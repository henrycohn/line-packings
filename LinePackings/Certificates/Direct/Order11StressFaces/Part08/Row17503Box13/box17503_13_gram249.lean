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
private def box17503_13_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram163_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_13_gram249_run0 : Option (Grid 11) := box17503_13_gram249_run0Rows.map Grid.ofRows
private theorem box17503_13_gram249_run0_eq : (box17503_13_gram163_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_13_gram249_run0 := by decide +kernel

private theorem box17503_13_gram249_run : box17503_13_gram163_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_13_gram249_run0 :=
  box17503_13_gram249_run0_eq

private def box17503_13_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram249_run0 0 0 1 10 (76457783358413) false).map Grid.toRows)
private def box17503_13_gram249_left : Option (Grid 11) := box17503_13_gram249_leftRows.map Grid.ofRows
private theorem box17503_13_gram249_left_eq : splitChild? row17503Orientation.signs box17503_13_gram249_run0 0 0 1 10 (76457783358413) false = box17503_13_gram249_left := by decide +kernel

private def box17503_13_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram249_run0 0 0 1 10 (76457783358413) true).map Grid.toRows)
private def box17503_13_gram249_right : Option (Grid 11) := box17503_13_gram249_rightRows.map Grid.ofRows
private theorem box17503_13_gram249_right_eq : splitChild? row17503Orientation.signs box17503_13_gram249_run0 0 0 1 10 (76457783358413) true = box17503_13_gram249_right := by decide +kernel

private theorem box17503_13_gram250_run : box17503_13_gram249_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram249_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram249_left

private def box17503_13_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram249_left 0 0 8 10 (-175480232555113) false).map Grid.toRows)
private def box17503_13_gram250_left : Option (Grid 11) := box17503_13_gram250_leftRows.map Grid.ofRows
private theorem box17503_13_gram250_left_eq : splitChild? row17503Orientation.signs box17503_13_gram249_left 0 0 8 10 (-175480232555113) false = box17503_13_gram250_left := by decide +kernel

private def box17503_13_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram249_left 0 0 8 10 (-175480232555113) true).map Grid.toRows)
private def box17503_13_gram250_right : Option (Grid 11) := box17503_13_gram250_rightRows.map Grid.ofRows
private theorem box17503_13_gram250_right_eq : splitChild? row17503Orientation.signs box17503_13_gram249_left 0 0 8 10 (-175480232555113) true = box17503_13_gram250_right := by decide +kernel

private def box17503_13_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram250_left.bind (run row17503Orientation.signs 5 0xa941904191a887a184a1))).map Grid.toRows)
private def box17503_13_gram251_run0 : Option (Grid 11) := box17503_13_gram251_run0Rows.map Grid.ofRows
private theorem box17503_13_gram251_run0_eq : (box17503_13_gram250_left.bind (run row17503Orientation.signs 5 0xa941904191a887a184a1)) = box17503_13_gram251_run0 := by decide +kernel

private theorem box17503_13_gram251_run : box17503_13_gram250_left.bind (run row17503Orientation.signs 5 0xa941904191a887a184a1) = box17503_13_gram251_run0 :=
  box17503_13_gram251_run0_eq

private def box17503_13_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram251_run0 0 0 1 8 (176191523173517) false).map Grid.toRows)
private def box17503_13_gram251_left : Option (Grid 11) := box17503_13_gram251_leftRows.map Grid.ofRows
private theorem box17503_13_gram251_left_eq : splitChild? row17503Orientation.signs box17503_13_gram251_run0 0 0 1 8 (176191523173517) false = box17503_13_gram251_left := by decide +kernel

private def box17503_13_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram251_run0 0 0 1 8 (176191523173517) true).map Grid.toRows)
private def box17503_13_gram251_right : Option (Grid 11) := box17503_13_gram251_rightRows.map Grid.ofRows
private theorem box17503_13_gram251_right_eq : splitChild? row17503Orientation.signs box17503_13_gram251_run0 0 0 1 8 (176191523173517) true = box17503_13_gram251_right := by decide +kernel

private def box17503_13_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram251_left.bind (run row17503Orientation.signs 8 0x21a721a6a285824342a1a671a271726142a02180321061a982a5a285a671a27121a061a9729682a5a28592a1a671a271a98061a9a697729682a5619492a190a1a271a98064a9729697a192a190a121a0a98090a1a0414031a98090a14381a0414031718384a14381a0818031))).map Grid.toRows)
private def box17503_13_gram252_run0 : Option (Grid 11) := box17503_13_gram252_run0Rows.map Grid.ofRows
private theorem box17503_13_gram252_run0_eq : (box17503_13_gram251_left.bind (run row17503Orientation.signs 8 0x21a721a6a285824342a1a671a271726142a02180321061a982a5a285a671a27121a061a9729682a5a28592a1a671a271a98061a9a697729682a5619492a190a1a271a98064a9729697a192a190a121a0a98090a1a0414031a98090a14381a0414031718384a14381a0818031)) = box17503_13_gram252_run0 := by decide +kernel

private def box17503_13_gram252_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram252_run0.bind (run row17503Orientation.signs 8 0x21a721a6a285824342a1a671a271726142a02180321061a982a5a285a671a27121a061a9729682a5a28592a1a671a271a98061a9a697729682a5619492a190a1a271a98064a9729697a192a190a121a0a98090a1a0414031a98090a1))).map Grid.toRows)
private def box17503_13_gram252_run8 : Option (Grid 11) := box17503_13_gram252_run8Rows.map Grid.ofRows
private theorem box17503_13_gram252_run8_eq : (box17503_13_gram252_run0.bind (run row17503Orientation.signs 8 0x21a721a6a285824342a1a671a271726142a02180321061a982a5a285a671a27121a061a9729682a5a28592a1a671a271a98061a9a697729682a5619492a190a1a271a98064a9729697a192a190a121a0a98090a1a0414031a98090a1)) = box17503_13_gram252_run8 := by decide +kernel

private def box17503_13_gram252_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram252_run8.bind (run row17503Orientation.signs 8 0x21a721a6a285824342a1a671a271726142a02180321061a982a5a285a671a27121a061a9729682a5a28592a1a671a271a98061a9a697729682a5619492a190a1a271a98064a9729697a192a1))).map Grid.toRows)
private def box17503_13_gram252_run16 : Option (Grid 11) := box17503_13_gram252_run16Rows.map Grid.ofRows
private theorem box17503_13_gram252_run16_eq : (box17503_13_gram252_run8.bind (run row17503Orientation.signs 8 0x21a721a6a285824342a1a671a271726142a02180321061a982a5a285a671a27121a061a9729682a5a28592a1a671a271a98061a9a697729682a5619492a190a1a271a98064a9729697a192a1)) = box17503_13_gram252_run16 := by decide +kernel

private def box17503_13_gram252_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram252_run16.bind (run row17503Orientation.signs 8 0x21a721a6a285824342a1a671a271726142a02180321061a982a5a285a671a27121a061a9729682a5a28592a1a671a271a98061a9a697729682a56194))).map Grid.toRows)
private def box17503_13_gram252_run24 : Option (Grid 11) := box17503_13_gram252_run24Rows.map Grid.ofRows
private theorem box17503_13_gram252_run24_eq : (box17503_13_gram252_run16.bind (run row17503Orientation.signs 8 0x21a721a6a285824342a1a671a271726142a02180321061a982a5a285a671a27121a061a9729682a5a28592a1a671a271a98061a9a697729682a56194)) = box17503_13_gram252_run24 := by decide +kernel

private def box17503_13_gram252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram252_run24.bind (run row17503Orientation.signs 8 0x21a721a6a285824342a1a671a271726142a02180321061a982a5a285a671a27121a061a9729682a5a28592a1))).map Grid.toRows)
private def box17503_13_gram252_run32 : Option (Grid 11) := box17503_13_gram252_run32Rows.map Grid.ofRows
private theorem box17503_13_gram252_run32_eq : (box17503_13_gram252_run24.bind (run row17503Orientation.signs 8 0x21a721a6a285824342a1a671a271726142a02180321061a982a5a285a671a27121a061a9729682a5a28592a1)) = box17503_13_gram252_run32 := by decide +kernel

private def box17503_13_gram252_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram252_run32.bind (run row17503Orientation.signs 8 0x21a721a6a285824342a1a671a271726142a02180321061a982a5a285))).map Grid.toRows)
private def box17503_13_gram252_run40 : Option (Grid 11) := box17503_13_gram252_run40Rows.map Grid.ofRows
private theorem box17503_13_gram252_run40_eq : (box17503_13_gram252_run32.bind (run row17503Orientation.signs 8 0x21a721a6a285824342a1a671a271726142a02180321061a982a5a285)) = box17503_13_gram252_run40 := by decide +kernel

private def box17503_13_gram252_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram252_run40.bind (run row17503Orientation.signs 6 0x21a721a6a285824342a1a671))).map Grid.toRows)
private def box17503_13_gram252_run48 : Option (Grid 11) := box17503_13_gram252_run48Rows.map Grid.ofRows
private theorem box17503_13_gram252_run48_eq : (box17503_13_gram252_run40.bind (run row17503Orientation.signs 6 0x21a721a6a285824342a1a671)) = box17503_13_gram252_run48 := by decide +kernel

private theorem box17503_13_gram252_run : box17503_13_gram251_left.bind (run row17503Orientation.signs 54 0x21a721a6a285824342a1a671a271726142a02180321061a982a5a285a671a27121a061a9729682a5a28592a1a671a271a98061a9a697729682a5619492a190a1a271a98064a9729697a192a190a121a0a98090a1a0414031a98090a14381a0414031718384a14381a0818031) = box17503_13_gram252_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x21a721a6a285824342a1a671a271726142a02180321061a982a5a285a671a27121a061a9729682a5a28592a1a671a271a98061a9a697729682a5619492a190a1a271a98064a9729697a192a190a121a0a98090a1a0414031a98090a14381a0414031718384a14381a0818031 box17503_13_gram252_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x21a721a6a285824342a1a671a271726142a02180321061a982a5a285a671a27121a061a9729682a5a28592a1a671a271a98061a9a697729682a5619492a190a1a271a98064a9729697a192a190a121a0a98090a1a0414031a98090a1 box17503_13_gram252_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x21a721a6a285824342a1a671a271726142a02180321061a982a5a285a671a27121a061a9729682a5a28592a1a671a271a98061a9a697729682a5619492a190a1a271a98064a9729697a192a1 box17503_13_gram252_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x21a721a6a285824342a1a671a271726142a02180321061a982a5a285a671a27121a061a9729682a5a28592a1a671a271a98061a9a697729682a56194 box17503_13_gram252_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x21a721a6a285824342a1a671a271726142a02180321061a982a5a285a671a27121a061a9729682a5a28592a1 box17503_13_gram252_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x21a721a6a285824342a1a671a271726142a02180321061a982a5a285 box17503_13_gram252_run40_eq (box17503_13_gram252_run48_eq))))))

def box17503_13_gram252 : Tree 11 := .close 54 0x21a721a6a285824342a1a671a271726142a02180321061a982a5a285a671a27121a061a9729682a5a28592a1a671a271a98061a9a697729682a5619492a190a1a271a98064a9729697a192a190a121a0a98090a1a0414031a98090a14381a0414031718384a14381a0818031
private theorem box17503_13_gram252_checked : box17503_13_gram252.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram251_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram252_run (by decide +kernel)

private def box17503_13_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram251_right.bind (run row17503Orientation.signs 2 0xa0848431))).map Grid.toRows)
private def box17503_13_gram253_run0 : Option (Grid 11) := box17503_13_gram253_run0Rows.map Grid.ofRows
private theorem box17503_13_gram253_run0_eq : (box17503_13_gram251_right.bind (run row17503Orientation.signs 2 0xa0848431)) = box17503_13_gram253_run0 := by decide +kernel

private theorem box17503_13_gram253_run : box17503_13_gram251_right.bind (run row17503Orientation.signs 2 0xa0848431) = box17503_13_gram253_run0 :=
  box17503_13_gram253_run0_eq

def box17503_13_gram253 : Tree 11 := .close 2 0xa0848431
private theorem box17503_13_gram253_checked : box17503_13_gram253.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram251_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram253_run (by decide +kernel)

def box17503_13_gram251 : Tree 11 := .split 5 0xa941904191a887a184a1 1 8 (176191523173517) box17503_13_gram252 box17503_13_gram253
private theorem box17503_13_gram251_checked : box17503_13_gram251.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram250_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram251_run box17503_13_gram251_left_eq box17503_13_gram251_right_eq box17503_13_gram252_checked box17503_13_gram253_checked

private theorem box17503_13_gram254_run : box17503_13_gram250_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram250_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram250_right

private def box17503_13_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram250_right 0 0 1 8 (176191523173517) false).map Grid.toRows)
private def box17503_13_gram254_left : Option (Grid 11) := box17503_13_gram254_leftRows.map Grid.ofRows
private theorem box17503_13_gram254_left_eq : splitChild? row17503Orientation.signs box17503_13_gram250_right 0 0 1 8 (176191523173517) false = box17503_13_gram254_left := by decide +kernel

private def box17503_13_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram250_right 0 0 1 8 (176191523173517) true).map Grid.toRows)
private def box17503_13_gram254_right : Option (Grid 11) := box17503_13_gram254_rightRows.map Grid.ofRows
private theorem box17503_13_gram254_right_eq : splitChild? row17503Orientation.signs box17503_13_gram250_right 0 0 1 8 (176191523173517) true = box17503_13_gram254_right := by decide +kernel

private def box17503_13_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram254_left.bind (run row17503Orientation.signs 4 0x90839381a0818031))).map Grid.toRows)
private def box17503_13_gram255_run0 : Option (Grid 11) := box17503_13_gram255_run0Rows.map Grid.ofRows
private theorem box17503_13_gram255_run0_eq : (box17503_13_gram254_left.bind (run row17503Orientation.signs 4 0x90839381a0818031)) = box17503_13_gram255_run0 := by decide +kernel

private theorem box17503_13_gram255_run : box17503_13_gram254_left.bind (run row17503Orientation.signs 4 0x90839381a0818031) = box17503_13_gram255_run0 :=
  box17503_13_gram255_run0_eq

private def box17503_13_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram255_run0 0 0 8 10 (-163102426405526) false).map Grid.toRows)
private def box17503_13_gram255_left : Option (Grid 11) := box17503_13_gram255_leftRows.map Grid.ofRows
private theorem box17503_13_gram255_left_eq : splitChild? row17503Orientation.signs box17503_13_gram255_run0 0 0 8 10 (-163102426405526) false = box17503_13_gram255_left := by decide +kernel

private def box17503_13_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram255_run0 0 0 8 10 (-163102426405526) true).map Grid.toRows)
private def box17503_13_gram255_right : Option (Grid 11) := box17503_13_gram255_rightRows.map Grid.ofRows
private theorem box17503_13_gram255_right_eq : splitChild? row17503Orientation.signs box17503_13_gram255_run0 0 0 8 10 (-163102426405526) true = box17503_13_gram255_right := by decide +kernel

private def box17503_13_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram255_left.bind (run row17503Orientation.signs 3 0x91a8a981a081))).map Grid.toRows)
private def box17503_13_gram256_run0 : Option (Grid 11) := box17503_13_gram256_run0Rows.map Grid.ofRows
private theorem box17503_13_gram256_run0_eq : (box17503_13_gram255_left.bind (run row17503Orientation.signs 3 0x91a8a981a081)) = box17503_13_gram256_run0 := by decide +kernel

private theorem box17503_13_gram256_run : box17503_13_gram255_left.bind (run row17503Orientation.signs 3 0x91a8a981a081) = box17503_13_gram256_run0 :=
  box17503_13_gram256_run0_eq

private def box17503_13_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram256_run0 0 0 1 10 (64079977208826) false).map Grid.toRows)
private def box17503_13_gram256_left : Option (Grid 11) := box17503_13_gram256_leftRows.map Grid.ofRows
private theorem box17503_13_gram256_left_eq : splitChild? row17503Orientation.signs box17503_13_gram256_run0 0 0 1 10 (64079977208826) false = box17503_13_gram256_left := by decide +kernel

private def box17503_13_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram256_run0 0 0 1 10 (64079977208826) true).map Grid.toRows)
private def box17503_13_gram256_right : Option (Grid 11) := box17503_13_gram256_rightRows.map Grid.ofRows
private theorem box17503_13_gram256_right_eq : splitChild? row17503Orientation.signs box17503_13_gram256_run0 0 0 1 10 (64079977208826) true = box17503_13_gram256_right := by decide +kernel

private def box17503_13_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram256_left.bind (run row17503Orientation.signs 5 0x90a1a0414031438184a1))).map Grid.toRows)
private def box17503_13_gram257_run0 : Option (Grid 11) := box17503_13_gram257_run0Rows.map Grid.ofRows
private theorem box17503_13_gram257_run0_eq : (box17503_13_gram256_left.bind (run row17503Orientation.signs 5 0x90a1a0414031438184a1)) = box17503_13_gram257_run0 := by decide +kernel

private theorem box17503_13_gram257_run : box17503_13_gram256_left.bind (run row17503Orientation.signs 5 0x90a1a0414031438184a1) = box17503_13_gram257_run0 :=
  box17503_13_gram257_run0_eq

private def box17503_13_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram257_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram257_left : Option (Grid 11) := box17503_13_gram257_leftRows.map Grid.ofRows
private theorem box17503_13_gram257_left_eq : splitChild? row17503Orientation.signs box17503_13_gram257_run0 0 0 1 8 (164169362333132) false = box17503_13_gram257_left := by decide +kernel

private def box17503_13_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram257_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram257_right : Option (Grid 11) := box17503_13_gram257_rightRows.map Grid.ofRows
private theorem box17503_13_gram257_right_eq : splitChild? row17503Orientation.signs box17503_13_gram257_run0 0 0 1 8 (164169362333132) true = box17503_13_gram257_right := by decide +kernel

private def box17503_13_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram257_left.bind (run row17503Orientation.signs 8 0x715275a151a8729697a192a1a25121a0a980512051a850a8a08190818031))).map Grid.toRows)
private def box17503_13_gram258_run0 : Option (Grid 11) := box17503_13_gram258_run0Rows.map Grid.ofRows
private theorem box17503_13_gram258_run0_eq : (box17503_13_gram257_left.bind (run row17503Orientation.signs 8 0x715275a151a8729697a192a1a25121a0a980512051a850a8a08190818031)) = box17503_13_gram258_run0 := by decide +kernel

private def box17503_13_gram258_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram258_run0.bind (run row17503Orientation.signs 7 0x715275a151a8729697a192a1a251))).map Grid.toRows)
private def box17503_13_gram258_run8 : Option (Grid 11) := box17503_13_gram258_run8Rows.map Grid.ofRows
private theorem box17503_13_gram258_run8_eq : (box17503_13_gram258_run0.bind (run row17503Orientation.signs 7 0x715275a151a8729697a192a1a251)) = box17503_13_gram258_run8 := by decide +kernel

private theorem box17503_13_gram258_run : box17503_13_gram257_left.bind (run row17503Orientation.signs 15 0x715275a151a8729697a192a1a25121a0a980512051a850a8a08190818031) = box17503_13_gram258_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x715275a151a8729697a192a1a25121a0a980512051a850a8a08190818031 box17503_13_gram258_run0_eq (box17503_13_gram258_run8_eq)

def box17503_13_gram258 : Tree 11 := .close 15 0x715275a151a8729697a192a1a25121a0a980512051a850a8a08190818031
private theorem box17503_13_gram258_checked : box17503_13_gram258.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram257_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram258_run (by decide +kernel)

private def box17503_13_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram257_right.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a0a980512051a850a8718387a1a08190818031))).map Grid.toRows)
private def box17503_13_gram259_run0 : Option (Grid 11) := box17503_13_gram259_run0Rows.map Grid.ofRows
private theorem box17503_13_gram259_run0_eq : (box17503_13_gram257_right.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a0a980512051a850a8718387a1a08190818031)) = box17503_13_gram259_run0 := by decide +kernel

private def box17503_13_gram259_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram259_run0.bind (run row17503Orientation.signs 7 0x21a7729697a192a1a25121a0a980))).map Grid.toRows)
private def box17503_13_gram259_run8 : Option (Grid 11) := box17503_13_gram259_run8Rows.map Grid.ofRows
private theorem box17503_13_gram259_run8_eq : (box17503_13_gram259_run0.bind (run row17503Orientation.signs 7 0x21a7729697a192a1a25121a0a980)) = box17503_13_gram259_run8 := by decide +kernel

private theorem box17503_13_gram259_run : box17503_13_gram257_right.bind (run row17503Orientation.signs 15 0x21a7729697a192a1a25121a0a980512051a850a8718387a1a08190818031) = box17503_13_gram259_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x21a7729697a192a1a25121a0a980512051a850a8718387a1a08190818031 box17503_13_gram259_run0_eq (box17503_13_gram259_run8_eq)

def box17503_13_gram259 : Tree 11 := .close 15 0x21a7729697a192a1a25121a0a980512051a850a8718387a1a08190818031
private theorem box17503_13_gram259_checked : box17503_13_gram259.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram257_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram259_run (by decide +kernel)

def box17503_13_gram257 : Tree 11 := .split 5 0x90a1a0414031438184a1 1 8 (164169362333132) box17503_13_gram258 box17503_13_gram259
private theorem box17503_13_gram257_checked : box17503_13_gram257.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram256_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram257_run box17503_13_gram257_left_eq box17503_13_gram257_right_eq box17503_13_gram258_checked box17503_13_gram259_checked

private def box17503_13_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram256_right.bind (run row17503Orientation.signs 8 0x3210729692a121a0a041403197a14381a94191a8718387a184a1a081))).map Grid.toRows)
private def box17503_13_gram260_run0 : Option (Grid 11) := box17503_13_gram260_run0Rows.map Grid.ofRows
private theorem box17503_13_gram260_run0_eq : (box17503_13_gram256_right.bind (run row17503Orientation.signs 8 0x3210729692a121a0a041403197a14381a94191a8718387a184a1a081)) = box17503_13_gram260_run0 := by decide +kernel

private def box17503_13_gram260_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram260_run0.bind (run row17503Orientation.signs 6 0x3210729692a121a0a0414031))).map Grid.toRows)
private def box17503_13_gram260_run8 : Option (Grid 11) := box17503_13_gram260_run8Rows.map Grid.ofRows
private theorem box17503_13_gram260_run8_eq : (box17503_13_gram260_run0.bind (run row17503Orientation.signs 6 0x3210729692a121a0a0414031)) = box17503_13_gram260_run8 := by decide +kernel

private theorem box17503_13_gram260_run : box17503_13_gram256_right.bind (run row17503Orientation.signs 14 0x3210729692a121a0a041403197a14381a94191a8718387a184a1a081) = box17503_13_gram260_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x3210729692a121a0a041403197a14381a94191a8718387a184a1a081 box17503_13_gram260_run0_eq (box17503_13_gram260_run8_eq)

private def box17503_13_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram260_run8 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram260_left : Option (Grid 11) := box17503_13_gram260_leftRows.map Grid.ofRows
private theorem box17503_13_gram260_left_eq : splitChild? row17503Orientation.signs box17503_13_gram260_run8 0 0 1 8 (164169362333132) false = box17503_13_gram260_left := by decide +kernel

private def box17503_13_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram260_run8 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram260_right : Option (Grid 11) := box17503_13_gram260_rightRows.map Grid.ofRows
private theorem box17503_13_gram260_right_eq : splitChild? row17503Orientation.signs box17503_13_gram260_run8 0 0 1 8 (164169362333132) true = box17503_13_gram260_right := by decide +kernel

private def box17503_13_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram260_left.bind (run row17503Orientation.signs 8 0xa852a27182312130321032a8729682a5a28597a192a1a271a341823121a07183a3814381a0818031))).map Grid.toRows)
private def box17503_13_gram261_run0 : Option (Grid 11) := box17503_13_gram261_run0Rows.map Grid.ofRows
private theorem box17503_13_gram261_run0_eq : (box17503_13_gram260_left.bind (run row17503Orientation.signs 8 0xa852a27182312130321032a8729682a5a28597a192a1a271a341823121a07183a3814381a0818031)) = box17503_13_gram261_run0 := by decide +kernel

private def box17503_13_gram261_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram261_run0.bind (run row17503Orientation.signs 8 0xa852a27182312130321032a8729682a5a28597a192a1a271))).map Grid.toRows)
private def box17503_13_gram261_run8 : Option (Grid 11) := box17503_13_gram261_run8Rows.map Grid.ofRows
private theorem box17503_13_gram261_run8_eq : (box17503_13_gram261_run0.bind (run row17503Orientation.signs 8 0xa852a27182312130321032a8729682a5a28597a192a1a271)) = box17503_13_gram261_run8 := by decide +kernel

private def box17503_13_gram261_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram261_run8.bind (run row17503Orientation.signs 4 0xa852a27182312130))).map Grid.toRows)
private def box17503_13_gram261_run16 : Option (Grid 11) := box17503_13_gram261_run16Rows.map Grid.ofRows
private theorem box17503_13_gram261_run16_eq : (box17503_13_gram261_run8.bind (run row17503Orientation.signs 4 0xa852a27182312130)) = box17503_13_gram261_run16 := by decide +kernel

private theorem box17503_13_gram261_run : box17503_13_gram260_left.bind (run row17503Orientation.signs 20 0xa852a27182312130321032a8729682a5a28597a192a1a271a341823121a07183a3814381a0818031) = box17503_13_gram261_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa852a27182312130321032a8729682a5a28597a192a1a271a341823121a07183a3814381a0818031 box17503_13_gram261_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa852a27182312130321032a8729682a5a28597a192a1a271 box17503_13_gram261_run8_eq (box17503_13_gram261_run16_eq))

def box17503_13_gram261 : Tree 11 := .close 20 0xa852a27182312130321032a8729682a5a28597a192a1a271a341823121a07183a3814381a0818031
private theorem box17503_13_gram261_checked : box17503_13_gram261.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram260_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram261_run (by decide +kernel)

private def box17503_13_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram260_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a0512091a851a850a8718387a1a0818031))).map Grid.toRows)
private def box17503_13_gram262_run0 : Option (Grid 11) := box17503_13_gram262_run0Rows.map Grid.ofRows
private theorem box17503_13_gram262_run0_eq : (box17503_13_gram260_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a0512091a851a850a8718387a1a0818031)) = box17503_13_gram262_run0 := by decide +kernel

private def box17503_13_gram262_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram262_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a251a94121a0))).map Grid.toRows)
private def box17503_13_gram262_run8 : Option (Grid 11) := box17503_13_gram262_run8Rows.map Grid.ofRows
private theorem box17503_13_gram262_run8_eq : (box17503_13_gram262_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a251a94121a0)) = box17503_13_gram262_run8 := by decide +kernel

private theorem box17503_13_gram262_run : box17503_13_gram260_right.bind (run row17503Orientation.signs 15 0x927697a192a172a1a251a94121a0512091a851a850a8718387a1a0818031) = box17503_13_gram262_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x927697a192a172a1a251a94121a0512091a851a850a8718387a1a0818031 box17503_13_gram262_run0_eq (box17503_13_gram262_run8_eq)

def box17503_13_gram262 : Tree 11 := .close 15 0x927697a192a172a1a251a94121a0512091a851a850a8718387a1a0818031
private theorem box17503_13_gram262_checked : box17503_13_gram262.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram260_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram262_run (by decide +kernel)

def box17503_13_gram260 : Tree 11 := .split 14 0x3210729692a121a0a041403197a14381a94191a8718387a184a1a081 1 8 (164169362333132) box17503_13_gram261 box17503_13_gram262
private theorem box17503_13_gram260_checked : box17503_13_gram260.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram256_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram260_run box17503_13_gram260_left_eq box17503_13_gram260_right_eq box17503_13_gram261_checked box17503_13_gram262_checked

def box17503_13_gram256 : Tree 11 := .split 3 0x91a8a981a081 1 10 (64079977208826) box17503_13_gram257 box17503_13_gram260
private theorem box17503_13_gram256_checked : box17503_13_gram256.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram255_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram256_run box17503_13_gram256_left_eq box17503_13_gram256_right_eq box17503_13_gram257_checked box17503_13_gram260_checked

private def box17503_13_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram255_right.bind (run row17503Orientation.signs 4 0x9083938191a8a285))).map Grid.toRows)
private def box17503_13_gram263_run0 : Option (Grid 11) := box17503_13_gram263_run0Rows.map Grid.ofRows
private theorem box17503_13_gram263_run0_eq : (box17503_13_gram255_right.bind (run row17503Orientation.signs 4 0x9083938191a8a285)) = box17503_13_gram263_run0 := by decide +kernel

private theorem box17503_13_gram263_run : box17503_13_gram255_right.bind (run row17503Orientation.signs 4 0x9083938191a8a285) = box17503_13_gram263_run0 :=
  box17503_13_gram263_run0_eq

private def box17503_13_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram263_run0 0 0 1 10 (64079977208826) false).map Grid.toRows)
private def box17503_13_gram263_left : Option (Grid 11) := box17503_13_gram263_leftRows.map Grid.ofRows
private theorem box17503_13_gram263_left_eq : splitChild? row17503Orientation.signs box17503_13_gram263_run0 0 0 1 10 (64079977208826) false = box17503_13_gram263_left := by decide +kernel

private def box17503_13_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram263_run0 0 0 1 10 (64079977208826) true).map Grid.toRows)
private def box17503_13_gram263_right : Option (Grid 11) := box17503_13_gram263_rightRows.map Grid.ofRows
private theorem box17503_13_gram263_right_eq : splitChild? row17503Orientation.signs box17503_13_gram263_run0 0 0 1 10 (64079977208826) true = box17503_13_gram263_right := by decide +kernel

private def box17503_13_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram263_left.bind (run row17503Orientation.signs 8 0x90a1a98090a1a98090a1a980a0414031438184a1))).map Grid.toRows)
private def box17503_13_gram264_run0 : Option (Grid 11) := box17503_13_gram264_run0Rows.map Grid.ofRows
private theorem box17503_13_gram264_run0_eq : (box17503_13_gram263_left.bind (run row17503Orientation.signs 8 0x90a1a98090a1a98090a1a980a0414031438184a1)) = box17503_13_gram264_run0 := by decide +kernel

private def box17503_13_gram264_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram264_run0.bind (run row17503Orientation.signs 2 0x90a1a980))).map Grid.toRows)
private def box17503_13_gram264_run8 : Option (Grid 11) := box17503_13_gram264_run8Rows.map Grid.ofRows
private theorem box17503_13_gram264_run8_eq : (box17503_13_gram264_run0.bind (run row17503Orientation.signs 2 0x90a1a980)) = box17503_13_gram264_run8 := by decide +kernel

private theorem box17503_13_gram264_run : box17503_13_gram263_left.bind (run row17503Orientation.signs 10 0x90a1a98090a1a98090a1a980a0414031438184a1) = box17503_13_gram264_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x90a1a98090a1a98090a1a980a0414031438184a1 box17503_13_gram264_run0_eq (box17503_13_gram264_run8_eq)

private def box17503_13_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram264_run8 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram264_left : Option (Grid 11) := box17503_13_gram264_leftRows.map Grid.ofRows
private theorem box17503_13_gram264_left_eq : splitChild? row17503Orientation.signs box17503_13_gram264_run8 0 0 1 8 (164169362333132) false = box17503_13_gram264_left := by decide +kernel

private def box17503_13_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram264_run8 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram264_right : Option (Grid 11) := box17503_13_gram264_rightRows.map Grid.ofRows
private theorem box17503_13_gram264_right_eq : splitChild? row17503Orientation.signs box17503_13_gram264_run8 0 0 1 8 (164169362333132) true = box17503_13_gram264_right := by decide +kernel

private def box17503_13_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram264_left.bind (run row17503Orientation.signs 8 0xa85282a1a271a25121a021a951a872969276a28597a192a172a1a25182a021a0a980512051a850a8918484a1a08190818031))).map Grid.toRows)
private def box17503_13_gram265_run0 : Option (Grid 11) := box17503_13_gram265_run0Rows.map Grid.ofRows
private theorem box17503_13_gram265_run0_eq : (box17503_13_gram264_left.bind (run row17503Orientation.signs 8 0xa85282a1a271a25121a021a951a872969276a28597a192a172a1a25182a021a0a980512051a850a8918484a1a08190818031)) = box17503_13_gram265_run0 := by decide +kernel

private def box17503_13_gram265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram265_run0.bind (run row17503Orientation.signs 8 0xa85282a1a271a25121a021a951a872969276a28597a192a172a1a25182a021a0a980))).map Grid.toRows)
private def box17503_13_gram265_run8 : Option (Grid 11) := box17503_13_gram265_run8Rows.map Grid.ofRows
private theorem box17503_13_gram265_run8_eq : (box17503_13_gram265_run0.bind (run row17503Orientation.signs 8 0xa85282a1a271a25121a021a951a872969276a28597a192a172a1a25182a021a0a980)) = box17503_13_gram265_run8 := by decide +kernel

private def box17503_13_gram265_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram265_run8.bind (run row17503Orientation.signs 8 0xa85282a1a271a25121a021a951a872969276))).map Grid.toRows)
private def box17503_13_gram265_run16 : Option (Grid 11) := box17503_13_gram265_run16Rows.map Grid.ofRows
private theorem box17503_13_gram265_run16_eq : (box17503_13_gram265_run8.bind (run row17503Orientation.signs 8 0xa85282a1a271a25121a021a951a872969276)) = box17503_13_gram265_run16 := by decide +kernel

private def box17503_13_gram265_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram265_run16.bind (run row17503Orientation.signs 1 0xa852))).map Grid.toRows)
private def box17503_13_gram265_run24 : Option (Grid 11) := box17503_13_gram265_run24Rows.map Grid.ofRows
private theorem box17503_13_gram265_run24_eq : (box17503_13_gram265_run16.bind (run row17503Orientation.signs 1 0xa852)) = box17503_13_gram265_run24 := by decide +kernel

private theorem box17503_13_gram265_run : box17503_13_gram264_left.bind (run row17503Orientation.signs 25 0xa85282a1a271a25121a021a951a872969276a28597a192a172a1a25182a021a0a980512051a850a8918484a1a08190818031) = box17503_13_gram265_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa85282a1a271a25121a021a951a872969276a28597a192a172a1a25182a021a0a980512051a850a8918484a1a08190818031 box17503_13_gram265_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa85282a1a271a25121a021a951a872969276a28597a192a172a1a25182a021a0a980 box17503_13_gram265_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa85282a1a271a25121a021a951a872969276 box17503_13_gram265_run16_eq (box17503_13_gram265_run24_eq)))

def box17503_13_gram265 : Tree 11 := .close 25 0xa85282a1a271a25121a021a951a872969276a28597a192a172a1a25182a021a0a980512051a850a8918484a1a08190818031
private theorem box17503_13_gram265_checked : box17503_13_gram265.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram264_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram265_run (by decide +kernel)

private def box17503_13_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram264_right.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a0a98051a89081a251a041403121a0512051a850a891844381a08184318031))).map Grid.toRows)
private def box17503_13_gram266_run0 : Option (Grid 11) := box17503_13_gram266_run0Rows.map Grid.ofRows
private theorem box17503_13_gram266_run0_eq : (box17503_13_gram264_right.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a0a98051a89081a251a041403121a0512051a850a891844381a08184318031)) = box17503_13_gram266_run0 := by decide +kernel

private def box17503_13_gram266_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram266_run0.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a0a98051a89081a251a041403121a0))).map Grid.toRows)
private def box17503_13_gram266_run8 : Option (Grid 11) := box17503_13_gram266_run8Rows.map Grid.ofRows
private theorem box17503_13_gram266_run8_eq : (box17503_13_gram266_run0.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a0a98051a89081a251a041403121a0)) = box17503_13_gram266_run8 := by decide +kernel

private def box17503_13_gram266_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram266_run8.bind (run row17503Orientation.signs 5 0x21a7729697a192a1a251))).map Grid.toRows)
private def box17503_13_gram266_run16 : Option (Grid 11) := box17503_13_gram266_run16Rows.map Grid.ofRows
private theorem box17503_13_gram266_run16_eq : (box17503_13_gram266_run8.bind (run row17503Orientation.signs 5 0x21a7729697a192a1a251)) = box17503_13_gram266_run16 := by decide +kernel

private theorem box17503_13_gram266_run : box17503_13_gram264_right.bind (run row17503Orientation.signs 21 0x21a7729697a192a1a25121a0a98051a89081a251a041403121a0512051a850a891844381a08184318031) = box17503_13_gram266_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a7729697a192a1a25121a0a98051a89081a251a041403121a0512051a850a891844381a08184318031 box17503_13_gram266_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a7729697a192a1a25121a0a98051a89081a251a041403121a0 box17503_13_gram266_run8_eq (box17503_13_gram266_run16_eq))

def box17503_13_gram266 : Tree 11 := .close 21 0x21a7729697a192a1a25121a0a98051a89081a251a041403121a0512051a850a891844381a08184318031
private theorem box17503_13_gram266_checked : box17503_13_gram266.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram264_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram266_run (by decide +kernel)

def box17503_13_gram264 : Tree 11 := .split 10 0x90a1a98090a1a98090a1a980a0414031438184a1 1 8 (164169362333132) box17503_13_gram265 box17503_13_gram266
private theorem box17503_13_gram264_checked : box17503_13_gram264.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram263_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram264_run box17503_13_gram264_left_eq box17503_13_gram264_right_eq box17503_13_gram265_checked box17503_13_gram266_checked

private def box17503_13_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram263_right.bind (run row17503Orientation.signs 8 0x90a1a341a04140314381a94191a884a1))).map Grid.toRows)
private def box17503_13_gram267_run0 : Option (Grid 11) := box17503_13_gram267_run0Rows.map Grid.ofRows
private theorem box17503_13_gram267_run0_eq : (box17503_13_gram263_right.bind (run row17503Orientation.signs 8 0x90a1a341a04140314381a94191a884a1)) = box17503_13_gram267_run0 := by decide +kernel

private theorem box17503_13_gram267_run : box17503_13_gram263_right.bind (run row17503Orientation.signs 8 0x90a1a341a04140314381a94191a884a1) = box17503_13_gram267_run0 :=
  box17503_13_gram267_run0_eq

private def box17503_13_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram267_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram267_left : Option (Grid 11) := box17503_13_gram267_leftRows.map Grid.ofRows
private theorem box17503_13_gram267_left_eq : splitChild? row17503Orientation.signs box17503_13_gram267_run0 0 0 1 8 (164169362333132) false = box17503_13_gram267_left := by decide +kernel

private def box17503_13_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram267_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram267_right : Option (Grid 11) := box17503_13_gram267_rightRows.map Grid.ofRows
private theorem box17503_13_gram267_right_eq : splitChild? row17503Orientation.signs box17503_13_gram267_run0 0 0 1 8 (164169362333132) true = box17503_13_gram267_right := by decide +kernel

private def box17503_13_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram267_left.bind (run row17503Orientation.signs 8 0x312021a932a8927682a572a1a25182a021a051a897a1a25121a0a980512051a850a8a381a08190818031))).map Grid.toRows)
private def box17503_13_gram268_run0 : Option (Grid 11) := box17503_13_gram268_run0Rows.map Grid.ofRows
private theorem box17503_13_gram268_run0_eq : (box17503_13_gram267_left.bind (run row17503Orientation.signs 8 0x312021a932a8927682a572a1a25182a021a051a897a1a25121a0a980512051a850a8a381a08190818031)) = box17503_13_gram268_run0 := by decide +kernel

private def box17503_13_gram268_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram268_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a572a1a25182a021a051a897a1a25121a0))).map Grid.toRows)
private def box17503_13_gram268_run8 : Option (Grid 11) := box17503_13_gram268_run8Rows.map Grid.ofRows
private theorem box17503_13_gram268_run8_eq : (box17503_13_gram268_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a572a1a25182a021a051a897a1a25121a0)) = box17503_13_gram268_run8 := by decide +kernel

private def box17503_13_gram268_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram268_run8.bind (run row17503Orientation.signs 5 0x312021a932a8927682a5))).map Grid.toRows)
private def box17503_13_gram268_run16 : Option (Grid 11) := box17503_13_gram268_run16Rows.map Grid.ofRows
private theorem box17503_13_gram268_run16_eq : (box17503_13_gram268_run8.bind (run row17503Orientation.signs 5 0x312021a932a8927682a5)) = box17503_13_gram268_run16 := by decide +kernel

private theorem box17503_13_gram268_run : box17503_13_gram267_left.bind (run row17503Orientation.signs 21 0x312021a932a8927682a572a1a25182a021a051a897a1a25121a0a980512051a850a8a381a08190818031) = box17503_13_gram268_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x312021a932a8927682a572a1a25182a021a051a897a1a25121a0a980512051a850a8a381a08190818031 box17503_13_gram268_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x312021a932a8927682a572a1a25182a021a051a897a1a25121a0 box17503_13_gram268_run8_eq (box17503_13_gram268_run16_eq))

def box17503_13_gram268 : Tree 11 := .close 21 0x312021a932a8927682a572a1a25182a021a051a897a1a25121a0a980512051a850a8a381a08190818031
private theorem box17503_13_gram268_checked : box17503_13_gram268.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram267_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram268_run (by decide +kernel)

private def box17503_13_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram267_right.bind (run row17503Orientation.signs 8 0x82312130321032a821a7729682a5a285824392a142a1a271a25142a021a05120321050a8729697a192a14381a341a041403121a0a98091a851a8718387a184a140a1a3814381a081908184318031))).map Grid.toRows)
private def box17503_13_gram269_run0 : Option (Grid 11) := box17503_13_gram269_run0Rows.map Grid.ofRows
private theorem box17503_13_gram269_run0_eq : (box17503_13_gram267_right.bind (run row17503Orientation.signs 8 0x82312130321032a821a7729682a5a285824392a142a1a271a25142a021a05120321050a8729697a192a14381a341a041403121a0a98091a851a8718387a184a140a1a3814381a081908184318031)) = box17503_13_gram269_run0 := by decide +kernel

private def box17503_13_gram269_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram269_run0.bind (run row17503Orientation.signs 8 0x82312130321032a821a7729682a5a285824392a142a1a271a25142a021a05120321050a8729697a192a14381a341a041403121a0a98091a851a8718387a1))).map Grid.toRows)
private def box17503_13_gram269_run8 : Option (Grid 11) := box17503_13_gram269_run8Rows.map Grid.ofRows
private theorem box17503_13_gram269_run8_eq : (box17503_13_gram269_run0.bind (run row17503Orientation.signs 8 0x82312130321032a821a7729682a5a285824392a142a1a271a25142a021a05120321050a8729697a192a14381a341a041403121a0a98091a851a8718387a1)) = box17503_13_gram269_run8 := by decide +kernel

private def box17503_13_gram269_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram269_run8.bind (run row17503Orientation.signs 8 0x82312130321032a821a7729682a5a285824392a142a1a271a25142a021a05120321050a8729697a192a14381a341))).map Grid.toRows)
private def box17503_13_gram269_run16 : Option (Grid 11) := box17503_13_gram269_run16Rows.map Grid.ofRows
private theorem box17503_13_gram269_run16_eq : (box17503_13_gram269_run8.bind (run row17503Orientation.signs 8 0x82312130321032a821a7729682a5a285824392a142a1a271a25142a021a05120321050a8729697a192a14381a341)) = box17503_13_gram269_run16 := by decide +kernel

private def box17503_13_gram269_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram269_run16.bind (run row17503Orientation.signs 8 0x82312130321032a821a7729682a5a285824392a142a1a271a25142a021a0))).map Grid.toRows)
private def box17503_13_gram269_run24 : Option (Grid 11) := box17503_13_gram269_run24Rows.map Grid.ofRows
private theorem box17503_13_gram269_run24_eq : (box17503_13_gram269_run16.bind (run row17503Orientation.signs 8 0x82312130321032a821a7729682a5a285824392a142a1a271a25142a021a0)) = box17503_13_gram269_run24 := by decide +kernel

private def box17503_13_gram269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram269_run24.bind (run row17503Orientation.signs 7 0x82312130321032a821a7729682a5))).map Grid.toRows)
private def box17503_13_gram269_run32 : Option (Grid 11) := box17503_13_gram269_run32Rows.map Grid.ofRows
private theorem box17503_13_gram269_run32_eq : (box17503_13_gram269_run24.bind (run row17503Orientation.signs 7 0x82312130321032a821a7729682a5)) = box17503_13_gram269_run32 := by decide +kernel

private theorem box17503_13_gram269_run : box17503_13_gram267_right.bind (run row17503Orientation.signs 39 0x82312130321032a821a7729682a5a285824392a142a1a271a25142a021a05120321050a8729697a192a14381a341a041403121a0a98091a851a8718387a184a140a1a3814381a081908184318031) = box17503_13_gram269_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x82312130321032a821a7729682a5a285824392a142a1a271a25142a021a05120321050a8729697a192a14381a341a041403121a0a98091a851a8718387a184a140a1a3814381a081908184318031 box17503_13_gram269_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x82312130321032a821a7729682a5a285824392a142a1a271a25142a021a05120321050a8729697a192a14381a341a041403121a0a98091a851a8718387a1 box17503_13_gram269_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x82312130321032a821a7729682a5a285824392a142a1a271a25142a021a05120321050a8729697a192a14381a341 box17503_13_gram269_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x82312130321032a821a7729682a5a285824392a142a1a271a25142a021a0 box17503_13_gram269_run24_eq (box17503_13_gram269_run32_eq))))

def box17503_13_gram269 : Tree 11 := .close 39 0x82312130321032a821a7729682a5a285824392a142a1a271a25142a021a05120321050a8729697a192a14381a341a041403121a0a98091a851a8718387a184a140a1a3814381a081908184318031
private theorem box17503_13_gram269_checked : box17503_13_gram269.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram267_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram269_run (by decide +kernel)

def box17503_13_gram267 : Tree 11 := .split 8 0x90a1a341a04140314381a94191a884a1 1 8 (164169362333132) box17503_13_gram268 box17503_13_gram269
private theorem box17503_13_gram267_checked : box17503_13_gram267.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram263_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram267_run box17503_13_gram267_left_eq box17503_13_gram267_right_eq box17503_13_gram268_checked box17503_13_gram269_checked

def box17503_13_gram263 : Tree 11 := .split 4 0x9083938191a8a285 1 10 (64079977208826) box17503_13_gram264 box17503_13_gram267
private theorem box17503_13_gram263_checked : box17503_13_gram263.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram255_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram263_run box17503_13_gram263_left_eq box17503_13_gram263_right_eq box17503_13_gram264_checked box17503_13_gram267_checked

def box17503_13_gram255 : Tree 11 := .split 4 0x90839381a0818031 8 10 (-163102426405526) box17503_13_gram256 box17503_13_gram263
private theorem box17503_13_gram255_checked : box17503_13_gram255.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram254_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram255_run box17503_13_gram255_left_eq box17503_13_gram255_right_eq box17503_13_gram256_checked box17503_13_gram263_checked

private def box17503_13_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram254_right.bind (run row17503Orientation.signs 8 0xa0414031438191a884a1a08184318031))).map Grid.toRows)
private def box17503_13_gram270_run0 : Option (Grid 11) := box17503_13_gram270_run0Rows.map Grid.ofRows
private theorem box17503_13_gram270_run0_eq : (box17503_13_gram254_right.bind (run row17503Orientation.signs 8 0xa0414031438191a884a1a08184318031)) = box17503_13_gram270_run0 := by decide +kernel

private theorem box17503_13_gram270_run : box17503_13_gram254_right.bind (run row17503Orientation.signs 8 0xa0414031438191a884a1a08184318031) = box17503_13_gram270_run0 :=
  box17503_13_gram270_run0_eq

private def box17503_13_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram270_run0 0 0 8 10 (-163102426405526) false).map Grid.toRows)
private def box17503_13_gram270_left : Option (Grid 11) := box17503_13_gram270_leftRows.map Grid.ofRows
private theorem box17503_13_gram270_left_eq : splitChild? row17503Orientation.signs box17503_13_gram270_run0 0 0 8 10 (-163102426405526) false = box17503_13_gram270_left := by decide +kernel

private def box17503_13_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram270_run0 0 0 8 10 (-163102426405526) true).map Grid.toRows)
private def box17503_13_gram270_right : Option (Grid 11) := box17503_13_gram270_rightRows.map Grid.ofRows
private theorem box17503_13_gram270_right_eq : splitChild? row17503Orientation.signs box17503_13_gram270_run0 0 0 8 10 (-163102426405526) true = box17503_13_gram270_right := by decide +kernel

private def box17503_13_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram270_left.bind (run row17503Orientation.signs 1 0xa084))).map Grid.toRows)
private def box17503_13_gram271_run0 : Option (Grid 11) := box17503_13_gram271_run0Rows.map Grid.ofRows
private theorem box17503_13_gram271_run0_eq : (box17503_13_gram270_left.bind (run row17503Orientation.signs 1 0xa084)) = box17503_13_gram271_run0 := by decide +kernel

private theorem box17503_13_gram271_run : box17503_13_gram270_left.bind (run row17503Orientation.signs 1 0xa084) = box17503_13_gram271_run0 :=
  box17503_13_gram271_run0_eq

def box17503_13_gram271 : Tree 11 := .close 1 0xa084
private theorem box17503_13_gram271_checked : box17503_13_gram271.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram270_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram271_run (by decide +kernel)

private theorem box17503_13_gram272_run : box17503_13_gram270_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram270_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram270_right

private def box17503_13_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram270_right 0 0 1 10 (64079977208826) false).map Grid.toRows)
private def box17503_13_gram272_left : Option (Grid 11) := box17503_13_gram272_leftRows.map Grid.ofRows
private theorem box17503_13_gram272_left_eq : splitChild? row17503Orientation.signs box17503_13_gram270_right 0 0 1 10 (64079977208826) false = box17503_13_gram272_left := by decide +kernel

private def box17503_13_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram270_right 0 0 1 10 (64079977208826) true).map Grid.toRows)
private def box17503_13_gram272_right : Option (Grid 11) := box17503_13_gram272_rightRows.map Grid.ofRows
private theorem box17503_13_gram272_right_eq : splitChild? row17503Orientation.signs box17503_13_gram270_right 0 0 1 10 (64079977208826) true = box17503_13_gram272_right := by decide +kernel

private def box17503_13_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram272_left.bind (run row17503Orientation.signs 8 0x32808230321032a882a5a285a271823121a0a3103210729697a192a1a941a04121a0))).map Grid.toRows)
private def box17503_13_gram273_run0 : Option (Grid 11) := box17503_13_gram273_run0Rows.map Grid.ofRows
private theorem box17503_13_gram273_run0_eq : (box17503_13_gram272_left.bind (run row17503Orientation.signs 8 0x32808230321032a882a5a285a271823121a0a3103210729697a192a1a941a04121a0)) = box17503_13_gram273_run0 := by decide +kernel

private def box17503_13_gram273_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram273_run0.bind (run row17503Orientation.signs 8 0x32808230321032a882a5a285a271823121a0))).map Grid.toRows)
private def box17503_13_gram273_run8 : Option (Grid 11) := box17503_13_gram273_run8Rows.map Grid.ofRows
private theorem box17503_13_gram273_run8_eq : (box17503_13_gram273_run0.bind (run row17503Orientation.signs 8 0x32808230321032a882a5a285a271823121a0)) = box17503_13_gram273_run8 := by decide +kernel

private def box17503_13_gram273_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram273_run8.bind (run row17503Orientation.signs 1 0x3280))).map Grid.toRows)
private def box17503_13_gram273_run16 : Option (Grid 11) := box17503_13_gram273_run16Rows.map Grid.ofRows
private theorem box17503_13_gram273_run16_eq : (box17503_13_gram273_run8.bind (run row17503Orientation.signs 1 0x3280)) = box17503_13_gram273_run16 := by decide +kernel

private theorem box17503_13_gram273_run : box17503_13_gram272_left.bind (run row17503Orientation.signs 17 0x32808230321032a882a5a285a271823121a0a3103210729697a192a1a941a04121a0) = box17503_13_gram273_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x32808230321032a882a5a285a271823121a0a3103210729697a192a1a941a04121a0 box17503_13_gram273_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x32808230321032a882a5a285a271823121a0 box17503_13_gram273_run8_eq (box17503_13_gram273_run16_eq))

def box17503_13_gram273 : Tree 11 := .close 17 0x32808230321032a882a5a285a271823121a0a3103210729697a192a1a941a04121a0
private theorem box17503_13_gram273_checked : box17503_13_gram273.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram272_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram273_run (by decide +kernel)

private def box17503_13_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram272_right.bind (run row17503Orientation.signs 8 0xa285824342a1a27142803210729697a192a142a1a94142a021a091a884a140a1a081))).map Grid.toRows)
private def box17503_13_gram274_run0 : Option (Grid 11) := box17503_13_gram274_run0Rows.map Grid.ofRows
private theorem box17503_13_gram274_run0_eq : (box17503_13_gram272_right.bind (run row17503Orientation.signs 8 0xa285824342a1a27142803210729697a192a142a1a94142a021a091a884a140a1a081)) = box17503_13_gram274_run0 := by decide +kernel

private def box17503_13_gram274_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram274_run0.bind (run row17503Orientation.signs 8 0xa285824342a1a27142803210729697a192a1))).map Grid.toRows)
private def box17503_13_gram274_run8 : Option (Grid 11) := box17503_13_gram274_run8Rows.map Grid.ofRows
private theorem box17503_13_gram274_run8_eq : (box17503_13_gram274_run0.bind (run row17503Orientation.signs 8 0xa285824342a1a27142803210729697a192a1)) = box17503_13_gram274_run8 := by decide +kernel

private def box17503_13_gram274_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram274_run8.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_13_gram274_run16 : Option (Grid 11) := box17503_13_gram274_run16Rows.map Grid.ofRows
private theorem box17503_13_gram274_run16_eq : (box17503_13_gram274_run8.bind (run row17503Orientation.signs 1 0xa285)) = box17503_13_gram274_run16 := by decide +kernel

private theorem box17503_13_gram274_run : box17503_13_gram272_right.bind (run row17503Orientation.signs 17 0xa285824342a1a27142803210729697a192a142a1a94142a021a091a884a140a1a081) = box17503_13_gram274_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa285824342a1a27142803210729697a192a142a1a94142a021a091a884a140a1a081 box17503_13_gram274_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa285824342a1a27142803210729697a192a1 box17503_13_gram274_run8_eq (box17503_13_gram274_run16_eq))

def box17503_13_gram274 : Tree 11 := .close 17 0xa285824342a1a27142803210729697a192a142a1a94142a021a091a884a140a1a081
private theorem box17503_13_gram274_checked : box17503_13_gram274.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram272_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram274_run (by decide +kernel)

def box17503_13_gram272 : Tree 11 := .split 0 0x0 1 10 (64079977208826) box17503_13_gram273 box17503_13_gram274
private theorem box17503_13_gram272_checked : box17503_13_gram272.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram270_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram272_run box17503_13_gram272_left_eq box17503_13_gram272_right_eq box17503_13_gram273_checked box17503_13_gram274_checked

def box17503_13_gram270 : Tree 11 := .split 8 0xa0414031438191a884a1a08184318031 8 10 (-163102426405526) box17503_13_gram271 box17503_13_gram272
private theorem box17503_13_gram270_checked : box17503_13_gram270.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram254_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram270_run box17503_13_gram270_left_eq box17503_13_gram270_right_eq box17503_13_gram271_checked box17503_13_gram272_checked

def box17503_13_gram254 : Tree 11 := .split 0 0x0 1 8 (176191523173517) box17503_13_gram255 box17503_13_gram270
private theorem box17503_13_gram254_checked : box17503_13_gram254.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram250_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram254_run box17503_13_gram254_left_eq box17503_13_gram254_right_eq box17503_13_gram255_checked box17503_13_gram270_checked

def box17503_13_gram250 : Tree 11 := .split 0 0x0 8 10 (-175480232555113) box17503_13_gram251 box17503_13_gram254
private theorem box17503_13_gram250_checked : box17503_13_gram250.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram249_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram250_run box17503_13_gram250_left_eq box17503_13_gram250_right_eq box17503_13_gram251_checked box17503_13_gram254_checked

private def box17503_13_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram249_right.bind (run row17503Orientation.signs 2 0x91a887a1))).map Grid.toRows)
private def box17503_13_gram275_run0 : Option (Grid 11) := box17503_13_gram275_run0Rows.map Grid.ofRows
private theorem box17503_13_gram275_run0_eq : (box17503_13_gram249_right.bind (run row17503Orientation.signs 2 0x91a887a1)) = box17503_13_gram275_run0 := by decide +kernel

private theorem box17503_13_gram275_run : box17503_13_gram249_right.bind (run row17503Orientation.signs 2 0x91a887a1) = box17503_13_gram275_run0 :=
  box17503_13_gram275_run0_eq

private def box17503_13_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram275_run0 0 0 8 10 (-175480232555113) false).map Grid.toRows)
private def box17503_13_gram275_left : Option (Grid 11) := box17503_13_gram275_leftRows.map Grid.ofRows
private theorem box17503_13_gram275_left_eq : splitChild? row17503Orientation.signs box17503_13_gram275_run0 0 0 8 10 (-175480232555113) false = box17503_13_gram275_left := by decide +kernel

private def box17503_13_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram275_run0 0 0 8 10 (-175480232555113) true).map Grid.toRows)
private def box17503_13_gram275_right : Option (Grid 11) := box17503_13_gram275_rightRows.map Grid.ofRows
private theorem box17503_13_gram275_right_eq : splitChild? row17503Orientation.signs box17503_13_gram275_run0 0 0 8 10 (-175480232555113) true = box17503_13_gram275_right := by decide +kernel

private def box17503_13_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram275_left.bind (run row17503Orientation.signs 8 0xa2717261a25121a0a2505120a2105198a0985098a194619495a37183a3919381a081a9419031803164a981a953a8a194a3919381a941934191a8))).map Grid.toRows)
private def box17503_13_gram276_run0 : Option (Grid 11) := box17503_13_gram276_run0Rows.map Grid.ofRows
private theorem box17503_13_gram276_run0_eq : (box17503_13_gram275_left.bind (run row17503Orientation.signs 8 0xa2717261a25121a0a2505120a2105198a0985098a194619495a37183a3919381a081a9419031803164a981a953a8a194a3919381a941934191a8)) = box17503_13_gram276_run0 := by decide +kernel

private def box17503_13_gram276_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram276_run0.bind (run row17503Orientation.signs 8 0xa2717261a25121a0a2505120a2105198a0985098a194619495a37183a3919381a081a9419031803164a9))).map Grid.toRows)
private def box17503_13_gram276_run8 : Option (Grid 11) := box17503_13_gram276_run8Rows.map Grid.ofRows
private theorem box17503_13_gram276_run8_eq : (box17503_13_gram276_run0.bind (run row17503Orientation.signs 8 0xa2717261a25121a0a2505120a2105198a0985098a194619495a37183a3919381a081a9419031803164a9)) = box17503_13_gram276_run8 := by decide +kernel

private def box17503_13_gram276_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram276_run8.bind (run row17503Orientation.signs 8 0xa2717261a25121a0a2505120a2105198a0985098a194619495a3))).map Grid.toRows)
private def box17503_13_gram276_run16 : Option (Grid 11) := box17503_13_gram276_run16Rows.map Grid.ofRows
private theorem box17503_13_gram276_run16_eq : (box17503_13_gram276_run8.bind (run row17503Orientation.signs 8 0xa2717261a25121a0a2505120a2105198a0985098a194619495a3)) = box17503_13_gram276_run16 := by decide +kernel

private def box17503_13_gram276_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram276_run16.bind (run row17503Orientation.signs 5 0xa2717261a25121a0a250))).map Grid.toRows)
private def box17503_13_gram276_run24 : Option (Grid 11) := box17503_13_gram276_run24Rows.map Grid.ofRows
private theorem box17503_13_gram276_run24_eq : (box17503_13_gram276_run16.bind (run row17503Orientation.signs 5 0xa2717261a25121a0a250)) = box17503_13_gram276_run24 := by decide +kernel

private theorem box17503_13_gram276_run : box17503_13_gram275_left.bind (run row17503Orientation.signs 29 0xa2717261a25121a0a2505120a2105198a0985098a194619495a37183a3919381a081a9419031803164a981a953a8a194a3919381a941934191a8) = box17503_13_gram276_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa2717261a25121a0a2505120a2105198a0985098a194619495a37183a3919381a081a9419031803164a981a953a8a194a3919381a941934191a8 box17503_13_gram276_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa2717261a25121a0a2505120a2105198a0985098a194619495a37183a3919381a081a9419031803164a9 box17503_13_gram276_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa2717261a25121a0a2505120a2105198a0985098a194619495a3 box17503_13_gram276_run16_eq (box17503_13_gram276_run24_eq)))

def box17503_13_gram276 : Tree 11 := .close 29 0xa2717261a25121a0a2505120a2105198a0985098a194619495a37183a3919381a081a9419031803164a981a953a8a194a3919381a941934191a8
private theorem box17503_13_gram276_checked : box17503_13_gram276.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram275_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram276_run (by decide +kernel)

private def box17503_13_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram275_right.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_13_gram277_run0 : Option (Grid 11) := box17503_13_gram277_run0Rows.map Grid.ofRows
private theorem box17503_13_gram277_run0_eq : (box17503_13_gram275_right.bind (run row17503Orientation.signs 1 0xa285)) = box17503_13_gram277_run0 := by decide +kernel

private theorem box17503_13_gram277_run : box17503_13_gram275_right.bind (run row17503Orientation.signs 1 0xa285) = box17503_13_gram277_run0 :=
  box17503_13_gram277_run0_eq

private def box17503_13_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram277_run0 0 0 1 8 (176191523173517) false).map Grid.toRows)
private def box17503_13_gram277_left : Option (Grid 11) := box17503_13_gram277_leftRows.map Grid.ofRows
private theorem box17503_13_gram277_left_eq : splitChild? row17503Orientation.signs box17503_13_gram277_run0 0 0 1 8 (176191523173517) false = box17503_13_gram277_left := by decide +kernel

private def box17503_13_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram277_run0 0 0 1 8 (176191523173517) true).map Grid.toRows)
private def box17503_13_gram277_right : Option (Grid 11) := box17503_13_gram277_rightRows.map Grid.ofRows
private theorem box17503_13_gram277_right_eq : splitChild? row17503Orientation.signs box17503_13_gram277_run0 0 0 1 8 (176191523173517) true = box17503_13_gram277_right := by decide +kernel

private def box17503_13_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram277_left.bind (run row17503Orientation.signs 4 0x7483438184a18031))).map Grid.toRows)
private def box17503_13_gram278_run0 : Option (Grid 11) := box17503_13_gram278_run0Rows.map Grid.ofRows
private theorem box17503_13_gram278_run0_eq : (box17503_13_gram277_left.bind (run row17503Orientation.signs 4 0x7483438184a18031)) = box17503_13_gram278_run0 := by decide +kernel

private theorem box17503_13_gram278_run : box17503_13_gram277_left.bind (run row17503Orientation.signs 4 0x7483438184a18031) = box17503_13_gram278_run0 :=
  box17503_13_gram278_run0_eq

private def box17503_13_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram278_run0 0 0 1 10 (88835589508000) false).map Grid.toRows)
private def box17503_13_gram278_left : Option (Grid 11) := box17503_13_gram278_leftRows.map Grid.ofRows
private theorem box17503_13_gram278_left_eq : splitChild? row17503Orientation.signs box17503_13_gram278_run0 0 0 1 10 (88835589508000) false = box17503_13_gram278_left := by decide +kernel

private def box17503_13_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram278_run0 0 0 1 10 (88835589508000) true).map Grid.toRows)
private def box17503_13_gram278_right : Option (Grid 11) := box17503_13_gram278_rightRows.map Grid.ofRows
private theorem box17503_13_gram278_right_eq : splitChild? row17503Orientation.signs box17503_13_gram278_run0 0 0 1 10 (88835589508000) true = box17503_13_gram278_right := by decide +kernel

private def box17503_13_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram278_left.bind (run row17503Orientation.signs 5 0xa0414031438184a1a941))).map Grid.toRows)
private def box17503_13_gram279_run0 : Option (Grid 11) := box17503_13_gram279_run0Rows.map Grid.ofRows
private theorem box17503_13_gram279_run0_eq : (box17503_13_gram278_left.bind (run row17503Orientation.signs 5 0xa0414031438184a1a941)) = box17503_13_gram279_run0 := by decide +kernel

private theorem box17503_13_gram279_run : box17503_13_gram278_left.bind (run row17503Orientation.signs 5 0xa0414031438184a1a941) = box17503_13_gram279_run0 :=
  box17503_13_gram279_run0_eq

private def box17503_13_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram279_run0 0 0 8 10 (-163102426405526) false).map Grid.toRows)
private def box17503_13_gram279_left : Option (Grid 11) := box17503_13_gram279_leftRows.map Grid.ofRows
private theorem box17503_13_gram279_left_eq : splitChild? row17503Orientation.signs box17503_13_gram279_run0 0 0 8 10 (-163102426405526) false = box17503_13_gram279_left := by decide +kernel

private def box17503_13_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram279_run0 0 0 8 10 (-163102426405526) true).map Grid.toRows)
private def box17503_13_gram279_right : Option (Grid 11) := box17503_13_gram279_rightRows.map Grid.ofRows
private theorem box17503_13_gram279_right_eq : splitChild? row17503Orientation.signs box17503_13_gram279_run0 0 0 8 10 (-163102426405526) true = box17503_13_gram279_right := by decide +kernel

private def box17503_13_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram279_left.bind (run row17503Orientation.signs 8 0x218382738762864281323281823187214280213032a87296427682a592a172a1a27140313210a39864a7729697a174a192a193814381a94142a021a091a8718387a184a1a381a081))).map Grid.toRows)
private def box17503_13_gram280_run0 : Option (Grid 11) := box17503_13_gram280_run0Rows.map Grid.ofRows
private theorem box17503_13_gram280_run0_eq : (box17503_13_gram279_left.bind (run row17503Orientation.signs 8 0x218382738762864281323281823187214280213032a87296427682a592a172a1a27140313210a39864a7729697a174a192a193814381a94142a021a091a8718387a184a1a381a081)) = box17503_13_gram280_run0 := by decide +kernel

private def box17503_13_gram280_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram280_run0.bind (run row17503Orientation.signs 8 0x218382738762864281323281823187214280213032a87296427682a592a172a1a27140313210a39864a7729697a174a192a193814381a941))).map Grid.toRows)
private def box17503_13_gram280_run8 : Option (Grid 11) := box17503_13_gram280_run8Rows.map Grid.ofRows
private theorem box17503_13_gram280_run8_eq : (box17503_13_gram280_run0.bind (run row17503Orientation.signs 8 0x218382738762864281323281823187214280213032a87296427682a592a172a1a27140313210a39864a7729697a174a192a193814381a941)) = box17503_13_gram280_run8 := by decide +kernel

private def box17503_13_gram280_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram280_run8.bind (run row17503Orientation.signs 8 0x218382738762864281323281823187214280213032a87296427682a592a172a1a27140313210a398))).map Grid.toRows)
private def box17503_13_gram280_run16 : Option (Grid 11) := box17503_13_gram280_run16Rows.map Grid.ofRows
private theorem box17503_13_gram280_run16_eq : (box17503_13_gram280_run8.bind (run row17503Orientation.signs 8 0x218382738762864281323281823187214280213032a87296427682a592a172a1a27140313210a398)) = box17503_13_gram280_run16 := by decide +kernel

private def box17503_13_gram280_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram280_run16.bind (run row17503Orientation.signs 8 0x218382738762864281323281823187214280213032a87296))).map Grid.toRows)
private def box17503_13_gram280_run24 : Option (Grid 11) := box17503_13_gram280_run24Rows.map Grid.ofRows
private theorem box17503_13_gram280_run24_eq : (box17503_13_gram280_run16.bind (run row17503Orientation.signs 8 0x218382738762864281323281823187214280213032a87296)) = box17503_13_gram280_run24 := by decide +kernel

private def box17503_13_gram280_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram280_run24.bind (run row17503Orientation.signs 4 0x2183827387628642))).map Grid.toRows)
private def box17503_13_gram280_run32 : Option (Grid 11) := box17503_13_gram280_run32Rows.map Grid.ofRows
private theorem box17503_13_gram280_run32_eq : (box17503_13_gram280_run24.bind (run row17503Orientation.signs 4 0x2183827387628642)) = box17503_13_gram280_run32 := by decide +kernel

private theorem box17503_13_gram280_run : box17503_13_gram279_left.bind (run row17503Orientation.signs 36 0x218382738762864281323281823187214280213032a87296427682a592a172a1a27140313210a39864a7729697a174a192a193814381a94142a021a091a8718387a184a1a381a081) = box17503_13_gram280_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x218382738762864281323281823187214280213032a87296427682a592a172a1a27140313210a39864a7729697a174a192a193814381a94142a021a091a8718387a184a1a381a081 box17503_13_gram280_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x218382738762864281323281823187214280213032a87296427682a592a172a1a27140313210a39864a7729697a174a192a193814381a941 box17503_13_gram280_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x218382738762864281323281823187214280213032a87296427682a592a172a1a27140313210a398 box17503_13_gram280_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x218382738762864281323281823187214280213032a87296 box17503_13_gram280_run24_eq (box17503_13_gram280_run32_eq))))

def box17503_13_gram280 : Tree 11 := .close 36 0x218382738762864281323281823187214280213032a87296427682a592a172a1a27140313210a39864a7729697a174a192a193814381a94142a021a091a8718387a184a1a381a081
private theorem box17503_13_gram280_checked : box17503_13_gram280.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram279_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram280_run (by decide +kernel)

private theorem box17503_13_gram281_run : box17503_13_gram279_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram279_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram279_right

private def box17503_13_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram279_right 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram281_left : Option (Grid 11) := box17503_13_gram281_leftRows.map Grid.ofRows
private theorem box17503_13_gram281_left_eq : splitChild? row17503Orientation.signs box17503_13_gram279_right 0 0 1 8 (164169362333132) false = box17503_13_gram281_left := by decide +kernel

private def box17503_13_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram279_right 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram281_right : Option (Grid 11) := box17503_13_gram281_rightRows.map Grid.ofRows
private theorem box17503_13_gram281_right_eq : splitChild? row17503Orientation.signs box17503_13_gram279_right 0 0 1 8 (164169362333132) true = box17503_13_gram281_right := by decide +kernel

private def box17503_13_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram281_left.bind (run row17503Orientation.signs 7 0xa041403197a14381718384a18031))).map Grid.toRows)
private def box17503_13_gram282_run0 : Option (Grid 11) := box17503_13_gram282_run0Rows.map Grid.ofRows
private theorem box17503_13_gram282_run0_eq : (box17503_13_gram281_left.bind (run row17503Orientation.signs 7 0xa041403197a14381718384a18031)) = box17503_13_gram282_run0 := by decide +kernel

private theorem box17503_13_gram282_run : box17503_13_gram281_left.bind (run row17503Orientation.signs 7 0xa041403197a14381718384a18031) = box17503_13_gram282_run0 :=
  box17503_13_gram282_run0_eq

private def box17503_13_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram282_run0 0 0 8 10 (-156913523330732) false).map Grid.toRows)
private def box17503_13_gram282_left : Option (Grid 11) := box17503_13_gram282_leftRows.map Grid.ofRows
private theorem box17503_13_gram282_left_eq : splitChild? row17503Orientation.signs box17503_13_gram282_run0 0 0 8 10 (-156913523330732) false = box17503_13_gram282_left := by decide +kernel

private def box17503_13_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram282_run0 0 0 8 10 (-156913523330732) true).map Grid.toRows)
private def box17503_13_gram282_right : Option (Grid 11) := box17503_13_gram282_rightRows.map Grid.ofRows
private theorem box17503_13_gram282_right_eq : splitChild? row17503Orientation.signs box17503_13_gram282_run0 0 0 8 10 (-156913523330732) true = box17503_13_gram282_right := by decide +kernel

private def box17503_13_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram282_left.bind (run row17503Orientation.signs 8 0xa285a275824375a172a142a1a271a251752142a021a0321051a851987296954397a154a192a19381a251a94121a0512095a853a891a851a850a8718387a1a381a081))).map Grid.toRows)
private def box17503_13_gram283_run0 : Option (Grid 11) := box17503_13_gram283_run0Rows.map Grid.ofRows
private theorem box17503_13_gram283_run0_eq : (box17503_13_gram282_left.bind (run row17503Orientation.signs 8 0xa285a275824375a172a142a1a271a251752142a021a0321051a851987296954397a154a192a19381a251a94121a0512095a853a891a851a850a8718387a1a381a081)) = box17503_13_gram283_run0 := by decide +kernel

private def box17503_13_gram283_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram283_run0.bind (run row17503Orientation.signs 8 0xa285a275824375a172a142a1a271a251752142a021a0321051a851987296954397a154a192a19381a251a94121a0512095a8))).map Grid.toRows)
private def box17503_13_gram283_run8 : Option (Grid 11) := box17503_13_gram283_run8Rows.map Grid.ofRows
private theorem box17503_13_gram283_run8_eq : (box17503_13_gram283_run0.bind (run row17503Orientation.signs 8 0xa285a275824375a172a142a1a271a251752142a021a0321051a851987296954397a154a192a19381a251a94121a0512095a8)) = box17503_13_gram283_run8 := by decide +kernel

private def box17503_13_gram283_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram283_run8.bind (run row17503Orientation.signs 8 0xa285a275824375a172a142a1a271a251752142a021a0321051a851987296954397a1))).map Grid.toRows)
private def box17503_13_gram283_run16 : Option (Grid 11) := box17503_13_gram283_run16Rows.map Grid.ofRows
private theorem box17503_13_gram283_run16_eq : (box17503_13_gram283_run8.bind (run row17503Orientation.signs 8 0xa285a275824375a172a142a1a271a251752142a021a0321051a851987296954397a1)) = box17503_13_gram283_run16 := by decide +kernel

private def box17503_13_gram283_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram283_run16.bind (run row17503Orientation.signs 8 0xa285a275824375a172a142a1a271a2517521))).map Grid.toRows)
private def box17503_13_gram283_run24 : Option (Grid 11) := box17503_13_gram283_run24Rows.map Grid.ofRows
private theorem box17503_13_gram283_run24_eq : (box17503_13_gram283_run16.bind (run row17503Orientation.signs 8 0xa285a275824375a172a142a1a271a2517521)) = box17503_13_gram283_run24 := by decide +kernel

private def box17503_13_gram283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram283_run24.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_13_gram283_run32 : Option (Grid 11) := box17503_13_gram283_run32Rows.map Grid.ofRows
private theorem box17503_13_gram283_run32_eq : (box17503_13_gram283_run24.bind (run row17503Orientation.signs 1 0xa285)) = box17503_13_gram283_run32 := by decide +kernel

private theorem box17503_13_gram283_run : box17503_13_gram282_left.bind (run row17503Orientation.signs 33 0xa285a275824375a172a142a1a271a251752142a021a0321051a851987296954397a154a192a19381a251a94121a0512095a853a891a851a850a8718387a1a381a081) = box17503_13_gram283_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa285a275824375a172a142a1a271a251752142a021a0321051a851987296954397a154a192a19381a251a94121a0512095a853a891a851a850a8718387a1a381a081 box17503_13_gram283_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa285a275824375a172a142a1a271a251752142a021a0321051a851987296954397a154a192a19381a251a94121a0512095a8 box17503_13_gram283_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa285a275824375a172a142a1a271a251752142a021a0321051a851987296954397a1 box17503_13_gram283_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa285a275824375a172a142a1a271a2517521 box17503_13_gram283_run24_eq (box17503_13_gram283_run32_eq))))

def box17503_13_gram283 : Tree 11 := .close 33 0xa285a275824375a172a142a1a271a251752142a021a0321051a851987296954397a154a192a19381a251a94121a0512095a853a891a851a850a8718387a1a381a081
private theorem box17503_13_gram283_checked : box17503_13_gram283.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram282_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram283_run (by decide +kernel)

private def box17503_13_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram282_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a172a1a25121a051a8729692a1a25121a0512051a850a8a081))).map Grid.toRows)
private def box17503_13_gram284_run0 : Option (Grid 11) := box17503_13_gram284_run0Rows.map Grid.ofRows
private theorem box17503_13_gram284_run0_eq : (box17503_13_gram282_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a172a1a25121a051a8729692a1a25121a0512051a850a8a081)) = box17503_13_gram284_run0 := by decide +kernel

private def box17503_13_gram284_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram284_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a172a1a25121a051a8))).map Grid.toRows)
private def box17503_13_gram284_run8 : Option (Grid 11) := box17503_13_gram284_run8Rows.map Grid.ofRows
private theorem box17503_13_gram284_run8_eq : (box17503_13_gram284_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a172a1a25121a051a8)) = box17503_13_gram284_run8 := by decide +kernel

private def box17503_13_gram284_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram284_run8.bind (run row17503Orientation.signs 2 0x21a72197))).map Grid.toRows)
private def box17503_13_gram284_run16 : Option (Grid 11) := box17503_13_gram284_run16Rows.map Grid.ofRows
private theorem box17503_13_gram284_run16_eq : (box17503_13_gram284_run8.bind (run row17503Orientation.signs 2 0x21a72197)) = box17503_13_gram284_run16 := by decide +kernel

private theorem box17503_13_gram284_run : box17503_13_gram282_right.bind (run row17503Orientation.signs 18 0x21a7219772969276976292a172a1a25121a051a8729692a1a25121a0512051a850a8a081) = box17503_13_gram284_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x21a7219772969276976292a172a1a25121a051a8729692a1a25121a0512051a850a8a081 box17503_13_gram284_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x21a7219772969276976292a172a1a25121a051a8 box17503_13_gram284_run8_eq (box17503_13_gram284_run16_eq))

def box17503_13_gram284 : Tree 11 := .close 18 0x21a7219772969276976292a172a1a25121a051a8729692a1a25121a0512051a850a8a081
private theorem box17503_13_gram284_checked : box17503_13_gram284.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram282_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram284_run (by decide +kernel)

def box17503_13_gram282 : Tree 11 := .split 7 0xa041403197a14381718384a18031 8 10 (-156913523330732) box17503_13_gram283 box17503_13_gram284
private theorem box17503_13_gram282_checked : box17503_13_gram282.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram281_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram282_run box17503_13_gram282_left_eq box17503_13_gram282_right_eq box17503_13_gram283_checked box17503_13_gram284_checked

private def box17503_13_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram281_right.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a27142a021a03210729697a192a14381a941a041403121a091a8718387a184a14381a08184318031))).map Grid.toRows)
private def box17503_13_gram285_run0 : Option (Grid 11) := box17503_13_gram285_run0Rows.map Grid.ofRows
private theorem box17503_13_gram285_run0_eq : (box17503_13_gram281_right.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a27142a021a03210729697a192a14381a941a041403121a091a8718387a184a14381a08184318031)) = box17503_13_gram285_run0 := by decide +kernel

private def box17503_13_gram285_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram285_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a27142a021a03210729697a192a14381a941a041403121a0))).map Grid.toRows)
private def box17503_13_gram285_run8 : Option (Grid 11) := box17503_13_gram285_run8Rows.map Grid.ofRows
private theorem box17503_13_gram285_run8_eq : (box17503_13_gram285_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a27142a021a03210729697a192a14381a941a041403121a0)) = box17503_13_gram285_run8 := by decide +kernel

private def box17503_13_gram285_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram285_run8.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a27142a021a03210))).map Grid.toRows)
private def box17503_13_gram285_run16 : Option (Grid 11) := box17503_13_gram285_run16Rows.map Grid.ofRows
private theorem box17503_13_gram285_run16_eq : (box17503_13_gram285_run8.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a27142a021a03210)) = box17503_13_gram285_run16 := by decide +kernel

private def box17503_13_gram285_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram285_run16.bind (run row17503Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box17503_13_gram285_run24 : Option (Grid 11) := box17503_13_gram285_run24Rows.map Grid.ofRows
private theorem box17503_13_gram285_run24_eq : (box17503_13_gram285_run16.bind (run row17503Orientation.signs 2 0x21a77296)) = box17503_13_gram285_run24 := by decide +kernel

private theorem box17503_13_gram285_run : box17503_13_gram281_right.bind (run row17503Orientation.signs 26 0x21a77296a285824392a142a1a27142a021a03210729697a192a14381a941a041403121a091a8718387a184a14381a08184318031) = box17503_13_gram285_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x21a77296a285824392a142a1a27142a021a03210729697a192a14381a941a041403121a091a8718387a184a14381a08184318031 box17503_13_gram285_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x21a77296a285824392a142a1a27142a021a03210729697a192a14381a941a041403121a0 box17503_13_gram285_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x21a77296a285824392a142a1a27142a021a03210 box17503_13_gram285_run16_eq (box17503_13_gram285_run24_eq)))

def box17503_13_gram285 : Tree 11 := .close 26 0x21a77296a285824392a142a1a27142a021a03210729697a192a14381a941a041403121a091a8718387a184a14381a08184318031
private theorem box17503_13_gram285_checked : box17503_13_gram285.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram281_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram285_run (by decide +kernel)

def box17503_13_gram281 : Tree 11 := .split 0 0x0 1 8 (164169362333132) box17503_13_gram282 box17503_13_gram285
private theorem box17503_13_gram281_checked : box17503_13_gram281.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram279_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram281_run box17503_13_gram281_left_eq box17503_13_gram281_right_eq box17503_13_gram282_checked box17503_13_gram285_checked

def box17503_13_gram279 : Tree 11 := .split 5 0xa0414031438184a1a941 8 10 (-163102426405526) box17503_13_gram280 box17503_13_gram281
private theorem box17503_13_gram279_checked : box17503_13_gram279.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram278_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram279_run box17503_13_gram279_left_eq box17503_13_gram279_right_eq box17503_13_gram280_checked box17503_13_gram281_checked

private def box17503_13_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram278_right.bind (run row17503Orientation.signs 8 0xa041403164a94381a371a94191a891a4718387a184a1))).map Grid.toRows)
private def box17503_13_gram286_run0 : Option (Grid 11) := box17503_13_gram286_run0Rows.map Grid.ofRows
private theorem box17503_13_gram286_run0_eq : (box17503_13_gram278_right.bind (run row17503Orientation.signs 8 0xa041403164a94381a371a94191a891a4718387a184a1)) = box17503_13_gram286_run0 := by decide +kernel

private def box17503_13_gram286_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram286_run0.bind (run row17503Orientation.signs 3 0xa041403164a9))).map Grid.toRows)
private def box17503_13_gram286_run8 : Option (Grid 11) := box17503_13_gram286_run8Rows.map Grid.ofRows
private theorem box17503_13_gram286_run8_eq : (box17503_13_gram286_run0.bind (run row17503Orientation.signs 3 0xa041403164a9)) = box17503_13_gram286_run8 := by decide +kernel

private theorem box17503_13_gram286_run : box17503_13_gram278_right.bind (run row17503Orientation.signs 11 0xa041403164a94381a371a94191a891a4718387a184a1) = box17503_13_gram286_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa041403164a94381a371a94191a891a4718387a184a1 box17503_13_gram286_run0_eq (box17503_13_gram286_run8_eq)

private def box17503_13_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram286_run8 0 0 8 10 (-163102426405526) false).map Grid.toRows)
private def box17503_13_gram286_left : Option (Grid 11) := box17503_13_gram286_leftRows.map Grid.ofRows
private theorem box17503_13_gram286_left_eq : splitChild? row17503Orientation.signs box17503_13_gram286_run8 0 0 8 10 (-163102426405526) false = box17503_13_gram286_left := by decide +kernel

private def box17503_13_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram286_run8 0 0 8 10 (-163102426405526) true).map Grid.toRows)
private def box17503_13_gram286_right : Option (Grid 11) := box17503_13_gram286_rightRows.map Grid.ofRows
private theorem box17503_13_gram286_right_eq : splitChild? row17503Orientation.signs box17503_13_gram286_run8 0 0 8 10 (-163102426405526) true = box17503_13_gram286_right := by decide +kernel

private def box17503_13_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram286_left.bind (run row17503Orientation.signs 8 0x321032a921a992a69276a285824342a1a671a2517251425121a061a95198429695a175a154a1a671a0414031321064a961a95198a697619495a397a192a193814381a941934121a0a21095a853a891a851a8a38584a1a381a081))).map Grid.toRows)
private def box17503_13_gram287_run0 : Option (Grid 11) := box17503_13_gram287_run0Rows.map Grid.ofRows
private theorem box17503_13_gram287_run0_eq : (box17503_13_gram286_left.bind (run row17503Orientation.signs 8 0x321032a921a992a69276a285824342a1a671a2517251425121a061a95198429695a175a154a1a671a0414031321064a961a95198a697619495a397a192a193814381a941934121a0a21095a853a891a851a8a38584a1a381a081)) = box17503_13_gram287_run0 := by decide +kernel

private def box17503_13_gram287_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram287_run0.bind (run row17503Orientation.signs 8 0x321032a921a992a69276a285824342a1a671a2517251425121a061a95198429695a175a154a1a671a0414031321064a961a95198a697619495a397a192a193814381a941934121a0a210))).map Grid.toRows)
private def box17503_13_gram287_run8 : Option (Grid 11) := box17503_13_gram287_run8Rows.map Grid.ofRows
private theorem box17503_13_gram287_run8_eq : (box17503_13_gram287_run0.bind (run row17503Orientation.signs 8 0x321032a921a992a69276a285824342a1a671a2517251425121a061a95198429695a175a154a1a671a0414031321064a961a95198a697619495a397a192a193814381a941934121a0a210)) = box17503_13_gram287_run8 := by decide +kernel

private def box17503_13_gram287_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram287_run8.bind (run row17503Orientation.signs 8 0x321032a921a992a69276a285824342a1a671a2517251425121a061a95198429695a175a154a1a671a0414031321064a961a95198a697619495a3))).map Grid.toRows)
private def box17503_13_gram287_run16 : Option (Grid 11) := box17503_13_gram287_run16Rows.map Grid.ofRows
private theorem box17503_13_gram287_run16_eq : (box17503_13_gram287_run8.bind (run row17503Orientation.signs 8 0x321032a921a992a69276a285824342a1a671a2517251425121a061a95198429695a175a154a1a671a0414031321064a961a95198a697619495a3)) = box17503_13_gram287_run16 := by decide +kernel

private def box17503_13_gram287_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram287_run16.bind (run row17503Orientation.signs 8 0x321032a921a992a69276a285824342a1a671a2517251425121a061a95198429695a175a154a1a671a041))).map Grid.toRows)
private def box17503_13_gram287_run24 : Option (Grid 11) := box17503_13_gram287_run24Rows.map Grid.ofRows
private theorem box17503_13_gram287_run24_eq : (box17503_13_gram287_run16.bind (run row17503Orientation.signs 8 0x321032a921a992a69276a285824342a1a671a2517251425121a061a95198429695a175a154a1a671a041)) = box17503_13_gram287_run24 := by decide +kernel

private def box17503_13_gram287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram287_run24.bind (run row17503Orientation.signs 8 0x321032a921a992a69276a285824342a1a671a2517251425121a0))).map Grid.toRows)
private def box17503_13_gram287_run32 : Option (Grid 11) := box17503_13_gram287_run32Rows.map Grid.ofRows
private theorem box17503_13_gram287_run32_eq : (box17503_13_gram287_run24.bind (run row17503Orientation.signs 8 0x321032a921a992a69276a285824342a1a671a2517251425121a0)) = box17503_13_gram287_run32 := by decide +kernel

private def box17503_13_gram287_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram287_run32.bind (run row17503Orientation.signs 5 0x321032a921a992a69276))).map Grid.toRows)
private def box17503_13_gram287_run40 : Option (Grid 11) := box17503_13_gram287_run40Rows.map Grid.ofRows
private theorem box17503_13_gram287_run40_eq : (box17503_13_gram287_run32.bind (run row17503Orientation.signs 5 0x321032a921a992a69276)) = box17503_13_gram287_run40 := by decide +kernel

private theorem box17503_13_gram287_run : box17503_13_gram286_left.bind (run row17503Orientation.signs 45 0x321032a921a992a69276a285824342a1a671a2517251425121a061a95198429695a175a154a1a671a0414031321064a961a95198a697619495a397a192a193814381a941934121a0a21095a853a891a851a8a38584a1a381a081) = box17503_13_gram287_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x321032a921a992a69276a285824342a1a671a2517251425121a061a95198429695a175a154a1a671a0414031321064a961a95198a697619495a397a192a193814381a941934121a0a21095a853a891a851a8a38584a1a381a081 box17503_13_gram287_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x321032a921a992a69276a285824342a1a671a2517251425121a061a95198429695a175a154a1a671a0414031321064a961a95198a697619495a397a192a193814381a941934121a0a210 box17503_13_gram287_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x321032a921a992a69276a285824342a1a671a2517251425121a061a95198429695a175a154a1a671a0414031321064a961a95198a697619495a3 box17503_13_gram287_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x321032a921a992a69276a285824342a1a671a2517251425121a061a95198429695a175a154a1a671a041 box17503_13_gram287_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a921a992a69276a285824342a1a671a2517251425121a0 box17503_13_gram287_run32_eq (box17503_13_gram287_run40_eq)))))

def box17503_13_gram287 : Tree 11 := .close 45 0x321032a921a992a69276a285824342a1a671a2517251425121a061a95198429695a175a154a1a671a0414031321064a961a95198a697619495a397a192a193814381a941934121a0a21095a853a891a851a8a38584a1a381a081
private theorem box17503_13_gram287_checked : box17503_13_gram287.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram286_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram287_run (by decide +kernel)

private def box17503_13_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram286_right.bind (run row17503Orientation.signs 4 0x53a8a385a28595a8))).map Grid.toRows)
private def box17503_13_gram288_run0 : Option (Grid 11) := box17503_13_gram288_run0Rows.map Grid.ofRows
private theorem box17503_13_gram288_run0_eq : (box17503_13_gram286_right.bind (run row17503Orientation.signs 4 0x53a8a385a28595a8)) = box17503_13_gram288_run0 := by decide +kernel

private theorem box17503_13_gram288_run : box17503_13_gram286_right.bind (run row17503Orientation.signs 4 0x53a8a385a28595a8) = box17503_13_gram288_run0 :=
  box17503_13_gram288_run0_eq

private def box17503_13_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram288_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram288_left : Option (Grid 11) := box17503_13_gram288_leftRows.map Grid.ofRows
private theorem box17503_13_gram288_left_eq : splitChild? row17503Orientation.signs box17503_13_gram288_run0 0 0 1 8 (164169362333132) false = box17503_13_gram288_left := by decide +kernel

private def box17503_13_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram288_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram288_right : Option (Grid 11) := box17503_13_gram288_rightRows.map Grid.ofRows
private theorem box17503_13_gram288_right_eq : splitChild? row17503Orientation.signs box17503_13_gram288_run0 0 0 1 8 (164169362333132) true = box17503_13_gram288_right := by decide +kernel

private def box17503_13_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram288_left.bind (run row17503Orientation.signs 8 0x8692864292a1428021808240423032a89276427682a5a2858243a271725142a021a03210519872964276954375a154a192a17251a041403121a053a851987296954397a175a174a154a192a14381a341a041403121a053a851a8519895a3718384a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_13_gram289_run0 : Option (Grid 11) := box17503_13_gram289_run0Rows.map Grid.ofRows
private theorem box17503_13_gram289_run0_eq : (box17503_13_gram288_left.bind (run row17503Orientation.signs 8 0x8692864292a1428021808240423032a89276427682a5a2858243a271725142a021a03210519872964276954375a154a192a17251a041403121a053a851987296954397a175a174a154a192a14381a341a041403121a053a851a8519895a3718384a140a1a38193814381a0818031)) = box17503_13_gram289_run0 := by decide +kernel

private def box17503_13_gram289_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram289_run0.bind (run row17503Orientation.signs 8 0x8692864292a1428021808240423032a89276427682a5a2858243a271725142a021a03210519872964276954375a154a192a17251a041403121a053a851987296954397a175a174a154a192a14381a341a041403121a053a851a8519895a3))).map Grid.toRows)
private def box17503_13_gram289_run8 : Option (Grid 11) := box17503_13_gram289_run8Rows.map Grid.ofRows
private theorem box17503_13_gram289_run8_eq : (box17503_13_gram289_run0.bind (run row17503Orientation.signs 8 0x8692864292a1428021808240423032a89276427682a5a2858243a271725142a021a03210519872964276954375a154a192a17251a041403121a053a851987296954397a175a174a154a192a14381a341a041403121a053a851a8519895a3)) = box17503_13_gram289_run8 := by decide +kernel

private def box17503_13_gram289_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram289_run8.bind (run row17503Orientation.signs 8 0x8692864292a1428021808240423032a89276427682a5a2858243a271725142a021a03210519872964276954375a154a192a17251a041403121a053a851987296954397a175a174a154a192a14381))).map Grid.toRows)
private def box17503_13_gram289_run16 : Option (Grid 11) := box17503_13_gram289_run16Rows.map Grid.ofRows
private theorem box17503_13_gram289_run16_eq : (box17503_13_gram289_run8.bind (run row17503Orientation.signs 8 0x8692864292a1428021808240423032a89276427682a5a2858243a271725142a021a03210519872964276954375a154a192a17251a041403121a053a851987296954397a175a174a154a192a14381)) = box17503_13_gram289_run16 := by decide +kernel

private def box17503_13_gram289_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram289_run16.bind (run row17503Orientation.signs 8 0x8692864292a1428021808240423032a89276427682a5a2858243a271725142a021a03210519872964276954375a154a192a17251a041403121a053a85198))).map Grid.toRows)
private def box17503_13_gram289_run24 : Option (Grid 11) := box17503_13_gram289_run24Rows.map Grid.ofRows
private theorem box17503_13_gram289_run24_eq : (box17503_13_gram289_run16.bind (run row17503Orientation.signs 8 0x8692864292a1428021808240423032a89276427682a5a2858243a271725142a021a03210519872964276954375a154a192a17251a041403121a053a85198)) = box17503_13_gram289_run24 := by decide +kernel

private def box17503_13_gram289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram289_run24.bind (run row17503Orientation.signs 8 0x8692864292a1428021808240423032a89276427682a5a2858243a271725142a021a03210519872964276954375a1))).map Grid.toRows)
private def box17503_13_gram289_run32 : Option (Grid 11) := box17503_13_gram289_run32Rows.map Grid.ofRows
private theorem box17503_13_gram289_run32_eq : (box17503_13_gram289_run24.bind (run row17503Orientation.signs 8 0x8692864292a1428021808240423032a89276427682a5a2858243a271725142a021a03210519872964276954375a1)) = box17503_13_gram289_run32 := by decide +kernel

private def box17503_13_gram289_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram289_run32.bind (run row17503Orientation.signs 8 0x8692864292a1428021808240423032a89276427682a5a2858243a2717251))).map Grid.toRows)
private def box17503_13_gram289_run40 : Option (Grid 11) := box17503_13_gram289_run40Rows.map Grid.ofRows
private theorem box17503_13_gram289_run40_eq : (box17503_13_gram289_run32.bind (run row17503Orientation.signs 8 0x8692864292a1428021808240423032a89276427682a5a2858243a2717251)) = box17503_13_gram289_run40 := by decide +kernel

private def box17503_13_gram289_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram289_run40.bind (run row17503Orientation.signs 7 0x8692864292a14280218082404230))).map Grid.toRows)
private def box17503_13_gram289_run48 : Option (Grid 11) := box17503_13_gram289_run48Rows.map Grid.ofRows
private theorem box17503_13_gram289_run48_eq : (box17503_13_gram289_run40.bind (run row17503Orientation.signs 7 0x8692864292a14280218082404230)) = box17503_13_gram289_run48 := by decide +kernel

private theorem box17503_13_gram289_run : box17503_13_gram288_left.bind (run row17503Orientation.signs 55 0x8692864292a1428021808240423032a89276427682a5a2858243a271725142a021a03210519872964276954375a154a192a17251a041403121a053a851987296954397a175a174a154a192a14381a341a041403121a053a851a8519895a3718384a140a1a38193814381a0818031) = box17503_13_gram289_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x8692864292a1428021808240423032a89276427682a5a2858243a271725142a021a03210519872964276954375a154a192a17251a041403121a053a851987296954397a175a174a154a192a14381a341a041403121a053a851a8519895a3718384a140a1a38193814381a0818031 box17503_13_gram289_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x8692864292a1428021808240423032a89276427682a5a2858243a271725142a021a03210519872964276954375a154a192a17251a041403121a053a851987296954397a175a174a154a192a14381a341a041403121a053a851a8519895a3 box17503_13_gram289_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x8692864292a1428021808240423032a89276427682a5a2858243a271725142a021a03210519872964276954375a154a192a17251a041403121a053a851987296954397a175a174a154a192a14381 box17503_13_gram289_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x8692864292a1428021808240423032a89276427682a5a2858243a271725142a021a03210519872964276954375a154a192a17251a041403121a053a85198 box17503_13_gram289_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x8692864292a1428021808240423032a89276427682a5a2858243a271725142a021a03210519872964276954375a1 box17503_13_gram289_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x8692864292a1428021808240423032a89276427682a5a2858243a2717251 box17503_13_gram289_run40_eq (box17503_13_gram289_run48_eq))))))

def box17503_13_gram289 : Tree 11 := .close 55 0x8692864292a1428021808240423032a89276427682a5a2858243a271725142a021a03210519872964276954375a154a192a17251a041403121a053a851987296954397a175a174a154a192a14381a341a041403121a053a851a8519895a3718384a140a1a38193814381a0818031
private theorem box17503_13_gram289_checked : box17503_13_gram289.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram288_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram289_run (by decide +kernel)

private def box17503_13_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram288_right.bind (run row17503Orientation.signs 8 0x312032a882a5a285a384824342a1438142a021a0a210421084a140a1a381a08184318031))).map Grid.toRows)
private def box17503_13_gram290_run0 : Option (Grid 11) := box17503_13_gram290_run0Rows.map Grid.ofRows
private theorem box17503_13_gram290_run0_eq : (box17503_13_gram288_right.bind (run row17503Orientation.signs 8 0x312032a882a5a285a384824342a1438142a021a0a210421084a140a1a381a08184318031)) = box17503_13_gram290_run0 := by decide +kernel

private def box17503_13_gram290_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram290_run0.bind (run row17503Orientation.signs 8 0x312032a882a5a285a384824342a1438142a021a0))).map Grid.toRows)
private def box17503_13_gram290_run8 : Option (Grid 11) := box17503_13_gram290_run8Rows.map Grid.ofRows
private theorem box17503_13_gram290_run8_eq : (box17503_13_gram290_run0.bind (run row17503Orientation.signs 8 0x312032a882a5a285a384824342a1438142a021a0)) = box17503_13_gram290_run8 := by decide +kernel

private def box17503_13_gram290_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram290_run8.bind (run row17503Orientation.signs 2 0x312032a8))).map Grid.toRows)
private def box17503_13_gram290_run16 : Option (Grid 11) := box17503_13_gram290_run16Rows.map Grid.ofRows
private theorem box17503_13_gram290_run16_eq : (box17503_13_gram290_run8.bind (run row17503Orientation.signs 2 0x312032a8)) = box17503_13_gram290_run16 := by decide +kernel

private theorem box17503_13_gram290_run : box17503_13_gram288_right.bind (run row17503Orientation.signs 18 0x312032a882a5a285a384824342a1438142a021a0a210421084a140a1a381a08184318031) = box17503_13_gram290_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x312032a882a5a285a384824342a1438142a021a0a210421084a140a1a381a08184318031 box17503_13_gram290_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a882a5a285a384824342a1438142a021a0 box17503_13_gram290_run8_eq (box17503_13_gram290_run16_eq))

def box17503_13_gram290 : Tree 11 := .close 18 0x312032a882a5a285a384824342a1438142a021a0a210421084a140a1a381a08184318031
private theorem box17503_13_gram290_checked : box17503_13_gram290.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram288_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram290_run (by decide +kernel)

def box17503_13_gram288 : Tree 11 := .split 4 0x53a8a385a28595a8 1 8 (164169362333132) box17503_13_gram289 box17503_13_gram290
private theorem box17503_13_gram288_checked : box17503_13_gram288.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram286_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram288_run box17503_13_gram288_left_eq box17503_13_gram288_right_eq box17503_13_gram289_checked box17503_13_gram290_checked

def box17503_13_gram286 : Tree 11 := .split 11 0xa041403164a94381a371a94191a891a4718387a184a1 8 10 (-163102426405526) box17503_13_gram287 box17503_13_gram288
private theorem box17503_13_gram286_checked : box17503_13_gram286.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram278_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram286_run box17503_13_gram286_left_eq box17503_13_gram286_right_eq box17503_13_gram287_checked box17503_13_gram288_checked

def box17503_13_gram278 : Tree 11 := .split 4 0x7483438184a18031 1 10 (88835589508000) box17503_13_gram279 box17503_13_gram286
private theorem box17503_13_gram278_checked : box17503_13_gram278.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram277_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram278_run box17503_13_gram278_left_eq box17503_13_gram278_right_eq box17503_13_gram279_checked box17503_13_gram286_checked

private def box17503_13_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram277_right.bind (run row17503Orientation.signs 2 0x41a88431))).map Grid.toRows)
private def box17503_13_gram291_run0 : Option (Grid 11) := box17503_13_gram291_run0Rows.map Grid.ofRows
private theorem box17503_13_gram291_run0_eq : (box17503_13_gram277_right.bind (run row17503Orientation.signs 2 0x41a88431)) = box17503_13_gram291_run0 := by decide +kernel

private theorem box17503_13_gram291_run : box17503_13_gram277_right.bind (run row17503Orientation.signs 2 0x41a88431) = box17503_13_gram291_run0 :=
  box17503_13_gram291_run0_eq

def box17503_13_gram291 : Tree 11 := .close 2 0x41a88431
private theorem box17503_13_gram291_checked : box17503_13_gram291.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram277_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram291_run (by decide +kernel)

def box17503_13_gram277 : Tree 11 := .split 1 0xa285 1 8 (176191523173517) box17503_13_gram278 box17503_13_gram291
private theorem box17503_13_gram277_checked : box17503_13_gram277.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram275_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram277_run box17503_13_gram277_left_eq box17503_13_gram277_right_eq box17503_13_gram278_checked box17503_13_gram291_checked

def box17503_13_gram275 : Tree 11 := .split 2 0x91a887a1 8 10 (-175480232555113) box17503_13_gram276 box17503_13_gram277
private theorem box17503_13_gram275_checked : box17503_13_gram275.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram249_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram275_run box17503_13_gram275_left_eq box17503_13_gram275_right_eq box17503_13_gram276_checked box17503_13_gram277_checked

def box17503_13_gram249 : Tree 11 := .split 1 0x8431 1 10 (76457783358413) box17503_13_gram250 box17503_13_gram275
theorem box17503_13_gram249_checked : box17503_13_gram249.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram163_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram249_run box17503_13_gram249_left_eq box17503_13_gram249_right_eq box17503_13_gram250_checked box17503_13_gram275_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
