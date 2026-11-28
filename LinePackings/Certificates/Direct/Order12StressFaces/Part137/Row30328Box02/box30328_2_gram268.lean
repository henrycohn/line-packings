module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.Bounds

/-! # Gram checks for row 30328 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_2_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram204_right.bind (run row30328Orientation.signs 8 0xa3b772a687b5a6b5ba7575a665b765a7))).map Grid.toRows)
private def box30328_2_gram268_run0 : Option (Grid 12) := box30328_2_gram268_run0Rows.map Grid.ofRows
private theorem box30328_2_gram268_run0_eq : (box30328_2_gram204_right.bind (run row30328Orientation.signs 8 0xa3b772a687b5a6b5ba7575a665b765a7)) = box30328_2_gram268_run0 := by decide +kernel

private theorem box30328_2_gram268_run : box30328_2_gram204_right.bind (run row30328Orientation.signs 8 0xa3b772a687b5a6b5ba7575a665b765a7) = box30328_2_gram268_run0 :=
  box30328_2_gram268_run0_eq

private def box30328_2_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram268_run0 0 0 0 5 (156926711306594) false).map Grid.toRows)
private def box30328_2_gram268_left : Option (Grid 12) := box30328_2_gram268_leftRows.map Grid.ofRows
private theorem box30328_2_gram268_left_eq : splitChild? row30328Orientation.signs box30328_2_gram268_run0 0 0 0 5 (156926711306594) false = box30328_2_gram268_left := by decide +kernel

private def box30328_2_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram268_run0 0 0 0 5 (156926711306594) true).map Grid.toRows)
private def box30328_2_gram268_right : Option (Grid 12) := box30328_2_gram268_rightRows.map Grid.ofRows
private theorem box30328_2_gram268_right_eq : splitChild? row30328Orientation.signs box30328_2_gram268_run0 0 0 0 5 (156926711306594) true = box30328_2_gram268_right := by decide +kernel

private def box30328_2_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram268_left.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_2_gram269_run0 : Option (Grid 12) := box30328_2_gram269_run0Rows.map Grid.ofRows
private theorem box30328_2_gram269_run0_eq : (box30328_2_gram268_left.bind (run row30328Orientation.signs 1 0x6052)) = box30328_2_gram269_run0 := by decide +kernel

private theorem box30328_2_gram269_run : box30328_2_gram268_left.bind (run row30328Orientation.signs 1 0x6052) = box30328_2_gram269_run0 :=
  box30328_2_gram269_run0_eq

private def box30328_2_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram269_run0 0 0 0 7 (156926711306594) false).map Grid.toRows)
private def box30328_2_gram269_left : Option (Grid 12) := box30328_2_gram269_leftRows.map Grid.ofRows
private theorem box30328_2_gram269_left_eq : splitChild? row30328Orientation.signs box30328_2_gram269_run0 0 0 0 7 (156926711306594) false = box30328_2_gram269_left := by decide +kernel

private def box30328_2_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram269_run0 0 0 0 7 (156926711306594) true).map Grid.toRows)
private def box30328_2_gram269_right : Option (Grid 12) := box30328_2_gram269_rightRows.map Grid.ofRows
private theorem box30328_2_gram269_right_eq : splitChild? row30328Orientation.signs box30328_2_gram269_run0 0 0 0 7 (156926711306594) true = box30328_2_gram269_right := by decide +kernel

private theorem box30328_2_gram270_run : box30328_2_gram269_left.bind (run row30328Orientation.signs 0 0x0) = box30328_2_gram269_left :=
  run_from_zero row30328Orientation.signs 0 box30328_2_gram269_left

private def box30328_2_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram269_left 0 0 5 7 (-69973799230109) false).map Grid.toRows)
private def box30328_2_gram270_left : Option (Grid 12) := box30328_2_gram270_leftRows.map Grid.ofRows
private theorem box30328_2_gram270_left_eq : splitChild? row30328Orientation.signs box30328_2_gram269_left 0 0 5 7 (-69973799230109) false = box30328_2_gram270_left := by decide +kernel

private def box30328_2_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram269_left 0 0 5 7 (-69973799230109) true).map Grid.toRows)
private def box30328_2_gram270_right : Option (Grid 12) := box30328_2_gram270_rightRows.map Grid.ofRows
private theorem box30328_2_gram270_right_eq : splitChild? row30328Orientation.signs box30328_2_gram269_left 0 0 5 7 (-69973799230109) true = box30328_2_gram270_right := by decide +kernel

private def box30328_2_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram270_left.bind (run row30328Orientation.signs 5 0xb2a6807387b5a6b5ba75))).map Grid.toRows)
private def box30328_2_gram271_run0 : Option (Grid 12) := box30328_2_gram271_run0Rows.map Grid.ofRows
private theorem box30328_2_gram271_run0_eq : (box30328_2_gram270_left.bind (run row30328Orientation.signs 5 0xb2a6807387b5a6b5ba75)) = box30328_2_gram271_run0 := by decide +kernel

private theorem box30328_2_gram271_run : box30328_2_gram270_left.bind (run row30328Orientation.signs 5 0xb2a6807387b5a6b5ba75) = box30328_2_gram271_run0 :=
  box30328_2_gram271_run0_eq

private def box30328_2_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram271_run0 0 0 0 5 (133219048460435) false).map Grid.toRows)
private def box30328_2_gram271_left : Option (Grid 12) := box30328_2_gram271_leftRows.map Grid.ofRows
private theorem box30328_2_gram271_left_eq : splitChild? row30328Orientation.signs box30328_2_gram271_run0 0 0 0 5 (133219048460435) false = box30328_2_gram271_left := by decide +kernel

private def box30328_2_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram271_run0 0 0 0 5 (133219048460435) true).map Grid.toRows)
private def box30328_2_gram271_right : Option (Grid 12) := box30328_2_gram271_rightRows.map Grid.ofRows
private theorem box30328_2_gram271_right_eq : splitChild? row30328Orientation.signs box30328_2_gram271_run0 0 0 0 5 (133219048460435) true = box30328_2_gram271_right := by decide +kernel

private def box30328_2_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram271_left.bind (run row30328Orientation.signs 17 0x60757083508280528570873082b6b285805282508230321082b63180865081502150))).map Grid.toRows)
private def box30328_2_gram272_run0 : Option (Grid 12) := box30328_2_gram272_run0Rows.map Grid.ofRows
private theorem box30328_2_gram272_run0_eq : (box30328_2_gram271_left.bind (run row30328Orientation.signs 17 0x60757083508280528570873082b6b285805282508230321082b63180865081502150)) = box30328_2_gram272_run0 := by decide +kernel

private theorem box30328_2_gram272_run : box30328_2_gram271_left.bind (run row30328Orientation.signs 17 0x60757083508280528570873082b6b285805282508230321082b63180865081502150) = box30328_2_gram272_run0 :=
  box30328_2_gram272_run0_eq

def box30328_2_gram272 : Tree 12 := .close 17 0x60757083508280528570873082b6b285805282508230321082b63180865081502150
private theorem box30328_2_gram272_checked : box30328_2_gram272.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram271_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram272_run (by decide +kernel)

private def box30328_2_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram271_right.bind (run row30328Orientation.signs 9 0x807380528760821082b66052865081502150))).map Grid.toRows)
private def box30328_2_gram273_run0 : Option (Grid 12) := box30328_2_gram273_run0Rows.map Grid.ofRows
private theorem box30328_2_gram273_run0_eq : (box30328_2_gram271_right.bind (run row30328Orientation.signs 9 0x807380528760821082b66052865081502150)) = box30328_2_gram273_run0 := by decide +kernel

private theorem box30328_2_gram273_run : box30328_2_gram271_right.bind (run row30328Orientation.signs 9 0x807380528760821082b66052865081502150) = box30328_2_gram273_run0 :=
  box30328_2_gram273_run0_eq

def box30328_2_gram273 : Tree 12 := .close 9 0x807380528760821082b66052865081502150
private theorem box30328_2_gram273_checked : box30328_2_gram273.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram271_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram273_run (by decide +kernel)

def box30328_2_gram271 : Tree 12 := .split 5 0xb2a6807387b5a6b5ba75 0 5 (133219048460435) box30328_2_gram272 box30328_2_gram273
private theorem box30328_2_gram271_checked : box30328_2_gram271.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram270_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram271_run box30328_2_gram271_left_eq box30328_2_gram271_right_eq box30328_2_gram272_checked box30328_2_gram273_checked

private def box30328_2_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram270_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_2_gram274_run0 : Option (Grid 12) := box30328_2_gram274_run0Rows.map Grid.ofRows
private theorem box30328_2_gram274_run0_eq : (box30328_2_gram270_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_2_gram274_run0 := by decide +kernel

private theorem box30328_2_gram274_run : box30328_2_gram270_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_2_gram274_run0 :=
  box30328_2_gram274_run0_eq

def box30328_2_gram274 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_2_gram274_checked : box30328_2_gram274.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram270_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram274_run (by decide +kernel)

def box30328_2_gram270 : Tree 12 := .split 0 0x0 5 7 (-69973799230109) box30328_2_gram271 box30328_2_gram274
private theorem box30328_2_gram270_checked : box30328_2_gram270.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram269_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram270_run box30328_2_gram270_left_eq box30328_2_gram270_right_eq box30328_2_gram271_checked box30328_2_gram274_checked

private def box30328_2_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram269_right.bind (run row30328Orientation.signs 4 0x72a68073a6727230))).map Grid.toRows)
private def box30328_2_gram275_run0 : Option (Grid 12) := box30328_2_gram275_run0Rows.map Grid.ofRows
private theorem box30328_2_gram275_run0_eq : (box30328_2_gram269_right.bind (run row30328Orientation.signs 4 0x72a68073a6727230)) = box30328_2_gram275_run0 := by decide +kernel

private theorem box30328_2_gram275_run : box30328_2_gram269_right.bind (run row30328Orientation.signs 4 0x72a68073a6727230) = box30328_2_gram275_run0 :=
  box30328_2_gram275_run0_eq

private def box30328_2_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram275_run0 0 0 5 7 (-69973799230109) false).map Grid.toRows)
private def box30328_2_gram275_left : Option (Grid 12) := box30328_2_gram275_leftRows.map Grid.ofRows
private theorem box30328_2_gram275_left_eq : splitChild? row30328Orientation.signs box30328_2_gram275_run0 0 0 5 7 (-69973799230109) false = box30328_2_gram275_left := by decide +kernel

private def box30328_2_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram275_run0 0 0 5 7 (-69973799230109) true).map Grid.toRows)
private def box30328_2_gram275_right : Option (Grid 12) := box30328_2_gram275_rightRows.map Grid.ofRows
private theorem box30328_2_gram275_right_eq : splitChild? row30328Orientation.signs box30328_2_gram275_run0 0 0 5 7 (-69973799230109) true = box30328_2_gram275_right := by decide +kernel

private def box30328_2_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram275_left.bind (run row30328Orientation.signs 21 0x763063b8b387867587308073805260528730823065b7b3a782b6b2a687b5ba758073a672327086508730))).map Grid.toRows)
private def box30328_2_gram276_run0 : Option (Grid 12) := box30328_2_gram276_run0Rows.map Grid.ofRows
private theorem box30328_2_gram276_run0_eq : (box30328_2_gram275_left.bind (run row30328Orientation.signs 21 0x763063b8b387867587308073805260528730823065b7b3a782b6b2a687b5ba758073a672327086508730)) = box30328_2_gram276_run0 := by decide +kernel

private theorem box30328_2_gram276_run : box30328_2_gram275_left.bind (run row30328Orientation.signs 21 0x763063b8b387867587308073805260528730823065b7b3a782b6b2a687b5ba758073a672327086508730) = box30328_2_gram276_run0 :=
  box30328_2_gram276_run0_eq

def box30328_2_gram276 : Tree 12 := .close 21 0x763063b8b387867587308073805260528730823065b7b3a782b6b2a687b5ba758073a672327086508730
private theorem box30328_2_gram276_checked : box30328_2_gram276.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram275_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram276_run (by decide +kernel)

private def box30328_2_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram275_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_2_gram277_run0 : Option (Grid 12) := box30328_2_gram277_run0Rows.map Grid.ofRows
private theorem box30328_2_gram277_run0_eq : (box30328_2_gram275_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_2_gram277_run0 := by decide +kernel

private theorem box30328_2_gram277_run : box30328_2_gram275_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_2_gram277_run0 :=
  box30328_2_gram277_run0_eq

def box30328_2_gram277 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_2_gram277_checked : box30328_2_gram277.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram275_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram277_run (by decide +kernel)

def box30328_2_gram275 : Tree 12 := .split 4 0x72a68073a6727230 5 7 (-69973799230109) box30328_2_gram276 box30328_2_gram277
private theorem box30328_2_gram275_checked : box30328_2_gram275.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram269_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram275_run box30328_2_gram275_left_eq box30328_2_gram275_right_eq box30328_2_gram276_checked box30328_2_gram277_checked

def box30328_2_gram269 : Tree 12 := .split 1 0x6052 0 7 (156926711306594) box30328_2_gram270 box30328_2_gram275
private theorem box30328_2_gram269_checked : box30328_2_gram269.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram268_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram269_run box30328_2_gram269_left_eq box30328_2_gram269_right_eq box30328_2_gram270_checked box30328_2_gram275_checked

private def box30328_2_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram268_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_2_gram278_run0 : Option (Grid 12) := box30328_2_gram278_run0Rows.map Grid.ofRows
private theorem box30328_2_gram278_run0_eq : (box30328_2_gram268_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_2_gram278_run0 := by decide +kernel

private theorem box30328_2_gram278_run : box30328_2_gram268_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_2_gram278_run0 :=
  box30328_2_gram278_run0_eq

private def box30328_2_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram278_run0 0 0 0 7 (156926711306594) false).map Grid.toRows)
private def box30328_2_gram278_left : Option (Grid 12) := box30328_2_gram278_leftRows.map Grid.ofRows
private theorem box30328_2_gram278_left_eq : splitChild? row30328Orientation.signs box30328_2_gram278_run0 0 0 0 7 (156926711306594) false = box30328_2_gram278_left := by decide +kernel

private def box30328_2_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram278_run0 0 0 0 7 (156926711306594) true).map Grid.toRows)
private def box30328_2_gram278_right : Option (Grid 12) := box30328_2_gram278_rightRows.map Grid.ofRows
private theorem box30328_2_gram278_right_eq : splitChild? row30328Orientation.signs box30328_2_gram278_run0 0 0 0 7 (156926711306594) true = box30328_2_gram278_right := by decide +kernel

private theorem box30328_2_gram279_run : box30328_2_gram278_left.bind (run row30328Orientation.signs 0 0x0) = box30328_2_gram278_left :=
  run_from_zero row30328Orientation.signs 0 box30328_2_gram278_left

private def box30328_2_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram278_left 0 0 5 7 (-69973799230109) false).map Grid.toRows)
private def box30328_2_gram279_left : Option (Grid 12) := box30328_2_gram279_leftRows.map Grid.ofRows
private theorem box30328_2_gram279_left_eq : splitChild? row30328Orientation.signs box30328_2_gram278_left 0 0 5 7 (-69973799230109) false = box30328_2_gram279_left := by decide +kernel

private def box30328_2_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram278_left 0 0 5 7 (-69973799230109) true).map Grid.toRows)
private def box30328_2_gram279_right : Option (Grid 12) := box30328_2_gram279_rightRows.map Grid.ofRows
private theorem box30328_2_gram279_right_eq : splitChild? row30328Orientation.signs box30328_2_gram278_left 0 0 5 7 (-69973799230109) true = box30328_2_gram279_right := by decide +kernel

private def box30328_2_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram279_left.bind (run row30328Orientation.signs 4 0x8073605265b787b5))).map Grid.toRows)
private def box30328_2_gram280_run0 : Option (Grid 12) := box30328_2_gram280_run0Rows.map Grid.ofRows
private theorem box30328_2_gram280_run0_eq : (box30328_2_gram279_left.bind (run row30328Orientation.signs 4 0x8073605265b787b5)) = box30328_2_gram280_run0 := by decide +kernel

private theorem box30328_2_gram280_run : box30328_2_gram279_left.bind (run row30328Orientation.signs 4 0x8073605265b787b5) = box30328_2_gram280_run0 :=
  box30328_2_gram280_run0_eq

private def box30328_2_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram280_run0 0 0 0 5 (180634374152753) false).map Grid.toRows)
private def box30328_2_gram280_left : Option (Grid 12) := box30328_2_gram280_leftRows.map Grid.ofRows
private theorem box30328_2_gram280_left_eq : splitChild? row30328Orientation.signs box30328_2_gram280_run0 0 0 0 5 (180634374152753) false = box30328_2_gram280_left := by decide +kernel

private def box30328_2_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram280_run0 0 0 0 5 (180634374152753) true).map Grid.toRows)
private def box30328_2_gram280_right : Option (Grid 12) := box30328_2_gram280_rightRows.map Grid.ofRows
private theorem box30328_2_gram280_right_eq : splitChild? row30328Orientation.signs box30328_2_gram280_run0 0 0 0 5 (180634374152753) true = box30328_2_gram280_right := by decide +kernel

private def box30328_2_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram280_left.bind (run row30328Orientation.signs 10 0x60b880b6b076b085807360528760865065206052))).map Grid.toRows)
private def box30328_2_gram281_run0 : Option (Grid 12) := box30328_2_gram281_run0Rows.map Grid.ofRows
private theorem box30328_2_gram281_run0_eq : (box30328_2_gram280_left.bind (run row30328Orientation.signs 10 0x60b880b6b076b085807360528760865065206052)) = box30328_2_gram281_run0 := by decide +kernel

private theorem box30328_2_gram281_run : box30328_2_gram280_left.bind (run row30328Orientation.signs 10 0x60b880b6b076b085807360528760865065206052) = box30328_2_gram281_run0 :=
  box30328_2_gram281_run0_eq

def box30328_2_gram281 : Tree 12 := .close 10 0x60b880b6b076b085807360528760865065206052
private theorem box30328_2_gram281_checked : box30328_2_gram281.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram280_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram281_run (by decide +kernel)

private def box30328_2_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram280_right.bind (run row30328Orientation.signs 9 0x60b8b076b085867580738760652060526520))).map Grid.toRows)
private def box30328_2_gram282_run0 : Option (Grid 12) := box30328_2_gram282_run0Rows.map Grid.ofRows
private theorem box30328_2_gram282_run0_eq : (box30328_2_gram280_right.bind (run row30328Orientation.signs 9 0x60b8b076b085867580738760652060526520)) = box30328_2_gram282_run0 := by decide +kernel

private theorem box30328_2_gram282_run : box30328_2_gram280_right.bind (run row30328Orientation.signs 9 0x60b8b076b085867580738760652060526520) = box30328_2_gram282_run0 :=
  box30328_2_gram282_run0_eq

def box30328_2_gram282 : Tree 12 := .close 9 0x60b8b076b085867580738760652060526520
private theorem box30328_2_gram282_checked : box30328_2_gram282.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram280_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram282_run (by decide +kernel)

def box30328_2_gram280 : Tree 12 := .split 4 0x8073605265b787b5 0 5 (180634374152753) box30328_2_gram281 box30328_2_gram282
private theorem box30328_2_gram280_checked : box30328_2_gram280.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram279_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram280_run box30328_2_gram280_left_eq box30328_2_gram280_right_eq box30328_2_gram281_checked box30328_2_gram282_checked

private def box30328_2_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram279_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_2_gram283_run0 : Option (Grid 12) := box30328_2_gram283_run0Rows.map Grid.ofRows
private theorem box30328_2_gram283_run0_eq : (box30328_2_gram279_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_2_gram283_run0 := by decide +kernel

private theorem box30328_2_gram283_run : box30328_2_gram279_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_2_gram283_run0 :=
  box30328_2_gram283_run0_eq

def box30328_2_gram283 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_2_gram283_checked : box30328_2_gram283.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram279_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram283_run (by decide +kernel)

def box30328_2_gram279 : Tree 12 := .split 0 0x0 5 7 (-69973799230109) box30328_2_gram280 box30328_2_gram283
private theorem box30328_2_gram279_checked : box30328_2_gram279.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram278_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram279_run box30328_2_gram279_left_eq box30328_2_gram279_right_eq box30328_2_gram280_checked box30328_2_gram283_checked

private def box30328_2_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram278_right.bind (run row30328Orientation.signs 13 0x10a5a073a320a07332a0a320a073a37232a072a6a073a6727230))).map Grid.toRows)
private def box30328_2_gram284_run0 : Option (Grid 12) := box30328_2_gram284_run0Rows.map Grid.ofRows
private theorem box30328_2_gram284_run0_eq : (box30328_2_gram278_right.bind (run row30328Orientation.signs 13 0x10a5a073a320a07332a0a320a073a37232a072a6a073a6727230)) = box30328_2_gram284_run0 := by decide +kernel

private theorem box30328_2_gram284_run : box30328_2_gram278_right.bind (run row30328Orientation.signs 13 0x10a5a073a320a07332a0a320a073a37232a072a6a073a6727230) = box30328_2_gram284_run0 :=
  box30328_2_gram284_run0_eq

def box30328_2_gram284 : Tree 12 := .close 13 0x10a5a073a320a07332a0a320a073a37232a072a6a073a6727230
private theorem box30328_2_gram284_checked : box30328_2_gram284.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram278_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram284_run (by decide +kernel)

def box30328_2_gram278 : Tree 12 := .split 1 0xa052 0 7 (156926711306594) box30328_2_gram279 box30328_2_gram284
private theorem box30328_2_gram278_checked : box30328_2_gram278.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram268_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram278_run box30328_2_gram278_left_eq box30328_2_gram278_right_eq box30328_2_gram279_checked box30328_2_gram284_checked

def box30328_2_gram268 : Tree 12 := .split 8 0xa3b772a687b5a6b5ba7575a665b765a7 0 5 (156926711306594) box30328_2_gram269 box30328_2_gram278
theorem box30328_2_gram268_checked : box30328_2_gram268.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram204_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram268_run box30328_2_gram268_left_eq box30328_2_gram268_right_eq box30328_2_gram269_checked box30328_2_gram278_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
