module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_17_gram265_run : box27686_17_gram249_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram249_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram249_right

private def box27686_17_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram249_right 0 0 3 7 (-7504690975634) false).map Grid.toRows)
private def box27686_17_gram265_left : Option (Grid 12) := box27686_17_gram265_leftRows.map Grid.ofRows
private theorem box27686_17_gram265_left_eq : splitChild? row27686Orientation.signs box27686_17_gram249_right 0 0 3 7 (-7504690975634) false = box27686_17_gram265_left := by decide +kernel

private def box27686_17_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram249_right 0 0 3 7 (-7504690975634) true).map Grid.toRows)
private def box27686_17_gram265_right : Option (Grid 12) := box27686_17_gram265_rightRows.map Grid.ofRows
private theorem box27686_17_gram265_right_eq : splitChild? row27686Orientation.signs box27686_17_gram249_right 0 0 3 7 (-7504690975634) true = box27686_17_gram265_right := by decide +kernel

private theorem box27686_17_gram266_run : box27686_17_gram265_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram265_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram265_left

private def box27686_17_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram265_left 0 0 1 10 (91901038730146) false).map Grid.toRows)
private def box27686_17_gram266_left : Option (Grid 12) := box27686_17_gram266_leftRows.map Grid.ofRows
private theorem box27686_17_gram266_left_eq : splitChild? row27686Orientation.signs box27686_17_gram265_left 0 0 1 10 (91901038730146) false = box27686_17_gram266_left := by decide +kernel

private def box27686_17_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram265_left 0 0 1 10 (91901038730146) true).map Grid.toRows)
private def box27686_17_gram266_right : Option (Grid 12) := box27686_17_gram266_rightRows.map Grid.ofRows
private theorem box27686_17_gram266_right_eq : splitChild? row27686Orientation.signs box27686_17_gram265_left 0 0 1 10 (91901038730146) true = box27686_17_gram266_right := by decide +kernel

private def box27686_17_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram266_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_17_gram267_run0 : Option (Grid 12) := box27686_17_gram267_run0Rows.map Grid.ofRows
private theorem box27686_17_gram267_run0_eq : (box27686_17_gram266_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_17_gram267_run0 := by decide +kernel

private theorem box27686_17_gram267_run : box27686_17_gram266_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_17_gram267_run0 :=
  box27686_17_gram267_run0_eq

private def box27686_17_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram267_run0 0 0 1 7 (-91901038730147) false).map Grid.toRows)
private def box27686_17_gram267_left : Option (Grid 12) := box27686_17_gram267_leftRows.map Grid.ofRows
private theorem box27686_17_gram267_left_eq : splitChild? row27686Orientation.signs box27686_17_gram267_run0 0 0 1 7 (-91901038730147) false = box27686_17_gram267_left := by decide +kernel

private def box27686_17_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram267_run0 0 0 1 7 (-91901038730147) true).map Grid.toRows)
private def box27686_17_gram267_right : Option (Grid 12) := box27686_17_gram267_rightRows.map Grid.ofRows
private theorem box27686_17_gram267_right_eq : splitChild? row27686Orientation.signs box27686_17_gram267_run0 0 0 1 7 (-91901038730147) true = box27686_17_gram267_right := by decide +kernel

private def box27686_17_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram267_left.bind (run row27686Orientation.signs 12 0x8174849387a198108173807387a187a39143a37143717031))).map Grid.toRows)
private def box27686_17_gram268_run0 : Option (Grid 12) := box27686_17_gram268_run0Rows.map Grid.ofRows
private theorem box27686_17_gram268_run0_eq : (box27686_17_gram267_left.bind (run row27686Orientation.signs 12 0x8174849387a198108173807387a187a39143a37143717031)) = box27686_17_gram268_run0 := by decide +kernel

private theorem box27686_17_gram268_run : box27686_17_gram267_left.bind (run row27686Orientation.signs 12 0x8174849387a198108173807387a187a39143a37143717031) = box27686_17_gram268_run0 :=
  box27686_17_gram268_run0_eq

def box27686_17_gram268 : Tree 12 := .close 12 0x8174849387a198108173807387a187a39143a37143717031
private theorem box27686_17_gram268_checked : box27686_17_gram268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram267_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram268_run (by decide +kernel)

private def box27686_17_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram267_right.bind (run row27686Orientation.signs 32 0x41a7a487a187a18471848174849387a14391a471847187419140718491748174849397839083984387a1809184719741981091748493978381738073703287a19871817387a197414031327087a39143a3714371))).map Grid.toRows)
private def box27686_17_gram269_run0 : Option (Grid 12) := box27686_17_gram269_run0Rows.map Grid.ofRows
private theorem box27686_17_gram269_run0_eq : (box27686_17_gram267_right.bind (run row27686Orientation.signs 32 0x41a7a487a187a18471848174849387a14391a471847187419140718491748174849397839083984387a1809184719741981091748493978381738073703287a19871817387a197414031327087a39143a3714371)) = box27686_17_gram269_run0 := by decide +kernel

private def box27686_17_gram269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram269_run0.bind (run row27686Orientation.signs 10 0x41a7a487a187a18471848174849387a14391a471))).map Grid.toRows)
private def box27686_17_gram269_run32 : Option (Grid 12) := box27686_17_gram269_run32Rows.map Grid.ofRows
private theorem box27686_17_gram269_run32_eq : (box27686_17_gram269_run0.bind (run row27686Orientation.signs 10 0x41a7a487a187a18471848174849387a14391a471)) = box27686_17_gram269_run32 := by decide +kernel

private theorem box27686_17_gram269_run : box27686_17_gram267_right.bind (run row27686Orientation.signs 42 0x41a7a487a187a18471848174849387a14391a471847187419140718491748174849397839083984387a1809184719741981091748493978381738073703287a19871817387a197414031327087a39143a3714371) = box27686_17_gram269_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x41a7a487a187a18471848174849387a14391a471847187419140718491748174849397839083984387a1809184719741981091748493978381738073703287a19871817387a197414031327087a39143a3714371 box27686_17_gram269_run0_eq (box27686_17_gram269_run32_eq)

def box27686_17_gram269 : Tree 12 := .close 42 0x41a7a487a187a18471848174849387a14391a471847187419140718491748174849397839083984387a1809184719741981091748493978381738073703287a19871817387a197414031327087a39143a3714371
private theorem box27686_17_gram269_checked : box27686_17_gram269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram267_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram269_run (by decide +kernel)

def box27686_17_gram267 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-91901038730147) box27686_17_gram268 box27686_17_gram269
private theorem box27686_17_gram267_checked : box27686_17_gram267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram266_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram267_run box27686_17_gram267_left_eq box27686_17_gram267_right_eq box27686_17_gram268_checked box27686_17_gram269_checked

private def box27686_17_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram266_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_17_gram270_run0 : Option (Grid 12) := box27686_17_gram270_run0Rows.map Grid.ofRows
private theorem box27686_17_gram270_run0_eq : (box27686_17_gram266_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_17_gram270_run0 := by decide +kernel

private theorem box27686_17_gram270_run : box27686_17_gram266_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_17_gram270_run0 :=
  box27686_17_gram270_run0_eq

private def box27686_17_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram270_run0 0 0 1 7 (-91901038730147) false).map Grid.toRows)
private def box27686_17_gram270_left : Option (Grid 12) := box27686_17_gram270_leftRows.map Grid.ofRows
private theorem box27686_17_gram270_left_eq : splitChild? row27686Orientation.signs box27686_17_gram270_run0 0 0 1 7 (-91901038730147) false = box27686_17_gram270_left := by decide +kernel

private def box27686_17_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram270_run0 0 0 1 7 (-91901038730147) true).map Grid.toRows)
private def box27686_17_gram270_right : Option (Grid 12) := box27686_17_gram270_rightRows.map Grid.ofRows
private theorem box27686_17_gram270_right_eq : splitChild? row27686Orientation.signs box27686_17_gram270_run0 0 0 1 7 (-91901038730147) true = box27686_17_gram270_right := by decide +kernel

private def box27686_17_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram270_left.bind (run row27686Orientation.signs 6 0x9741914040319143a4714371))).map Grid.toRows)
private def box27686_17_gram271_run0 : Option (Grid 12) := box27686_17_gram271_run0Rows.map Grid.ofRows
private theorem box27686_17_gram271_run0_eq : (box27686_17_gram270_left.bind (run row27686Orientation.signs 6 0x9741914040319143a4714371)) = box27686_17_gram271_run0 := by decide +kernel

private theorem box27686_17_gram271_run : box27686_17_gram270_left.bind (run row27686Orientation.signs 6 0x9741914040319143a4714371) = box27686_17_gram271_run0 :=
  box27686_17_gram271_run0_eq

private def box27686_17_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram271_run0 0 0 3 7 (-19427885268775) false).map Grid.toRows)
private def box27686_17_gram271_left : Option (Grid 12) := box27686_17_gram271_leftRows.map Grid.ofRows
private theorem box27686_17_gram271_left_eq : splitChild? row27686Orientation.signs box27686_17_gram271_run0 0 0 3 7 (-19427885268775) false = box27686_17_gram271_left := by decide +kernel

private def box27686_17_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram271_run0 0 0 3 7 (-19427885268775) true).map Grid.toRows)
private def box27686_17_gram271_right : Option (Grid 12) := box27686_17_gram271_rightRows.map Grid.ofRows
private theorem box27686_17_gram271_right_eq : splitChild? row27686Orientation.signs box27686_17_gram271_run0 0 0 3 7 (-19427885268775) true = box27686_17_gram271_right := by decide +kernel

private def box27686_17_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram271_left.bind (run row27686Orientation.signs 24 0x8174849387a1437171a8817387a187939873817387a1981087938173807387a180919871974087a39143a37143717031))).map Grid.toRows)
private def box27686_17_gram272_run0 : Option (Grid 12) := box27686_17_gram272_run0Rows.map Grid.ofRows
private theorem box27686_17_gram272_run0_eq : (box27686_17_gram271_left.bind (run row27686Orientation.signs 24 0x8174849387a1437171a8817387a187939873817387a1981087938173807387a180919871974087a39143a37143717031)) = box27686_17_gram272_run0 := by decide +kernel

private theorem box27686_17_gram272_run : box27686_17_gram271_left.bind (run row27686Orientation.signs 24 0x8174849387a1437171a8817387a187939873817387a1981087938173807387a180919871974087a39143a37143717031) = box27686_17_gram272_run0 :=
  box27686_17_gram272_run0_eq

def box27686_17_gram272 : Tree 12 := .close 24 0x8174849387a1437171a8817387a187939873817387a1981087938173807387a180919871974087a39143a37143717031
private theorem box27686_17_gram272_checked : box27686_17_gram272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram271_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram272_run (by decide +kernel)

private def box27686_17_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram271_right.bind (run row27686Orientation.signs 32 0xa087a0848493a083a073807387a184a143918091a481874170949174978398739173817387a1874184939783817387a18471981084738173807387a187a3a3717031))).map Grid.toRows)
private def box27686_17_gram273_run0 : Option (Grid 12) := box27686_17_gram273_run0Rows.map Grid.ofRows
private theorem box27686_17_gram273_run0_eq : (box27686_17_gram271_right.bind (run row27686Orientation.signs 32 0xa087a0848493a083a073807387a184a143918091a481874170949174978398739173817387a1874184939783817387a18471981084738173807387a187a3a3717031)) = box27686_17_gram273_run0 := by decide +kernel

private def box27686_17_gram273_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram273_run0.bind (run row27686Orientation.signs 1 0xa087))).map Grid.toRows)
private def box27686_17_gram273_run32 : Option (Grid 12) := box27686_17_gram273_run32Rows.map Grid.ofRows
private theorem box27686_17_gram273_run32_eq : (box27686_17_gram273_run0.bind (run row27686Orientation.signs 1 0xa087)) = box27686_17_gram273_run32 := by decide +kernel

private theorem box27686_17_gram273_run : box27686_17_gram271_right.bind (run row27686Orientation.signs 33 0xa087a0848493a083a073807387a184a143918091a481874170949174978398739173817387a1874184939783817387a18471981084738173807387a187a3a3717031) = box27686_17_gram273_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xa087a0848493a083a073807387a184a143918091a481874170949174978398739173817387a1874184939783817387a18471981084738173807387a187a3a3717031 box27686_17_gram273_run0_eq (box27686_17_gram273_run32_eq)

def box27686_17_gram273 : Tree 12 := .close 33 0xa087a0848493a083a073807387a184a143918091a481874170949174978398739173817387a1874184939783817387a18471981084738173807387a187a3a3717031
private theorem box27686_17_gram273_checked : box27686_17_gram273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram271_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram273_run (by decide +kernel)

def box27686_17_gram271 : Tree 12 := .split 6 0x9741914040319143a4714371 3 7 (-19427885268775) box27686_17_gram272 box27686_17_gram273
private theorem box27686_17_gram271_checked : box27686_17_gram271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram270_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram271_run box27686_17_gram271_left_eq box27686_17_gram271_right_eq box27686_17_gram272_checked box27686_17_gram273_checked

private def box27686_17_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram270_right.bind (run row27686Orientation.signs 9 0x87a19831327087a3914375a1a37143717031))).map Grid.toRows)
private def box27686_17_gram274_run0 : Option (Grid 12) := box27686_17_gram274_run0Rows.map Grid.ofRows
private theorem box27686_17_gram274_run0_eq : (box27686_17_gram270_right.bind (run row27686Orientation.signs 9 0x87a19831327087a3914375a1a37143717031)) = box27686_17_gram274_run0 := by decide +kernel

private theorem box27686_17_gram274_run : box27686_17_gram270_right.bind (run row27686Orientation.signs 9 0x87a19831327087a3914375a1a37143717031) = box27686_17_gram274_run0 :=
  box27686_17_gram274_run0_eq

private def box27686_17_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram274_run0 0 0 3 7 (-19427885268775) false).map Grid.toRows)
private def box27686_17_gram274_left : Option (Grid 12) := box27686_17_gram274_leftRows.map Grid.ofRows
private theorem box27686_17_gram274_left_eq : splitChild? row27686Orientation.signs box27686_17_gram274_run0 0 0 3 7 (-19427885268775) false = box27686_17_gram274_left := by decide +kernel

private def box27686_17_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram274_run0 0 0 3 7 (-19427885268775) true).map Grid.toRows)
private def box27686_17_gram274_right : Option (Grid 12) := box27686_17_gram274_rightRows.map Grid.ofRows
private theorem box27686_17_gram274_right_eq : splitChild? row27686Orientation.signs box27686_17_gram274_run0 0 0 3 7 (-19427885268775) true = box27686_17_gram274_right := by decide +kernel

private def box27686_17_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram274_left.bind (run row27686Orientation.signs 22 0x213032102173213032102173807321303210849321735371974140312130321084732173a073437170312130))).map Grid.toRows)
private def box27686_17_gram275_run0 : Option (Grid 12) := box27686_17_gram275_run0Rows.map Grid.ofRows
private theorem box27686_17_gram275_run0_eq : (box27686_17_gram274_left.bind (run row27686Orientation.signs 22 0x213032102173213032102173807321303210849321735371974140312130321084732173a073437170312130)) = box27686_17_gram275_run0 := by decide +kernel

private theorem box27686_17_gram275_run : box27686_17_gram274_left.bind (run row27686Orientation.signs 22 0x213032102173213032102173807321303210849321735371974140312130321084732173a073437170312130) = box27686_17_gram275_run0 :=
  box27686_17_gram275_run0_eq

private def box27686_17_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram275_run0 0 0 1 10 (103422215487222) false).map Grid.toRows)
private def box27686_17_gram275_left : Option (Grid 12) := box27686_17_gram275_leftRows.map Grid.ofRows
private theorem box27686_17_gram275_left_eq : splitChild? row27686Orientation.signs box27686_17_gram275_run0 0 0 1 10 (103422215487222) false = box27686_17_gram275_left := by decide +kernel

private def box27686_17_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram275_run0 0 0 1 10 (103422215487222) true).map Grid.toRows)
private def box27686_17_gram275_right : Option (Grid 12) := box27686_17_gram275_rightRows.map Grid.ofRows
private theorem box27686_17_gram275_right_eq : splitChild? row27686Orientation.signs box27686_17_gram275_run0 0 0 1 10 (103422215487222) true = box27686_17_gram275_right := by decide +kernel

private def box27686_17_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram275_left.bind (run row27686Orientation.signs 32 0x906160516190914096b861a591749783908398738073a6536352605287a150a1a0918091a981973186216320981032109174a9839783827352738173217380736152605287a15371504198402130321084a5849385735273817321738073703287a185a175a154a1a471a371984021303210))).map Grid.toRows)
private def box27686_17_gram276_run0 : Option (Grid 12) := box27686_17_gram276_run0Rows.map Grid.ofRows
private theorem box27686_17_gram276_run0_eq : (box27686_17_gram275_left.bind (run row27686Orientation.signs 32 0x906160516190914096b861a591749783908398738073a6536352605287a150a1a0918091a981973186216320981032109174a9839783827352738173217380736152605287a15371504198402130321084a5849385735273817321738073703287a185a175a154a1a471a371984021303210)) = box27686_17_gram276_run0 := by decide +kernel

private def box27686_17_gram276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram276_run0.bind (run row27686Orientation.signs 25 0x906160516190914096b861a591749783908398738073a6536352605287a150a1a0918091a981973186216320981032109174))).map Grid.toRows)
private def box27686_17_gram276_run32 : Option (Grid 12) := box27686_17_gram276_run32Rows.map Grid.ofRows
private theorem box27686_17_gram276_run32_eq : (box27686_17_gram276_run0.bind (run row27686Orientation.signs 25 0x906160516190914096b861a591749783908398738073a6536352605287a150a1a0918091a981973186216320981032109174)) = box27686_17_gram276_run32 := by decide +kernel

private theorem box27686_17_gram276_run : box27686_17_gram275_left.bind (run row27686Orientation.signs 57 0x906160516190914096b861a591749783908398738073a6536352605287a150a1a0918091a981973186216320981032109174a9839783827352738173217380736152605287a15371504198402130321084a5849385735273817321738073703287a185a175a154a1a471a371984021303210) = box27686_17_gram276_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x906160516190914096b861a591749783908398738073a6536352605287a150a1a0918091a981973186216320981032109174a9839783827352738173217380736152605287a15371504198402130321084a5849385735273817321738073703287a185a175a154a1a471a371984021303210 box27686_17_gram276_run0_eq (box27686_17_gram276_run32_eq)

def box27686_17_gram276 : Tree 12 := .close 57 0x906160516190914096b861a591749783908398738073a6536352605287a150a1a0918091a981973186216320981032109174a9839783827352738173217380736152605287a15371504198402130321084a5849385735273817321738073703287a185a175a154a1a471a371984021303210
private theorem box27686_17_gram276_checked : box27686_17_gram276.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram275_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram276_run (by decide +kernel)

private def box27686_17_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram275_right.bind (run row27686Orientation.signs 32 0x61a996b898b661a5a695a68595749174a69397839873956287a196a185a154a1a981a48197418621a9409840914086b963b996b8b398a675917497839283908398738273817380736352763287a196a18091a981847197418741a0418621a9409840914061a5a67591749783908385738273527381738073a6536352763287a184a1a4818741a04180419840213032105273817321738073635287a184a1874180412130321081732173703287a184a1874132108493a9835273817387a184a198402130632032108173217380736052703287a184a18471537150415273817387a175a154a1a471a371))).map Grid.toRows)
private def box27686_17_gram277_run0 : Option (Grid 12) := box27686_17_gram277_run0Rows.map Grid.ofRows
private theorem box27686_17_gram277_run0_eq : (box27686_17_gram275_right.bind (run row27686Orientation.signs 32 0x61a996b898b661a5a695a68595749174a69397839873956287a196a185a154a1a981a48197418621a9409840914086b963b996b8b398a675917497839283908398738273817380736352763287a196a18091a981847197418741a0418621a9409840914061a5a67591749783908385738273527381738073a6536352763287a184a1a4818741a04180419840213032105273817321738073635287a184a1874180412130321081732173703287a184a1874132108493a9835273817387a184a198402130632032108173217380736052703287a184a18471537150415273817387a175a154a1a471a371)) = box27686_17_gram277_run0 := by decide +kernel

private def box27686_17_gram277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram277_run0.bind (run row27686Orientation.signs 32 0x61a996b898b661a5a695a68595749174a69397839873956287a196a185a154a1a981a48197418621a9409840914086b963b996b8b398a675917497839283908398738273817380736352763287a196a18091a981847197418741a0418621a9409840914061a5a67591749783908385738273527381738073a6536352763287a184a1a4818741a04180419840213032105273817321738073635287a184a1874180412130321081732173))).map Grid.toRows)
private def box27686_17_gram277_run32 : Option (Grid 12) := box27686_17_gram277_run32Rows.map Grid.ofRows
private theorem box27686_17_gram277_run32_eq : (box27686_17_gram277_run0.bind (run row27686Orientation.signs 32 0x61a996b898b661a5a695a68595749174a69397839873956287a196a185a154a1a981a48197418621a9409840914086b963b996b8b398a675917497839283908398738273817380736352763287a196a18091a981847197418741a0418621a9409840914061a5a67591749783908385738273527381738073a6536352763287a184a1a4818741a04180419840213032105273817321738073635287a184a1874180412130321081732173)) = box27686_17_gram277_run32 := by decide +kernel

private def box27686_17_gram277_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram277_run32.bind (run row27686Orientation.signs 32 0x61a996b898b661a5a695a68595749174a69397839873956287a196a185a154a1a981a48197418621a9409840914086b963b996b8b398a675917497839283908398738273817380736352763287a196a18091a981847197418741a0418621a9409840914061a5a6759174))).map Grid.toRows)
private def box27686_17_gram277_run64 : Option (Grid 12) := box27686_17_gram277_run64Rows.map Grid.ofRows
private theorem box27686_17_gram277_run64_eq : (box27686_17_gram277_run32.bind (run row27686Orientation.signs 32 0x61a996b898b661a5a695a68595749174a69397839873956287a196a185a154a1a981a48197418621a9409840914086b963b996b8b398a675917497839283908398738273817380736352763287a196a18091a981847197418741a0418621a9409840914061a5a6759174)) = box27686_17_gram277_run64 := by decide +kernel

private def box27686_17_gram277_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram277_run64.bind (run row27686Orientation.signs 21 0x61a996b898b661a5a695a68595749174a69397839873956287a196a185a154a1a981a48197418621a940))).map Grid.toRows)
private def box27686_17_gram277_run96 : Option (Grid 12) := box27686_17_gram277_run96Rows.map Grid.ofRows
private theorem box27686_17_gram277_run96_eq : (box27686_17_gram277_run64.bind (run row27686Orientation.signs 21 0x61a996b898b661a5a695a68595749174a69397839873956287a196a185a154a1a981a48197418621a940)) = box27686_17_gram277_run96 := by decide +kernel

private theorem box27686_17_gram277_run : box27686_17_gram275_right.bind (run row27686Orientation.signs 117 0x61a996b898b661a5a695a68595749174a69397839873956287a196a185a154a1a981a48197418621a9409840914086b963b996b8b398a675917497839283908398738273817380736352763287a196a18091a981847197418741a0418621a9409840914061a5a67591749783908385738273527381738073a6536352763287a184a1a4818741a04180419840213032105273817321738073635287a184a1874180412130321081732173703287a184a1874132108493a9835273817387a184a198402130632032108173217380736052703287a184a18471537150415273817387a175a154a1a471a371) = box27686_17_gram277_run96 :=
  run_from_eq row27686Orientation.signs 32 85 0x61a996b898b661a5a695a68595749174a69397839873956287a196a185a154a1a981a48197418621a9409840914086b963b996b8b398a675917497839283908398738273817380736352763287a196a18091a981847197418741a0418621a9409840914061a5a67591749783908385738273527381738073a6536352763287a184a1a4818741a04180419840213032105273817321738073635287a184a1874180412130321081732173703287a184a1874132108493a9835273817387a184a198402130632032108173217380736052703287a184a18471537150415273817387a175a154a1a471a371 box27686_17_gram277_run0_eq (run_from_eq row27686Orientation.signs 32 53 0x61a996b898b661a5a695a68595749174a69397839873956287a196a185a154a1a981a48197418621a9409840914086b963b996b8b398a675917497839283908398738273817380736352763287a196a18091a981847197418741a0418621a9409840914061a5a67591749783908385738273527381738073a6536352763287a184a1a4818741a04180419840213032105273817321738073635287a184a1874180412130321081732173 box27686_17_gram277_run32_eq (run_from_eq row27686Orientation.signs 32 21 0x61a996b898b661a5a695a68595749174a69397839873956287a196a185a154a1a981a48197418621a9409840914086b963b996b8b398a675917497839283908398738273817380736352763287a196a18091a981847197418741a0418621a9409840914061a5a6759174 box27686_17_gram277_run64_eq (box27686_17_gram277_run96_eq)))

def box27686_17_gram277 : Tree 12 := .close 117 0x61a996b898b661a5a695a68595749174a69397839873956287a196a185a154a1a981a48197418621a9409840914086b963b996b8b398a675917497839283908398738273817380736352763287a196a18091a981847197418741a0418621a9409840914061a5a67591749783908385738273527381738073a6536352763287a184a1a4818741a04180419840213032105273817321738073635287a184a1874180412130321081732173703287a184a1874132108493a9835273817387a184a198402130632032108173217380736052703287a184a18471537150415273817387a175a154a1a471a371
private theorem box27686_17_gram277_checked : box27686_17_gram277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram275_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram277_run (by decide +kernel)

def box27686_17_gram275 : Tree 12 := .split 22 0x213032102173213032102173807321303210849321735371974140312130321084732173a073437170312130 1 10 (103422215487222) box27686_17_gram276 box27686_17_gram277
private theorem box27686_17_gram275_checked : box27686_17_gram275.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram274_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram275_run box27686_17_gram275_left_eq box27686_17_gram275_right_eq box27686_17_gram276_checked box27686_17_gram277_checked

private def box27686_17_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram274_right.bind (run row27686Orientation.signs 32 0x52b6b273b753b562b352b532b39852b6b2659873b573b2735273b781874197313210b398b19852b6b794917497839873b573b2738173217387a1b7818741973121303210b398b198b7949174978398738173217387a187419731213032109174b19397838173217387a1874121303210b39898738173217387a18741973191749783817387a1817387a1847187418493817387a184719840213032108493817321738073703287a18471213032108173217387a15371213084738173))).map Grid.toRows)
private def box27686_17_gram278_run0 : Option (Grid 12) := box27686_17_gram278_run0Rows.map Grid.ofRows
private theorem box27686_17_gram278_run0_eq : (box27686_17_gram274_right.bind (run row27686Orientation.signs 32 0x52b6b273b753b562b352b532b39852b6b2659873b573b2735273b781874197313210b398b19852b6b794917497839873b573b2738173217387a1b7818741973121303210b398b198b7949174978398738173217387a187419731213032109174b19397838173217387a1874121303210b39898738173217387a18741973191749783817387a1817387a1847187418493817387a184719840213032108493817321738073703287a18471213032108173217387a15371213084738173)) = box27686_17_gram278_run0 := by decide +kernel

private def box27686_17_gram278_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram278_run0.bind (run row27686Orientation.signs 32 0x52b6b273b753b562b352b532b39852b6b2659873b573b2735273b781874197313210b398b19852b6b794917497839873b573b2738173217387a1b7818741973121303210b398b198b7949174978398738173217387a187419731213032109174b19397838173217387a1874121303210b39898738173217387a18741))).map Grid.toRows)
private def box27686_17_gram278_run32 : Option (Grid 12) := box27686_17_gram278_run32Rows.map Grid.ofRows
private theorem box27686_17_gram278_run32_eq : (box27686_17_gram278_run0.bind (run row27686Orientation.signs 32 0x52b6b273b753b562b352b532b39852b6b2659873b573b2735273b781874197313210b398b19852b6b794917497839873b573b2738173217387a1b7818741973121303210b398b198b7949174978398738173217387a187419731213032109174b19397838173217387a1874121303210b39898738173217387a18741)) = box27686_17_gram278_run32 := by decide +kernel

private def box27686_17_gram278_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram278_run32.bind (run row27686Orientation.signs 30 0x52b6b273b753b562b352b532b39852b6b2659873b573b2735273b781874197313210b398b19852b6b794917497839873b573b2738173217387a1b781))).map Grid.toRows)
private def box27686_17_gram278_run64 : Option (Grid 12) := box27686_17_gram278_run64Rows.map Grid.ofRows
private theorem box27686_17_gram278_run64_eq : (box27686_17_gram278_run32.bind (run row27686Orientation.signs 30 0x52b6b273b753b562b352b532b39852b6b2659873b573b2735273b781874197313210b398b19852b6b794917497839873b573b2738173217387a1b781)) = box27686_17_gram278_run64 := by decide +kernel

private theorem box27686_17_gram278_run : box27686_17_gram274_right.bind (run row27686Orientation.signs 94 0x52b6b273b753b562b352b532b39852b6b2659873b573b2735273b781874197313210b398b19852b6b794917497839873b573b2738173217387a1b7818741973121303210b398b198b7949174978398738173217387a187419731213032109174b19397838173217387a1874121303210b39898738173217387a18741973191749783817387a1817387a1847187418493817387a184719840213032108493817321738073703287a18471213032108173217387a15371213084738173) = box27686_17_gram278_run64 :=
  run_from_eq row27686Orientation.signs 32 62 0x52b6b273b753b562b352b532b39852b6b2659873b573b2735273b781874197313210b398b19852b6b794917497839873b573b2738173217387a1b7818741973121303210b398b198b7949174978398738173217387a187419731213032109174b19397838173217387a1874121303210b39898738173217387a18741973191749783817387a1817387a1847187418493817387a184719840213032108493817321738073703287a18471213032108173217387a15371213084738173 box27686_17_gram278_run0_eq (run_from_eq row27686Orientation.signs 32 30 0x52b6b273b753b562b352b532b39852b6b2659873b573b2735273b781874197313210b398b19852b6b794917497839873b573b2738173217387a1b7818741973121303210b398b198b7949174978398738173217387a187419731213032109174b19397838173217387a1874121303210b39898738173217387a18741 box27686_17_gram278_run32_eq (box27686_17_gram278_run64_eq))

def box27686_17_gram278 : Tree 12 := .close 94 0x52b6b273b753b562b352b532b39852b6b2659873b573b2735273b781874197313210b398b19852b6b794917497839873b573b2738173217387a1b7818741973121303210b398b198b7949174978398738173217387a187419731213032109174b19397838173217387a1874121303210b39898738173217387a18741973191749783817387a1817387a1847187418493817387a184719840213032108493817321738073703287a18471213032108173217387a15371213084738173
private theorem box27686_17_gram278_checked : box27686_17_gram278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram274_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram278_run (by decide +kernel)

def box27686_17_gram274 : Tree 12 := .split 9 0x87a19831327087a3914375a1a37143717031 3 7 (-19427885268775) box27686_17_gram275 box27686_17_gram278
private theorem box27686_17_gram274_checked : box27686_17_gram274.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram270_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram274_run box27686_17_gram274_left_eq box27686_17_gram274_right_eq box27686_17_gram275_checked box27686_17_gram278_checked

def box27686_17_gram270 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-91901038730147) box27686_17_gram271 box27686_17_gram274
private theorem box27686_17_gram270_checked : box27686_17_gram270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram266_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram270_run box27686_17_gram270_left_eq box27686_17_gram270_right_eq box27686_17_gram271_checked box27686_17_gram274_checked

def box27686_17_gram266 : Tree 12 := .split 0 0x0 1 10 (91901038730146) box27686_17_gram267 box27686_17_gram270
private theorem box27686_17_gram266_checked : box27686_17_gram266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram265_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram266_run box27686_17_gram266_left_eq box27686_17_gram266_right_eq box27686_17_gram267_checked box27686_17_gram270_checked

private theorem box27686_17_gram279_run : box27686_17_gram265_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram265_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram265_right

private def box27686_17_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram265_right 0 0 1 10 (91901038730146) false).map Grid.toRows)
private def box27686_17_gram279_left : Option (Grid 12) := box27686_17_gram279_leftRows.map Grid.ofRows
private theorem box27686_17_gram279_left_eq : splitChild? row27686Orientation.signs box27686_17_gram265_right 0 0 1 10 (91901038730146) false = box27686_17_gram279_left := by decide +kernel

private def box27686_17_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram265_right 0 0 1 10 (91901038730146) true).map Grid.toRows)
private def box27686_17_gram279_right : Option (Grid 12) := box27686_17_gram279_rightRows.map Grid.ofRows
private theorem box27686_17_gram279_right_eq : splitChild? row27686Orientation.signs box27686_17_gram265_right 0 0 1 10 (91901038730146) true = box27686_17_gram279_right := by decide +kernel

private def box27686_17_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram279_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_17_gram280_run0 : Option (Grid 12) := box27686_17_gram280_run0Rows.map Grid.ofRows
private theorem box27686_17_gram280_run0_eq : (box27686_17_gram279_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_17_gram280_run0 := by decide +kernel

private theorem box27686_17_gram280_run : box27686_17_gram279_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_17_gram280_run0 :=
  box27686_17_gram280_run0_eq

private def box27686_17_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram280_run0 0 0 1 7 (-91901038730147) false).map Grid.toRows)
private def box27686_17_gram280_left : Option (Grid 12) := box27686_17_gram280_leftRows.map Grid.ofRows
private theorem box27686_17_gram280_left_eq : splitChild? row27686Orientation.signs box27686_17_gram280_run0 0 0 1 7 (-91901038730147) false = box27686_17_gram280_left := by decide +kernel

private def box27686_17_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram280_run0 0 0 1 7 (-91901038730147) true).map Grid.toRows)
private def box27686_17_gram280_right : Option (Grid 12) := box27686_17_gram280_rightRows.map Grid.ofRows
private theorem box27686_17_gram280_right_eq : splitChild? row27686Orientation.signs box27686_17_gram280_run0 0 0 1 7 (-91901038730147) true = box27686_17_gram280_right := by decide +kernel

private def box27686_17_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram280_left.bind (run row27686Orientation.signs 14 0x981091749783807387a198108173807387a187a39143a37143717031))).map Grid.toRows)
private def box27686_17_gram281_run0 : Option (Grid 12) := box27686_17_gram281_run0Rows.map Grid.ofRows
private theorem box27686_17_gram281_run0_eq : (box27686_17_gram280_left.bind (run row27686Orientation.signs 14 0x981091749783807387a198108173807387a187a39143a37143717031)) = box27686_17_gram281_run0 := by decide +kernel

private theorem box27686_17_gram281_run : box27686_17_gram280_left.bind (run row27686Orientation.signs 14 0x981091749783807387a198108173807387a187a39143a37143717031) = box27686_17_gram281_run0 :=
  box27686_17_gram281_run0_eq

def box27686_17_gram281 : Tree 12 := .close 14 0x981091749783807387a198108173807387a187a39143a37143717031
private theorem box27686_17_gram281_checked : box27686_17_gram281.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram280_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram281_run (by decide +kernel)

private def box27686_17_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram280_right.bind (run row27686Orientation.signs 30 0x9187917387a18741973181909810917484939783807387a180919731981091749783817387a1981081738073914387a14371437587a375a1a3717031))).map Grid.toRows)
private def box27686_17_gram282_run0 : Option (Grid 12) := box27686_17_gram282_run0Rows.map Grid.ofRows
private theorem box27686_17_gram282_run0_eq : (box27686_17_gram280_right.bind (run row27686Orientation.signs 30 0x9187917387a18741973181909810917484939783807387a180919731981091749783817387a1981081738073914387a14371437587a375a1a3717031)) = box27686_17_gram282_run0 := by decide +kernel

private theorem box27686_17_gram282_run : box27686_17_gram280_right.bind (run row27686Orientation.signs 30 0x9187917387a18741973181909810917484939783807387a180919731981091749783817387a1981081738073914387a14371437587a375a1a3717031) = box27686_17_gram282_run0 :=
  box27686_17_gram282_run0_eq

def box27686_17_gram282 : Tree 12 := .close 30 0x9187917387a18741973181909810917484939783807387a180919731981091749783817387a1981081738073914387a14371437587a375a1a3717031
private theorem box27686_17_gram282_checked : box27686_17_gram282.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram280_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram282_run (by decide +kernel)

def box27686_17_gram280 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-91901038730147) box27686_17_gram281 box27686_17_gram282
private theorem box27686_17_gram280_checked : box27686_17_gram280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram279_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram280_run box27686_17_gram280_left_eq box27686_17_gram280_right_eq box27686_17_gram281_checked box27686_17_gram282_checked

private def box27686_17_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram279_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_17_gram283_run0 : Option (Grid 12) := box27686_17_gram283_run0Rows.map Grid.ofRows
private theorem box27686_17_gram283_run0_eq : (box27686_17_gram279_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_17_gram283_run0 := by decide +kernel

private theorem box27686_17_gram283_run : box27686_17_gram279_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_17_gram283_run0 :=
  box27686_17_gram283_run0_eq

private def box27686_17_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram283_run0 0 0 1 7 (-91901038730147) false).map Grid.toRows)
private def box27686_17_gram283_left : Option (Grid 12) := box27686_17_gram283_leftRows.map Grid.ofRows
private theorem box27686_17_gram283_left_eq : splitChild? row27686Orientation.signs box27686_17_gram283_run0 0 0 1 7 (-91901038730147) false = box27686_17_gram283_left := by decide +kernel

private def box27686_17_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram283_run0 0 0 1 7 (-91901038730147) true).map Grid.toRows)
private def box27686_17_gram283_right : Option (Grid 12) := box27686_17_gram283_rightRows.map Grid.ofRows
private theorem box27686_17_gram283_right_eq : splitChild? row27686Orientation.signs box27686_17_gram283_run0 0 0 1 7 (-91901038730147) true = box27686_17_gram283_right := by decide +kernel

private def box27686_17_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram283_left.bind (run row27686Orientation.signs 2 0x91434371))).map Grid.toRows)
private def box27686_17_gram284_run0 : Option (Grid 12) := box27686_17_gram284_run0Rows.map Grid.ofRows
private theorem box27686_17_gram284_run0_eq : (box27686_17_gram283_left.bind (run row27686Orientation.signs 2 0x91434371)) = box27686_17_gram284_run0 := by decide +kernel

private theorem box27686_17_gram284_run : box27686_17_gram283_left.bind (run row27686Orientation.signs 2 0x91434371) = box27686_17_gram284_run0 :=
  box27686_17_gram284_run0_eq

private def box27686_17_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram284_run0 0 0 3 7 (4418503317507) false).map Grid.toRows)
private def box27686_17_gram284_left : Option (Grid 12) := box27686_17_gram284_leftRows.map Grid.ofRows
private theorem box27686_17_gram284_left_eq : splitChild? row27686Orientation.signs box27686_17_gram284_run0 0 0 3 7 (4418503317507) false = box27686_17_gram284_left := by decide +kernel

private def box27686_17_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram284_run0 0 0 3 7 (4418503317507) true).map Grid.toRows)
private def box27686_17_gram284_right : Option (Grid 12) := box27686_17_gram284_rightRows.map Grid.ofRows
private theorem box27686_17_gram284_right_eq : splitChild? row27686Orientation.signs box27686_17_gram284_run0 0 0 3 7 (4418503317507) true = box27686_17_gram284_right := by decide +kernel

private def box27686_17_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram284_left.bind (run row27686Orientation.signs 25 0x81a7a18787938193719397839873917387a197318190981091749783807387a198108173807387a187a39143a37143717031))).map Grid.toRows)
private def box27686_17_gram285_run0 : Option (Grid 12) := box27686_17_gram285_run0Rows.map Grid.ofRows
private theorem box27686_17_gram285_run0_eq : (box27686_17_gram284_left.bind (run row27686Orientation.signs 25 0x81a7a18787938193719397839873917387a197318190981091749783807387a198108173807387a187a39143a37143717031)) = box27686_17_gram285_run0 := by decide +kernel

private theorem box27686_17_gram285_run : box27686_17_gram284_left.bind (run row27686Orientation.signs 25 0x81a7a18787938193719397839873917387a197318190981091749783807387a198108173807387a187a39143a37143717031) = box27686_17_gram285_run0 :=
  box27686_17_gram285_run0_eq

def box27686_17_gram285 : Tree 12 := .close 25 0x81a7a18787938193719397839873917387a197318190981091749783807387a198108173807387a187a39143a37143717031
private theorem box27686_17_gram285_checked : box27686_17_gram285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram284_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram285_run (by decide +kernel)

private def box27686_17_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram284_right.bind (run row27686Orientation.signs 15 0x917497839873917387a197318190917497839810807387a187a3a3717031))).map Grid.toRows)
private def box27686_17_gram286_run0 : Option (Grid 12) := box27686_17_gram286_run0Rows.map Grid.ofRows
private theorem box27686_17_gram286_run0_eq : (box27686_17_gram284_right.bind (run row27686Orientation.signs 15 0x917497839873917387a197318190917497839810807387a187a3a3717031)) = box27686_17_gram286_run0 := by decide +kernel

private theorem box27686_17_gram286_run : box27686_17_gram284_right.bind (run row27686Orientation.signs 15 0x917497839873917387a197318190917497839810807387a187a3a3717031) = box27686_17_gram286_run0 :=
  box27686_17_gram286_run0_eq

def box27686_17_gram286 : Tree 12 := .close 15 0x917497839873917387a197318190917497839810807387a187a3a3717031
private theorem box27686_17_gram286_checked : box27686_17_gram286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram284_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram286_run (by decide +kernel)

def box27686_17_gram284 : Tree 12 := .split 2 0x91434371 3 7 (4418503317507) box27686_17_gram285 box27686_17_gram286
private theorem box27686_17_gram284_checked : box27686_17_gram284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram283_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram284_run box27686_17_gram284_left_eq box27686_17_gram284_right_eq box27686_17_gram285_checked box27686_17_gram286_checked

private def box27686_17_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram283_right.bind (run row27686Orientation.signs 28 0x8493817387a19840849384738173807387a1817387a18173985387a185738173954387a1547153719541403187a3914375a1a37143717031))).map Grid.toRows)
private def box27686_17_gram287_run0 : Option (Grid 12) := box27686_17_gram287_run0Rows.map Grid.ofRows
private theorem box27686_17_gram287_run0_eq : (box27686_17_gram283_right.bind (run row27686Orientation.signs 28 0x8493817387a19840849384738173807387a1817387a18173985387a185738173954387a1547153719541403187a3914375a1a37143717031)) = box27686_17_gram287_run0 := by decide +kernel

private theorem box27686_17_gram287_run : box27686_17_gram283_right.bind (run row27686Orientation.signs 28 0x8493817387a19840849384738173807387a1817387a18173985387a185738173954387a1547153719541403187a3914375a1a37143717031) = box27686_17_gram287_run0 :=
  box27686_17_gram287_run0_eq

private def box27686_17_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram287_run0 0 0 3 7 (4418503317507) false).map Grid.toRows)
private def box27686_17_gram287_left : Option (Grid 12) := box27686_17_gram287_leftRows.map Grid.ofRows
private theorem box27686_17_gram287_left_eq : splitChild? row27686Orientation.signs box27686_17_gram287_run0 0 0 3 7 (4418503317507) false = box27686_17_gram287_left := by decide +kernel

private def box27686_17_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram287_run0 0 0 3 7 (4418503317507) true).map Grid.toRows)
private def box27686_17_gram287_right : Option (Grid 12) := box27686_17_gram287_rightRows.map Grid.ofRows
private theorem box27686_17_gram287_right_eq : splitChild? row27686Orientation.signs box27686_17_gram287_run0 0 0 3 7 (4418503317507) true = box27686_17_gram287_right := by decide +kernel

private def box27686_17_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram287_left.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b78187413210b398b19891748493978398738173217387a1439187419731213032109174b193978391738173217387a1874121303210b398b794978398738173217387a1874197312130321091748173217387a18471874121303210849397838173217387a1847198408173807387a18471327021308473817387a15371437170313270))).map Grid.toRows)
private def box27686_17_gram288_run0 : Option (Grid 12) := box27686_17_gram288_run0Rows.map Grid.ofRows
private theorem box27686_17_gram288_run0_eq : (box27686_17_gram287_left.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b78187413210b398b19891748493978398738173217387a1439187419731213032109174b193978391738173217387a1874121303210b398b794978398738173217387a1874197312130321091748173217387a18471874121303210849397838173217387a1847198408173807387a18471327021308473817387a15371437170313270)) = box27686_17_gram288_run0 := by decide +kernel

private def box27686_17_gram288_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram288_run0.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b78187413210b398b19891748493978398738173217387a1439187419731213032109174b193978391738173217387a1874121303210b398b794978398738173217387a1))).map Grid.toRows)
private def box27686_17_gram288_run32 : Option (Grid 12) := box27686_17_gram288_run32Rows.map Grid.ofRows
private theorem box27686_17_gram288_run32_eq : (box27686_17_gram288_run0.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b78187413210b398b19891748493978398738173217387a1439187419731213032109174b193978391738173217387a1874121303210b398b794978398738173217387a1)) = box27686_17_gram288_run32 := by decide +kernel

private def box27686_17_gram288_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram288_run32.bind (run row27686Orientation.signs 7 0x52b6b573b2735273b753b7818741))).map Grid.toRows)
private def box27686_17_gram288_run64 : Option (Grid 12) := box27686_17_gram288_run64Rows.map Grid.ofRows
private theorem box27686_17_gram288_run64_eq : (box27686_17_gram288_run32.bind (run row27686Orientation.signs 7 0x52b6b573b2735273b753b7818741)) = box27686_17_gram288_run64 := by decide +kernel

private theorem box27686_17_gram288_run : box27686_17_gram287_left.bind (run row27686Orientation.signs 71 0x52b6b573b2735273b753b78187413210b398b19891748493978398738173217387a1439187419731213032109174b193978391738173217387a1874121303210b398b794978398738173217387a1874197312130321091748173217387a18471874121303210849397838173217387a1847198408173807387a18471327021308473817387a15371437170313270) = box27686_17_gram288_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x52b6b573b2735273b753b78187413210b398b19891748493978398738173217387a1439187419731213032109174b193978391738173217387a1874121303210b398b794978398738173217387a1874197312130321091748173217387a18471874121303210849397838173217387a1847198408173807387a18471327021308473817387a15371437170313270 box27686_17_gram288_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x52b6b573b2735273b753b78187413210b398b19891748493978398738173217387a1439187419731213032109174b193978391738173217387a1874121303210b398b794978398738173217387a1 box27686_17_gram288_run32_eq (box27686_17_gram288_run64_eq))

def box27686_17_gram288 : Tree 12 := .close 71 0x52b6b573b2735273b753b78187413210b398b19891748493978398738173217387a1439187419731213032109174b193978391738173217387a1874121303210b398b794978398738173217387a1874197312130321091748173217387a18471874121303210849397838173217387a1847198408173807387a18471327021308473817387a15371437170313270
private theorem box27686_17_gram288_checked : box27686_17_gram288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram287_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram288_run (by decide +kernel)

private def box27686_17_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram287_right.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b56275a1b78153713270b398b19852b6b265719487938193978370839873b573b27352739173b75387a175a18091b7815371973132708130b398b198b794719491748793978370839873b5739173807387a18091b7819731b198917497839873817387a18793b1939173817387a187419731b3989174b78397839873817387a1847187419731917484939783817387a1847198109174978384738173807387a19840849384738173807387a170319840))).map Grid.toRows)
private def box27686_17_gram289_run0 : Option (Grid 12) := box27686_17_gram289_run0Rows.map Grid.ofRows
private theorem box27686_17_gram289_run0_eq : (box27686_17_gram287_right.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b56275a1b78153713270b398b19852b6b265719487938193978370839873b573b27352739173b75387a175a18091b7815371973132708130b398b198b794719491748793978370839873b5739173807387a18091b7819731b198917497839873817387a18793b1939173817387a187419731b3989174b78397839873817387a1847187419731917484939783817387a1847198109174978384738173807387a19840849384738173807387a170319840)) = box27686_17_gram289_run0 := by decide +kernel

private def box27686_17_gram289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram289_run0.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b56275a1b78153713270b398b19852b6b265719487938193978370839873b573b27352739173b75387a175a18091b7815371973132708130b398b198b794719491748793978370839873b5739173807387a18091b7819731b198917497839873817387a18793b1939173817387a18741))).map Grid.toRows)
private def box27686_17_gram289_run32 : Option (Grid 12) := box27686_17_gram289_run32Rows.map Grid.ofRows
private theorem box27686_17_gram289_run32_eq : (box27686_17_gram289_run0.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b56275a1b78153713270b398b19852b6b265719487938193978370839873b573b27352739173b75387a175a18091b7815371973132708130b398b198b794719491748793978370839873b5739173807387a18091b7819731b198917497839873817387a18793b1939173817387a18741)) = box27686_17_gram289_run32 := by decide +kernel

private def box27686_17_gram289_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram289_run32.bind (run row27686Orientation.signs 29 0xb265b573b2735273b753b56275a1b78153713270b398b19852b6b265719487938193978370839873b573b27352739173b75387a175a18091b781))).map Grid.toRows)
private def box27686_17_gram289_run64 : Option (Grid 12) := box27686_17_gram289_run64Rows.map Grid.ofRows
private theorem box27686_17_gram289_run64_eq : (box27686_17_gram289_run32.bind (run row27686Orientation.signs 29 0xb265b573b2735273b753b56275a1b78153713270b398b19852b6b265719487938193978370839873b573b27352739173b75387a175a18091b781)) = box27686_17_gram289_run64 := by decide +kernel

private theorem box27686_17_gram289_run : box27686_17_gram287_right.bind (run row27686Orientation.signs 93 0xb265b573b2735273b753b56275a1b78153713270b398b19852b6b265719487938193978370839873b573b27352739173b75387a175a18091b7815371973132708130b398b198b794719491748793978370839873b5739173807387a18091b7819731b198917497839873817387a18793b1939173817387a187419731b3989174b78397839873817387a1847187419731917484939783817387a1847198109174978384738173807387a19840849384738173807387a170319840) = box27686_17_gram289_run64 :=
  run_from_eq row27686Orientation.signs 32 61 0xb265b573b2735273b753b56275a1b78153713270b398b19852b6b265719487938193978370839873b573b27352739173b75387a175a18091b7815371973132708130b398b198b794719491748793978370839873b5739173807387a18091b7819731b198917497839873817387a18793b1939173817387a187419731b3989174b78397839873817387a1847187419731917484939783817387a1847198109174978384738173807387a19840849384738173807387a170319840 box27686_17_gram289_run0_eq (run_from_eq row27686Orientation.signs 32 29 0xb265b573b2735273b753b56275a1b78153713270b398b19852b6b265719487938193978370839873b573b27352739173b75387a175a18091b7815371973132708130b398b198b794719491748793978370839873b5739173807387a18091b7819731b198917497839873817387a18793b1939173817387a18741 box27686_17_gram289_run32_eq (box27686_17_gram289_run64_eq))

def box27686_17_gram289 : Tree 12 := .close 93 0xb265b573b2735273b753b56275a1b78153713270b398b19852b6b265719487938193978370839873b573b27352739173b75387a175a18091b7815371973132708130b398b198b794719491748793978370839873b5739173807387a18091b7819731b198917497839873817387a18793b1939173817387a187419731b3989174b78397839873817387a1847187419731917484939783817387a1847198109174978384738173807387a19840849384738173807387a170319840
private theorem box27686_17_gram289_checked : box27686_17_gram289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram287_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram289_run (by decide +kernel)

def box27686_17_gram287 : Tree 12 := .split 28 0x8493817387a19840849384738173807387a1817387a18173985387a185738173954387a1547153719541403187a3914375a1a37143717031 3 7 (4418503317507) box27686_17_gram288 box27686_17_gram289
private theorem box27686_17_gram287_checked : box27686_17_gram287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram283_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram287_run box27686_17_gram287_left_eq box27686_17_gram287_right_eq box27686_17_gram288_checked box27686_17_gram289_checked

def box27686_17_gram283 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-91901038730147) box27686_17_gram284 box27686_17_gram287
private theorem box27686_17_gram283_checked : box27686_17_gram283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram279_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram283_run box27686_17_gram283_left_eq box27686_17_gram283_right_eq box27686_17_gram284_checked box27686_17_gram287_checked

def box27686_17_gram279 : Tree 12 := .split 0 0x0 1 10 (91901038730146) box27686_17_gram280 box27686_17_gram283
private theorem box27686_17_gram279_checked : box27686_17_gram279.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram265_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram279_run box27686_17_gram279_left_eq box27686_17_gram279_right_eq box27686_17_gram280_checked box27686_17_gram283_checked

def box27686_17_gram265 : Tree 12 := .split 0 0x0 3 7 (-7504690975634) box27686_17_gram266 box27686_17_gram279
theorem box27686_17_gram265_checked : box27686_17_gram265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram249_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram265_run box27686_17_gram265_left_eq box27686_17_gram265_right_eq box27686_17_gram266_checked box27686_17_gram279_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
