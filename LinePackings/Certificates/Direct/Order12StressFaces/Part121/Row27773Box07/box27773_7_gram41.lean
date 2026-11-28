module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box07.Bounds

/-! # Gram checks for row 27773 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27773_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram40_left.bind (run row27773Orientation.signs 2 0xa2878271))).map Grid.toRows)
private def box27773_7_gram41_run0 : Option (Grid 12) := box27773_7_gram41_run0Rows.map Grid.ofRows
private theorem box27773_7_gram41_run0_eq : (box27773_7_gram40_left.bind (run row27773Orientation.signs 2 0xa2878271)) = box27773_7_gram41_run0 := by decide +kernel

private theorem box27773_7_gram41_run : box27773_7_gram40_left.bind (run row27773Orientation.signs 2 0xa2878271) = box27773_7_gram41_run0 :=
  box27773_7_gram41_run0_eq

private def box27773_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram41_run0 0 0 0 5 (161441581636485) false).map Grid.toRows)
private def box27773_7_gram41_left : Option (Grid 12) := box27773_7_gram41_leftRows.map Grid.ofRows
private theorem box27773_7_gram41_left_eq : splitChild? row27773Orientation.signs box27773_7_gram41_run0 0 0 0 5 (161441581636485) false = box27773_7_gram41_left := by decide +kernel

private def box27773_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram41_run0 0 0 0 5 (161441581636485) true).map Grid.toRows)
private def box27773_7_gram41_right : Option (Grid 12) := box27773_7_gram41_rightRows.map Grid.ofRows
private theorem box27773_7_gram41_right_eq : splitChild? row27773Orientation.signs box27773_7_gram41_run0 0 0 0 5 (161441581636485) true = box27773_7_gram41_right := by decide +kernel

private def box27773_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram41_left.bind (run row27773Orientation.signs 1 0x4051))).map Grid.toRows)
private def box27773_7_gram42_run0 : Option (Grid 12) := box27773_7_gram42_run0Rows.map Grid.ofRows
private theorem box27773_7_gram42_run0_eq : (box27773_7_gram41_left.bind (run row27773Orientation.signs 1 0x4051)) = box27773_7_gram42_run0 := by decide +kernel

private theorem box27773_7_gram42_run : box27773_7_gram41_left.bind (run row27773Orientation.signs 1 0x4051) = box27773_7_gram42_run0 :=
  box27773_7_gram42_run0_eq

private def box27773_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram42_run0 0 0 1 2 (53924485936099) false).map Grid.toRows)
private def box27773_7_gram42_left : Option (Grid 12) := box27773_7_gram42_leftRows.map Grid.ofRows
private theorem box27773_7_gram42_left_eq : splitChild? row27773Orientation.signs box27773_7_gram42_run0 0 0 1 2 (53924485936099) false = box27773_7_gram42_left := by decide +kernel

private def box27773_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram42_run0 0 0 1 2 (53924485936099) true).map Grid.toRows)
private def box27773_7_gram42_right : Option (Grid 12) := box27773_7_gram42_rightRows.map Grid.ofRows
private theorem box27773_7_gram42_right_eq : splitChild? row27773Orientation.signs box27773_7_gram42_run0 0 0 1 2 (53924485936099) true = box27773_7_gram42_right := by decide +kernel

private def box27773_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram42_left.bind (run row27773Orientation.signs 2 0xa021a271))).map Grid.toRows)
private def box27773_7_gram43_run0 : Option (Grid 12) := box27773_7_gram43_run0Rows.map Grid.ofRows
private theorem box27773_7_gram43_run0_eq : (box27773_7_gram42_left.bind (run row27773Orientation.signs 2 0xa021a271)) = box27773_7_gram43_run0 := by decide +kernel

private theorem box27773_7_gram43_run : box27773_7_gram42_left.bind (run row27773Orientation.signs 2 0xa021a271) = box27773_7_gram43_run0 :=
  box27773_7_gram43_run0_eq

private def box27773_7_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram43_run0 0 0 0 5 (138790687257739) false).map Grid.toRows)
private def box27773_7_gram43_left : Option (Grid 12) := box27773_7_gram43_leftRows.map Grid.ofRows
private theorem box27773_7_gram43_left_eq : splitChild? row27773Orientation.signs box27773_7_gram43_run0 0 0 0 5 (138790687257739) false = box27773_7_gram43_left := by decide +kernel

private def box27773_7_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram43_run0 0 0 0 5 (138790687257739) true).map Grid.toRows)
private def box27773_7_gram43_right : Option (Grid 12) := box27773_7_gram43_rightRows.map Grid.ofRows
private theorem box27773_7_gram43_right_eq : splitChild? row27773Orientation.signs box27773_7_gram43_run0 0 0 0 5 (138790687257739) true = box27773_7_gram43_right := by decide +kernel

private def box27773_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram43_left.bind (run row27773Orientation.signs 14 0xa0654390a640a495905376429540a065405160214350325053105210))).map Grid.toRows)
private def box27773_7_gram44_run0 : Option (Grid 12) := box27773_7_gram44_run0Rows.map Grid.ofRows
private theorem box27773_7_gram44_run0_eq : (box27773_7_gram43_left.bind (run row27773Orientation.signs 14 0xa0654390a640a495905376429540a065405160214350325053105210)) = box27773_7_gram44_run0 := by decide +kernel

private theorem box27773_7_gram44_run : box27773_7_gram43_left.bind (run row27773Orientation.signs 14 0xa0654390a640a495905376429540a065405160214350325053105210) = box27773_7_gram44_run0 :=
  box27773_7_gram44_run0_eq

private def box27773_7_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram44_run0 0 0 1 2 (37535543704439) false).map Grid.toRows)
private def box27773_7_gram44_left : Option (Grid 12) := box27773_7_gram44_leftRows.map Grid.ofRows
private theorem box27773_7_gram44_left_eq : splitChild? row27773Orientation.signs box27773_7_gram44_run0 0 0 1 2 (37535543704439) false = box27773_7_gram44_left := by decide +kernel

private def box27773_7_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram44_run0 0 0 1 2 (37535543704439) true).map Grid.toRows)
private def box27773_7_gram44_right : Option (Grid 12) := box27773_7_gram44_rightRows.map Grid.ofRows
private theorem box27773_7_gram44_right_eq : splitChild? row27773Orientation.signs box27773_7_gram44_run0 0 0 1 2 (37535543704439) true = box27773_7_gram44_right := by decide +kernel

private def box27773_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram44_left.bind (run row27773Orientation.signs 32 0xa2b6b2a6a653a38263828672763282a1a28182713271a32173a8a2b686a5a365a165715461a27532813282a1a2818271a7218521a3216321a640634073a8a2b660a5a365a06561a2a152813282a1a2818271a721a6214321a021a4506340a2b6427660a5a06561a28132a2818271a62176214321a021a2b642767564b26464726372615260528132a281a671827142517621612052103210))).map Grid.toRows)
private def box27773_7_gram45_run0 : Option (Grid 12) := box27773_7_gram45_run0Rows.map Grid.ofRows
private theorem box27773_7_gram45_run0_eq : (box27773_7_gram44_left.bind (run row27773Orientation.signs 32 0xa2b6b2a6a653a38263828672763282a1a28182713271a32173a8a2b686a5a365a165715461a27532813282a1a2818271a7218521a3216321a640634073a8a2b660a5a365a06561a2a152813282a1a2818271a721a6214321a021a4506340a2b6427660a5a06561a28132a2818271a62176214321a021a2b642767564b26464726372615260528132a281a671827142517621612052103210)) = box27773_7_gram45_run0 := by decide +kernel

private def box27773_7_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram45_run0.bind (run row27773Orientation.signs 32 0xa2b6b2a6a653a38263828672763282a1a28182713271a32173a8a2b686a5a365a165715461a27532813282a1a2818271a7218521a3216321a640634073a8a2b660a5a365a06561a2a152813282a1a2818271a721a6214321))).map Grid.toRows)
private def box27773_7_gram45_run32 : Option (Grid 12) := box27773_7_gram45_run32Rows.map Grid.ofRows
private theorem box27773_7_gram45_run32_eq : (box27773_7_gram45_run0.bind (run row27773Orientation.signs 32 0xa2b6b2a6a653a38263828672763282a1a28182713271a32173a8a2b686a5a365a165715461a27532813282a1a2818271a7218521a3216321a640634073a8a2b660a5a365a06561a2a152813282a1a2818271a721a6214321)) = box27773_7_gram45_run32 := by decide +kernel

private def box27773_7_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram45_run32.bind (run row27773Orientation.signs 12 0xa2b6b2a6a653a38263828672763282a1a28182713271a321))).map Grid.toRows)
private def box27773_7_gram45_run64 : Option (Grid 12) := box27773_7_gram45_run64Rows.map Grid.ofRows
private theorem box27773_7_gram45_run64_eq : (box27773_7_gram45_run32.bind (run row27773Orientation.signs 12 0xa2b6b2a6a653a38263828672763282a1a28182713271a321)) = box27773_7_gram45_run64 := by decide +kernel

private theorem box27773_7_gram45_run : box27773_7_gram44_left.bind (run row27773Orientation.signs 76 0xa2b6b2a6a653a38263828672763282a1a28182713271a32173a8a2b686a5a365a165715461a27532813282a1a2818271a7218521a3216321a640634073a8a2b660a5a365a06561a2a152813282a1a2818271a721a6214321a021a4506340a2b6427660a5a06561a28132a2818271a62176214321a021a2b642767564b26464726372615260528132a281a671827142517621612052103210) = box27773_7_gram45_run64 :=
  run_from_eq row27773Orientation.signs 32 44 0xa2b6b2a6a653a38263828672763282a1a28182713271a32173a8a2b686a5a365a165715461a27532813282a1a2818271a7218521a3216321a640634073a8a2b660a5a365a06561a2a152813282a1a2818271a721a6214321a021a4506340a2b6427660a5a06561a28132a2818271a62176214321a021a2b642767564b26464726372615260528132a281a671827142517621612052103210 box27773_7_gram45_run0_eq (run_from_eq row27773Orientation.signs 32 12 0xa2b6b2a6a653a38263828672763282a1a28182713271a32173a8a2b686a5a365a165715461a27532813282a1a2818271a7218521a3216321a640634073a8a2b660a5a365a06561a2a152813282a1a2818271a721a6214321 box27773_7_gram45_run32_eq (box27773_7_gram45_run64_eq))

def box27773_7_gram45 : Tree 12 := .close 76 0xa2b6b2a6a653a38263828672763282a1a28182713271a32173a8a2b686a5a365a165715461a27532813282a1a2818271a7218521a3216321a640634073a8a2b660a5a365a06561a2a152813282a1a2818271a721a6214321a021a4506340a2b6427660a5a06561a28132a2818271a62176214321a021a2b642767564b26464726372615260528132a281a671827142517621612052103210
private theorem box27773_7_gram45_checked : box27773_7_gram45.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram44_left = true :=
  Tree.checkToFrom_close_eq box27773_7_gram45_run (by decide +kernel)

private def box27773_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram44_right.bind (run row27773Orientation.signs 32 0x73a8813282a1a2818271a721a321813282a18271813282a18271813282a18271813282a18271813282a18271a265a621a265a281a640615281328271a02152103210))).map Grid.toRows)
private def box27773_7_gram46_run0 : Option (Grid 12) := box27773_7_gram46_run0Rows.map Grid.ofRows
private theorem box27773_7_gram46_run0_eq : (box27773_7_gram44_right.bind (run row27773Orientation.signs 32 0x73a8813282a1a2818271a721a321813282a18271813282a18271813282a18271813282a18271813282a18271a265a621a265a281a640615281328271a02152103210)) = box27773_7_gram46_run0 := by decide +kernel

private def box27773_7_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram46_run0.bind (run row27773Orientation.signs 1 0x73a8))).map Grid.toRows)
private def box27773_7_gram46_run32 : Option (Grid 12) := box27773_7_gram46_run32Rows.map Grid.ofRows
private theorem box27773_7_gram46_run32_eq : (box27773_7_gram46_run0.bind (run row27773Orientation.signs 1 0x73a8)) = box27773_7_gram46_run32 := by decide +kernel

private theorem box27773_7_gram46_run : box27773_7_gram44_right.bind (run row27773Orientation.signs 33 0x73a8813282a1a2818271a721a321813282a18271813282a18271813282a18271813282a18271813282a18271a265a621a265a281a640615281328271a02152103210) = box27773_7_gram46_run32 :=
  run_from_eq row27773Orientation.signs 32 1 0x73a8813282a1a2818271a721a321813282a18271813282a18271813282a18271813282a18271813282a18271a265a621a265a281a640615281328271a02152103210 box27773_7_gram46_run0_eq (box27773_7_gram46_run32_eq)

private def box27773_7_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram46_run32 0 0 0 5 (127465240068366) false).map Grid.toRows)
private def box27773_7_gram46_left : Option (Grid 12) := box27773_7_gram46_leftRows.map Grid.ofRows
private theorem box27773_7_gram46_left_eq : splitChild? row27773Orientation.signs box27773_7_gram46_run32 0 0 0 5 (127465240068366) false = box27773_7_gram46_left := by decide +kernel

private def box27773_7_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram46_run32 0 0 0 5 (127465240068366) true).map Grid.toRows)
private def box27773_7_gram46_right : Option (Grid 12) := box27773_7_gram46_rightRows.map Grid.ofRows
private theorem box27773_7_gram46_right_eq : splitChild? row27773Orientation.signs box27773_7_gram46_run32 0 0 0 5 (127465240068366) true = box27773_7_gram46_right := by decide +kernel

private def box27773_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram46_left.bind (run row27773Orientation.signs 29 0xa7537543a38282a1a2818271327173a871547543a352a1527532813282a18271a721a3217321435073a8a2657154a35275324051a62153105210))).map Grid.toRows)
private def box27773_7_gram47_run0 : Option (Grid 12) := box27773_7_gram47_run0Rows.map Grid.ofRows
private theorem box27773_7_gram47_run0_eq : (box27773_7_gram46_left.bind (run row27773Orientation.signs 29 0xa7537543a38282a1a2818271327173a871547543a352a1527532813282a18271a721a3217321435073a8a2657154a35275324051a62153105210)) = box27773_7_gram47_run0 := by decide +kernel

private theorem box27773_7_gram47_run : box27773_7_gram46_left.bind (run row27773Orientation.signs 29 0xa7537543a38282a1a2818271327173a871547543a352a1527532813282a18271a721a3217321435073a8a2657154a35275324051a62153105210) = box27773_7_gram47_run0 :=
  box27773_7_gram47_run0_eq

def box27773_7_gram47 : Tree 12 := .close 29 0xa7537543a38282a1a2818271327173a871547543a352a1527532813282a18271a721a3217321435073a8a2657154a35275324051a62153105210
private theorem box27773_7_gram47_checked : box27773_7_gram47.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram46_left = true :=
  Tree.checkToFrom_close_eq box27773_7_gram47_run (by decide +kernel)

private def box27773_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram46_right.bind (run row27773Orientation.signs 14 0x52a3a253a38282a1a2818271a321a265813282a18271a62153105210))).map Grid.toRows)
private def box27773_7_gram48_run0 : Option (Grid 12) := box27773_7_gram48_run0Rows.map Grid.ofRows
private theorem box27773_7_gram48_run0_eq : (box27773_7_gram46_right.bind (run row27773Orientation.signs 14 0x52a3a253a38282a1a2818271a321a265813282a18271a62153105210)) = box27773_7_gram48_run0 := by decide +kernel

private theorem box27773_7_gram48_run : box27773_7_gram46_right.bind (run row27773Orientation.signs 14 0x52a3a253a38282a1a2818271a321a265813282a18271a62153105210) = box27773_7_gram48_run0 :=
  box27773_7_gram48_run0_eq

def box27773_7_gram48 : Tree 12 := .close 14 0x52a3a253a38282a1a2818271a321a265813282a18271a62153105210
private theorem box27773_7_gram48_checked : box27773_7_gram48.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram46_right = true :=
  Tree.checkToFrom_close_eq box27773_7_gram48_run (by decide +kernel)

def box27773_7_gram46 : Tree 12 := .split 33 0x73a8813282a1a2818271a721a321813282a18271813282a18271813282a18271813282a18271813282a18271a265a621a265a281a640615281328271a02152103210 0 5 (127465240068366) box27773_7_gram47 box27773_7_gram48
private theorem box27773_7_gram46_checked : box27773_7_gram46.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram44_right = true :=
  Tree.checkToFrom_split_eq box27773_7_gram46_run box27773_7_gram46_left_eq box27773_7_gram46_right_eq box27773_7_gram47_checked box27773_7_gram48_checked

def box27773_7_gram44 : Tree 12 := .split 14 0xa0654390a640a495905376429540a065405160214350325053105210 1 2 (37535543704439) box27773_7_gram45 box27773_7_gram46
private theorem box27773_7_gram44_checked : box27773_7_gram44.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram43_left = true :=
  Tree.checkToFrom_split_eq box27773_7_gram44_run box27773_7_gram44_left_eq box27773_7_gram44_right_eq box27773_7_gram45_checked box27773_7_gram46_checked

private def box27773_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram43_right.bind (run row27773Orientation.signs 32 0xa2b65094b2649053534142314031439032509540531043105210509490535341403143909540531043105094905353414031439095405310431050949053534140314390a640954053104310a495a06550949053534140314390a640954053104310905350435341403143909540531043109053504353414031439095404310a495a06550949053534140316021439095404310905350435341403143909540431090535341403143909540904343904310905340514350615095405310))).map Grid.toRows)
private def box27773_7_gram49_run0 : Option (Grid 12) := box27773_7_gram49_run0Rows.map Grid.ofRows
private theorem box27773_7_gram49_run0_eq : (box27773_7_gram43_right.bind (run row27773Orientation.signs 32 0xa2b65094b2649053534142314031439032509540531043105210509490535341403143909540531043105094905353414031439095405310431050949053534140314390a640954053104310a495a06550949053534140314390a640954053104310905350435341403143909540531043109053504353414031439095404310a495a06550949053534140316021439095404310905350435341403143909540431090535341403143909540904343904310905340514350615095405310)) = box27773_7_gram49_run0 := by decide +kernel

private def box27773_7_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram49_run0.bind (run row27773Orientation.signs 32 0xa2b65094b2649053534142314031439032509540531043105210509490535341403143909540531043105094905353414031439095405310431050949053534140314390a640954053104310a495a06550949053534140314390a64095405310431090535043534140314390954053104310905350435341403143909540))).map Grid.toRows)
private def box27773_7_gram49_run32 : Option (Grid 12) := box27773_7_gram49_run32Rows.map Grid.ofRows
private theorem box27773_7_gram49_run32_eq : (box27773_7_gram49_run0.bind (run row27773Orientation.signs 32 0xa2b65094b2649053534142314031439032509540531043105210509490535341403143909540531043105094905353414031439095405310431050949053534140314390a640954053104310a495a06550949053534140314390a64095405310431090535043534140314390954053104310905350435341403143909540)) = box27773_7_gram49_run32 := by decide +kernel

private def box27773_7_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram49_run32.bind (run row27773Orientation.signs 31 0xa2b65094b2649053534142314031439032509540531043105210509490535341403143909540531043105094905353414031439095405310431050949053))).map Grid.toRows)
private def box27773_7_gram49_run64 : Option (Grid 12) := box27773_7_gram49_run64Rows.map Grid.ofRows
private theorem box27773_7_gram49_run64_eq : (box27773_7_gram49_run32.bind (run row27773Orientation.signs 31 0xa2b65094b2649053534142314031439032509540531043105210509490535341403143909540531043105094905353414031439095405310431050949053)) = box27773_7_gram49_run64 := by decide +kernel

private theorem box27773_7_gram49_run : box27773_7_gram43_right.bind (run row27773Orientation.signs 95 0xa2b65094b2649053534142314031439032509540531043105210509490535341403143909540531043105094905353414031439095405310431050949053534140314390a640954053104310a495a06550949053534140314390a640954053104310905350435341403143909540531043109053504353414031439095404310a495a06550949053534140316021439095404310905350435341403143909540431090535341403143909540904343904310905340514350615095405310) = box27773_7_gram49_run64 :=
  run_from_eq row27773Orientation.signs 32 63 0xa2b65094b2649053534142314031439032509540531043105210509490535341403143909540531043105094905353414031439095405310431050949053534140314390a640954053104310a495a06550949053534140314390a640954053104310905350435341403143909540531043109053504353414031439095404310a495a06550949053534140316021439095404310905350435341403143909540431090535341403143909540904343904310905340514350615095405310 box27773_7_gram49_run0_eq (run_from_eq row27773Orientation.signs 32 31 0xa2b65094b2649053534142314031439032509540531043105210509490535341403143909540531043105094905353414031439095405310431050949053534140314390a640954053104310a495a06550949053534140314390a64095405310431090535043534140314390954053104310905350435341403143909540 box27773_7_gram49_run32_eq (box27773_7_gram49_run64_eq))

private def box27773_7_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram49_run64 0 0 1 2 (37535543704439) false).map Grid.toRows)
private def box27773_7_gram49_left : Option (Grid 12) := box27773_7_gram49_leftRows.map Grid.ofRows
private theorem box27773_7_gram49_left_eq : splitChild? row27773Orientation.signs box27773_7_gram49_run64 0 0 1 2 (37535543704439) false = box27773_7_gram49_left := by decide +kernel

private def box27773_7_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram49_run64 0 0 1 2 (37535543704439) true).map Grid.toRows)
private def box27773_7_gram49_right : Option (Grid 12) := box27773_7_gram49_rightRows.map Grid.ofRows
private theorem box27773_7_gram49_right_eq : splitChild? row27773Orientation.signs box27773_7_gram49_run64 0 0 1 2 (37535543704439) true = box27773_7_gram49_right := by decide +kernel

private def box27773_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram49_left.bind (run row27773Orientation.signs 21 0x543153904390954050949053905140515341539043909540431050949053405153414390954053104310))).map Grid.toRows)
private def box27773_7_gram50_run0 : Option (Grid 12) := box27773_7_gram50_run0Rows.map Grid.ofRows
private theorem box27773_7_gram50_run0_eq : (box27773_7_gram49_left.bind (run row27773Orientation.signs 21 0x543153904390954050949053905140515341539043909540431050949053405153414390954053104310)) = box27773_7_gram50_run0 := by decide +kernel

private theorem box27773_7_gram50_run : box27773_7_gram49_left.bind (run row27773Orientation.signs 21 0x543153904390954050949053905140515341539043909540431050949053405153414390954053104310) = box27773_7_gram50_run0 :=
  box27773_7_gram50_run0_eq

def box27773_7_gram50 : Tree 12 := .close 21 0x543153904390954050949053905140515341539043909540431050949053405153414390954053104310
private theorem box27773_7_gram50_checked : box27773_7_gram50.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram49_left = true :=
  Tree.checkToFrom_close_eq box27773_7_gram50_run (by decide +kernel)

private def box27773_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram49_right.bind (run row27773Orientation.signs 31 0x805385438043847280727042853282a18271705153414231403143904310a26590537532843281328271425140515341a621439061509540431052103210))).map Grid.toRows)
private def box27773_7_gram51_run0 : Option (Grid 12) := box27773_7_gram51_run0Rows.map Grid.ofRows
private theorem box27773_7_gram51_run0_eq : (box27773_7_gram49_right.bind (run row27773Orientation.signs 31 0x805385438043847280727042853282a18271705153414231403143904310a26590537532843281328271425140515341a621439061509540431052103210)) = box27773_7_gram51_run0 := by decide +kernel

private theorem box27773_7_gram51_run : box27773_7_gram49_right.bind (run row27773Orientation.signs 31 0x805385438043847280727042853282a18271705153414231403143904310a26590537532843281328271425140515341a621439061509540431052103210) = box27773_7_gram51_run0 :=
  box27773_7_gram51_run0_eq

def box27773_7_gram51 : Tree 12 := .close 31 0x805385438043847280727042853282a18271705153414231403143904310a26590537532843281328271425140515341a621439061509540431052103210
private theorem box27773_7_gram51_checked : box27773_7_gram51.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram49_right = true :=
  Tree.checkToFrom_close_eq box27773_7_gram51_run (by decide +kernel)

def box27773_7_gram49 : Tree 12 := .split 95 0xa2b65094b2649053534142314031439032509540531043105210509490535341403143909540531043105094905353414031439095405310431050949053534140314390a640954053104310a495a06550949053534140314390a640954053104310905350435341403143909540531043109053504353414031439095404310a495a06550949053534140316021439095404310905350435341403143909540431090535341403143909540904343904310905340514350615095405310 1 2 (37535543704439) box27773_7_gram50 box27773_7_gram51
private theorem box27773_7_gram49_checked : box27773_7_gram49.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram43_right = true :=
  Tree.checkToFrom_split_eq box27773_7_gram49_run box27773_7_gram49_left_eq box27773_7_gram49_right_eq box27773_7_gram50_checked box27773_7_gram51_checked

def box27773_7_gram43 : Tree 12 := .split 2 0xa021a271 0 5 (138790687257739) box27773_7_gram44 box27773_7_gram49
private theorem box27773_7_gram43_checked : box27773_7_gram43.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram42_left = true :=
  Tree.checkToFrom_split_eq box27773_7_gram43_run box27773_7_gram43_left_eq box27773_7_gram43_right_eq box27773_7_gram44_checked box27773_7_gram49_checked

private def box27773_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram42_right.bind (run row27773Orientation.signs 2 0x63203210))).map Grid.toRows)
private def box27773_7_gram52_run0 : Option (Grid 12) := box27773_7_gram52_run0Rows.map Grid.ofRows
private theorem box27773_7_gram52_run0_eq : (box27773_7_gram42_right.bind (run row27773Orientation.signs 2 0x63203210)) = box27773_7_gram52_run0 := by decide +kernel

private theorem box27773_7_gram52_run : box27773_7_gram42_right.bind (run row27773Orientation.signs 2 0x63203210) = box27773_7_gram52_run0 :=
  box27773_7_gram52_run0_eq

private def box27773_7_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram52_run0 0 0 0 5 (138790687257739) false).map Grid.toRows)
private def box27773_7_gram52_left : Option (Grid 12) := box27773_7_gram52_leftRows.map Grid.ofRows
private theorem box27773_7_gram52_left_eq : splitChild? row27773Orientation.signs box27773_7_gram52_run0 0 0 0 5 (138790687257739) false = box27773_7_gram52_left := by decide +kernel

private def box27773_7_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram52_run0 0 0 0 5 (138790687257739) true).map Grid.toRows)
private def box27773_7_gram52_right : Option (Grid 12) := box27773_7_gram52_rightRows.map Grid.ofRows
private theorem box27773_7_gram52_right_eq : splitChild? row27773Orientation.signs box27773_7_gram52_run0 0 0 0 5 (138790687257739) true = box27773_7_gram52_right := by decide +kernel

private def box27773_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram52_left.bind (run row27773Orientation.signs 6 0x905391509540905340515310))).map Grid.toRows)
private def box27773_7_gram53_run0 : Option (Grid 12) := box27773_7_gram53_run0Rows.map Grid.ofRows
private theorem box27773_7_gram53_run0_eq : (box27773_7_gram52_left.bind (run row27773Orientation.signs 6 0x905391509540905340515310)) = box27773_7_gram53_run0 := by decide +kernel

private theorem box27773_7_gram53_run : box27773_7_gram52_left.bind (run row27773Orientation.signs 6 0x905391509540905340515310) = box27773_7_gram53_run0 :=
  box27773_7_gram53_run0_eq

private def box27773_7_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram53_run0 0 0 1 2 (70313428167759) false).map Grid.toRows)
private def box27773_7_gram53_left : Option (Grid 12) := box27773_7_gram53_leftRows.map Grid.ofRows
private theorem box27773_7_gram53_left_eq : splitChild? row27773Orientation.signs box27773_7_gram53_run0 0 0 1 2 (70313428167759) false = box27773_7_gram53_left := by decide +kernel

private def box27773_7_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram53_run0 0 0 1 2 (70313428167759) true).map Grid.toRows)
private def box27773_7_gram53_right : Option (Grid 12) := box27773_7_gram53_rightRows.map Grid.ofRows
private theorem box27773_7_gram53_right_eq : splitChild? row27773Orientation.signs box27773_7_gram53_run0 0 0 1 2 (70313428167759) true = box27773_7_gram53_right := by decide +kernel

private def box27773_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram53_left.bind (run row27773Orientation.signs 29 0x73a8a721a3217194975375327132a28173a88271a7217194975373a8a721719497537532713273a8a721a321a265a621a2656152a27152103210))).map Grid.toRows)
private def box27773_7_gram54_run0 : Option (Grid 12) := box27773_7_gram54_run0Rows.map Grid.ofRows
private theorem box27773_7_gram54_run0_eq : (box27773_7_gram53_left.bind (run row27773Orientation.signs 29 0x73a8a721a3217194975375327132a28173a88271a7217194975373a8a721719497537532713273a8a721a321a265a621a2656152a27152103210)) = box27773_7_gram54_run0 := by decide +kernel

private theorem box27773_7_gram54_run : box27773_7_gram53_left.bind (run row27773Orientation.signs 29 0x73a8a721a3217194975375327132a28173a88271a7217194975373a8a721719497537532713273a8a721a321a265a621a2656152a27152103210) = box27773_7_gram54_run0 :=
  box27773_7_gram54_run0_eq

private def box27773_7_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram54_run0 0 0 0 5 (127465240068366) false).map Grid.toRows)
private def box27773_7_gram54_left : Option (Grid 12) := box27773_7_gram54_leftRows.map Grid.ofRows
private theorem box27773_7_gram54_left_eq : splitChild? row27773Orientation.signs box27773_7_gram54_run0 0 0 0 5 (127465240068366) false = box27773_7_gram54_left := by decide +kernel

private def box27773_7_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram54_run0 0 0 0 5 (127465240068366) true).map Grid.toRows)
private def box27773_7_gram54_right : Option (Grid 12) := box27773_7_gram54_rightRows.map Grid.ofRows
private theorem box27773_7_gram54_right_eq : splitChild? row27773Orientation.signs box27773_7_gram54_run0 0 0 0 5 (127465240068366) true = box27773_7_gram54_right := by decide +kernel

private def box27773_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram54_left.bind (run row27773Orientation.signs 12 0xa1626152a281827152717541715475437532435053105210))).map Grid.toRows)
private def box27773_7_gram55_run0 : Option (Grid 12) := box27773_7_gram55_run0Rows.map Grid.ofRows
private theorem box27773_7_gram55_run0_eq : (box27773_7_gram54_left.bind (run row27773Orientation.signs 12 0xa1626152a281827152717541715475437532435053105210)) = box27773_7_gram55_run0 := by decide +kernel

private theorem box27773_7_gram55_run : box27773_7_gram54_left.bind (run row27773Orientation.signs 12 0xa1626152a281827152717541715475437532435053105210) = box27773_7_gram55_run0 :=
  box27773_7_gram55_run0_eq

def box27773_7_gram55 : Tree 12 := .close 12 0xa1626152a281827152717541715475437532435053105210
private theorem box27773_7_gram55_checked : box27773_7_gram55.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram54_left = true :=
  Tree.checkToFrom_close_eq box27773_7_gram55_run (by decide +kernel)

private def box27773_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram54_right.bind (run row27773Orientation.signs 16 0xa182a17282a1a781a2818271a175a26571547543753282a1a781435053105210))).map Grid.toRows)
private def box27773_7_gram56_run0 : Option (Grid 12) := box27773_7_gram56_run0Rows.map Grid.ofRows
private theorem box27773_7_gram56_run0_eq : (box27773_7_gram54_right.bind (run row27773Orientation.signs 16 0xa182a17282a1a781a2818271a175a26571547543753282a1a781435053105210)) = box27773_7_gram56_run0 := by decide +kernel

private theorem box27773_7_gram56_run : box27773_7_gram54_right.bind (run row27773Orientation.signs 16 0xa182a17282a1a781a2818271a175a26571547543753282a1a781435053105210) = box27773_7_gram56_run0 :=
  box27773_7_gram56_run0_eq

def box27773_7_gram56 : Tree 12 := .close 16 0xa182a17282a1a781a2818271a175a26571547543753282a1a781435053105210
private theorem box27773_7_gram56_checked : box27773_7_gram56.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram54_right = true :=
  Tree.checkToFrom_close_eq box27773_7_gram56_run (by decide +kernel)

def box27773_7_gram54 : Tree 12 := .split 29 0x73a8a721a3217194975375327132a28173a88271a7217194975373a8a721719497537532713273a8a721a321a265a621a2656152a27152103210 0 5 (127465240068366) box27773_7_gram55 box27773_7_gram56
private theorem box27773_7_gram54_checked : box27773_7_gram54.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram53_left = true :=
  Tree.checkToFrom_split_eq box27773_7_gram54_run box27773_7_gram54_left_eq box27773_7_gram54_right_eq box27773_7_gram55_checked box27773_7_gram56_checked

private def box27773_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram53_right.bind (run row27773Orientation.signs 32 0x73a8a721a3217194975373a8a2818271a721a321719497538132803282a1a281827173a871949753813282a18271a72173a8719497538132a32173a882a1a281a7217194975373a8813282a1a721a321a265a621a265b26461527532a281823152103210))).map Grid.toRows)
private def box27773_7_gram57_run0 : Option (Grid 12) := box27773_7_gram57_run0Rows.map Grid.ofRows
private theorem box27773_7_gram57_run0_eq : (box27773_7_gram53_right.bind (run row27773Orientation.signs 32 0x73a8a721a3217194975373a8a2818271a721a321719497538132803282a1a281827173a871949753813282a18271a72173a8719497538132a32173a882a1a281a7217194975373a8813282a1a721a321a265a621a265b26461527532a281823152103210)) = box27773_7_gram57_run0 := by decide +kernel

private def box27773_7_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram57_run0.bind (run row27773Orientation.signs 18 0x73a8a721a3217194975373a8a2818271a721a321719497538132803282a1a281827173a8))).map Grid.toRows)
private def box27773_7_gram57_run32 : Option (Grid 12) := box27773_7_gram57_run32Rows.map Grid.ofRows
private theorem box27773_7_gram57_run32_eq : (box27773_7_gram57_run0.bind (run row27773Orientation.signs 18 0x73a8a721a3217194975373a8a2818271a721a321719497538132803282a1a281827173a8)) = box27773_7_gram57_run32 := by decide +kernel

private theorem box27773_7_gram57_run : box27773_7_gram53_right.bind (run row27773Orientation.signs 50 0x73a8a721a3217194975373a8a2818271a721a321719497538132803282a1a281827173a871949753813282a18271a72173a8719497538132a32173a882a1a281a7217194975373a8813282a1a721a321a265a621a265b26461527532a281823152103210) = box27773_7_gram57_run32 :=
  run_from_eq row27773Orientation.signs 32 18 0x73a8a721a3217194975373a8a2818271a721a321719497538132803282a1a281827173a871949753813282a18271a72173a8719497538132a32173a882a1a281a7217194975373a8813282a1a721a321a265a621a265b26461527532a281823152103210 box27773_7_gram57_run0_eq (box27773_7_gram57_run32_eq)

private def box27773_7_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram57_run32 0 0 0 5 (127465240068366) false).map Grid.toRows)
private def box27773_7_gram57_left : Option (Grid 12) := box27773_7_gram57_leftRows.map Grid.ofRows
private theorem box27773_7_gram57_left_eq : splitChild? row27773Orientation.signs box27773_7_gram57_run32 0 0 0 5 (127465240068366) false = box27773_7_gram57_left := by decide +kernel

private def box27773_7_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram57_run32 0 0 0 5 (127465240068366) true).map Grid.toRows)
private def box27773_7_gram57_right : Option (Grid 12) := box27773_7_gram57_rightRows.map Grid.ofRows
private theorem box27773_7_gram57_right_eq : splitChild? row27773Orientation.signs box27773_7_gram57_run32 0 0 0 5 (127465240068366) true = box27773_7_gram57_right := by decide +kernel

private def box27773_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram57_left.bind (run row27773Orientation.signs 32 0x63b963a8a3b6b3a6a37573a2a382b352a73282a1a7818271a62186216321965061509640612063ba75a873a8a287b5a660a5a0657194b2a3a0839753905373a2a382813282a1a781a2818271a721a621a32160219540a2657194975390536152605275328132a281827140519540853053105210))).map Grid.toRows)
private def box27773_7_gram58_run0 : Option (Grid 12) := box27773_7_gram58_run0Rows.map Grid.ofRows
private theorem box27773_7_gram58_run0_eq : (box27773_7_gram57_left.bind (run row27773Orientation.signs 32 0x63b963a8a3b6b3a6a37573a2a382b352a73282a1a7818271a62186216321965061509640612063ba75a873a8a287b5a660a5a0657194b2a3a0839753905373a2a382813282a1a781a2818271a721a621a32160219540a2657194975390536152605275328132a281827140519540853053105210)) = box27773_7_gram58_run0 := by decide +kernel

private def box27773_7_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram58_run0.bind (run row27773Orientation.signs 26 0x63b963a8a3b6b3a6a37573a2a382b352a73282a1a7818271a62186216321965061509640612063ba75a873a8a287b5a660a5a065))).map Grid.toRows)
private def box27773_7_gram58_run32 : Option (Grid 12) := box27773_7_gram58_run32Rows.map Grid.ofRows
private theorem box27773_7_gram58_run32_eq : (box27773_7_gram58_run0.bind (run row27773Orientation.signs 26 0x63b963a8a3b6b3a6a37573a2a382b352a73282a1a7818271a62186216321965061509640612063ba75a873a8a287b5a660a5a065)) = box27773_7_gram58_run32 := by decide +kernel

private theorem box27773_7_gram58_run : box27773_7_gram57_left.bind (run row27773Orientation.signs 58 0x63b963a8a3b6b3a6a37573a2a382b352a73282a1a7818271a62186216321965061509640612063ba75a873a8a287b5a660a5a0657194b2a3a0839753905373a2a382813282a1a781a2818271a721a621a32160219540a2657194975390536152605275328132a281827140519540853053105210) = box27773_7_gram58_run32 :=
  run_from_eq row27773Orientation.signs 32 26 0x63b963a8a3b6b3a6a37573a2a382b352a73282a1a7818271a62186216321965061509640612063ba75a873a8a287b5a660a5a0657194b2a3a0839753905373a2a382813282a1a781a2818271a721a621a32160219540a2657194975390536152605275328132a281827140519540853053105210 box27773_7_gram58_run0_eq (box27773_7_gram58_run32_eq)

def box27773_7_gram58 : Tree 12 := .close 58 0x63b963a8a3b6b3a6a37573a2a382b352a73282a1a7818271a62186216321965061509640612063ba75a873a8a287b5a660a5a0657194b2a3a0839753905373a2a382813282a1a781a2818271a721a621a32160219540a2657194975390536152605275328132a281827140519540853053105210
private theorem box27773_7_gram58_checked : box27773_7_gram58.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram57_left = true :=
  Tree.checkToFrom_close_eq box27773_7_gram58_run (by decide +kernel)

private def box27773_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram57_right.bind (run row27773Orientation.signs 32 0xb265b5935263b243b362b342b490439063bab5a6b065b2a3a273905373a2a382b03282a1a7818271a621a321b4a0a45043509540b5a6a265a0657194b2a3a083975390536352615260527532b03242514051a621954053105210))).map Grid.toRows)
private def box27773_7_gram59_run0 : Option (Grid 12) := box27773_7_gram59_run0Rows.map Grid.ofRows
private theorem box27773_7_gram59_run0_eq : (box27773_7_gram57_right.bind (run row27773Orientation.signs 32 0xb265b5935263b243b362b342b490439063bab5a6b065b2a3a273905373a2a382b03282a1a7818271a621a321b4a0a45043509540b5a6a265a0657194b2a3a083975390536352615260527532b03242514051a621954053105210)) = box27773_7_gram59_run0 := by decide +kernel

private def box27773_7_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram59_run0.bind (run row27773Orientation.signs 13 0xb265b5935263b243b362b342b490439063bab5a6b065b2a3a273))).map Grid.toRows)
private def box27773_7_gram59_run32 : Option (Grid 12) := box27773_7_gram59_run32Rows.map Grid.ofRows
private theorem box27773_7_gram59_run32_eq : (box27773_7_gram59_run0.bind (run row27773Orientation.signs 13 0xb265b5935263b243b362b342b490439063bab5a6b065b2a3a273)) = box27773_7_gram59_run32 := by decide +kernel

private theorem box27773_7_gram59_run : box27773_7_gram57_right.bind (run row27773Orientation.signs 45 0xb265b5935263b243b362b342b490439063bab5a6b065b2a3a273905373a2a382b03282a1a7818271a621a321b4a0a45043509540b5a6a265a0657194b2a3a083975390536352615260527532b03242514051a621954053105210) = box27773_7_gram59_run32 :=
  run_from_eq row27773Orientation.signs 32 13 0xb265b5935263b243b362b342b490439063bab5a6b065b2a3a273905373a2a382b03282a1a7818271a621a321b4a0a45043509540b5a6a265a0657194b2a3a083975390536352615260527532b03242514051a621954053105210 box27773_7_gram59_run0_eq (box27773_7_gram59_run32_eq)

def box27773_7_gram59 : Tree 12 := .close 45 0xb265b5935263b243b362b342b490439063bab5a6b065b2a3a273905373a2a382b03282a1a7818271a621a321b4a0a45043509540b5a6a265a0657194b2a3a083975390536352615260527532b03242514051a621954053105210
private theorem box27773_7_gram59_checked : box27773_7_gram59.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram57_right = true :=
  Tree.checkToFrom_close_eq box27773_7_gram59_run (by decide +kernel)

def box27773_7_gram57 : Tree 12 := .split 50 0x73a8a721a3217194975373a8a2818271a721a321719497538132803282a1a281827173a871949753813282a18271a72173a8719497538132a32173a882a1a281a7217194975373a8813282a1a721a321a265a621a265b26461527532a281823152103210 0 5 (127465240068366) box27773_7_gram58 box27773_7_gram59
private theorem box27773_7_gram57_checked : box27773_7_gram57.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram53_right = true :=
  Tree.checkToFrom_split_eq box27773_7_gram57_run box27773_7_gram57_left_eq box27773_7_gram57_right_eq box27773_7_gram58_checked box27773_7_gram59_checked

def box27773_7_gram53 : Tree 12 := .split 6 0x905391509540905340515310 1 2 (70313428167759) box27773_7_gram54 box27773_7_gram57
private theorem box27773_7_gram53_checked : box27773_7_gram53.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram52_left = true :=
  Tree.checkToFrom_split_eq box27773_7_gram53_run box27773_7_gram53_left_eq box27773_7_gram53_right_eq box27773_7_gram54_checked box27773_7_gram57_checked

private def box27773_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram52_right.bind (run row27773Orientation.signs 32 0x73a8428750949253905382a1405153414031a721a32143909540843053104310a2655094905352439143807282a1a27170515341423140314390954053104310a2657094509497549753905352437532534142314031439095405310431073a890535243504353414031a721a3214390954053104310a2655094905353414031a6214390615095405310431090535243534142314031439095404310a26590535043605253414031439095404310905350435341403143909540431050949053a271534140314390954043109043403143909043439043104051435053105210))).map Grid.toRows)
private def box27773_7_gram60_run0 : Option (Grid 12) := box27773_7_gram60_run0Rows.map Grid.ofRows
private theorem box27773_7_gram60_run0_eq : (box27773_7_gram52_right.bind (run row27773Orientation.signs 32 0x73a8428750949253905382a1405153414031a721a32143909540843053104310a2655094905352439143807282a1a27170515341423140314390954053104310a2657094509497549753905352437532534142314031439095405310431073a890535243504353414031a721a3214390954053104310a2655094905353414031a6214390615095405310431090535243534142314031439095404310a26590535043605253414031439095404310905350435341403143909540431050949053a271534140314390954043109043403143909043439043104051435053105210)) = box27773_7_gram60_run0 := by decide +kernel

private def box27773_7_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram60_run0.bind (run row27773Orientation.signs 32 0x73a8428750949253905382a1405153414031a721a32143909540843053104310a2655094905352439143807282a1a27170515341423140314390954053104310a2657094509497549753905352437532534142314031439095405310431073a890535243504353414031a721a3214390954053104310a2655094905353414031a6214390615095405310431090535243534142314031439095404310a2659053))).map Grid.toRows)
private def box27773_7_gram60_run32 : Option (Grid 12) := box27773_7_gram60_run32Rows.map Grid.ofRows
private theorem box27773_7_gram60_run32_eq : (box27773_7_gram60_run0.bind (run row27773Orientation.signs 32 0x73a8428750949253905382a1405153414031a721a32143909540843053104310a2655094905352439143807282a1a27170515341423140314390954053104310a2657094509497549753905352437532534142314031439095405310431073a890535243504353414031a721a3214390954053104310a2655094905353414031a6214390615095405310431090535243534142314031439095404310a2659053)) = box27773_7_gram60_run32 := by decide +kernel

private def box27773_7_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram60_run32.bind (run row27773Orientation.signs 32 0x73a8428750949253905382a1405153414031a721a32143909540843053104310a2655094905352439143807282a1a27170515341423140314390954053104310a2657094509497549753905352437532534142314031439095405310431073a8))).map Grid.toRows)
private def box27773_7_gram60_run64 : Option (Grid 12) := box27773_7_gram60_run64Rows.map Grid.ofRows
private theorem box27773_7_gram60_run64_eq : (box27773_7_gram60_run32.bind (run row27773Orientation.signs 32 0x73a8428750949253905382a1405153414031a721a32143909540843053104310a2655094905352439143807282a1a27170515341423140314390954053104310a2657094509497549753905352437532534142314031439095405310431073a8)) = box27773_7_gram60_run64 := by decide +kernel

private def box27773_7_gram60_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram60_run64.bind (run row27773Orientation.signs 16 0x73a8428750949253905382a1405153414031a721a32143909540843053104310))).map Grid.toRows)
private def box27773_7_gram60_run96 : Option (Grid 12) := box27773_7_gram60_run96Rows.map Grid.ofRows
private theorem box27773_7_gram60_run96_eq : (box27773_7_gram60_run64.bind (run row27773Orientation.signs 16 0x73a8428750949253905382a1405153414031a721a32143909540843053104310)) = box27773_7_gram60_run96 := by decide +kernel

private theorem box27773_7_gram60_run : box27773_7_gram52_right.bind (run row27773Orientation.signs 112 0x73a8428750949253905382a1405153414031a721a32143909540843053104310a2655094905352439143807282a1a27170515341423140314390954053104310a2657094509497549753905352437532534142314031439095405310431073a890535243504353414031a721a3214390954053104310a2655094905353414031a6214390615095405310431090535243534142314031439095404310a26590535043605253414031439095404310905350435341403143909540431050949053a271534140314390954043109043403143909043439043104051435053105210) = box27773_7_gram60_run96 :=
  run_from_eq row27773Orientation.signs 32 80 0x73a8428750949253905382a1405153414031a721a32143909540843053104310a2655094905352439143807282a1a27170515341423140314390954053104310a2657094509497549753905352437532534142314031439095405310431073a890535243504353414031a721a3214390954053104310a2655094905353414031a6214390615095405310431090535243534142314031439095404310a26590535043605253414031439095404310905350435341403143909540431050949053a271534140314390954043109043403143909043439043104051435053105210 box27773_7_gram60_run0_eq (run_from_eq row27773Orientation.signs 32 48 0x73a8428750949253905382a1405153414031a721a32143909540843053104310a2655094905352439143807282a1a27170515341423140314390954053104310a2657094509497549753905352437532534142314031439095405310431073a890535243504353414031a721a3214390954053104310a2655094905353414031a6214390615095405310431090535243534142314031439095404310a2659053 box27773_7_gram60_run32_eq (run_from_eq row27773Orientation.signs 32 16 0x73a8428750949253905382a1405153414031a721a32143909540843053104310a2655094905352439143807282a1a27170515341423140314390954053104310a2657094509497549753905352437532534142314031439095405310431073a8 box27773_7_gram60_run64_eq (box27773_7_gram60_run96_eq)))

private def box27773_7_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram60_run96 0 0 1 2 (70313428167759) false).map Grid.toRows)
private def box27773_7_gram60_left : Option (Grid 12) := box27773_7_gram60_leftRows.map Grid.ofRows
private theorem box27773_7_gram60_left_eq : splitChild? row27773Orientation.signs box27773_7_gram60_run96 0 0 1 2 (70313428167759) false = box27773_7_gram60_left := by decide +kernel

private def box27773_7_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram60_run96 0 0 1 2 (70313428167759) true).map Grid.toRows)
private def box27773_7_gram60_right : Option (Grid 12) := box27773_7_gram60_rightRows.map Grid.ofRows
private theorem box27773_7_gram60_right_eq : splitChild? row27773Orientation.signs box27773_7_gram60_run96 0 0 1 2 (70313428167759) true = box27773_7_gram60_right := by decide +kernel

private def box27773_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram60_left.bind (run row27773Orientation.signs 23 0xa182a17282a1a781a2818271a265719497547543524397427342813282a182715341923142314390531043103210))).map Grid.toRows)
private def box27773_7_gram61_run0 : Option (Grid 12) := box27773_7_gram61_run0Rows.map Grid.ofRows
private theorem box27773_7_gram61_run0_eq : (box27773_7_gram60_left.bind (run row27773Orientation.signs 23 0xa182a17282a1a781a2818271a265719497547543524397427342813282a182715341923142314390531043103210)) = box27773_7_gram61_run0 := by decide +kernel

private theorem box27773_7_gram61_run : box27773_7_gram60_left.bind (run row27773Orientation.signs 23 0xa182a17282a1a781a2818271a265719497547543524397427342813282a182715341923142314390531043103210) = box27773_7_gram61_run0 :=
  box27773_7_gram61_run0_eq

def box27773_7_gram61 : Tree 12 := .close 23 0xa182a17282a1a781a2818271a265719497547543524397427342813282a182715341923142314390531043103210
private theorem box27773_7_gram61_checked : box27773_7_gram61.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram60_left = true :=
  Tree.checkToFrom_close_eq box27773_7_gram61_run (by decide +kernel)

private def box27773_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram60_right.bind (run row27773Orientation.signs 18 0xa182a17282a1a781a2818271a26571949754975352437532813242314390531052103210))).map Grid.toRows)
private def box27773_7_gram62_run0 : Option (Grid 12) := box27773_7_gram62_run0Rows.map Grid.ofRows
private theorem box27773_7_gram62_run0_eq : (box27773_7_gram60_right.bind (run row27773Orientation.signs 18 0xa182a17282a1a781a2818271a26571949754975352437532813242314390531052103210)) = box27773_7_gram62_run0 := by decide +kernel

private theorem box27773_7_gram62_run : box27773_7_gram60_right.bind (run row27773Orientation.signs 18 0xa182a17282a1a781a2818271a26571949754975352437532813242314390531052103210) = box27773_7_gram62_run0 :=
  box27773_7_gram62_run0_eq

def box27773_7_gram62 : Tree 12 := .close 18 0xa182a17282a1a781a2818271a26571949754975352437532813242314390531052103210
private theorem box27773_7_gram62_checked : box27773_7_gram62.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram60_right = true :=
  Tree.checkToFrom_close_eq box27773_7_gram62_run (by decide +kernel)

def box27773_7_gram60 : Tree 12 := .split 112 0x73a8428750949253905382a1405153414031a721a32143909540843053104310a2655094905352439143807282a1a27170515341423140314390954053104310a2657094509497549753905352437532534142314031439095405310431073a890535243504353414031a721a3214390954053104310a2655094905353414031a6214390615095405310431090535243534142314031439095404310a26590535043605253414031439095404310905350435341403143909540431050949053a271534140314390954043109043403143909043439043104051435053105210 1 2 (70313428167759) box27773_7_gram61 box27773_7_gram62
private theorem box27773_7_gram60_checked : box27773_7_gram60.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram52_right = true :=
  Tree.checkToFrom_split_eq box27773_7_gram60_run box27773_7_gram60_left_eq box27773_7_gram60_right_eq box27773_7_gram61_checked box27773_7_gram62_checked

def box27773_7_gram52 : Tree 12 := .split 2 0x63203210 0 5 (138790687257739) box27773_7_gram53 box27773_7_gram60
private theorem box27773_7_gram52_checked : box27773_7_gram52.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram42_right = true :=
  Tree.checkToFrom_split_eq box27773_7_gram52_run box27773_7_gram52_left_eq box27773_7_gram52_right_eq box27773_7_gram53_checked box27773_7_gram60_checked

def box27773_7_gram42 : Tree 12 := .split 1 0x4051 1 2 (53924485936099) box27773_7_gram43 box27773_7_gram52
private theorem box27773_7_gram42_checked : box27773_7_gram42.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram41_left = true :=
  Tree.checkToFrom_split_eq box27773_7_gram42_run box27773_7_gram42_left_eq box27773_7_gram42_right_eq box27773_7_gram43_checked box27773_7_gram52_checked

private def box27773_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram41_right.bind (run row27773Orientation.signs 2 0x43904051))).map Grid.toRows)
private def box27773_7_gram63_run0 : Option (Grid 12) := box27773_7_gram63_run0Rows.map Grid.ofRows
private theorem box27773_7_gram63_run0_eq : (box27773_7_gram41_right.bind (run row27773Orientation.signs 2 0x43904051)) = box27773_7_gram63_run0 := by decide +kernel

private theorem box27773_7_gram63_run : box27773_7_gram41_right.bind (run row27773Orientation.signs 2 0x43904051) = box27773_7_gram63_run0 :=
  box27773_7_gram63_run0_eq

private def box27773_7_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram63_run0 0 0 1 2 (53924485936099) false).map Grid.toRows)
private def box27773_7_gram63_left : Option (Grid 12) := box27773_7_gram63_leftRows.map Grid.ofRows
private theorem box27773_7_gram63_left_eq : splitChild? row27773Orientation.signs box27773_7_gram63_run0 0 0 1 2 (53924485936099) false = box27773_7_gram63_left := by decide +kernel

private def box27773_7_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram63_run0 0 0 1 2 (53924485936099) true).map Grid.toRows)
private def box27773_7_gram63_right : Option (Grid 12) := box27773_7_gram63_rightRows.map Grid.ofRows
private theorem box27773_7_gram63_right_eq : splitChild? row27773Orientation.signs box27773_7_gram63_run0 0 0 1 2 (53924485936099) true = box27773_7_gram63_right := by decide +kernel

private theorem box27773_7_gram64_run : box27773_7_gram63_left.bind (run row27773Orientation.signs 0 0x0) = box27773_7_gram63_left :=
  run_from_zero row27773Orientation.signs 0 box27773_7_gram63_left

private def box27773_7_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram63_left 0 0 0 5 (184092476015230) false).map Grid.toRows)
private def box27773_7_gram64_left : Option (Grid 12) := box27773_7_gram64_leftRows.map Grid.ofRows
private theorem box27773_7_gram64_left_eq : splitChild? row27773Orientation.signs box27773_7_gram63_left 0 0 0 5 (184092476015230) false = box27773_7_gram64_left := by decide +kernel

private def box27773_7_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_7_gram63_left 0 0 0 5 (184092476015230) true).map Grid.toRows)
private def box27773_7_gram64_right : Option (Grid 12) := box27773_7_gram64_rightRows.map Grid.ofRows
private theorem box27773_7_gram64_right_eq : splitChild? row27773Orientation.signs box27773_7_gram63_left 0 0 0 5 (184092476015230) true = box27773_7_gram64_right := by decide +kernel

private def box27773_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram64_left.bind (run row27773Orientation.signs 3 0x304143505310))).map Grid.toRows)
private def box27773_7_gram65_run0 : Option (Grid 12) := box27773_7_gram65_run0Rows.map Grid.ofRows
private theorem box27773_7_gram65_run0_eq : (box27773_7_gram64_left.bind (run row27773Orientation.signs 3 0x304143505310)) = box27773_7_gram65_run0 := by decide +kernel

private theorem box27773_7_gram65_run : box27773_7_gram64_left.bind (run row27773Orientation.signs 3 0x304143505310) = box27773_7_gram65_run0 :=
  box27773_7_gram65_run0_eq

def box27773_7_gram65 : Tree 12 := .close 3 0x304143505310
private theorem box27773_7_gram65_checked : box27773_7_gram65.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram64_left = true :=
  Tree.checkToFrom_close_eq box27773_7_gram65_run (by decide +kernel)

private def box27773_7_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram64_right.bind (run row27773Orientation.signs 3 0x543143505310))).map Grid.toRows)
private def box27773_7_gram66_run0 : Option (Grid 12) := box27773_7_gram66_run0Rows.map Grid.ofRows
private theorem box27773_7_gram66_run0_eq : (box27773_7_gram64_right.bind (run row27773Orientation.signs 3 0x543143505310)) = box27773_7_gram66_run0 := by decide +kernel

private theorem box27773_7_gram66_run : box27773_7_gram64_right.bind (run row27773Orientation.signs 3 0x543143505310) = box27773_7_gram66_run0 :=
  box27773_7_gram66_run0_eq

def box27773_7_gram66 : Tree 12 := .close 3 0x543143505310
private theorem box27773_7_gram66_checked : box27773_7_gram66.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram64_right = true :=
  Tree.checkToFrom_close_eq box27773_7_gram66_run (by decide +kernel)

def box27773_7_gram64 : Tree 12 := .split 0 0x0 0 5 (184092476015230) box27773_7_gram65 box27773_7_gram66
private theorem box27773_7_gram64_checked : box27773_7_gram64.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram63_left = true :=
  Tree.checkToFrom_split_eq box27773_7_gram64_run box27773_7_gram64_left_eq box27773_7_gram64_right_eq box27773_7_gram65_checked box27773_7_gram66_checked

private def box27773_7_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_7_gram63_right.bind (run row27773Orientation.signs 5 0x30414321425152103210))).map Grid.toRows)
private def box27773_7_gram67_run0 : Option (Grid 12) := box27773_7_gram67_run0Rows.map Grid.ofRows
private theorem box27773_7_gram67_run0_eq : (box27773_7_gram63_right.bind (run row27773Orientation.signs 5 0x30414321425152103210)) = box27773_7_gram67_run0 := by decide +kernel

private theorem box27773_7_gram67_run : box27773_7_gram63_right.bind (run row27773Orientation.signs 5 0x30414321425152103210) = box27773_7_gram67_run0 :=
  box27773_7_gram67_run0_eq

def box27773_7_gram67 : Tree 12 := .close 5 0x30414321425152103210
private theorem box27773_7_gram67_checked : box27773_7_gram67.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram63_right = true :=
  Tree.checkToFrom_close_eq box27773_7_gram67_run (by decide +kernel)

def box27773_7_gram63 : Tree 12 := .split 2 0x43904051 1 2 (53924485936099) box27773_7_gram64 box27773_7_gram67
private theorem box27773_7_gram63_checked : box27773_7_gram63.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram41_right = true :=
  Tree.checkToFrom_split_eq box27773_7_gram63_run box27773_7_gram63_left_eq box27773_7_gram63_right_eq box27773_7_gram64_checked box27773_7_gram67_checked

def box27773_7_gram41 : Tree 12 := .split 2 0xa2878271 0 5 (161441581636485) box27773_7_gram42 box27773_7_gram63
theorem box27773_7_gram41_checked : box27773_7_gram41.checkToFrom row27773Orientation.signs (fun _ => false) box27773_7_gram40_left = true :=
  Tree.checkToFrom_split_eq box27773_7_gram41_run box27773_7_gram41_left_eq box27773_7_gram41_right_eq box27773_7_gram42_checked box27773_7_gram63_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
