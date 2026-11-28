module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box15.Bounds

/-! # Gram checks for row 27785 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram42_right.bind (run row27785Orientation.signs 10 0xb043a19797b4b38454a3b4939143a04390434031))).map Grid.toRows)
private def box27785_15_gram60_run0 : Option (Grid 12) := box27785_15_gram60_run0Rows.map Grid.ofRows
private theorem box27785_15_gram60_run0_eq : (box27785_15_gram42_right.bind (run row27785Orientation.signs 10 0xb043a19797b4b38454a3b4939143a04390434031)) = box27785_15_gram60_run0 := by decide +kernel

private theorem box27785_15_gram60_run : box27785_15_gram42_right.bind (run row27785Orientation.signs 10 0xb043a19797b4b38454a3b4939143a04390434031) = box27785_15_gram60_run0 :=
  box27785_15_gram60_run0_eq

private def box27785_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram60_run0 0 0 4 8 (-79726608603989) false).map Grid.toRows)
private def box27785_15_gram60_left : Option (Grid 12) := box27785_15_gram60_leftRows.map Grid.ofRows
private theorem box27785_15_gram60_left_eq : splitChild? row27785Orientation.signs box27785_15_gram60_run0 0 0 4 8 (-79726608603989) false = box27785_15_gram60_left := by decide +kernel

private def box27785_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram60_run0 0 0 4 8 (-79726608603989) true).map Grid.toRows)
private def box27785_15_gram60_right : Option (Grid 12) := box27785_15_gram60_rightRows.map Grid.ofRows
private theorem box27785_15_gram60_right_eq : splitChild? row27785Orientation.signs box27785_15_gram60_run0 0 0 4 8 (-79726608603989) true = box27785_15_gram60_right := by decide +kernel

private def box27785_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram60_left.bind (run row27785Orientation.signs 32 0xa27332a0a27332a0a27332a0a27332a0a27332a0a27332a0a27332a03270a3b870b4ba84b490a0847084b083ba73a0417041a28771a4a784b3847384a1848043))).map Grid.toRows)
private def box27785_15_gram61_run0 : Option (Grid 12) := box27785_15_gram61_run0Rows.map Grid.ofRows
private theorem box27785_15_gram61_run0_eq : (box27785_15_gram60_left.bind (run row27785Orientation.signs 32 0xa27332a0a27332a0a27332a0a27332a0a27332a0a27332a0a27332a03270a3b870b4ba84b490a0847084b083ba73a0417041a28771a4a784b3847384a1848043)) = box27785_15_gram61_run0 := by decide +kernel

private theorem box27785_15_gram61_run : box27785_15_gram60_left.bind (run row27785Orientation.signs 32 0xa27332a0a27332a0a27332a0a27332a0a27332a0a27332a0a27332a03270a3b870b4ba84b490a0847084b083ba73a0417041a28771a4a784b3847384a1848043) = box27785_15_gram61_run0 :=
  box27785_15_gram61_run0_eq

private def box27785_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram61_run0 0 0 3 4 (115996855652458) false).map Grid.toRows)
private def box27785_15_gram61_left : Option (Grid 12) := box27785_15_gram61_leftRows.map Grid.ofRows
private theorem box27785_15_gram61_left_eq : splitChild? row27785Orientation.signs box27785_15_gram61_run0 0 0 3 4 (115996855652458) false = box27785_15_gram61_left := by decide +kernel

private def box27785_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram61_run0 0 0 3 4 (115996855652458) true).map Grid.toRows)
private def box27785_15_gram61_right : Option (Grid 12) := box27785_15_gram61_rightRows.map Grid.ofRows
private theorem box27785_15_gram61_right_eq : splitChild? row27785Orientation.signs box27785_15_gram61_run0 0 0 3 4 (115996855652458) true = box27785_15_gram61_right := by decide +kernel

private def box27785_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram61_left.bind (run row27785Orientation.signs 5 0xb4909143b04390434031))).map Grid.toRows)
private def box27785_15_gram62_run0 : Option (Grid 12) := box27785_15_gram62_run0Rows.map Grid.ofRows
private theorem box27785_15_gram62_run0_eq : (box27785_15_gram61_left.bind (run row27785Orientation.signs 5 0xb4909143b04390434031)) = box27785_15_gram62_run0 := by decide +kernel

private theorem box27785_15_gram62_run : box27785_15_gram61_left.bind (run row27785Orientation.signs 5 0xb4909143b04390434031) = box27785_15_gram62_run0 :=
  box27785_15_gram62_run0_eq

private def box27785_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram62_run0 0 0 4 8 (-84711632269028) false).map Grid.toRows)
private def box27785_15_gram62_left : Option (Grid 12) := box27785_15_gram62_leftRows.map Grid.ofRows
private theorem box27785_15_gram62_left_eq : splitChild? row27785Orientation.signs box27785_15_gram62_run0 0 0 4 8 (-84711632269028) false = box27785_15_gram62_left := by decide +kernel

private def box27785_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram62_run0 0 0 4 8 (-84711632269028) true).map Grid.toRows)
private def box27785_15_gram62_right : Option (Grid 12) := box27785_15_gram62_rightRows.map Grid.ofRows
private theorem box27785_15_gram62_right_eq : splitChild? row27785Orientation.signs box27785_15_gram62_run0 0 0 4 8 (-84711632269028) true = box27785_15_gram62_right := by decide +kernel

private def box27785_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram62_left.bind (run row27785Orientation.signs 32 0x64b752b676b27532b57152b6b265b273a2737532b57132a052b652a3b273a2737532b57132a052b67532b57152b652a3b273a2737532b57132a052b652a3b273a273753232a052b6b273a273b57132a0987497a375a354a352a3a2736072753232a0a94073a871a470a4a184a273a04332a0a3b8b7a897b481b4ba84a27332a0b490b193b083a273a784b3847384a043804332a0))).map Grid.toRows)
private def box27785_15_gram63_run0 : Option (Grid 12) := box27785_15_gram63_run0Rows.map Grid.ofRows
private theorem box27785_15_gram63_run0_eq : (box27785_15_gram62_left.bind (run row27785Orientation.signs 32 0x64b752b676b27532b57152b6b265b273a2737532b57132a052b652a3b273a2737532b57132a052b67532b57152b652a3b273a2737532b57132a052b652a3b273a273753232a052b6b273a273b57132a0987497a375a354a352a3a2736072753232a0a94073a871a470a4a184a273a04332a0a3b8b7a897b481b4ba84a27332a0b490b193b083a273a784b3847384a043804332a0)) = box27785_15_gram63_run0 := by decide +kernel

private def box27785_15_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram63_run0.bind (run row27785Orientation.signs 32 0x64b752b676b27532b57152b6b265b273a2737532b57132a052b652a3b273a2737532b57132a052b67532b57152b652a3b273a2737532b57132a052b652a3b273a273753232a052b6b273a273b57132a0987497a3))).map Grid.toRows)
private def box27785_15_gram63_run32 : Option (Grid 12) := box27785_15_gram63_run32Rows.map Grid.ofRows
private theorem box27785_15_gram63_run32_eq : (box27785_15_gram63_run0.bind (run row27785Orientation.signs 32 0x64b752b676b27532b57152b6b265b273a2737532b57132a052b652a3b273a2737532b57132a052b67532b57152b652a3b273a2737532b57132a052b652a3b273a273753232a052b6b273a273b57132a0987497a3)) = box27785_15_gram63_run32 := by decide +kernel

private def box27785_15_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram63_run32.bind (run row27785Orientation.signs 10 0x64b752b676b27532b57152b6b265b273a2737532))).map Grid.toRows)
private def box27785_15_gram63_run64 : Option (Grid 12) := box27785_15_gram63_run64Rows.map Grid.ofRows
private theorem box27785_15_gram63_run64_eq : (box27785_15_gram63_run32.bind (run row27785Orientation.signs 10 0x64b752b676b27532b57152b6b265b273a2737532)) = box27785_15_gram63_run64 := by decide +kernel

private theorem box27785_15_gram63_run : box27785_15_gram62_left.bind (run row27785Orientation.signs 74 0x64b752b676b27532b57152b6b265b273a2737532b57132a052b652a3b273a2737532b57132a052b67532b57152b652a3b273a2737532b57132a052b652a3b273a273753232a052b6b273a273b57132a0987497a375a354a352a3a2736072753232a0a94073a871a470a4a184a273a04332a0a3b8b7a897b481b4ba84a27332a0b490b193b083a273a784b3847384a043804332a0) = box27785_15_gram63_run64 :=
  run_from_eq row27785Orientation.signs 32 42 0x64b752b676b27532b57152b6b265b273a2737532b57132a052b652a3b273a2737532b57132a052b67532b57152b652a3b273a2737532b57132a052b652a3b273a273753232a052b6b273a273b57132a0987497a375a354a352a3a2736072753232a0a94073a871a470a4a184a273a04332a0a3b8b7a897b481b4ba84a27332a0b490b193b083a273a784b3847384a043804332a0 box27785_15_gram63_run0_eq (run_from_eq row27785Orientation.signs 32 10 0x64b752b676b27532b57152b6b265b273a2737532b57132a052b652a3b273a2737532b57132a052b67532b57152b652a3b273a2737532b57132a052b652a3b273a273753232a052b6b273a273b57132a0987497a3 box27785_15_gram63_run32_eq (box27785_15_gram63_run64_eq))

private def box27785_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram63_run64 0 0 3 4 (111437869774499) false).map Grid.toRows)
private def box27785_15_gram63_left : Option (Grid 12) := box27785_15_gram63_leftRows.map Grid.ofRows
private theorem box27785_15_gram63_left_eq : splitChild? row27785Orientation.signs box27785_15_gram63_run64 0 0 3 4 (111437869774499) false = box27785_15_gram63_left := by decide +kernel

private def box27785_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram63_run64 0 0 3 4 (111437869774499) true).map Grid.toRows)
private def box27785_15_gram63_right : Option (Grid 12) := box27785_15_gram63_rightRows.map Grid.ofRows
private theorem box27785_15_gram63_right_eq : splitChild? row27785Orientation.signs box27785_15_gram63_run64 0 0 3 4 (111437869774499) true = box27785_15_gram63_right := by decide +kernel

private def box27785_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram63_left.bind (run row27785Orientation.signs 32 0xb06464b26072706276b164b142b0b2406420b7a864b742b761a5b26560b4ba8452a3a273b571534142a032a0b490a62052b660b471a470a4739497847384a18475a354a3b193b083b273a2539843a14391438143b043a043904380437532b5715341403132a0))).map Grid.toRows)
private def box27785_15_gram64_run0 : Option (Grid 12) := box27785_15_gram64_run0Rows.map Grid.ofRows
private theorem box27785_15_gram64_run0_eq : (box27785_15_gram63_left.bind (run row27785Orientation.signs 32 0xb06464b26072706276b164b142b0b2406420b7a864b742b761a5b26560b4ba8452a3a273b571534142a032a0b490a62052b660b471a470a4739497847384a18475a354a3b193b083b273a2539843a14391438143b043a043904380437532b5715341403132a0)) = box27785_15_gram64_run0 := by decide +kernel

private def box27785_15_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram64_run0.bind (run row27785Orientation.signs 19 0xb06464b26072706276b164b142b0b2406420b7a864b742b761a5b26560b4ba8452a3a273b571))).map Grid.toRows)
private def box27785_15_gram64_run32 : Option (Grid 12) := box27785_15_gram64_run32Rows.map Grid.ofRows
private theorem box27785_15_gram64_run32_eq : (box27785_15_gram64_run0.bind (run row27785Orientation.signs 19 0xb06464b26072706276b164b142b0b2406420b7a864b742b761a5b26560b4ba8452a3a273b571)) = box27785_15_gram64_run32 := by decide +kernel

private theorem box27785_15_gram64_run : box27785_15_gram63_left.bind (run row27785Orientation.signs 51 0xb06464b26072706276b164b142b0b2406420b7a864b742b761a5b26560b4ba8452a3a273b571534142a032a0b490a62052b660b471a470a4739497847384a18475a354a3b193b083b273a2539843a14391438143b043a043904380437532b5715341403132a0) = box27785_15_gram64_run32 :=
  run_from_eq row27785Orientation.signs 32 19 0xb06464b26072706276b164b142b0b2406420b7a864b742b761a5b26560b4ba8452a3a273b571534142a032a0b490a62052b660b471a470a4739497847384a18475a354a3b193b083b273a2539843a14391438143b043a043904380437532b5715341403132a0 box27785_15_gram64_run0_eq (box27785_15_gram64_run32_eq)

def box27785_15_gram64 : Tree 12 := .close 51 0xb06464b26072706276b164b142b0b2406420b7a864b742b761a5b26560b4ba8452a3a273b571534142a032a0b490a62052b660b471a470a4739497847384a18475a354a3b193b083b273a2539843a14391438143b043a043904380437532b5715341403132a0
private theorem box27785_15_gram64_checked : box27785_15_gram64.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram63_left = true :=
  Tree.checkToFrom_close_eq box27785_15_gram64_run (by decide +kernel)

private def box27785_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram63_right.bind (run row27785Orientation.signs 20 0x52b652a3b273a273b571534132a0b384a3847384b184a08454a3b193914381438043753253414031))).map Grid.toRows)
private def box27785_15_gram65_run0 : Option (Grid 12) := box27785_15_gram65_run0Rows.map Grid.ofRows
private theorem box27785_15_gram65_run0_eq : (box27785_15_gram63_right.bind (run row27785Orientation.signs 20 0x52b652a3b273a273b571534132a0b384a3847384b184a08454a3b193914381438043753253414031)) = box27785_15_gram65_run0 := by decide +kernel

private theorem box27785_15_gram65_run : box27785_15_gram63_right.bind (run row27785Orientation.signs 20 0x52b652a3b273a273b571534132a0b384a3847384b184a08454a3b193914381438043753253414031) = box27785_15_gram65_run0 :=
  box27785_15_gram65_run0_eq

def box27785_15_gram65 : Tree 12 := .close 20 0x52b652a3b273a273b571534132a0b384a3847384b184a08454a3b193914381438043753253414031
private theorem box27785_15_gram65_checked : box27785_15_gram65.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram63_right = true :=
  Tree.checkToFrom_close_eq box27785_15_gram65_run (by decide +kernel)

def box27785_15_gram63 : Tree 12 := .split 74 0x64b752b676b27532b57152b6b265b273a2737532b57132a052b652a3b273a2737532b57132a052b67532b57152b652a3b273a2737532b57132a052b652a3b273a273753232a052b6b273a273b57132a0987497a375a354a352a3a2736072753232a0a94073a871a470a4a184a273a04332a0a3b8b7a897b481b4ba84a27332a0b490b193b083a273a784b3847384a043804332a0 3 4 (111437869774499) box27785_15_gram64 box27785_15_gram65
private theorem box27785_15_gram63_checked : box27785_15_gram63.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram62_left = true :=
  Tree.checkToFrom_split_eq box27785_15_gram63_run box27785_15_gram63_left_eq box27785_15_gram63_right_eq box27785_15_gram64_checked box27785_15_gram65_checked

private def box27785_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram62_right.bind (run row27785Orientation.signs 10 0xa27332a0a27332a0a3b864b7ba84a7847384a043))).map Grid.toRows)
private def box27785_15_gram66_run0 : Option (Grid 12) := box27785_15_gram66_run0Rows.map Grid.ofRows
private theorem box27785_15_gram66_run0_eq : (box27785_15_gram62_right.bind (run row27785Orientation.signs 10 0xa27332a0a27332a0a3b864b7ba84a7847384a043)) = box27785_15_gram66_run0 := by decide +kernel

private theorem box27785_15_gram66_run : box27785_15_gram62_right.bind (run row27785Orientation.signs 10 0xa27332a0a27332a0a3b864b7ba84a7847384a043) = box27785_15_gram66_run0 :=
  box27785_15_gram66_run0_eq

private def box27785_15_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram66_run0 0 0 3 4 (111437869774499) false).map Grid.toRows)
private def box27785_15_gram66_left : Option (Grid 12) := box27785_15_gram66_leftRows.map Grid.ofRows
private theorem box27785_15_gram66_left_eq : splitChild? row27785Orientation.signs box27785_15_gram66_run0 0 0 3 4 (111437869774499) false = box27785_15_gram66_left := by decide +kernel

private def box27785_15_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram66_run0 0 0 3 4 (111437869774499) true).map Grid.toRows)
private def box27785_15_gram66_right : Option (Grid 12) := box27785_15_gram66_rightRows.map Grid.ofRows
private theorem box27785_15_gram66_right_eq : splitChild? row27785Orientation.signs box27785_15_gram66_run0 0 0 3 4 (111437869774499) true = box27785_15_gram66_right := by decide +kernel

private def box27785_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram66_left.bind (run row27785Orientation.signs 32 0x60b4b084607276b164b1b49064b761a5a6207620b7a860b471a4ba84b084a193a2736072648132a0b490ba40a94073a470a4a3847384a184a084b193b083a27391438143a04390438043403132a0))).map Grid.toRows)
private def box27785_15_gram67_run0 : Option (Grid 12) := box27785_15_gram67_run0Rows.map Grid.ofRows
private theorem box27785_15_gram67_run0_eq : (box27785_15_gram66_left.bind (run row27785Orientation.signs 32 0x60b4b084607276b164b1b49064b761a5a6207620b7a860b471a4ba84b084a193a2736072648132a0b490ba40a94073a470a4a3847384a184a084b193b083a27391438143a04390438043403132a0)) = box27785_15_gram67_run0 := by decide +kernel

private def box27785_15_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram67_run0.bind (run row27785Orientation.signs 7 0x60b4b084607276b164b1b49064b7))).map Grid.toRows)
private def box27785_15_gram67_run32 : Option (Grid 12) := box27785_15_gram67_run32Rows.map Grid.ofRows
private theorem box27785_15_gram67_run32_eq : (box27785_15_gram67_run0.bind (run row27785Orientation.signs 7 0x60b4b084607276b164b1b49064b7)) = box27785_15_gram67_run32 := by decide +kernel

private theorem box27785_15_gram67_run : box27785_15_gram66_left.bind (run row27785Orientation.signs 39 0x60b4b084607276b164b1b49064b761a5a6207620b7a860b471a4ba84b084a193a2736072648132a0b490ba40a94073a470a4a3847384a184a084b193b083a27391438143a04390438043403132a0) = box27785_15_gram67_run32 :=
  run_from_eq row27785Orientation.signs 32 7 0x60b4b084607276b164b1b49064b761a5a6207620b7a860b471a4ba84b084a193a2736072648132a0b490ba40a94073a470a4a3847384a184a084b193b083a27391438143a04390438043403132a0 box27785_15_gram67_run0_eq (box27785_15_gram67_run32_eq)

def box27785_15_gram67 : Tree 12 := .close 39 0x60b4b084607276b164b1b49064b761a5a6207620b7a860b471a4ba84b084a193a2736072648132a0b490ba40a94073a470a4a3847384a184a084b193b083a27391438143a04390438043403132a0
private theorem box27785_15_gram67_checked : box27785_15_gram67.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram66_left = true :=
  Tree.checkToFrom_close_eq box27785_15_gram67_run (by decide +kernel)

private def box27785_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram66_right.bind (run row27785Orientation.signs 32 0x706276b161a560b471a4a193b043b490a940a620a3b860b470a4b394ba8464b7b193a273b043a043769292a032a0b490a3b8b7a897b4b394ba84978497a3b083a273607232a0b490a940984080b473a470a4b3847384b084a27398439143b043a04390438043403132a0))).map Grid.toRows)
private def box27785_15_gram68_run0 : Option (Grid 12) := box27785_15_gram68_run0Rows.map Grid.ofRows
private theorem box27785_15_gram68_run0_eq : (box27785_15_gram66_right.bind (run row27785Orientation.signs 32 0x706276b161a560b471a4a193b043b490a940a620a3b860b470a4b394ba8464b7b193a273b043a043769292a032a0b490a3b8b7a897b4b394ba84978497a3b083a273607232a0b490a940984080b473a470a4b3847384b084a27398439143b043a04390438043403132a0)) = box27785_15_gram68_run0 := by decide +kernel

private def box27785_15_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram68_run0.bind (run row27785Orientation.signs 21 0x706276b161a560b471a4a193b043b490a940a620a3b860b470a4b394ba8464b7b193a273b043a0437692))).map Grid.toRows)
private def box27785_15_gram68_run32 : Option (Grid 12) := box27785_15_gram68_run32Rows.map Grid.ofRows
private theorem box27785_15_gram68_run32_eq : (box27785_15_gram68_run0.bind (run row27785Orientation.signs 21 0x706276b161a560b471a4a193b043b490a940a620a3b860b470a4b394ba8464b7b193a273b043a0437692)) = box27785_15_gram68_run32 := by decide +kernel

private theorem box27785_15_gram68_run : box27785_15_gram66_right.bind (run row27785Orientation.signs 53 0x706276b161a560b471a4a193b043b490a940a620a3b860b470a4b394ba8464b7b193a273b043a043769292a032a0b490a3b8b7a897b4b394ba84978497a3b083a273607232a0b490a940984080b473a470a4b3847384b084a27398439143b043a04390438043403132a0) = box27785_15_gram68_run32 :=
  run_from_eq row27785Orientation.signs 32 21 0x706276b161a560b471a4a193b043b490a940a620a3b860b470a4b394ba8464b7b193a273b043a043769292a032a0b490a3b8b7a897b4b394ba84978497a3b083a273607232a0b490a940984080b473a470a4b3847384b084a27398439143b043a04390438043403132a0 box27785_15_gram68_run0_eq (box27785_15_gram68_run32_eq)

def box27785_15_gram68 : Tree 12 := .close 53 0x706276b161a560b471a4a193b043b490a940a620a3b860b470a4b394ba8464b7b193a273b043a043769292a032a0b490a3b8b7a897b4b394ba84978497a3b083a273607232a0b490a940984080b473a470a4b3847384b084a27398439143b043a04390438043403132a0
private theorem box27785_15_gram68_checked : box27785_15_gram68.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram66_right = true :=
  Tree.checkToFrom_close_eq box27785_15_gram68_run (by decide +kernel)

def box27785_15_gram66 : Tree 12 := .split 10 0xa27332a0a27332a0a3b864b7ba84a7847384a043 3 4 (111437869774499) box27785_15_gram67 box27785_15_gram68
private theorem box27785_15_gram66_checked : box27785_15_gram66.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram62_right = true :=
  Tree.checkToFrom_split_eq box27785_15_gram66_run box27785_15_gram66_left_eq box27785_15_gram66_right_eq box27785_15_gram67_checked box27785_15_gram68_checked

def box27785_15_gram62 : Tree 12 := .split 5 0xb4909143b04390434031 4 8 (-84711632269028) box27785_15_gram63 box27785_15_gram66
private theorem box27785_15_gram62_checked : box27785_15_gram62.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram61_left = true :=
  Tree.checkToFrom_split_eq box27785_15_gram62_run box27785_15_gram62_left_eq box27785_15_gram62_right_eq box27785_15_gram63_checked box27785_15_gram66_checked

private def box27785_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram61_right.bind (run row27785Orientation.signs 32 0x7251752121b752b621a5b26552a3b193a273b562b57121b032a0b240a3b8b7a842b752b6b26571a4b394ba84a184a08475a352a3b193a273b0437532b57142b032a0b490b24042b9a3b8b7a842b752b6b26581b480b471a4b394ba84a184a08475a352a3b193a193b273a273b0437532b57192a032a0b490a940a3b8b7a852b681b480b471a4b394ba84a184a08475a352a3b193a193b273a273a253b0437532b57132a0b490a940a3b8b7a852b681b480b471a4b394ba84a184a08475a352a3b193a193b083b273a273b0437532b54132a0b490a940a3b8b7a852b681b480b4b394ba84a08475a354a352a3b193b083b273a273b043b54132a0b490a3b8b7a880b4b394ba8454a3b193b083a273b043a04332a0b490a3b8b394ba84b083a2735341903132a0b490b3847384b084a08454a3a2739143b043a04390438043403132a0))).map Grid.toRows)
private def box27785_15_gram69_run0 : Option (Grid 12) := box27785_15_gram69_run0Rows.map Grid.ofRows
private theorem box27785_15_gram69_run0_eq : (box27785_15_gram61_right.bind (run row27785Orientation.signs 32 0x7251752121b752b621a5b26552a3b193a273b562b57121b032a0b240a3b8b7a842b752b6b26571a4b394ba84a184a08475a352a3b193a273b0437532b57142b032a0b490b24042b9a3b8b7a842b752b6b26581b480b471a4b394ba84a184a08475a352a3b193a193b273a273b0437532b57192a032a0b490a940a3b8b7a852b681b480b471a4b394ba84a184a08475a352a3b193a193b273a273a253b0437532b57132a0b490a940a3b8b7a852b681b480b471a4b394ba84a184a08475a352a3b193a193b083b273a273b0437532b54132a0b490a940a3b8b7a852b681b480b4b394ba84a08475a354a352a3b193b083b273a273b043b54132a0b490a3b8b7a880b4b394ba8454a3b193b083a273b043a04332a0b490a3b8b394ba84b083a2735341903132a0b490b3847384b084a08454a3a2739143b043a04390438043403132a0)) = box27785_15_gram69_run0 := by decide +kernel

private def box27785_15_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram69_run0.bind (run row27785Orientation.signs 32 0x7251752121b752b621a5b26552a3b193a273b562b57121b032a0b240a3b8b7a842b752b6b26571a4b394ba84a184a08475a352a3b193a273b0437532b57142b032a0b490b24042b9a3b8b7a842b752b6b26581b480b471a4b394ba84a184a08475a352a3b193a193b273a273b0437532b57192a032a0b490a940a3b8b7a852b681b480b471a4b394ba84a184a08475a352a3b193a193b273a273a253b0437532b57132a0b490a940a3b8b7a852b681b480b471a4b394ba84a184a08475a352a3b193a193b083b273a273b0437532b54132a0b490a940a3b8b7a852b681b480b4b394ba84a08475a354a352a3b193b083b273a273b043b54132a0b490a3b8b7a880b4))).map Grid.toRows)
private def box27785_15_gram69_run32 : Option (Grid 12) := box27785_15_gram69_run32Rows.map Grid.ofRows
private theorem box27785_15_gram69_run32_eq : (box27785_15_gram69_run0.bind (run row27785Orientation.signs 32 0x7251752121b752b621a5b26552a3b193a273b562b57121b032a0b240a3b8b7a842b752b6b26571a4b394ba84a184a08475a352a3b193a273b0437532b57142b032a0b490b24042b9a3b8b7a842b752b6b26581b480b471a4b394ba84a184a08475a352a3b193a193b273a273b0437532b57192a032a0b490a940a3b8b7a852b681b480b471a4b394ba84a184a08475a352a3b193a193b273a273a253b0437532b57132a0b490a940a3b8b7a852b681b480b471a4b394ba84a184a08475a352a3b193a193b083b273a273b0437532b54132a0b490a940a3b8b7a852b681b480b4b394ba84a08475a354a352a3b193b083b273a273b043b54132a0b490a3b8b7a880b4)) = box27785_15_gram69_run32 := by decide +kernel

private def box27785_15_gram69_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram69_run32.bind (run row27785Orientation.signs 32 0x7251752121b752b621a5b26552a3b193a273b562b57121b032a0b240a3b8b7a842b752b6b26571a4b394ba84a184a08475a352a3b193a273b0437532b57142b032a0b490b24042b9a3b8b7a842b752b6b26581b480b471a4b394ba84a184a08475a352a3b193a193b273a273b0437532b57192a032a0b490a940a3b8b7a852b681b480b471a4b394ba84a184a08475a352a3b193a193b273a273a253b0437532b57132a0b490a940a3b8b7a852b681b480b471a4b394ba84a184a08475a352a3b193))).map Grid.toRows)
private def box27785_15_gram69_run64 : Option (Grid 12) := box27785_15_gram69_run64Rows.map Grid.ofRows
private theorem box27785_15_gram69_run64_eq : (box27785_15_gram69_run32.bind (run row27785Orientation.signs 32 0x7251752121b752b621a5b26552a3b193a273b562b57121b032a0b240a3b8b7a842b752b6b26571a4b394ba84a184a08475a352a3b193a273b0437532b57142b032a0b490b24042b9a3b8b7a842b752b6b26581b480b471a4b394ba84a184a08475a352a3b193a193b273a273b0437532b57192a032a0b490a940a3b8b7a852b681b480b471a4b394ba84a184a08475a352a3b193a193b273a273a253b0437532b57132a0b490a940a3b8b7a852b681b480b471a4b394ba84a184a08475a352a3b193)) = box27785_15_gram69_run64 := by decide +kernel

private def box27785_15_gram69_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram69_run64.bind (run row27785Orientation.signs 32 0x7251752121b752b621a5b26552a3b193a273b562b57121b032a0b240a3b8b7a842b752b6b26571a4b394ba84a184a08475a352a3b193a273b0437532b57142b032a0b490b24042b9a3b8b7a842b752b6b26581b480b471a4b394ba84a184a08475a352a3b193a193b273a273b0437532b57192a032a0b490a940a3b8b7a852b681b4))).map Grid.toRows)
private def box27785_15_gram69_run96 : Option (Grid 12) := box27785_15_gram69_run96Rows.map Grid.ofRows
private theorem box27785_15_gram69_run96_eq : (box27785_15_gram69_run64.bind (run row27785Orientation.signs 32 0x7251752121b752b621a5b26552a3b193a273b562b57121b032a0b240a3b8b7a842b752b6b26571a4b394ba84a184a08475a352a3b193a273b0437532b57142b032a0b490b24042b9a3b8b7a842b752b6b26581b480b471a4b394ba84a184a08475a352a3b193a193b273a273b0437532b57192a032a0b490a940a3b8b7a852b681b4)) = box27785_15_gram69_run96 := by decide +kernel

private def box27785_15_gram69_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram69_run96.bind (run row27785Orientation.signs 32 0x7251752121b752b621a5b26552a3b193a273b562b57121b032a0b240a3b8b7a842b752b6b26571a4b394ba84a184a08475a352a3b193a273b0437532b57142b032a0))).map Grid.toRows)
private def box27785_15_gram69_run128 : Option (Grid 12) := box27785_15_gram69_run128Rows.map Grid.ofRows
private theorem box27785_15_gram69_run128_eq : (box27785_15_gram69_run96.bind (run row27785Orientation.signs 32 0x7251752121b752b621a5b26552a3b193a273b562b57121b032a0b240a3b8b7a842b752b6b26571a4b394ba84a184a08475a352a3b193a273b0437532b57142b032a0)) = box27785_15_gram69_run128 := by decide +kernel

private def box27785_15_gram69_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram69_run128.bind (run row27785Orientation.signs 1 0x7251))).map Grid.toRows)
private def box27785_15_gram69_run160 : Option (Grid 12) := box27785_15_gram69_run160Rows.map Grid.ofRows
private theorem box27785_15_gram69_run160_eq : (box27785_15_gram69_run128.bind (run row27785Orientation.signs 1 0x7251)) = box27785_15_gram69_run160 := by decide +kernel

private theorem box27785_15_gram69_run : box27785_15_gram61_right.bind (run row27785Orientation.signs 161 0x7251752121b752b621a5b26552a3b193a273b562b57121b032a0b240a3b8b7a842b752b6b26571a4b394ba84a184a08475a352a3b193a273b0437532b57142b032a0b490b24042b9a3b8b7a842b752b6b26581b480b471a4b394ba84a184a08475a352a3b193a193b273a273b0437532b57192a032a0b490a940a3b8b7a852b681b480b471a4b394ba84a184a08475a352a3b193a193b273a273a253b0437532b57132a0b490a940a3b8b7a852b681b480b471a4b394ba84a184a08475a352a3b193a193b083b273a273b0437532b54132a0b490a940a3b8b7a852b681b480b4b394ba84a08475a354a352a3b193b083b273a273b043b54132a0b490a3b8b7a880b4b394ba8454a3b193b083a273b043a04332a0b490a3b8b394ba84b083a2735341903132a0b490b3847384b084a08454a3a2739143b043a04390438043403132a0) = box27785_15_gram69_run160 :=
  run_from_eq row27785Orientation.signs 32 129 0x7251752121b752b621a5b26552a3b193a273b562b57121b032a0b240a3b8b7a842b752b6b26571a4b394ba84a184a08475a352a3b193a273b0437532b57142b032a0b490b24042b9a3b8b7a842b752b6b26581b480b471a4b394ba84a184a08475a352a3b193a193b273a273b0437532b57192a032a0b490a940a3b8b7a852b681b480b471a4b394ba84a184a08475a352a3b193a193b273a273a253b0437532b57132a0b490a940a3b8b7a852b681b480b471a4b394ba84a184a08475a352a3b193a193b083b273a273b0437532b54132a0b490a940a3b8b7a852b681b480b4b394ba84a08475a354a352a3b193b083b273a273b043b54132a0b490a3b8b7a880b4b394ba8454a3b193b083a273b043a04332a0b490a3b8b394ba84b083a2735341903132a0b490b3847384b084a08454a3a2739143b043a04390438043403132a0 box27785_15_gram69_run0_eq (run_from_eq row27785Orientation.signs 32 97 0x7251752121b752b621a5b26552a3b193a273b562b57121b032a0b240a3b8b7a842b752b6b26571a4b394ba84a184a08475a352a3b193a273b0437532b57142b032a0b490b24042b9a3b8b7a842b752b6b26581b480b471a4b394ba84a184a08475a352a3b193a193b273a273b0437532b57192a032a0b490a940a3b8b7a852b681b480b471a4b394ba84a184a08475a352a3b193a193b273a273a253b0437532b57132a0b490a940a3b8b7a852b681b480b471a4b394ba84a184a08475a352a3b193a193b083b273a273b0437532b54132a0b490a940a3b8b7a852b681b480b4b394ba84a08475a354a352a3b193b083b273a273b043b54132a0b490a3b8b7a880b4 box27785_15_gram69_run32_eq (run_from_eq row27785Orientation.signs 32 65 0x7251752121b752b621a5b26552a3b193a273b562b57121b032a0b240a3b8b7a842b752b6b26571a4b394ba84a184a08475a352a3b193a273b0437532b57142b032a0b490b24042b9a3b8b7a842b752b6b26581b480b471a4b394ba84a184a08475a352a3b193a193b273a273b0437532b57192a032a0b490a940a3b8b7a852b681b480b471a4b394ba84a184a08475a352a3b193a193b273a273a253b0437532b57132a0b490a940a3b8b7a852b681b480b471a4b394ba84a184a08475a352a3b193 box27785_15_gram69_run64_eq (run_from_eq row27785Orientation.signs 32 33 0x7251752121b752b621a5b26552a3b193a273b562b57121b032a0b240a3b8b7a842b752b6b26571a4b394ba84a184a08475a352a3b193a273b0437532b57142b032a0b490b24042b9a3b8b7a842b752b6b26581b480b471a4b394ba84a184a08475a352a3b193a193b273a273b0437532b57192a032a0b490a940a3b8b7a852b681b4 box27785_15_gram69_run96_eq (run_from_eq row27785Orientation.signs 32 1 0x7251752121b752b621a5b26552a3b193a273b562b57121b032a0b240a3b8b7a842b752b6b26571a4b394ba84a184a08475a352a3b193a273b0437532b57142b032a0 box27785_15_gram69_run128_eq (box27785_15_gram69_run160_eq)))))

def box27785_15_gram69 : Tree 12 := .close 161 0x7251752121b752b621a5b26552a3b193a273b562b57121b032a0b240a3b8b7a842b752b6b26571a4b394ba84a184a08475a352a3b193a273b0437532b57142b032a0b490b24042b9a3b8b7a842b752b6b26581b480b471a4b394ba84a184a08475a352a3b193a193b273a273b0437532b57192a032a0b490a940a3b8b7a852b681b480b471a4b394ba84a184a08475a352a3b193a193b273a273a253b0437532b57132a0b490a940a3b8b7a852b681b480b471a4b394ba84a184a08475a352a3b193a193b083b273a273b0437532b54132a0b490a940a3b8b7a852b681b480b4b394ba84a08475a354a352a3b193b083b273a273b043b54132a0b490a3b8b7a880b4b394ba8454a3b193b083a273b043a04332a0b490a3b8b394ba84b083a2735341903132a0b490b3847384b084a08454a3a2739143b043a04390438043403132a0
private theorem box27785_15_gram69_checked : box27785_15_gram69.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram61_right = true :=
  Tree.checkToFrom_close_eq box27785_15_gram69_run (by decide +kernel)

def box27785_15_gram61 : Tree 12 := .split 32 0xa27332a0a27332a0a27332a0a27332a0a27332a0a27332a0a27332a03270a3b870b4ba84b490a0847084b083ba73a0417041a28771a4a784b3847384a1848043 3 4 (115996855652458) box27785_15_gram62 box27785_15_gram69
private theorem box27785_15_gram61_checked : box27785_15_gram61.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram60_left = true :=
  Tree.checkToFrom_split_eq box27785_15_gram61_run box27785_15_gram61_left_eq box27785_15_gram61_right_eq box27785_15_gram62_checked box27785_15_gram69_checked

private def box27785_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram60_right.bind (run row27785Orientation.signs 3 0xa28775a4a184))).map Grid.toRows)
private def box27785_15_gram70_run0 : Option (Grid 12) := box27785_15_gram70_run0Rows.map Grid.ofRows
private theorem box27785_15_gram70_run0_eq : (box27785_15_gram60_right.bind (run row27785Orientation.signs 3 0xa28775a4a184)) = box27785_15_gram70_run0 := by decide +kernel

private theorem box27785_15_gram70_run : box27785_15_gram60_right.bind (run row27785Orientation.signs 3 0xa28775a4a184) = box27785_15_gram70_run0 :=
  box27785_15_gram70_run0_eq

private def box27785_15_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram70_run0 0 0 3 4 (115996855652458) false).map Grid.toRows)
private def box27785_15_gram70_left : Option (Grid 12) := box27785_15_gram70_leftRows.map Grid.ofRows
private theorem box27785_15_gram70_left_eq : splitChild? row27785Orientation.signs box27785_15_gram70_run0 0 0 3 4 (115996855652458) false = box27785_15_gram70_left := by decide +kernel

private def box27785_15_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram70_run0 0 0 3 4 (115996855652458) true).map Grid.toRows)
private def box27785_15_gram70_right : Option (Grid 12) := box27785_15_gram70_rightRows.map Grid.ofRows
private theorem box27785_15_gram70_right_eq : splitChild? row27785Orientation.signs box27785_15_gram70_run0 0 0 3 4 (115996855652458) true = box27785_15_gram70_right := by decide +kernel

private def box27785_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram70_left.bind (run row27785Orientation.signs 15 0xa3b864b781939843ba90a9409840b084a0849143a04390438043a0414031))).map Grid.toRows)
private def box27785_15_gram71_run0 : Option (Grid 12) := box27785_15_gram71_run0Rows.map Grid.ofRows
private theorem box27785_15_gram71_run0_eq : (box27785_15_gram70_left.bind (run row27785Orientation.signs 15 0xa3b864b781939843ba90a9409840b084a0849143a04390438043a0414031)) = box27785_15_gram71_run0 := by decide +kernel

private theorem box27785_15_gram71_run : box27785_15_gram70_left.bind (run row27785Orientation.signs 15 0xa3b864b781939843ba90a9409840b084a0849143a04390438043a0414031) = box27785_15_gram71_run0 :=
  box27785_15_gram71_run0_eq

private def box27785_15_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram71_run0 0 0 4 8 (-74741584938950) false).map Grid.toRows)
private def box27785_15_gram71_left : Option (Grid 12) := box27785_15_gram71_leftRows.map Grid.ofRows
private theorem box27785_15_gram71_left_eq : splitChild? row27785Orientation.signs box27785_15_gram71_run0 0 0 4 8 (-74741584938950) false = box27785_15_gram71_left := by decide +kernel

private def box27785_15_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram71_run0 0 0 4 8 (-74741584938950) true).map Grid.toRows)
private def box27785_15_gram71_right : Option (Grid 12) := box27785_15_gram71_rightRows.map Grid.ofRows
private theorem box27785_15_gram71_right_eq : splitChild? row27785Orientation.signs box27785_15_gram71_run0 0 0 4 8 (-74741584938950) true = box27785_15_gram71_right := by decide +kernel

private def box27785_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram71_left.bind (run row27785Orientation.signs 25 0xa27332a0a27332a0a27332a0a273b7a8ba8497a354a132a0b490ba40a28773a4a784b384a3847384a184b084b08380436481))).map Grid.toRows)
private def box27785_15_gram72_run0 : Option (Grid 12) := box27785_15_gram72_run0Rows.map Grid.ofRows
private theorem box27785_15_gram72_run0_eq : (box27785_15_gram71_left.bind (run row27785Orientation.signs 25 0xa27332a0a27332a0a27332a0a273b7a8ba8497a354a132a0b490ba40a28773a4a784b384a3847384a184b084b08380436481)) = box27785_15_gram72_run0 := by decide +kernel

private theorem box27785_15_gram72_run : box27785_15_gram71_left.bind (run row27785Orientation.signs 25 0xa27332a0a27332a0a27332a0a273b7a8ba8497a354a132a0b490ba40a28773a4a784b384a3847384a184b084b08380436481) = box27785_15_gram72_run0 :=
  box27785_15_gram72_run0_eq

private def box27785_15_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram72_run0 0 0 3 4 (111437869774499) false).map Grid.toRows)
private def box27785_15_gram72_left : Option (Grid 12) := box27785_15_gram72_leftRows.map Grid.ofRows
private theorem box27785_15_gram72_left_eq : splitChild? row27785Orientation.signs box27785_15_gram72_run0 0 0 3 4 (111437869774499) false = box27785_15_gram72_left := by decide +kernel

private def box27785_15_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram72_run0 0 0 3 4 (111437869774499) true).map Grid.toRows)
private def box27785_15_gram72_right : Option (Grid 12) := box27785_15_gram72_rightRows.map Grid.ofRows
private theorem box27785_15_gram72_right_eq : splitChild? row27785Orientation.signs box27785_15_gram72_run0 0 0 3 4 (111437869774499) true = box27785_15_gram72_right := by decide +kernel

private def box27785_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram72_left.bind (run row27785Orientation.signs 24 0xa152a25152b6a273b571b27132a021808270b19871a470a4a3847384a18475a352a3b193819398439143804353414031))).map Grid.toRows)
private def box27785_15_gram73_run0 : Option (Grid 12) := box27785_15_gram73_run0Rows.map Grid.ofRows
private theorem box27785_15_gram73_run0_eq : (box27785_15_gram72_left.bind (run row27785Orientation.signs 24 0xa152a25152b6a273b571b27132a021808270b19871a470a4a3847384a18475a352a3b193819398439143804353414031)) = box27785_15_gram73_run0 := by decide +kernel

private theorem box27785_15_gram73_run : box27785_15_gram72_left.bind (run row27785Orientation.signs 24 0xa152a25152b6a273b571b27132a021808270b19871a470a4a3847384a18475a352a3b193819398439143804353414031) = box27785_15_gram73_run0 :=
  box27785_15_gram73_run0_eq

def box27785_15_gram73 : Tree 12 := .close 24 0xa152a25152b6a273b571b27132a021808270b19871a470a4a3847384a18475a352a3b193819398439143804353414031
private theorem box27785_15_gram73_checked : box27785_15_gram73.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram72_left = true :=
  Tree.checkToFrom_close_eq box27785_15_gram73_run (by decide +kernel)

private def box27785_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram72_right.bind (run row27785Orientation.signs 32 0x71527532214042b752b6b57675a352a3b273a27376327532b571534132a06340b7a864b763b752b663b460b471a4ba84b3847384b08475a352a3b193a193b273a2737692607254a1b571534192a032a0b490ba40a940634096b760b473a471a470a49784b384a3847384b184a184b084a08475a354a3b193a1938193b08398439143a0439043804353414031))).map Grid.toRows)
private def box27785_15_gram74_run0 : Option (Grid 12) := box27785_15_gram74_run0Rows.map Grid.ofRows
private theorem box27785_15_gram74_run0_eq : (box27785_15_gram72_right.bind (run row27785Orientation.signs 32 0x71527532214042b752b6b57675a352a3b273a27376327532b571534132a06340b7a864b763b752b663b460b471a4ba84b3847384b08475a352a3b193a193b273a2737692607254a1b571534192a032a0b490ba40a940634096b760b473a471a470a49784b384a3847384b184a184b084a08475a354a3b193a1938193b08398439143a0439043804353414031)) = box27785_15_gram74_run0 := by decide +kernel

private def box27785_15_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram74_run0.bind (run row27785Orientation.signs 32 0x71527532214042b752b6b57675a352a3b273a27376327532b571534132a06340b7a864b763b752b663b460b471a4ba84b3847384b08475a352a3b193a193b273a2737692607254a1b5715341))).map Grid.toRows)
private def box27785_15_gram74_run32 : Option (Grid 12) := box27785_15_gram74_run32Rows.map Grid.ofRows
private theorem box27785_15_gram74_run32_eq : (box27785_15_gram74_run0.bind (run row27785Orientation.signs 32 0x71527532214042b752b6b57675a352a3b273a27376327532b571534132a06340b7a864b763b752b663b460b471a4ba84b3847384b08475a352a3b193a193b273a2737692607254a1b5715341)) = box27785_15_gram74_run32 := by decide +kernel

private def box27785_15_gram74_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram74_run32.bind (run row27785Orientation.signs 6 0x71527532214042b752b6b576))).map Grid.toRows)
private def box27785_15_gram74_run64 : Option (Grid 12) := box27785_15_gram74_run64Rows.map Grid.ofRows
private theorem box27785_15_gram74_run64_eq : (box27785_15_gram74_run32.bind (run row27785Orientation.signs 6 0x71527532214042b752b6b576)) = box27785_15_gram74_run64 := by decide +kernel

private theorem box27785_15_gram74_run : box27785_15_gram72_right.bind (run row27785Orientation.signs 70 0x71527532214042b752b6b57675a352a3b273a27376327532b571534132a06340b7a864b763b752b663b460b471a4ba84b3847384b08475a352a3b193a193b273a2737692607254a1b571534192a032a0b490ba40a940634096b760b473a471a470a49784b384a3847384b184a184b084a08475a354a3b193a1938193b08398439143a0439043804353414031) = box27785_15_gram74_run64 :=
  run_from_eq row27785Orientation.signs 32 38 0x71527532214042b752b6b57675a352a3b273a27376327532b571534132a06340b7a864b763b752b663b460b471a4ba84b3847384b08475a352a3b193a193b273a2737692607254a1b571534192a032a0b490ba40a940634096b760b473a471a470a49784b384a3847384b184a184b084a08475a354a3b193a1938193b08398439143a0439043804353414031 box27785_15_gram74_run0_eq (run_from_eq row27785Orientation.signs 32 6 0x71527532214042b752b6b57675a352a3b273a27376327532b571534132a06340b7a864b763b752b663b460b471a4ba84b3847384b08475a352a3b193a193b273a2737692607254a1b5715341 box27785_15_gram74_run32_eq (box27785_15_gram74_run64_eq))

def box27785_15_gram74 : Tree 12 := .close 70 0x71527532214042b752b6b57675a352a3b273a27376327532b571534132a06340b7a864b763b752b663b460b471a4ba84b3847384b08475a352a3b193a193b273a2737692607254a1b571534192a032a0b490ba40a940634096b760b473a471a470a49784b384a3847384b184a184b084a08475a354a3b193a1938193b08398439143a0439043804353414031
private theorem box27785_15_gram74_checked : box27785_15_gram74.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram72_right = true :=
  Tree.checkToFrom_close_eq box27785_15_gram74_run (by decide +kernel)

def box27785_15_gram72 : Tree 12 := .split 25 0xa27332a0a27332a0a27332a0a273b7a8ba8497a354a132a0b490ba40a28773a4a784b384a3847384a184b084b08380436481 3 4 (111437869774499) box27785_15_gram73 box27785_15_gram74
private theorem box27785_15_gram72_checked : box27785_15_gram72.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram71_left = true :=
  Tree.checkToFrom_split_eq box27785_15_gram72_run box27785_15_gram72_left_eq box27785_15_gram72_right_eq box27785_15_gram73_checked box27785_15_gram74_checked

private def box27785_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram71_right.bind (run row27785Orientation.signs 3 0xa78484a7a784))).map Grid.toRows)
private def box27785_15_gram75_run0 : Option (Grid 12) := box27785_15_gram75_run0Rows.map Grid.ofRows
private theorem box27785_15_gram75_run0_eq : (box27785_15_gram71_right.bind (run row27785Orientation.signs 3 0xa78484a7a784)) = box27785_15_gram75_run0 := by decide +kernel

private theorem box27785_15_gram75_run : box27785_15_gram71_right.bind (run row27785Orientation.signs 3 0xa78484a7a784) = box27785_15_gram75_run0 :=
  box27785_15_gram75_run0_eq

def box27785_15_gram75 : Tree 12 := .close 3 0xa78484a7a784
private theorem box27785_15_gram75_checked : box27785_15_gram75.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram71_right = true :=
  Tree.checkToFrom_close_eq box27785_15_gram75_run (by decide +kernel)

def box27785_15_gram71 : Tree 12 := .split 15 0xa3b864b781939843ba90a9409840b084a0849143a04390438043a0414031 4 8 (-74741584938950) box27785_15_gram72 box27785_15_gram75
private theorem box27785_15_gram71_checked : box27785_15_gram71.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram70_left = true :=
  Tree.checkToFrom_split_eq box27785_15_gram71_run box27785_15_gram71_left_eq box27785_15_gram71_right_eq box27785_15_gram72_checked box27785_15_gram75_checked

private def box27785_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram70_right.bind (run row27785Orientation.signs 23 0xa3b8b394ba84b083a27353419031ba90b490327070a4b3847384b084a08454a39143b043a04390438043a0414031))).map Grid.toRows)
private def box27785_15_gram76_run0 : Option (Grid 12) := box27785_15_gram76_run0Rows.map Grid.ofRows
private theorem box27785_15_gram76_run0_eq : (box27785_15_gram70_right.bind (run row27785Orientation.signs 23 0xa3b8b394ba84b083a27353419031ba90b490327070a4b3847384b084a08454a39143b043a04390438043a0414031)) = box27785_15_gram76_run0 := by decide +kernel

private theorem box27785_15_gram76_run : box27785_15_gram70_right.bind (run row27785Orientation.signs 23 0xa3b8b394ba84b083a27353419031ba90b490327070a4b3847384b084a08454a39143b043a04390438043a0414031) = box27785_15_gram76_run0 :=
  box27785_15_gram76_run0_eq

private def box27785_15_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram76_run0 0 0 4 8 (-74741584938950) false).map Grid.toRows)
private def box27785_15_gram76_left : Option (Grid 12) := box27785_15_gram76_leftRows.map Grid.ofRows
private theorem box27785_15_gram76_left_eq : splitChild? row27785Orientation.signs box27785_15_gram76_run0 0 0 4 8 (-74741584938950) false = box27785_15_gram76_left := by decide +kernel

private def box27785_15_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram76_run0 0 0 4 8 (-74741584938950) true).map Grid.toRows)
private def box27785_15_gram76_right : Option (Grid 12) := box27785_15_gram76_rightRows.map Grid.ofRows
private theorem box27785_15_gram76_right_eq : splitChild? row27785Orientation.signs box27785_15_gram76_run0 0 0 4 8 (-74741584938950) true = box27785_15_gram76_right := by decide +kernel

private def box27785_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram76_left.bind (run row27785Orientation.signs 32 0xb562b571b27152b621a5b26571a4a18475a352a3b193a193b273a273b5627532b57132a0a9402130a3b873a852b6b26581b4b39475a352a3b193b273a2737532b57132a0b490a3b8b7a873a852b671a4b394ba84a18475a352a3b193a193b273a273b043a0437532b57132a0b490a940a3b8b7a873a852b681b4b394ba8452a3b193b273a273b043a043b57132a0b490a3b8b7a871a4b394ba8475a3b193a193b083a273b043a04332a0b490a940a3b8b394ba84a784b3847384a184b084a273b043a043804332a0b490))).map Grid.toRows)
private def box27785_15_gram77_run0 : Option (Grid 12) := box27785_15_gram77_run0Rows.map Grid.ofRows
private theorem box27785_15_gram77_run0_eq : (box27785_15_gram76_left.bind (run row27785Orientation.signs 32 0xb562b571b27152b621a5b26571a4a18475a352a3b193a193b273a273b5627532b57132a0a9402130a3b873a852b6b26581b4b39475a352a3b193b273a2737532b57132a0b490a3b8b7a873a852b671a4b394ba84a18475a352a3b193a193b273a273b043a0437532b57132a0b490a940a3b8b7a873a852b681b4b394ba8452a3b193b273a273b043a043b57132a0b490a3b8b7a871a4b394ba8475a3b193a193b083a273b043a04332a0b490a940a3b8b394ba84a784b3847384a184b084a273b043a043804332a0b490)) = box27785_15_gram77_run0 := by decide +kernel

private def box27785_15_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram77_run0.bind (run row27785Orientation.signs 32 0xb562b571b27152b621a5b26571a4a18475a352a3b193a193b273a273b5627532b57132a0a9402130a3b873a852b6b26581b4b39475a352a3b193b273a2737532b57132a0b490a3b8b7a873a852b671a4b394ba84a18475a352a3b193a193b273a273b043a0437532b57132a0b490a940a3b8b7a873a852b681b4b394ba8452a3b193b273a273b043a043))).map Grid.toRows)
private def box27785_15_gram77_run32 : Option (Grid 12) := box27785_15_gram77_run32Rows.map Grid.ofRows
private theorem box27785_15_gram77_run32_eq : (box27785_15_gram77_run0.bind (run row27785Orientation.signs 32 0xb562b571b27152b621a5b26571a4a18475a352a3b193a193b273a273b5627532b57132a0a9402130a3b873a852b6b26581b4b39475a352a3b193b273a2737532b57132a0b490a3b8b7a873a852b671a4b394ba84a18475a352a3b193a193b273a273b043a0437532b57132a0b490a940a3b8b7a873a852b681b4b394ba8452a3b193b273a273b043a043)) = box27785_15_gram77_run32 := by decide +kernel

private def box27785_15_gram77_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram77_run32.bind (run row27785Orientation.signs 32 0xb562b571b27152b621a5b26571a4a18475a352a3b193a193b273a273b5627532b57132a0a9402130a3b873a852b6b26581b4b39475a352a3b193b273a2737532b57132a0b490a3b8b7a8))).map Grid.toRows)
private def box27785_15_gram77_run64 : Option (Grid 12) := box27785_15_gram77_run64Rows.map Grid.ofRows
private theorem box27785_15_gram77_run64_eq : (box27785_15_gram77_run32.bind (run row27785Orientation.signs 32 0xb562b571b27152b621a5b26571a4a18475a352a3b193a193b273a273b5627532b57132a0a9402130a3b873a852b6b26581b4b39475a352a3b193b273a2737532b57132a0b490a3b8b7a8)) = box27785_15_gram77_run64 := by decide +kernel

private def box27785_15_gram77_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram77_run64.bind (run row27785Orientation.signs 5 0xb562b571b27152b621a5))).map Grid.toRows)
private def box27785_15_gram77_run96 : Option (Grid 12) := box27785_15_gram77_run96Rows.map Grid.ofRows
private theorem box27785_15_gram77_run96_eq : (box27785_15_gram77_run64.bind (run row27785Orientation.signs 5 0xb562b571b27152b621a5)) = box27785_15_gram77_run96 := by decide +kernel

private theorem box27785_15_gram77_run : box27785_15_gram76_left.bind (run row27785Orientation.signs 101 0xb562b571b27152b621a5b26571a4a18475a352a3b193a193b273a273b5627532b57132a0a9402130a3b873a852b6b26581b4b39475a352a3b193b273a2737532b57132a0b490a3b8b7a873a852b671a4b394ba84a18475a352a3b193a193b273a273b043a0437532b57132a0b490a940a3b8b7a873a852b681b4b394ba8452a3b193b273a273b043a043b57132a0b490a3b8b7a871a4b394ba8475a3b193a193b083a273b043a04332a0b490a940a3b8b394ba84a784b3847384a184b084a273b043a043804332a0b490) = box27785_15_gram77_run96 :=
  run_from_eq row27785Orientation.signs 32 69 0xb562b571b27152b621a5b26571a4a18475a352a3b193a193b273a273b5627532b57132a0a9402130a3b873a852b6b26581b4b39475a352a3b193b273a2737532b57132a0b490a3b8b7a873a852b671a4b394ba84a18475a352a3b193a193b273a273b043a0437532b57132a0b490a940a3b8b7a873a852b681b4b394ba8452a3b193b273a273b043a043b57132a0b490a3b8b7a871a4b394ba8475a3b193a193b083a273b043a04332a0b490a940a3b8b394ba84a784b3847384a184b084a273b043a043804332a0b490 box27785_15_gram77_run0_eq (run_from_eq row27785Orientation.signs 32 37 0xb562b571b27152b621a5b26571a4a18475a352a3b193a193b273a273b5627532b57132a0a9402130a3b873a852b6b26581b4b39475a352a3b193b273a2737532b57132a0b490a3b8b7a873a852b671a4b394ba84a18475a352a3b193a193b273a273b043a0437532b57132a0b490a940a3b8b7a873a852b681b4b394ba8452a3b193b273a273b043a043 box27785_15_gram77_run32_eq (run_from_eq row27785Orientation.signs 32 5 0xb562b571b27152b621a5b26571a4a18475a352a3b193a193b273a273b5627532b57132a0a9402130a3b873a852b6b26581b4b39475a352a3b193b273a2737532b57132a0b490a3b8b7a8 box27785_15_gram77_run64_eq (box27785_15_gram77_run96_eq)))

def box27785_15_gram77 : Tree 12 := .close 101 0xb562b571b27152b621a5b26571a4a18475a352a3b193a193b273a273b5627532b57132a0a9402130a3b873a852b6b26581b4b39475a352a3b193b273a2737532b57132a0b490a3b8b7a873a852b671a4b394ba84a18475a352a3b193a193b273a273b043a0437532b57132a0b490a940a3b8b7a873a852b681b4b394ba8452a3b193b273a273b043a043b57132a0b490a3b8b7a871a4b394ba8475a3b193a193b083a273b043a04332a0b490a940a3b8b394ba84a784b3847384a184b084a273b043a043804332a0b490
private theorem box27785_15_gram77_checked : box27785_15_gram77.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram76_left = true :=
  Tree.checkToFrom_close_eq box27785_15_gram77_run (by decide +kernel)

private def box27785_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram76_right.bind (run row27785Orientation.signs 3 0xa78484a7a784))).map Grid.toRows)
private def box27785_15_gram78_run0 : Option (Grid 12) := box27785_15_gram78_run0Rows.map Grid.ofRows
private theorem box27785_15_gram78_run0_eq : (box27785_15_gram76_right.bind (run row27785Orientation.signs 3 0xa78484a7a784)) = box27785_15_gram78_run0 := by decide +kernel

private theorem box27785_15_gram78_run : box27785_15_gram76_right.bind (run row27785Orientation.signs 3 0xa78484a7a784) = box27785_15_gram78_run0 :=
  box27785_15_gram78_run0_eq

def box27785_15_gram78 : Tree 12 := .close 3 0xa78484a7a784
private theorem box27785_15_gram78_checked : box27785_15_gram78.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram76_right = true :=
  Tree.checkToFrom_close_eq box27785_15_gram78_run (by decide +kernel)

def box27785_15_gram76 : Tree 12 := .split 23 0xa3b8b394ba84b083a27353419031ba90b490327070a4b3847384b084a08454a39143b043a04390438043a0414031 4 8 (-74741584938950) box27785_15_gram77 box27785_15_gram78
private theorem box27785_15_gram76_checked : box27785_15_gram76.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram70_right = true :=
  Tree.checkToFrom_split_eq box27785_15_gram76_run box27785_15_gram76_left_eq box27785_15_gram76_right_eq box27785_15_gram77_checked box27785_15_gram78_checked

def box27785_15_gram70 : Tree 12 := .split 3 0xa28775a4a184 3 4 (115996855652458) box27785_15_gram71 box27785_15_gram76
private theorem box27785_15_gram70_checked : box27785_15_gram70.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram60_right = true :=
  Tree.checkToFrom_split_eq box27785_15_gram70_run box27785_15_gram70_left_eq box27785_15_gram70_right_eq box27785_15_gram71_checked box27785_15_gram76_checked

def box27785_15_gram60 : Tree 12 := .split 10 0xb043a19797b4b38454a3b4939143a04390434031 4 8 (-79726608603989) box27785_15_gram61 box27785_15_gram70
theorem box27785_15_gram60_checked : box27785_15_gram60.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram42_right = true :=
  Tree.checkToFrom_split_eq box27785_15_gram60_run box27785_15_gram60_left_eq box27785_15_gram60_right_eq box27785_15_gram61_checked box27785_15_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
