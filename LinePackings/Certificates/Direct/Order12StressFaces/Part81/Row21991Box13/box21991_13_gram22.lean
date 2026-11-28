module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box13.Bounds

/-! # Gram checks for row 21991 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21991_13_gram22_run : box21991_13_gram18_right.bind (run row21991Orientation.signs 0 0x0) = box21991_13_gram18_right :=
  run_from_zero row21991Orientation.signs 0 box21991_13_gram18_right

private def box21991_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram18_right 0 0 0 8 (178519841506934) false).map Grid.toRows)
private def box21991_13_gram22_left : Option (Grid 12) := box21991_13_gram22_leftRows.map Grid.ofRows
private theorem box21991_13_gram22_left_eq : splitChild? row21991Orientation.signs box21991_13_gram18_right 0 0 0 8 (178519841506934) false = box21991_13_gram22_left := by decide +kernel

private def box21991_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram18_right 0 0 0 8 (178519841506934) true).map Grid.toRows)
private def box21991_13_gram22_right : Option (Grid 12) := box21991_13_gram22_rightRows.map Grid.ofRows
private theorem box21991_13_gram22_right_eq : splitChild? row21991Orientation.signs box21991_13_gram18_right 0 0 0 8 (178519841506934) true = box21991_13_gram22_right := by decide +kernel

private def box21991_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram22_left.bind (run row21991Orientation.signs 3 0x90a3a087b083))).map Grid.toRows)
private def box21991_13_gram23_run0 : Option (Grid 12) := box21991_13_gram23_run0Rows.map Grid.ofRows
private theorem box21991_13_gram23_run0_eq : (box21991_13_gram22_left.bind (run row21991Orientation.signs 3 0x90a3a087b083)) = box21991_13_gram23_run0 := by decide +kernel

private theorem box21991_13_gram23_run : box21991_13_gram22_left.bind (run row21991Orientation.signs 3 0x90a3a087b083) = box21991_13_gram23_run0 :=
  box21991_13_gram23_run0_eq

private def box21991_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram23_run0 0 0 0 7 (191073150064259) false).map Grid.toRows)
private def box21991_13_gram23_left : Option (Grid 12) := box21991_13_gram23_leftRows.map Grid.ofRows
private theorem box21991_13_gram23_left_eq : splitChild? row21991Orientation.signs box21991_13_gram23_run0 0 0 0 7 (191073150064259) false = box21991_13_gram23_left := by decide +kernel

private def box21991_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram23_run0 0 0 0 7 (191073150064259) true).map Grid.toRows)
private def box21991_13_gram23_right : Option (Grid 12) := box21991_13_gram23_rightRows.map Grid.ofRows
private theorem box21991_13_gram23_right_eq : splitChild? row21991Orientation.signs box21991_13_gram23_run0 0 0 0 7 (191073150064259) true = box21991_13_gram23_right := by decide +kernel

private def box21991_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram23_left.bind (run row21991Orientation.signs 8 0x607276b0b6909460607276b0b690b087))).map Grid.toRows)
private def box21991_13_gram24_run0 : Option (Grid 12) := box21991_13_gram24_run0Rows.map Grid.ofRows
private theorem box21991_13_gram24_run0_eq : (box21991_13_gram23_left.bind (run row21991Orientation.signs 8 0x607276b0b6909460607276b0b690b087)) = box21991_13_gram24_run0 := by decide +kernel

private theorem box21991_13_gram24_run : box21991_13_gram23_left.bind (run row21991Orientation.signs 8 0x607276b0b6909460607276b0b690b087) = box21991_13_gram24_run0 :=
  box21991_13_gram24_run0_eq

private def box21991_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram24_run0 0 0 0 8 (163115051389148) false).map Grid.toRows)
private def box21991_13_gram24_left : Option (Grid 12) := box21991_13_gram24_leftRows.map Grid.ofRows
private theorem box21991_13_gram24_left_eq : splitChild? row21991Orientation.signs box21991_13_gram24_run0 0 0 0 8 (163115051389148) false = box21991_13_gram24_left := by decide +kernel

private def box21991_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram24_run0 0 0 0 8 (163115051389148) true).map Grid.toRows)
private def box21991_13_gram24_right : Option (Grid 12) := box21991_13_gram24_rightRows.map Grid.ofRows
private theorem box21991_13_gram24_right_eq : splitChild? row21991Orientation.signs box21991_13_gram24_run0 0 0 0 8 (163115051389148) true = box21991_13_gram24_right := by decide +kernel

private def box21991_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram24_left.bind (run row21991Orientation.signs 32 0x906490a3a043607276424231403176b094a032a0a340431074ba40a94296a09421534351b4a094a092a0b490a9609460a640b087a0879083a273548143814081738032802180827098408130))).map Grid.toRows)
private def box21991_13_gram25_run0 : Option (Grid 12) := box21991_13_gram25_run0Rows.map Grid.ofRows
private theorem box21991_13_gram25_run0_eq : (box21991_13_gram24_left.bind (run row21991Orientation.signs 32 0x906490a3a043607276424231403176b094a032a0a340431074ba40a94296a09421534351b4a094a092a0b490a9609460a640b087a0879083a273548143814081738032802180827098408130)) = box21991_13_gram25_run0 := by decide +kernel

private def box21991_13_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram25_run0.bind (run row21991Orientation.signs 6 0x906490a3a043607276424231))).map Grid.toRows)
private def box21991_13_gram25_run32 : Option (Grid 12) := box21991_13_gram25_run32Rows.map Grid.ofRows
private theorem box21991_13_gram25_run32_eq : (box21991_13_gram25_run0.bind (run row21991Orientation.signs 6 0x906490a3a043607276424231)) = box21991_13_gram25_run32 := by decide +kernel

private theorem box21991_13_gram25_run : box21991_13_gram24_left.bind (run row21991Orientation.signs 38 0x906490a3a043607276424231403176b094a032a0a340431074ba40a94296a09421534351b4a094a092a0b490a9609460a640b087a0879083a273548143814081738032802180827098408130) = box21991_13_gram25_run32 :=
  run_from_eq row21991Orientation.signs 32 6 0x906490a3a043607276424231403176b094a032a0a340431074ba40a94296a09421534351b4a094a092a0b490a9609460a640b087a0879083a273548143814081738032802180827098408130 box21991_13_gram25_run0_eq (box21991_13_gram25_run32_eq)

def box21991_13_gram25 : Tree 12 := .close 38 0x906490a3a043607276424231403176b094a032a0a340431074ba40a94296a09421534351b4a094a092a0b490a9609460a640b087a0879083a273548143814081738032802180827098408130
private theorem box21991_13_gram25_checked : box21991_13_gram25.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram24_left = true :=
  Tree.checkToFrom_close_eq box21991_13_gram25_run (by decide +kernel)

private def box21991_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram24_right.bind (run row21991Orientation.signs 5 0xa27332a0a087a2737380))).map Grid.toRows)
private def box21991_13_gram26_run0 : Option (Grid 12) := box21991_13_gram26_run0Rows.map Grid.ofRows
private theorem box21991_13_gram26_run0_eq : (box21991_13_gram24_right.bind (run row21991Orientation.signs 5 0xa27332a0a087a2737380)) = box21991_13_gram26_run0 := by decide +kernel

private theorem box21991_13_gram26_run : box21991_13_gram24_right.bind (run row21991Orientation.signs 5 0xa27332a0a087a2737380) = box21991_13_gram26_run0 :=
  box21991_13_gram26_run0_eq

private def box21991_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram26_run0 0 0 0 7 (181945014225136) false).map Grid.toRows)
private def box21991_13_gram26_left : Option (Grid 12) := box21991_13_gram26_leftRows.map Grid.ofRows
private theorem box21991_13_gram26_left_eq : splitChild? row21991Orientation.signs box21991_13_gram26_run0 0 0 0 7 (181945014225136) false = box21991_13_gram26_left := by decide +kernel

private def box21991_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram26_run0 0 0 0 7 (181945014225136) true).map Grid.toRows)
private def box21991_13_gram26_right : Option (Grid 12) := box21991_13_gram26_rightRows.map Grid.ofRows
private theorem box21991_13_gram26_right_eq : splitChild? row21991Orientation.signs box21991_13_gram26_run0 0 0 0 7 (181945014225136) true = box21991_13_gram26_right := by decide +kernel

private def box21991_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram26_left.bind (run row21991Orientation.signs 16 0xb094b06490a3a9b0b4a094a0b690b4909460b087a08790a3a382607282703270))).map Grid.toRows)
private def box21991_13_gram27_run0 : Option (Grid 12) := box21991_13_gram27_run0Rows.map Grid.ofRows
private theorem box21991_13_gram27_run0_eq : (box21991_13_gram26_left.bind (run row21991Orientation.signs 16 0xb094b06490a3a9b0b4a094a0b690b4909460b087a08790a3a382607282703270)) = box21991_13_gram27_run0 := by decide +kernel

private theorem box21991_13_gram27_run : box21991_13_gram26_left.bind (run row21991Orientation.signs 16 0xb094b06490a3a9b0b4a094a0b690b4909460b087a08790a3a382607282703270) = box21991_13_gram27_run0 :=
  box21991_13_gram27_run0_eq

def box21991_13_gram27 : Tree 12 := .close 16 0xb094b06490a3a9b0b4a094a0b690b4909460b087a08790a3a382607282703270
private theorem box21991_13_gram27_checked : box21991_13_gram27.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box21991_13_gram27_run (by decide +kernel)

private def box21991_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram26_right.bind (run row21991Orientation.signs 32 0xa210219691a461a4a194a9b091b094a092a0a6909460b160a130913061a490a3a273a382a9b032a0b690a690a640a130b087a08790a3a273a3827380827032707320))).map Grid.toRows)
private def box21991_13_gram28_run0 : Option (Grid 12) := box21991_13_gram28_run0Rows.map Grid.ofRows
private theorem box21991_13_gram28_run0_eq : (box21991_13_gram26_right.bind (run row21991Orientation.signs 32 0xa210219691a461a4a194a9b091b094a092a0a6909460b160a130913061a490a3a273a382a9b032a0b690a690a640a130b087a08790a3a273a3827380827032707320)) = box21991_13_gram28_run0 := by decide +kernel

private def box21991_13_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram28_run0.bind (run row21991Orientation.signs 1 0xa210))).map Grid.toRows)
private def box21991_13_gram28_run32 : Option (Grid 12) := box21991_13_gram28_run32Rows.map Grid.ofRows
private theorem box21991_13_gram28_run32_eq : (box21991_13_gram28_run0.bind (run row21991Orientation.signs 1 0xa210)) = box21991_13_gram28_run32 := by decide +kernel

private theorem box21991_13_gram28_run : box21991_13_gram26_right.bind (run row21991Orientation.signs 33 0xa210219691a461a4a194a9b091b094a092a0a6909460b160a130913061a490a3a273a382a9b032a0b690a690a640a130b087a08790a3a273a3827380827032707320) = box21991_13_gram28_run32 :=
  run_from_eq row21991Orientation.signs 32 1 0xa210219691a461a4a194a9b091b094a092a0a6909460b160a130913061a490a3a273a382a9b032a0b690a690a640a130b087a08790a3a273a3827380827032707320 box21991_13_gram28_run0_eq (box21991_13_gram28_run32_eq)

def box21991_13_gram28 : Tree 12 := .close 33 0xa210219691a461a4a194a9b091b094a092a0a6909460b160a130913061a490a3a273a382a9b032a0b690a690a640a130b087a08790a3a273a3827380827032707320
private theorem box21991_13_gram28_checked : box21991_13_gram28.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box21991_13_gram28_run (by decide +kernel)

def box21991_13_gram26 : Tree 12 := .split 5 0xa27332a0a087a2737380 0 7 (181945014225136) box21991_13_gram27 box21991_13_gram28
private theorem box21991_13_gram26_checked : box21991_13_gram26.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram24_right = true :=
  Tree.checkToFrom_split_eq box21991_13_gram26_run box21991_13_gram26_left_eq box21991_13_gram26_right_eq box21991_13_gram27_checked box21991_13_gram28_checked

def box21991_13_gram24 : Tree 12 := .split 8 0x607276b0b6909460607276b0b690b087 0 8 (163115051389148) box21991_13_gram25 box21991_13_gram26
private theorem box21991_13_gram24_checked : box21991_13_gram24.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram23_left = true :=
  Tree.checkToFrom_split_eq box21991_13_gram24_run box21991_13_gram24_left_eq box21991_13_gram24_right_eq box21991_13_gram25_checked box21991_13_gram26_checked

private def box21991_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram23_right.bind (run row21991Orientation.signs 2 0xa0877320))).map Grid.toRows)
private def box21991_13_gram29_run0 : Option (Grid 12) := box21991_13_gram29_run0Rows.map Grid.ofRows
private theorem box21991_13_gram29_run0_eq : (box21991_13_gram23_right.bind (run row21991Orientation.signs 2 0xa0877320)) = box21991_13_gram29_run0 := by decide +kernel

private theorem box21991_13_gram29_run : box21991_13_gram23_right.bind (run row21991Orientation.signs 2 0xa0877320) = box21991_13_gram29_run0 :=
  box21991_13_gram29_run0_eq

private def box21991_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram29_run0 0 0 0 8 (163115051389148) false).map Grid.toRows)
private def box21991_13_gram29_left : Option (Grid 12) := box21991_13_gram29_leftRows.map Grid.ofRows
private theorem box21991_13_gram29_left_eq : splitChild? row21991Orientation.signs box21991_13_gram29_run0 0 0 0 8 (163115051389148) false = box21991_13_gram29_left := by decide +kernel

private def box21991_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram29_run0 0 0 0 8 (163115051389148) true).map Grid.toRows)
private def box21991_13_gram29_right : Option (Grid 12) := box21991_13_gram29_rightRows.map Grid.ofRows
private theorem box21991_13_gram29_right_eq : splitChild? row21991Orientation.signs box21991_13_gram29_run0 0 0 0 8 (163115051389148) true = box21991_13_gram29_right := by decide +kernel

private def box21991_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram29_left.bind (run row21991Orientation.signs 6 0x97b0b0879083408198a08130))).map Grid.toRows)
private def box21991_13_gram30_run0 : Option (Grid 12) := box21991_13_gram30_run0Rows.map Grid.ofRows
private theorem box21991_13_gram30_run0_eq : (box21991_13_gram29_left.bind (run row21991Orientation.signs 6 0x97b0b0879083408198a08130)) = box21991_13_gram30_run0 := by decide +kernel

private theorem box21991_13_gram30_run : box21991_13_gram29_left.bind (run row21991Orientation.signs 6 0x97b0b0879083408198a08130) = box21991_13_gram30_run0 :=
  box21991_13_gram30_run0_eq

private def box21991_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram30_run0 0 0 0 7 (200201285903382) false).map Grid.toRows)
private def box21991_13_gram30_left : Option (Grid 12) := box21991_13_gram30_leftRows.map Grid.ofRows
private theorem box21991_13_gram30_left_eq : splitChild? row21991Orientation.signs box21991_13_gram30_run0 0 0 0 7 (200201285903382) false = box21991_13_gram30_left := by decide +kernel

private def box21991_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram30_run0 0 0 0 7 (200201285903382) true).map Grid.toRows)
private def box21991_13_gram30_right : Option (Grid 12) := box21991_13_gram30_rightRows.map Grid.ofRows
private theorem box21991_13_gram30_right_eq : splitChild? row21991Orientation.signs box21991_13_gram30_run0 0 0 0 7 (200201285903382) true = box21991_13_gram30_right := by decide +kernel

private def box21991_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram30_left.bind (run row21991Orientation.signs 32 0x906490a360a240a2a382a04294a0a640a2404296409660a240b192a032a0b490b160a2404296b17561a4b4a094a092a0b690a6909460a640a1307130a3b8b387b087a087b375a27360727690738032808270))).map Grid.toRows)
private def box21991_13_gram31_run0 : Option (Grid 12) := box21991_13_gram31_run0Rows.map Grid.ofRows
private theorem box21991_13_gram31_run0_eq : (box21991_13_gram30_left.bind (run row21991Orientation.signs 32 0x906490a360a240a2a382a04294a0a640a2404296409660a240b192a032a0b490b160a2404296b17561a4b4a094a092a0b690a6909460a640a1307130a3b8b387b087a087b375a27360727690738032808270)) = box21991_13_gram31_run0 := by decide +kernel

private def box21991_13_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram31_run0.bind (run row21991Orientation.signs 9 0x906490a360a240a2a382a04294a0a640a240))).map Grid.toRows)
private def box21991_13_gram31_run32 : Option (Grid 12) := box21991_13_gram31_run32Rows.map Grid.ofRows
private theorem box21991_13_gram31_run32_eq : (box21991_13_gram31_run0.bind (run row21991Orientation.signs 9 0x906490a360a240a2a382a04294a0a640a240)) = box21991_13_gram31_run32 := by decide +kernel

private theorem box21991_13_gram31_run : box21991_13_gram30_left.bind (run row21991Orientation.signs 41 0x906490a360a240a2a382a04294a0a640a2404296409660a240b192a032a0b490b160a2404296b17561a4b4a094a092a0b690a6909460a640a1307130a3b8b387b087a087b375a27360727690738032808270) = box21991_13_gram31_run32 :=
  run_from_eq row21991Orientation.signs 32 9 0x906490a360a240a2a382a04294a0a640a2404296409660a240b192a032a0b490b160a2404296b17561a4b4a094a092a0b690a6909460a640a1307130a3b8b387b087a087b375a27360727690738032808270 box21991_13_gram31_run0_eq (box21991_13_gram31_run32_eq)

def box21991_13_gram31 : Tree 12 := .close 41 0x906490a360a240a2a382a04294a0a640a2404296409660a240b192a032a0b490b160a2404296b17561a4b4a094a092a0b690a6909460a640a1307130a3b8b387b087a087b375a27360727690738032808270
private theorem box21991_13_gram31_checked : box21991_13_gram31.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram30_left = true :=
  Tree.checkToFrom_close_eq box21991_13_gram31_run (by decide +kernel)

private def box21991_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram30_right.bind (run row21991Orientation.signs 32 0x21402130321042962196409692a390a360a2a382618286b140b186a0b4a094a092a032a0b49094609160a940a640a240213032104296218661a4916486b160b140b186a0b4a094a092a0b4909460a640a2402130b187a1874296b17561a486b140b191b061b0b4a094a092a032a0b690a690a1307130a3b871b8b387b187b087a087b375b175a27373803280827071307320))).map Grid.toRows)
private def box21991_13_gram32_run0 : Option (Grid 12) := box21991_13_gram32_run0Rows.map Grid.ofRows
private theorem box21991_13_gram32_run0_eq : (box21991_13_gram30_right.bind (run row21991Orientation.signs 32 0x21402130321042962196409692a390a360a2a382618286b140b186a0b4a094a092a032a0b49094609160a940a640a240213032104296218661a4916486b160b140b186a0b4a094a092a0b4909460a640a2402130b187a1874296b17561a486b140b191b061b0b4a094a092a032a0b690a690a1307130a3b871b8b387b187b087a087b375b175a27373803280827071307320)) = box21991_13_gram32_run0 := by decide +kernel

private def box21991_13_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram32_run0.bind (run row21991Orientation.signs 32 0x21402130321042962196409692a390a360a2a382618286b140b186a0b4a094a092a032a0b49094609160a940a640a240213032104296218661a4916486b160b140b186a0b4a094a092a0b4909460a640a240))).map Grid.toRows)
private def box21991_13_gram32_run32 : Option (Grid 12) := box21991_13_gram32_run32Rows.map Grid.ofRows
private theorem box21991_13_gram32_run32_eq : (box21991_13_gram32_run0.bind (run row21991Orientation.signs 32 0x21402130321042962196409692a390a360a2a382618286b140b186a0b4a094a092a032a0b49094609160a940a640a240213032104296218661a4916486b160b140b186a0b4a094a092a0b4909460a640a240)) = box21991_13_gram32_run32 := by decide +kernel

private def box21991_13_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram32_run32.bind (run row21991Orientation.signs 9 0x21402130321042962196409692a390a360a2))).map Grid.toRows)
private def box21991_13_gram32_run64 : Option (Grid 12) := box21991_13_gram32_run64Rows.map Grid.ofRows
private theorem box21991_13_gram32_run64_eq : (box21991_13_gram32_run32.bind (run row21991Orientation.signs 9 0x21402130321042962196409692a390a360a2)) = box21991_13_gram32_run64 := by decide +kernel

private theorem box21991_13_gram32_run : box21991_13_gram30_right.bind (run row21991Orientation.signs 73 0x21402130321042962196409692a390a360a2a382618286b140b186a0b4a094a092a032a0b49094609160a940a640a240213032104296218661a4916486b160b140b186a0b4a094a092a0b4909460a640a2402130b187a1874296b17561a486b140b191b061b0b4a094a092a032a0b690a690a1307130a3b871b8b387b187b087a087b375b175a27373803280827071307320) = box21991_13_gram32_run64 :=
  run_from_eq row21991Orientation.signs 32 41 0x21402130321042962196409692a390a360a2a382618286b140b186a0b4a094a092a032a0b49094609160a940a640a240213032104296218661a4916486b160b140b186a0b4a094a092a0b4909460a640a2402130b187a1874296b17561a486b140b191b061b0b4a094a092a032a0b690a690a1307130a3b871b8b387b187b087a087b375b175a27373803280827071307320 box21991_13_gram32_run0_eq (run_from_eq row21991Orientation.signs 32 9 0x21402130321042962196409692a390a360a2a382618286b140b186a0b4a094a092a032a0b49094609160a940a640a240213032104296218661a4916486b160b140b186a0b4a094a092a0b4909460a640a240 box21991_13_gram32_run32_eq (box21991_13_gram32_run64_eq))

def box21991_13_gram32 : Tree 12 := .close 73 0x21402130321042962196409692a390a360a2a382618286b140b186a0b4a094a092a032a0b49094609160a940a640a240213032104296218661a4916486b160b140b186a0b4a094a092a0b4909460a640a2402130b187a1874296b17561a486b140b191b061b0b4a094a092a032a0b690a690a1307130a3b871b8b387b187b087a087b375b175a27373803280827071307320
private theorem box21991_13_gram32_checked : box21991_13_gram32.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box21991_13_gram32_run (by decide +kernel)

def box21991_13_gram30 : Tree 12 := .split 6 0x97b0b0879083408198a08130 0 7 (200201285903382) box21991_13_gram31 box21991_13_gram32
private theorem box21991_13_gram30_checked : box21991_13_gram30.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram29_left = true :=
  Tree.checkToFrom_split_eq box21991_13_gram30_run box21991_13_gram30_left_eq box21991_13_gram30_right_eq box21991_13_gram31_checked box21991_13_gram32_checked

private def box21991_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram29_right.bind (run row21991Orientation.signs 6 0xb69090a3b087438173808130))).map Grid.toRows)
private def box21991_13_gram33_run0 : Option (Grid 12) := box21991_13_gram33_run0Rows.map Grid.ofRows
private theorem box21991_13_gram33_run0_eq : (box21991_13_gram29_right.bind (run row21991Orientation.signs 6 0xb69090a3b087438173808130)) = box21991_13_gram33_run0 := by decide +kernel

private theorem box21991_13_gram33_run : box21991_13_gram29_right.bind (run row21991Orientation.signs 6 0xb69090a3b087438173808130) = box21991_13_gram33_run0 :=
  box21991_13_gram33_run0_eq

private def box21991_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram33_run0 0 0 0 7 (200201285903382) false).map Grid.toRows)
private def box21991_13_gram33_left : Option (Grid 12) := box21991_13_gram33_leftRows.map Grid.ofRows
private theorem box21991_13_gram33_left_eq : splitChild? row21991Orientation.signs box21991_13_gram33_run0 0 0 0 7 (200201285903382) false = box21991_13_gram33_left := by decide +kernel

private def box21991_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram33_run0 0 0 0 7 (200201285903382) true).map Grid.toRows)
private def box21991_13_gram33_right : Option (Grid 12) := box21991_13_gram33_rightRows.map Grid.ofRows
private theorem box21991_13_gram33_right_eq : splitChild? row21991Orientation.signs box21991_13_gram33_run0 0 0 0 7 (200201285903382) true = box21991_13_gram33_right := by decide +kernel

private def box21991_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram33_left.bind (run row21991Orientation.signs 32 0x64316321432163a0619091609130213032104296219661a494a092a0a690a1906190a9609160a6402130321061a421a490a3a273a38242814031a9b091b061b032a0b690a690b160a13091302130429661a490a3a27343a2a382a9b092a032a0b690a690a1304296b17590a3a273a38294a092a032a0a387b087a087a273607276b07380827032707130))).map Grid.toRows)
private def box21991_13_gram34_run0 : Option (Grid 12) := box21991_13_gram34_run0Rows.map Grid.ofRows
private theorem box21991_13_gram34_run0_eq : (box21991_13_gram33_left.bind (run row21991Orientation.signs 32 0x64316321432163a0619091609130213032104296219661a494a092a0a690a1906190a9609160a6402130321061a421a490a3a273a38242814031a9b091b061b032a0b690a690b160a13091302130429661a490a3a27343a2a382a9b092a032a0b690a690a1304296b17590a3a273a38294a092a032a0a387b087a087a273607276b07380827032707130)) = box21991_13_gram34_run0 := by decide +kernel

private def box21991_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram34_run0.bind (run row21991Orientation.signs 32 0x64316321432163a0619091609130213032104296219661a494a092a0a690a1906190a9609160a6402130321061a421a490a3a273a38242814031a9b091b061b032a0b690a690b160a130))).map Grid.toRows)
private def box21991_13_gram34_run32 : Option (Grid 12) := box21991_13_gram34_run32Rows.map Grid.ofRows
private theorem box21991_13_gram34_run32_eq : (box21991_13_gram34_run0.bind (run row21991Orientation.signs 32 0x64316321432163a0619091609130213032104296219661a494a092a0a690a1906190a9609160a6402130321061a421a490a3a273a38242814031a9b091b061b032a0b690a690b160a130)) = box21991_13_gram34_run32 := by decide +kernel

private def box21991_13_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram34_run32.bind (run row21991Orientation.signs 5 0x64316321432163a06190))).map Grid.toRows)
private def box21991_13_gram34_run64 : Option (Grid 12) := box21991_13_gram34_run64Rows.map Grid.ofRows
private theorem box21991_13_gram34_run64_eq : (box21991_13_gram34_run32.bind (run row21991Orientation.signs 5 0x64316321432163a06190)) = box21991_13_gram34_run64 := by decide +kernel

private theorem box21991_13_gram34_run : box21991_13_gram33_left.bind (run row21991Orientation.signs 69 0x64316321432163a0619091609130213032104296219661a494a092a0a690a1906190a9609160a6402130321061a421a490a3a273a38242814031a9b091b061b032a0b690a690b160a13091302130429661a490a3a27343a2a382a9b092a032a0b690a690a1304296b17590a3a273a38294a092a032a0a387b087a087a273607276b07380827032707130) = box21991_13_gram34_run64 :=
  run_from_eq row21991Orientation.signs 32 37 0x64316321432163a0619091609130213032104296219661a494a092a0a690a1906190a9609160a6402130321061a421a490a3a273a38242814031a9b091b061b032a0b690a690b160a13091302130429661a490a3a27343a2a382a9b092a032a0b690a690a1304296b17590a3a273a38294a092a032a0a387b087a087a273607276b07380827032707130 box21991_13_gram34_run0_eq (run_from_eq row21991Orientation.signs 32 5 0x64316321432163a0619091609130213032104296219661a494a092a0a690a1906190a9609160a6402130321061a421a490a3a273a38242814031a9b091b061b032a0b690a690b160a130 box21991_13_gram34_run32_eq (box21991_13_gram34_run64_eq))

def box21991_13_gram34 : Tree 12 := .close 69 0x64316321432163a0619091609130213032104296219661a494a092a0a690a1906190a9609160a6402130321061a421a490a3a273a38242814031a9b091b061b032a0b690a690b160a13091302130429661a490a3a27343a2a382a9b092a032a0b690a690a1304296b17590a3a273a38294a092a032a0a387b087a087a273607276b07380827032707130
private theorem box21991_13_gram34_checked : box21991_13_gram34.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram33_left = true :=
  Tree.checkToFrom_close_eq box21991_13_gram34_run (by decide +kernel)

private def box21991_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram33_right.bind (run row21991Orientation.signs 32 0x43a24031429643a294a098b74296403197b094a043a24281403121304296a27343a294a092a032a0429690a3a27394a092a032a098a0a3b8b387b087a087b375b175a27373808270327071307320))).map Grid.toRows)
private def box21991_13_gram35_run0 : Option (Grid 12) := box21991_13_gram35_run0Rows.map Grid.ofRows
private theorem box21991_13_gram35_run0_eq : (box21991_13_gram33_right.bind (run row21991Orientation.signs 32 0x43a24031429643a294a098b74296403197b094a043a24281403121304296a27343a294a092a032a0429690a3a27394a092a032a098a0a3b8b387b087a087b375b175a27373808270327071307320)) = box21991_13_gram35_run0 := by decide +kernel

private def box21991_13_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram35_run0.bind (run row21991Orientation.signs 7 0x43a24031429643a294a098b74296))).map Grid.toRows)
private def box21991_13_gram35_run32 : Option (Grid 12) := box21991_13_gram35_run32Rows.map Grid.ofRows
private theorem box21991_13_gram35_run32_eq : (box21991_13_gram35_run0.bind (run row21991Orientation.signs 7 0x43a24031429643a294a098b74296)) = box21991_13_gram35_run32 := by decide +kernel

private theorem box21991_13_gram35_run : box21991_13_gram33_right.bind (run row21991Orientation.signs 39 0x43a24031429643a294a098b74296403197b094a043a24281403121304296a27343a294a092a032a0429690a3a27394a092a032a098a0a3b8b387b087a087b375b175a27373808270327071307320) = box21991_13_gram35_run32 :=
  run_from_eq row21991Orientation.signs 32 7 0x43a24031429643a294a098b74296403197b094a043a24281403121304296a27343a294a092a032a0429690a3a27394a092a032a098a0a3b8b387b087a087b375b175a27373808270327071307320 box21991_13_gram35_run0_eq (box21991_13_gram35_run32_eq)

private def box21991_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram35_run32 0 0 0 8 (170817446448041) false).map Grid.toRows)
private def box21991_13_gram35_left : Option (Grid 12) := box21991_13_gram35_leftRows.map Grid.ofRows
private theorem box21991_13_gram35_left_eq : splitChild? row21991Orientation.signs box21991_13_gram35_run32 0 0 0 8 (170817446448041) false = box21991_13_gram35_left := by decide +kernel

private def box21991_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram35_run32 0 0 0 8 (170817446448041) true).map Grid.toRows)
private def box21991_13_gram35_right : Option (Grid 12) := box21991_13_gram35_rightRows.map Grid.ofRows
private theorem box21991_13_gram35_right_eq : splitChild? row21991Orientation.signs box21991_13_gram35_run32 0 0 0 8 (170817446448041) true = box21991_13_gram35_right := by decide +kernel

private def box21991_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram35_left.bind (run row21991Orientation.signs 32 0xa083a382a342a04242814031432132a0a24021303210429621a492a3a27384a243a2a3824281403194a032a0a380a1302130a387a087429621a492a390a3a27343a243814281408194a032a0a38073808270a1308130))).map Grid.toRows)
private def box21991_13_gram36_run0 : Option (Grid 12) := box21991_13_gram36_run0Rows.map Grid.ofRows
private theorem box21991_13_gram36_run0_eq : (box21991_13_gram35_left.bind (run row21991Orientation.signs 32 0xa083a382a342a04242814031432132a0a24021303210429621a492a3a27384a243a2a3824281403194a032a0a380a1302130a387a087429621a492a390a3a27343a243814281408194a032a0a38073808270a1308130)) = box21991_13_gram36_run0 := by decide +kernel

private def box21991_13_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram36_run0.bind (run row21991Orientation.signs 11 0xa083a382a342a04242814031432132a0a24021303210))).map Grid.toRows)
private def box21991_13_gram36_run32 : Option (Grid 12) := box21991_13_gram36_run32Rows.map Grid.ofRows
private theorem box21991_13_gram36_run32_eq : (box21991_13_gram36_run0.bind (run row21991Orientation.signs 11 0xa083a382a342a04242814031432132a0a24021303210)) = box21991_13_gram36_run32 := by decide +kernel

private theorem box21991_13_gram36_run : box21991_13_gram35_left.bind (run row21991Orientation.signs 43 0xa083a382a342a04242814031432132a0a24021303210429621a492a3a27384a243a2a3824281403194a032a0a380a1302130a387a087429621a492a390a3a27343a243814281408194a032a0a38073808270a1308130) = box21991_13_gram36_run32 :=
  run_from_eq row21991Orientation.signs 32 11 0xa083a382a342a04242814031432132a0a24021303210429621a492a3a27384a243a2a3824281403194a032a0a380a1302130a387a087429621a492a390a3a27343a243814281408194a032a0a38073808270a1308130 box21991_13_gram36_run0_eq (box21991_13_gram36_run32_eq)

def box21991_13_gram36 : Tree 12 := .close 43 0xa083a382a342a04242814031432132a0a24021303210429621a492a3a27384a243a2a3824281403194a032a0a380a1302130a387a087429621a492a390a3a27343a243814281408194a032a0a38073808270a1308130
private theorem box21991_13_gram36_checked : box21991_13_gram36.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram35_left = true :=
  Tree.checkToFrom_close_eq box21991_13_gram36_run (by decide +kernel)

private def box21991_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram35_right.bind (run row21991Orientation.signs 32 0xa4324281a24182418421432132a0a240a130213032104296219661a492a3a27384a2a382428140314321a9b0a6b094b061b0b4a032a0b6909160a1302130a387a287b087a0874296b17561a421a492a390a39183a2739173a38275324381403161b094a032a0a690738082708230a1308130))).map Grid.toRows)
private def box21991_13_gram37_run0 : Option (Grid 12) := box21991_13_gram37_run0Rows.map Grid.ofRows
private theorem box21991_13_gram37_run0_eq : (box21991_13_gram35_right.bind (run row21991Orientation.signs 32 0xa4324281a24182418421432132a0a240a130213032104296219661a492a3a27384a2a382428140314321a9b0a6b094b061b0b4a032a0b6909160a1302130a387a287b087a0874296b17561a421a492a390a39183a2739173a38275324381403161b094a032a0a690738082708230a1308130)) = box21991_13_gram37_run0 := by decide +kernel

private def box21991_13_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram37_run0.bind (run row21991Orientation.signs 25 0xa4324281a24182418421432132a0a240a130213032104296219661a492a3a27384a2a382428140314321a9b0a6b094b061b0))).map Grid.toRows)
private def box21991_13_gram37_run32 : Option (Grid 12) := box21991_13_gram37_run32Rows.map Grid.ofRows
private theorem box21991_13_gram37_run32_eq : (box21991_13_gram37_run0.bind (run row21991Orientation.signs 25 0xa4324281a24182418421432132a0a240a130213032104296219661a492a3a27384a2a382428140314321a9b0a6b094b061b0)) = box21991_13_gram37_run32 := by decide +kernel

private theorem box21991_13_gram37_run : box21991_13_gram35_right.bind (run row21991Orientation.signs 57 0xa4324281a24182418421432132a0a240a130213032104296219661a492a3a27384a2a382428140314321a9b0a6b094b061b0b4a032a0b6909160a1302130a387a287b087a0874296b17561a421a492a390a39183a2739173a38275324381403161b094a032a0a690738082708230a1308130) = box21991_13_gram37_run32 :=
  run_from_eq row21991Orientation.signs 32 25 0xa4324281a24182418421432132a0a240a130213032104296219661a492a3a27384a2a382428140314321a9b0a6b094b061b0b4a032a0b6909160a1302130a387a287b087a0874296b17561a421a492a390a39183a2739173a38275324381403161b094a032a0a690738082708230a1308130 box21991_13_gram37_run0_eq (box21991_13_gram37_run32_eq)

def box21991_13_gram37 : Tree 12 := .close 57 0xa4324281a24182418421432132a0a240a130213032104296219661a492a3a27384a2a382428140314321a9b0a6b094b061b0b4a032a0b6909160a1302130a387a287b087a0874296b17561a421a492a390a39183a2739173a38275324381403161b094a032a0a690738082708230a1308130
private theorem box21991_13_gram37_checked : box21991_13_gram37.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram35_right = true :=
  Tree.checkToFrom_close_eq box21991_13_gram37_run (by decide +kernel)

def box21991_13_gram35 : Tree 12 := .split 39 0x43a24031429643a294a098b74296403197b094a043a24281403121304296a27343a294a092a032a0429690a3a27394a092a032a098a0a3b8b387b087a087b375b175a27373808270327071307320 0 8 (170817446448041) box21991_13_gram36 box21991_13_gram37
private theorem box21991_13_gram35_checked : box21991_13_gram35.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram33_right = true :=
  Tree.checkToFrom_split_eq box21991_13_gram35_run box21991_13_gram35_left_eq box21991_13_gram35_right_eq box21991_13_gram36_checked box21991_13_gram37_checked

def box21991_13_gram33 : Tree 12 := .split 6 0xb69090a3b087438173808130 0 7 (200201285903382) box21991_13_gram34 box21991_13_gram35
private theorem box21991_13_gram33_checked : box21991_13_gram33.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram29_right = true :=
  Tree.checkToFrom_split_eq box21991_13_gram33_run box21991_13_gram33_left_eq box21991_13_gram33_right_eq box21991_13_gram34_checked box21991_13_gram35_checked

def box21991_13_gram29 : Tree 12 := .split 2 0xa0877320 0 8 (163115051389148) box21991_13_gram30 box21991_13_gram33
private theorem box21991_13_gram29_checked : box21991_13_gram29.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram23_right = true :=
  Tree.checkToFrom_split_eq box21991_13_gram29_run box21991_13_gram29_left_eq box21991_13_gram29_right_eq box21991_13_gram30_checked box21991_13_gram33_checked

def box21991_13_gram23 : Tree 12 := .split 3 0x90a3a087b083 0 7 (191073150064259) box21991_13_gram24 box21991_13_gram29
private theorem box21991_13_gram23_checked : box21991_13_gram23.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box21991_13_gram23_run box21991_13_gram23_left_eq box21991_13_gram23_right_eq box21991_13_gram24_checked box21991_13_gram29_checked

private def box21991_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram22_right.bind (run row21991Orientation.signs 13 0x321082a7a287b6402130321082a7a287b0872185b08382308130))).map Grid.toRows)
private def box21991_13_gram38_run0 : Option (Grid 12) := box21991_13_gram38_run0Rows.map Grid.ofRows
private theorem box21991_13_gram38_run0_eq : (box21991_13_gram22_right.bind (run row21991Orientation.signs 13 0x321082a7a287b6402130321082a7a287b0872185b08382308130)) = box21991_13_gram38_run0 := by decide +kernel

private theorem box21991_13_gram38_run : box21991_13_gram22_right.bind (run row21991Orientation.signs 13 0x321082a7a287b6402130321082a7a287b0872185b08382308130) = box21991_13_gram38_run0 :=
  box21991_13_gram38_run0_eq

private def box21991_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram38_run0 0 0 0 7 (191073150064259) false).map Grid.toRows)
private def box21991_13_gram38_left : Option (Grid 12) := box21991_13_gram38_leftRows.map Grid.ofRows
private theorem box21991_13_gram38_left_eq : splitChild? row21991Orientation.signs box21991_13_gram38_run0 0 0 0 7 (191073150064259) false = box21991_13_gram38_left := by decide +kernel

private def box21991_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram38_run0 0 0 0 7 (191073150064259) true).map Grid.toRows)
private def box21991_13_gram38_right : Option (Grid 12) := box21991_13_gram38_rightRows.map Grid.ofRows
private theorem box21991_13_gram38_right_eq : splitChild? row21991Orientation.signs box21991_13_gram38_run0 0 0 0 7 (191073150064259) true = box21991_13_gram38_right := by decide +kernel

private def box21991_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram38_left.bind (run row21991Orientation.signs 7 0x946090a3607276b0b690b087a087))).map Grid.toRows)
private def box21991_13_gram39_run0 : Option (Grid 12) := box21991_13_gram39_run0Rows.map Grid.ofRows
private theorem box21991_13_gram39_run0_eq : (box21991_13_gram38_left.bind (run row21991Orientation.signs 7 0x946090a3607276b0b690b087a087)) = box21991_13_gram39_run0 := by decide +kernel

private theorem box21991_13_gram39_run : box21991_13_gram38_left.bind (run row21991Orientation.signs 7 0x946090a3607276b0b690b087a087) = box21991_13_gram39_run0 :=
  box21991_13_gram39_run0_eq

private def box21991_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram39_run0 0 0 0 8 (193924631624720) false).map Grid.toRows)
private def box21991_13_gram39_left : Option (Grid 12) := box21991_13_gram39_leftRows.map Grid.ofRows
private theorem box21991_13_gram39_left_eq : splitChild? row21991Orientation.signs box21991_13_gram39_run0 0 0 0 8 (193924631624720) false = box21991_13_gram39_left := by decide +kernel

private def box21991_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram39_run0 0 0 0 8 (193924631624720) true).map Grid.toRows)
private def box21991_13_gram39_right : Option (Grid 12) := box21991_13_gram39_rightRows.map Grid.ofRows
private theorem box21991_13_gram39_right_eq : splitChild? row21991Orientation.signs box21991_13_gram39_run0 0 0 0 8 (193924631624720) true = box21991_13_gram39_right := by decide +kernel

private def box21991_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram39_left.bind (run row21991Orientation.signs 23 0x74ba9183b490946098b7429690a39762a9b097b091b094a092a0984090a3a9b0b4a032a0a287b087a08782708130))).map Grid.toRows)
private def box21991_13_gram40_run0 : Option (Grid 12) := box21991_13_gram40_run0Rows.map Grid.ofRows
private theorem box21991_13_gram40_run0_eq : (box21991_13_gram39_left.bind (run row21991Orientation.signs 23 0x74ba9183b490946098b7429690a39762a9b097b091b094a092a0984090a3a9b0b4a032a0a287b087a08782708130)) = box21991_13_gram40_run0 := by decide +kernel

private theorem box21991_13_gram40_run : box21991_13_gram39_left.bind (run row21991Orientation.signs 23 0x74ba9183b490946098b7429690a39762a9b097b091b094a092a0984090a3a9b0b4a032a0a287b087a08782708130) = box21991_13_gram40_run0 :=
  box21991_13_gram40_run0_eq

private def box21991_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram40_run0 0 0 0 7 (181945014225136) false).map Grid.toRows)
private def box21991_13_gram40_left : Option (Grid 12) := box21991_13_gram40_leftRows.map Grid.ofRows
private theorem box21991_13_gram40_left_eq : splitChild? row21991Orientation.signs box21991_13_gram40_run0 0 0 0 7 (181945014225136) false = box21991_13_gram40_left := by decide +kernel

private def box21991_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram40_run0 0 0 0 7 (181945014225136) true).map Grid.toRows)
private def box21991_13_gram40_right : Option (Grid 12) := box21991_13_gram40_rightRows.map Grid.ofRows
private theorem box21991_13_gram40_right_eq : splitChild? row21991Orientation.signs box21991_13_gram40_run0 0 0 0 7 (181945014225136) true = box21991_13_gram40_right := by decide +kernel

private def box21991_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram40_left.bind (run row21991Orientation.signs 16 0x906490a34031a9b094b0b4a0431040b7b087a08790a343a2a382607274b08270))).map Grid.toRows)
private def box21991_13_gram41_run0 : Option (Grid 12) := box21991_13_gram41_run0Rows.map Grid.ofRows
private theorem box21991_13_gram41_run0_eq : (box21991_13_gram40_left.bind (run row21991Orientation.signs 16 0x906490a34031a9b094b0b4a0431040b7b087a08790a343a2a382607274b08270)) = box21991_13_gram41_run0 := by decide +kernel

private theorem box21991_13_gram41_run : box21991_13_gram40_left.bind (run row21991Orientation.signs 16 0x906490a34031a9b094b0b4a0431040b7b087a08790a343a2a382607274b08270) = box21991_13_gram41_run0 :=
  box21991_13_gram41_run0_eq

def box21991_13_gram41 : Tree 12 := .close 16 0x906490a34031a9b094b0b4a0431040b7b087a08790a343a2a382607274b08270
private theorem box21991_13_gram41_checked : box21991_13_gram41.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram40_left = true :=
  Tree.checkToFrom_close_eq box21991_13_gram41_run (by decide +kernel)

private def box21991_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram40_right.bind (run row21991Orientation.signs 23 0x3120219691a461a4a19492a3a382a9b0a6b094b0b4a092a032a0b6909460a640a130a287b087a08790a3a3828270))).map Grid.toRows)
private def box21991_13_gram42_run0 : Option (Grid 12) := box21991_13_gram42_run0Rows.map Grid.ofRows
private theorem box21991_13_gram42_run0_eq : (box21991_13_gram40_right.bind (run row21991Orientation.signs 23 0x3120219691a461a4a19492a3a382a9b0a6b094b0b4a092a032a0b6909460a640a130a287b087a08790a3a3828270)) = box21991_13_gram42_run0 := by decide +kernel

private theorem box21991_13_gram42_run : box21991_13_gram40_right.bind (run row21991Orientation.signs 23 0x3120219691a461a4a19492a3a382a9b0a6b094b0b4a092a032a0b6909460a640a130a287b087a08790a3a3828270) = box21991_13_gram42_run0 :=
  box21991_13_gram42_run0_eq

def box21991_13_gram42 : Tree 12 := .close 23 0x3120219691a461a4a19492a3a382a9b0a6b094b0b4a092a032a0b6909460a640a130a287b087a08790a3a3828270
private theorem box21991_13_gram42_checked : box21991_13_gram42.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram40_right = true :=
  Tree.checkToFrom_close_eq box21991_13_gram42_run (by decide +kernel)

def box21991_13_gram40 : Tree 12 := .split 23 0x74ba9183b490946098b7429690a39762a9b097b091b094a092a0984090a3a9b0b4a032a0a287b087a08782708130 0 7 (181945014225136) box21991_13_gram41 box21991_13_gram42
private theorem box21991_13_gram40_checked : box21991_13_gram40.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram39_left = true :=
  Tree.checkToFrom_split_eq box21991_13_gram40_run box21991_13_gram40_left_eq box21991_13_gram40_right_eq box21991_13_gram41_checked box21991_13_gram42_checked

private def box21991_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram39_right.bind (run row21991Orientation.signs 32 0x61b7b1a771b6b17571a461a4a16475327491b671b6909460916071203210a6b7a1b761b7b097b18774b671b62185b17561a490a3a382607297627532a132a9b097b0a6b076b094b0b69021307120321074ba85b782a7a287b1877185218592a390a3a38260727532a9b076b091b0b4a0b690b49021307120321085b782a7a287b087a08721857532738082308130))).map Grid.toRows)
private def box21991_13_gram43_run0 : Option (Grid 12) := box21991_13_gram43_run0Rows.map Grid.ofRows
private theorem box21991_13_gram43_run0_eq : (box21991_13_gram39_right.bind (run row21991Orientation.signs 32 0x61b7b1a771b6b17571a461a4a16475327491b671b6909460916071203210a6b7a1b761b7b097b18774b671b62185b17561a490a3a382607297627532a132a9b097b0a6b076b094b0b69021307120321074ba85b782a7a287b1877185218592a390a3a38260727532a9b076b091b0b4a0b690b49021307120321085b782a7a287b087a08721857532738082308130)) = box21991_13_gram43_run0 := by decide +kernel

private def box21991_13_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram43_run0.bind (run row21991Orientation.signs 32 0x61b7b1a771b6b17571a461a4a16475327491b671b6909460916071203210a6b7a1b761b7b097b18774b671b62185b17561a490a3a382607297627532a132a9b097b0a6b076b094b0b69021307120))).map Grid.toRows)
private def box21991_13_gram43_run32 : Option (Grid 12) := box21991_13_gram43_run32Rows.map Grid.ofRows
private theorem box21991_13_gram43_run32_eq : (box21991_13_gram43_run0.bind (run row21991Orientation.signs 32 0x61b7b1a771b6b17571a461a4a16475327491b671b6909460916071203210a6b7a1b761b7b097b18774b671b62185b17561a490a3a382607297627532a132a9b097b0a6b076b094b0b69021307120)) = box21991_13_gram43_run32 := by decide +kernel

private def box21991_13_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram43_run32.bind (run row21991Orientation.signs 7 0x61b7b1a771b6b17571a461a4a164))).map Grid.toRows)
private def box21991_13_gram43_run64 : Option (Grid 12) := box21991_13_gram43_run64Rows.map Grid.ofRows
private theorem box21991_13_gram43_run64_eq : (box21991_13_gram43_run32.bind (run row21991Orientation.signs 7 0x61b7b1a771b6b17571a461a4a164)) = box21991_13_gram43_run64 := by decide +kernel

private theorem box21991_13_gram43_run : box21991_13_gram39_right.bind (run row21991Orientation.signs 71 0x61b7b1a771b6b17571a461a4a16475327491b671b6909460916071203210a6b7a1b761b7b097b18774b671b62185b17561a490a3a382607297627532a132a9b097b0a6b076b094b0b69021307120321074ba85b782a7a287b1877185218592a390a3a38260727532a9b076b091b0b4a0b690b49021307120321085b782a7a287b087a08721857532738082308130) = box21991_13_gram43_run64 :=
  run_from_eq row21991Orientation.signs 32 39 0x61b7b1a771b6b17571a461a4a16475327491b671b6909460916071203210a6b7a1b761b7b097b18774b671b62185b17561a490a3a382607297627532a132a9b097b0a6b076b094b0b69021307120321074ba85b782a7a287b1877185218592a390a3a38260727532a9b076b091b0b4a0b690b49021307120321085b782a7a287b087a08721857532738082308130 box21991_13_gram43_run0_eq (run_from_eq row21991Orientation.signs 32 7 0x61b7b1a771b6b17571a461a4a16475327491b671b6909460916071203210a6b7a1b761b7b097b18774b671b62185b17561a490a3a382607297627532a132a9b097b0a6b076b094b0b69021307120 box21991_13_gram43_run32_eq (box21991_13_gram43_run64_eq))

def box21991_13_gram43 : Tree 12 := .close 71 0x61b7b1a771b6b17571a461a4a16475327491b671b6909460916071203210a6b7a1b761b7b097b18774b671b62185b17561a490a3a382607297627532a132a9b097b0a6b076b094b0b69021307120321074ba85b782a7a287b1877185218592a390a3a38260727532a9b076b091b0b4a0b690b49021307120321085b782a7a287b087a08721857532738082308130
private theorem box21991_13_gram43_checked : box21991_13_gram43.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram39_right = true :=
  Tree.checkToFrom_close_eq box21991_13_gram43_run (by decide +kernel)

def box21991_13_gram39 : Tree 12 := .split 7 0x946090a3607276b0b690b087a087 0 8 (193924631624720) box21991_13_gram40 box21991_13_gram43
private theorem box21991_13_gram39_checked : box21991_13_gram39.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram38_left = true :=
  Tree.checkToFrom_split_eq box21991_13_gram39_run box21991_13_gram39_left_eq box21991_13_gram39_right_eq box21991_13_gram40_checked box21991_13_gram43_checked

private def box21991_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram38_right.bind (run row21991Orientation.signs 1 0x7320))).map Grid.toRows)
private def box21991_13_gram44_run0 : Option (Grid 12) := box21991_13_gram44_run0Rows.map Grid.ofRows
private theorem box21991_13_gram44_run0_eq : (box21991_13_gram38_right.bind (run row21991Orientation.signs 1 0x7320)) = box21991_13_gram44_run0 := by decide +kernel

private theorem box21991_13_gram44_run : box21991_13_gram38_right.bind (run row21991Orientation.signs 1 0x7320) = box21991_13_gram44_run0 :=
  box21991_13_gram44_run0_eq

private def box21991_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram44_run0 0 0 0 8 (193924631624720) false).map Grid.toRows)
private def box21991_13_gram44_left : Option (Grid 12) := box21991_13_gram44_leftRows.map Grid.ofRows
private theorem box21991_13_gram44_left_eq : splitChild? row21991Orientation.signs box21991_13_gram44_run0 0 0 0 8 (193924631624720) false = box21991_13_gram44_left := by decide +kernel

private def box21991_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram44_run0 0 0 0 8 (193924631624720) true).map Grid.toRows)
private def box21991_13_gram44_right : Option (Grid 12) := box21991_13_gram44_rightRows.map Grid.ofRows
private theorem box21991_13_gram44_right_eq : splitChild? row21991Orientation.signs box21991_13_gram44_run0 0 0 0 8 (193924631624720) true = box21991_13_gram44_right := by decide +kernel

private def box21991_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram44_left.bind (run row21991Orientation.signs 15 0x429692a332a02130a38294a032a090a3a38232a0a287a087a38282708130))).map Grid.toRows)
private def box21991_13_gram45_run0 : Option (Grid 12) := box21991_13_gram45_run0Rows.map Grid.ofRows
private theorem box21991_13_gram45_run0_eq : (box21991_13_gram44_left.bind (run row21991Orientation.signs 15 0x429692a332a02130a38294a032a090a3a38232a0a287a087a38282708130)) = box21991_13_gram45_run0 := by decide +kernel

private theorem box21991_13_gram45_run : box21991_13_gram44_left.bind (run row21991Orientation.signs 15 0x429692a332a02130a38294a032a090a3a38232a0a287a087a38282708130) = box21991_13_gram45_run0 :=
  box21991_13_gram45_run0_eq

private def box21991_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram45_run0 0 0 0 7 (200201285903382) false).map Grid.toRows)
private def box21991_13_gram45_left : Option (Grid 12) := box21991_13_gram45_leftRows.map Grid.ofRows
private theorem box21991_13_gram45_left_eq : splitChild? row21991Orientation.signs box21991_13_gram45_run0 0 0 0 7 (200201285903382) false = box21991_13_gram45_left := by decide +kernel

private def box21991_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram45_run0 0 0 0 7 (200201285903382) true).map Grid.toRows)
private def box21991_13_gram45_right : Option (Grid 12) := box21991_13_gram45_rightRows.map Grid.ofRows
private theorem box21991_13_gram45_right_eq : splitChild? row21991Orientation.signs box21991_13_gram45_run0 0 0 0 7 (200201285903382) true = box21991_13_gram45_right := by decide +kernel

private def box21991_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram45_left.bind (run row21991Orientation.signs 32 0x216021303210219661a460a492a3914343a2a3826172a342428140314321a9b0a6b076b032a0b6909460a1302130429692a390a343a2a38260724031a9b076b094b0b4a032a0b6907130a287b087a087429692a390a343a2a382428173808270))).map Grid.toRows)
private def box21991_13_gram46_run0 : Option (Grid 12) := box21991_13_gram46_run0Rows.map Grid.ofRows
private theorem box21991_13_gram46_run0_eq : (box21991_13_gram45_left.bind (run row21991Orientation.signs 32 0x216021303210219661a460a492a3914343a2a3826172a342428140314321a9b0a6b076b032a0b6909460a1302130429692a390a343a2a38260724031a9b076b094b0b4a032a0b6907130a287b087a087429692a390a343a2a382428173808270)) = box21991_13_gram46_run0 := by decide +kernel

private def box21991_13_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram46_run0.bind (run row21991Orientation.signs 16 0x216021303210219661a460a492a3914343a2a3826172a342428140314321a9b0))).map Grid.toRows)
private def box21991_13_gram46_run32 : Option (Grid 12) := box21991_13_gram46_run32Rows.map Grid.ofRows
private theorem box21991_13_gram46_run32_eq : (box21991_13_gram46_run0.bind (run row21991Orientation.signs 16 0x216021303210219661a460a492a3914343a2a3826172a342428140314321a9b0)) = box21991_13_gram46_run32 := by decide +kernel

private theorem box21991_13_gram46_run : box21991_13_gram45_left.bind (run row21991Orientation.signs 48 0x216021303210219661a460a492a3914343a2a3826172a342428140314321a9b0a6b076b032a0b6909460a1302130429692a390a343a2a38260724031a9b076b094b0b4a032a0b6907130a287b087a087429692a390a343a2a382428173808270) = box21991_13_gram46_run32 :=
  run_from_eq row21991Orientation.signs 32 16 0x216021303210219661a460a492a3914343a2a3826172a342428140314321a9b0a6b076b032a0b6909460a1302130429692a390a343a2a38260724031a9b076b094b0b4a032a0b6907130a287b087a087429692a390a343a2a382428173808270 box21991_13_gram46_run0_eq (box21991_13_gram46_run32_eq)

def box21991_13_gram46 : Tree 12 := .close 48 0x216021303210219661a460a492a3914343a2a3826172a342428140314321a9b0a6b076b032a0b6909460a1302130429692a390a343a2a38260724031a9b076b094b0b4a032a0b6907130a287b087a087429692a390a343a2a382428173808270
private theorem box21991_13_gram46_checked : box21991_13_gram46.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram45_left = true :=
  Tree.checkToFrom_close_eq box21991_13_gram46_run (by decide +kernel)

private def box21991_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram45_right.bind (run row21991Orientation.signs 32 0xa783a3424231432132a02130429621a492a343a2a382a1324231a9b094b0b4a032a021304296218592a390a343a2a3824031a9b094b0b4a032a0a387a287b087a08790a343a2a3824281738082707320))).map Grid.toRows)
private def box21991_13_gram47_run0 : Option (Grid 12) := box21991_13_gram47_run0Rows.map Grid.ofRows
private theorem box21991_13_gram47_run0_eq : (box21991_13_gram45_right.bind (run row21991Orientation.signs 32 0xa783a3424231432132a02130429621a492a343a2a382a1324231a9b094b0b4a032a021304296218592a390a343a2a3824031a9b094b0b4a032a0a387a287b087a08790a343a2a3824281738082707320)) = box21991_13_gram47_run0 := by decide +kernel

private def box21991_13_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram47_run0.bind (run row21991Orientation.signs 8 0xa783a3424231432132a02130429621a4))).map Grid.toRows)
private def box21991_13_gram47_run32 : Option (Grid 12) := box21991_13_gram47_run32Rows.map Grid.ofRows
private theorem box21991_13_gram47_run32_eq : (box21991_13_gram47_run0.bind (run row21991Orientation.signs 8 0xa783a3424231432132a02130429621a4)) = box21991_13_gram47_run32 := by decide +kernel

private theorem box21991_13_gram47_run : box21991_13_gram45_right.bind (run row21991Orientation.signs 40 0xa783a3424231432132a02130429621a492a343a2a382a1324231a9b094b0b4a032a021304296218592a390a343a2a3824031a9b094b0b4a032a0a387a287b087a08790a343a2a3824281738082707320) = box21991_13_gram47_run32 :=
  run_from_eq row21991Orientation.signs 32 8 0xa783a3424231432132a02130429621a492a343a2a382a1324231a9b094b0b4a032a021304296218592a390a343a2a3824031a9b094b0b4a032a0a387a287b087a08790a343a2a3824281738082707320 box21991_13_gram47_run0_eq (box21991_13_gram47_run32_eq)

def box21991_13_gram47 : Tree 12 := .close 40 0xa783a3424231432132a02130429621a492a343a2a382a1324231a9b094b0b4a032a021304296218592a390a343a2a3824031a9b094b0b4a032a0a387a287b087a08790a343a2a3824281738082707320
private theorem box21991_13_gram47_checked : box21991_13_gram47.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram45_right = true :=
  Tree.checkToFrom_close_eq box21991_13_gram47_run (by decide +kernel)

def box21991_13_gram45 : Tree 12 := .split 15 0x429692a332a02130a38294a032a090a3a38232a0a287a087a38282708130 0 7 (200201285903382) box21991_13_gram46 box21991_13_gram47
private theorem box21991_13_gram45_checked : box21991_13_gram45.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram44_left = true :=
  Tree.checkToFrom_split_eq box21991_13_gram45_run box21991_13_gram45_left_eq box21991_13_gram45_right_eq box21991_13_gram46_checked box21991_13_gram47_checked

private def box21991_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram44_right.bind (run row21991Orientation.signs 5 0x31203287218582308130))).map Grid.toRows)
private def box21991_13_gram48_run0 : Option (Grid 12) := box21991_13_gram48_run0Rows.map Grid.ofRows
private theorem box21991_13_gram48_run0_eq : (box21991_13_gram44_right.bind (run row21991Orientation.signs 5 0x31203287218582308130)) = box21991_13_gram48_run0 := by decide +kernel

private theorem box21991_13_gram48_run : box21991_13_gram44_right.bind (run row21991Orientation.signs 5 0x31203287218582308130) = box21991_13_gram48_run0 :=
  box21991_13_gram48_run0_eq

def box21991_13_gram48 : Tree 12 := .close 5 0x31203287218582308130
private theorem box21991_13_gram48_checked : box21991_13_gram48.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram44_right = true :=
  Tree.checkToFrom_close_eq box21991_13_gram48_run (by decide +kernel)

def box21991_13_gram44 : Tree 12 := .split 1 0x7320 0 8 (193924631624720) box21991_13_gram45 box21991_13_gram48
private theorem box21991_13_gram44_checked : box21991_13_gram44.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram38_right = true :=
  Tree.checkToFrom_split_eq box21991_13_gram44_run box21991_13_gram44_left_eq box21991_13_gram44_right_eq box21991_13_gram45_checked box21991_13_gram48_checked

def box21991_13_gram38 : Tree 12 := .split 13 0x321082a7a287b6402130321082a7a287b0872185b08382308130 0 7 (191073150064259) box21991_13_gram39 box21991_13_gram44
private theorem box21991_13_gram38_checked : box21991_13_gram38.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box21991_13_gram38_run box21991_13_gram38_left_eq box21991_13_gram38_right_eq box21991_13_gram39_checked box21991_13_gram44_checked

def box21991_13_gram22 : Tree 12 := .split 0 0x0 0 8 (178519841506934) box21991_13_gram23 box21991_13_gram38
theorem box21991_13_gram22_checked : box21991_13_gram22.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box21991_13_gram22_run box21991_13_gram22_left_eq box21991_13_gram22_right_eq box21991_13_gram23_checked box21991_13_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
