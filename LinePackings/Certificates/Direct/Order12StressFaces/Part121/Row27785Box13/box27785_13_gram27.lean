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
private def box27785_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram26_left.bind (run row27785Orientation.signs 7 0xb490b083b043b384b08380436481))).map Grid.toRows)
private def box27785_13_gram27_run0 : Option (Grid 12) := box27785_13_gram27_run0Rows.map Grid.ofRows
private theorem box27785_13_gram27_run0_eq : (box27785_13_gram26_left.bind (run row27785Orientation.signs 7 0xb490b083b043b384b08380436481)) = box27785_13_gram27_run0 := by decide +kernel

private theorem box27785_13_gram27_run : box27785_13_gram26_left.bind (run row27785Orientation.signs 7 0xb490b083b043b384b08380436481) = box27785_13_gram27_run0 :=
  box27785_13_gram27_run0_eq

private def box27785_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram27_run0 0 0 3 4 (106609948696894) false).map Grid.toRows)
private def box27785_13_gram27_left : Option (Grid 12) := box27785_13_gram27_leftRows.map Grid.ofRows
private theorem box27785_13_gram27_left_eq : splitChild? row27785Orientation.signs box27785_13_gram27_run0 0 0 3 4 (106609948696894) false = box27785_13_gram27_left := by decide +kernel

private def box27785_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram27_run0 0 0 3 4 (106609948696894) true).map Grid.toRows)
private def box27785_13_gram27_right : Option (Grid 12) := box27785_13_gram27_rightRows.map Grid.ofRows
private theorem box27785_13_gram27_right_eq : splitChild? row27785Orientation.signs box27785_13_gram27_run0 0 0 3 4 (106609948696894) true = box27785_13_gram27_right := by decide +kernel

private def box27785_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram27_left.bind (run row27785Orientation.signs 9 0x97b4504354a39143b0439043804354314031))).map Grid.toRows)
private def box27785_13_gram28_run0 : Option (Grid 12) := box27785_13_gram28_run0Rows.map Grid.ofRows
private theorem box27785_13_gram28_run0_eq : (box27785_13_gram27_left.bind (run row27785Orientation.signs 9 0x97b4504354a39143b0439043804354314031)) = box27785_13_gram28_run0 := by decide +kernel

private theorem box27785_13_gram28_run : box27785_13_gram27_left.bind (run row27785Orientation.signs 9 0x97b4504354a39143b0439043804354314031) = box27785_13_gram28_run0 :=
  box27785_13_gram28_run0_eq

private def box27785_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram28_run0 0 0 4 8 (-98982568175426) false).map Grid.toRows)
private def box27785_13_gram28_left : Option (Grid 12) := box27785_13_gram28_leftRows.map Grid.ofRows
private theorem box27785_13_gram28_left_eq : splitChild? row27785Orientation.signs box27785_13_gram28_run0 0 0 4 8 (-98982568175426) false = box27785_13_gram28_left := by decide +kernel

private def box27785_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram28_run0 0 0 4 8 (-98982568175426) true).map Grid.toRows)
private def box27785_13_gram28_right : Option (Grid 12) := box27785_13_gram28_rightRows.map Grid.ofRows
private theorem box27785_13_gram28_right_eq : splitChild? row27785Orientation.signs box27785_13_gram28_run0 0 0 4 8 (-98982568175426) true = box27785_13_gram28_right := by decide +kernel

private def box27785_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram28_left.bind (run row27785Orientation.signs 26 0x64b770a4a043a3b8b7a8ba40a043a3b8ba84ba74a051b490b7a861b7ba84a184ba74b083b490a197a784b384b184b08480436481))).map Grid.toRows)
private def box27785_13_gram29_run0 : Option (Grid 12) := box27785_13_gram29_run0Rows.map Grid.ofRows
private theorem box27785_13_gram29_run0_eq : (box27785_13_gram28_left.bind (run row27785Orientation.signs 26 0x64b770a4a043a3b8b7a8ba40a043a3b8ba84ba74a051b490b7a861b7ba84a184ba74b083b490a197a784b384b184b08480436481)) = box27785_13_gram29_run0 := by decide +kernel

private theorem box27785_13_gram29_run : box27785_13_gram28_left.bind (run row27785Orientation.signs 26 0x64b770a4a043a3b8b7a8ba40a043a3b8ba84ba74a051b490b7a861b7ba84a184ba74b083b490a197a784b384b184b08480436481) = box27785_13_gram29_run0 :=
  box27785_13_gram29_run0_eq

private def box27785_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram29_run0 0 0 3 4 (97277583275006) false).map Grid.toRows)
private def box27785_13_gram29_left : Option (Grid 12) := box27785_13_gram29_leftRows.map Grid.ofRows
private theorem box27785_13_gram29_left_eq : splitChild? row27785Orientation.signs box27785_13_gram29_run0 0 0 3 4 (97277583275006) false = box27785_13_gram29_left := by decide +kernel

private def box27785_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram29_run0 0 0 3 4 (97277583275006) true).map Grid.toRows)
private def box27785_13_gram29_right : Option (Grid 12) := box27785_13_gram29_rightRows.map Grid.ofRows
private theorem box27785_13_gram29_right_eq : splitChild? row27785Orientation.signs box27785_13_gram29_run0 0 0 3 4 (97277583275006) true = box27785_13_gram29_right := by decide +kernel

private def box27785_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram29_left.bind (run row27785Orientation.signs 17 0x706276b16175762060b475a471a470a454a3b193a1439143b043a043607254314031))).map Grid.toRows)
private def box27785_13_gram30_run0 : Option (Grid 12) := box27785_13_gram30_run0Rows.map Grid.ofRows
private theorem box27785_13_gram30_run0_eq : (box27785_13_gram29_left.bind (run row27785Orientation.signs 17 0x706276b16175762060b475a471a470a454a3b193a1439143b043a043607254314031)) = box27785_13_gram30_run0 := by decide +kernel

private theorem box27785_13_gram30_run : box27785_13_gram29_left.bind (run row27785Orientation.signs 17 0x706276b16175762060b475a471a470a454a3b193a1439143b043a043607254314031) = box27785_13_gram30_run0 :=
  box27785_13_gram30_run0_eq

def box27785_13_gram30 : Tree 12 := .close 17 0x706276b16175762060b475a471a470a454a3b193a1439143b043a043607254314031
private theorem box27785_13_gram30_checked : box27785_13_gram30.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box27785_13_gram30_run (by decide +kernel)

private def box27785_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram29_right.bind (run row27785Orientation.signs 32 0x7652753276b132a0a3b8b7a852b6617575a471a4ba7475a354a352a3b193a273a143a043b5415341b490b2703270ba407620a3b8b7a873b460b475a470a4b3847384b084a084ba7454a3b193b4839143b043a0439043804360724031ba40))).map Grid.toRows)
private def box27785_13_gram31_run0 : Option (Grid 12) := box27785_13_gram31_run0Rows.map Grid.ofRows
private theorem box27785_13_gram31_run0_eq : (box27785_13_gram29_right.bind (run row27785Orientation.signs 32 0x7652753276b132a0a3b8b7a852b6617575a471a4ba7475a354a352a3b193a273a143a043b5415341b490b2703270ba407620a3b8b7a873b460b475a470a4b3847384b084a084ba7454a3b193b4839143b043a0439043804360724031ba40)) = box27785_13_gram31_run0 := by decide +kernel

private def box27785_13_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram31_run0.bind (run row27785Orientation.signs 15 0x7652753276b132a0a3b8b7a852b6617575a471a4ba7475a354a352a3b193))).map Grid.toRows)
private def box27785_13_gram31_run32 : Option (Grid 12) := box27785_13_gram31_run32Rows.map Grid.ofRows
private theorem box27785_13_gram31_run32_eq : (box27785_13_gram31_run0.bind (run row27785Orientation.signs 15 0x7652753276b132a0a3b8b7a852b6617575a471a4ba7475a354a352a3b193)) = box27785_13_gram31_run32 := by decide +kernel

private theorem box27785_13_gram31_run : box27785_13_gram29_right.bind (run row27785Orientation.signs 47 0x7652753276b132a0a3b8b7a852b6617575a471a4ba7475a354a352a3b193a273a143a043b5415341b490b2703270ba407620a3b8b7a873b460b475a470a4b3847384b084a084ba7454a3b193b4839143b043a0439043804360724031ba40) = box27785_13_gram31_run32 :=
  run_from_eq row27785Orientation.signs 32 15 0x7652753276b132a0a3b8b7a852b6617575a471a4ba7475a354a352a3b193a273a143a043b5415341b490b2703270ba407620a3b8b7a873b460b475a470a4b3847384b084a084ba7454a3b193b4839143b043a0439043804360724031ba40 box27785_13_gram31_run0_eq (box27785_13_gram31_run32_eq)

def box27785_13_gram31 : Tree 12 := .close 47 0x7652753276b132a0a3b8b7a852b6617575a471a4ba7475a354a352a3b193a273a143a043b5415341b490b2703270ba407620a3b8b7a873b460b475a470a4b3847384b084a084ba7454a3b193b4839143b043a0439043804360724031ba40
private theorem box27785_13_gram31_checked : box27785_13_gram31.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box27785_13_gram31_run (by decide +kernel)

def box27785_13_gram29 : Tree 12 := .split 26 0x64b770a4a043a3b8b7a8ba40a043a3b8ba84ba74a051b490b7a861b7ba84a184ba74b083b490a197a784b384b184b08480436481 3 4 (97277583275006) box27785_13_gram30 box27785_13_gram31
private theorem box27785_13_gram29_checked : box27785_13_gram29.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram28_left = true :=
  Tree.checkToFrom_split_eq box27785_13_gram29_run box27785_13_gram29_left_eq box27785_13_gram29_right_eq box27785_13_gram30_checked box27785_13_gram31_checked

private def box27785_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram28_right.bind (run row27785Orientation.signs 6 0xa184b490a197a784b184b084))).map Grid.toRows)
private def box27785_13_gram32_run0 : Option (Grid 12) := box27785_13_gram32_run0Rows.map Grid.ofRows
private theorem box27785_13_gram32_run0_eq : (box27785_13_gram28_right.bind (run row27785Orientation.signs 6 0xa184b490a197a784b184b084)) = box27785_13_gram32_run0 := by decide +kernel

private theorem box27785_13_gram32_run : box27785_13_gram28_right.bind (run row27785Orientation.signs 6 0xa184b490a197a784b184b084) = box27785_13_gram32_run0 :=
  box27785_13_gram32_run0_eq

private def box27785_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram32_run0 0 0 3 4 (97277583275006) false).map Grid.toRows)
private def box27785_13_gram32_left : Option (Grid 12) := box27785_13_gram32_leftRows.map Grid.ofRows
private theorem box27785_13_gram32_left_eq : splitChild? row27785Orientation.signs box27785_13_gram32_run0 0 0 3 4 (97277583275006) false = box27785_13_gram32_left := by decide +kernel

private def box27785_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram32_run0 0 0 3 4 (97277583275006) true).map Grid.toRows)
private def box27785_13_gram32_right : Option (Grid 12) := box27785_13_gram32_rightRows.map Grid.ofRows
private theorem box27785_13_gram32_right_eq : splitChild? row27785Orientation.signs box27785_13_gram32_run0 0 0 3 4 (97277583275006) true = box27785_13_gram32_right := by decide +kernel

private def box27785_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram32_left.bind (run row27785Orientation.signs 28 0x762060b464b761b754a36481a38460728130a3b8b7a870a4ba84a0848043b490ba4080b4b084b1939143b043a04390438043a04154314031))).map Grid.toRows)
private def box27785_13_gram33_run0 : Option (Grid 12) := box27785_13_gram33_run0Rows.map Grid.ofRows
private theorem box27785_13_gram33_run0_eq : (box27785_13_gram32_left.bind (run row27785Orientation.signs 28 0x762060b464b761b754a36481a38460728130a3b8b7a870a4ba84a0848043b490ba4080b4b084b1939143b043a04390438043a04154314031)) = box27785_13_gram33_run0 := by decide +kernel

private theorem box27785_13_gram33_run : box27785_13_gram32_left.bind (run row27785Orientation.signs 28 0x762060b464b761b754a36481a38460728130a3b8b7a870a4ba84a0848043b490ba4080b4b084b1939143b043a04390438043a04154314031) = box27785_13_gram33_run0 :=
  box27785_13_gram33_run0_eq

private def box27785_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram33_run0 0 0 4 8 (-93889691313062) false).map Grid.toRows)
private def box27785_13_gram33_left : Option (Grid 12) := box27785_13_gram33_leftRows.map Grid.ofRows
private theorem box27785_13_gram33_left_eq : splitChild? row27785Orientation.signs box27785_13_gram33_run0 0 0 4 8 (-93889691313062) false = box27785_13_gram33_left := by decide +kernel

private def box27785_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram33_run0 0 0 4 8 (-93889691313062) true).map Grid.toRows)
private def box27785_13_gram33_right : Option (Grid 12) := box27785_13_gram33_rightRows.map Grid.ofRows
private theorem box27785_13_gram33_right_eq : splitChild? row27785Orientation.signs box27785_13_gram33_run0 0 0 4 8 (-93889691313062) true = box27785_13_gram33_right := by decide +kernel

private def box27785_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram33_left.bind (run row27785Orientation.signs 24 0xb761762121b6b176617575a454a3b193b271b261762121808270b7a8617575a471a4ba84a784b384a384a18481438043))).map Grid.toRows)
private def box27785_13_gram34_run0 : Option (Grid 12) := box27785_13_gram34_run0Rows.map Grid.ofRows
private theorem box27785_13_gram34_run0_eq : (box27785_13_gram33_left.bind (run row27785Orientation.signs 24 0xb761762121b6b176617575a454a3b193b271b261762121808270b7a8617575a471a4ba84a784b384a384a18481438043)) = box27785_13_gram34_run0 := by decide +kernel

private theorem box27785_13_gram34_run : box27785_13_gram33_left.bind (run row27785Orientation.signs 24 0xb761762121b6b176617575a454a3b193b271b261762121808270b7a8617575a471a4ba84a784b384a384a18481438043) = box27785_13_gram34_run0 :=
  box27785_13_gram34_run0_eq

def box27785_13_gram34 : Tree 12 := .close 24 0xb761762121b6b176617575a454a3b193b271b261762121808270b7a8617575a471a4ba84a784b384a384a18481438043
private theorem box27785_13_gram34_checked : box27785_13_gram34.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram33_left = true :=
  Tree.checkToFrom_close_eq box27785_13_gram34_run (by decide +kernel)

private def box27785_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram33_right.bind (run row27785Orientation.signs 26 0x7251752152b621b6617575a454a3b571b2717621218082706150b7a860b475a471a450a4ba84a784a384a184a084b08381438043))).map Grid.toRows)
private def box27785_13_gram35_run0 : Option (Grid 12) := box27785_13_gram35_run0Rows.map Grid.ofRows
private theorem box27785_13_gram35_run0_eq : (box27785_13_gram33_right.bind (run row27785Orientation.signs 26 0x7251752152b621b6617575a454a3b571b2717621218082706150b7a860b475a471a450a4ba84a784a384a184a084b08381438043)) = box27785_13_gram35_run0 := by decide +kernel

private theorem box27785_13_gram35_run : box27785_13_gram33_right.bind (run row27785Orientation.signs 26 0x7251752152b621b6617575a454a3b571b2717621218082706150b7a860b475a471a450a4ba84a784a384a184a084b08381438043) = box27785_13_gram35_run0 :=
  box27785_13_gram35_run0_eq

def box27785_13_gram35 : Tree 12 := .close 26 0x7251752152b621b6617575a454a3b571b2717621218082706150b7a860b475a471a450a4ba84a784a384a184a084b08381438043
private theorem box27785_13_gram35_checked : box27785_13_gram35.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram33_right = true :=
  Tree.checkToFrom_close_eq box27785_13_gram35_run (by decide +kernel)

def box27785_13_gram33 : Tree 12 := .split 28 0x762060b464b761b754a36481a38460728130a3b8b7a870a4ba84a0848043b490ba4080b4b084b1939143b043a04390438043a04154314031 4 8 (-93889691313062) box27785_13_gram34 box27785_13_gram35
private theorem box27785_13_gram33_checked : box27785_13_gram33.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram32_left = true :=
  Tree.checkToFrom_split_eq box27785_13_gram33_run box27785_13_gram33_left_eq box27785_13_gram33_right_eq box27785_13_gram34_checked box27785_13_gram35_checked

private def box27785_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram32_right.bind (run row27785Orientation.signs 32 0xb61061b7b176617560b4b064b1936072706276b164b1b490b340762064b7617560b4b0646072706276b16451762064b761b775b6617560b4762064b775b661a560b4a640762064b760b4762064b760b475a360725341762064b773b460b475a471a470a454a3a143a0437620a3b8b7a864b76072b541ba407620b7a860b470a4ba8454a3a0436072b490ba40a3b864b770a4ba84b784a084b193b083b490ba4080b4b3847384b0849143b043a04390438043a0414031))).map Grid.toRows)
private def box27785_13_gram36_run0 : Option (Grid 12) := box27785_13_gram36_run0Rows.map Grid.ofRows
private theorem box27785_13_gram36_run0_eq : (box27785_13_gram32_right.bind (run row27785Orientation.signs 32 0xb61061b7b176617560b4b064b1936072706276b164b1b490b340762064b7617560b4b0646072706276b16451762064b761b775b6617560b4762064b775b661a560b4a640762064b760b4762064b760b475a360725341762064b773b460b475a471a470a454a3a143a0437620a3b8b7a864b76072b541ba407620b7a860b470a4ba8454a3a0436072b490ba40a3b864b770a4ba84b784a084b193b083b490ba4080b4b3847384b0849143b043a04390438043a0414031)) = box27785_13_gram36_run0 := by decide +kernel

private def box27785_13_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram36_run0.bind (run row27785Orientation.signs 32 0xb61061b7b176617560b4b064b1936072706276b164b1b490b340762064b7617560b4b0646072706276b16451762064b761b775b6617560b4762064b775b661a560b4a640762064b760b4762064b760b475a360725341762064b773b460b475a471a470a454a3a143a0437620a3b8b7a864b76072b541))).map Grid.toRows)
private def box27785_13_gram36_run32 : Option (Grid 12) := box27785_13_gram36_run32Rows.map Grid.ofRows
private theorem box27785_13_gram36_run32_eq : (box27785_13_gram36_run0.bind (run row27785Orientation.signs 32 0xb61061b7b176617560b4b064b1936072706276b164b1b490b340762064b7617560b4b0646072706276b16451762064b761b775b6617560b4762064b775b661a560b4a640762064b760b4762064b760b475a360725341762064b773b460b475a471a470a454a3a143a0437620a3b8b7a864b76072b541)) = box27785_13_gram36_run32 := by decide +kernel

private def box27785_13_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram36_run32.bind (run row27785Orientation.signs 27 0xb61061b7b176617560b4b064b1936072706276b164b1b490b340762064b7617560b4b0646072706276b16451762064b761b775b66175))).map Grid.toRows)
private def box27785_13_gram36_run64 : Option (Grid 12) := box27785_13_gram36_run64Rows.map Grid.ofRows
private theorem box27785_13_gram36_run64_eq : (box27785_13_gram36_run32.bind (run row27785Orientation.signs 27 0xb61061b7b176617560b4b064b1936072706276b164b1b490b340762064b7617560b4b0646072706276b16451762064b761b775b66175)) = box27785_13_gram36_run64 := by decide +kernel

private theorem box27785_13_gram36_run : box27785_13_gram32_right.bind (run row27785Orientation.signs 91 0xb61061b7b176617560b4b064b1936072706276b164b1b490b340762064b7617560b4b0646072706276b16451762064b761b775b6617560b4762064b775b661a560b4a640762064b760b4762064b760b475a360725341762064b773b460b475a471a470a454a3a143a0437620a3b8b7a864b76072b541ba407620b7a860b470a4ba8454a3a0436072b490ba40a3b864b770a4ba84b784a084b193b083b490ba4080b4b3847384b0849143b043a04390438043a0414031) = box27785_13_gram36_run64 :=
  run_from_eq row27785Orientation.signs 32 59 0xb61061b7b176617560b4b064b1936072706276b164b1b490b340762064b7617560b4b0646072706276b16451762064b761b775b6617560b4762064b775b661a560b4a640762064b760b4762064b760b475a360725341762064b773b460b475a471a470a454a3a143a0437620a3b8b7a864b76072b541ba407620b7a860b470a4ba8454a3a0436072b490ba40a3b864b770a4ba84b784a084b193b083b490ba4080b4b3847384b0849143b043a04390438043a0414031 box27785_13_gram36_run0_eq (run_from_eq row27785Orientation.signs 32 27 0xb61061b7b176617560b4b064b1936072706276b164b1b490b340762064b7617560b4b0646072706276b16451762064b761b775b6617560b4762064b775b661a560b4a640762064b760b4762064b760b475a360725341762064b773b460b475a471a470a454a3a143a0437620a3b8b7a864b76072b541 box27785_13_gram36_run32_eq (box27785_13_gram36_run64_eq))

def box27785_13_gram36 : Tree 12 := .close 91 0xb61061b7b176617560b4b064b1936072706276b164b1b490b340762064b7617560b4b0646072706276b16451762064b761b775b6617560b4762064b775b661a560b4a640762064b760b4762064b760b475a360725341762064b773b460b475a471a470a454a3a143a0437620a3b8b7a864b76072b541ba407620b7a860b470a4ba8454a3a0436072b490ba40a3b864b770a4ba84b784a084b193b083b490ba4080b4b3847384b0849143b043a04390438043a0414031
private theorem box27785_13_gram36_checked : box27785_13_gram36.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box27785_13_gram36_run (by decide +kernel)

def box27785_13_gram32 : Tree 12 := .split 6 0xa184b490a197a784b184b084 3 4 (97277583275006) box27785_13_gram33 box27785_13_gram36
private theorem box27785_13_gram32_checked : box27785_13_gram32.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram28_right = true :=
  Tree.checkToFrom_split_eq box27785_13_gram32_run box27785_13_gram32_left_eq box27785_13_gram32_right_eq box27785_13_gram33_checked box27785_13_gram36_checked

def box27785_13_gram28 : Tree 12 := .split 9 0x97b4504354a39143b0439043804354314031 4 8 (-98982568175426) box27785_13_gram29 box27785_13_gram32
private theorem box27785_13_gram28_checked : box27785_13_gram28.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram27_left = true :=
  Tree.checkToFrom_split_eq box27785_13_gram28_run box27785_13_gram28_left_eq box27785_13_gram28_right_eq box27785_13_gram29_checked box27785_13_gram32_checked

private def box27785_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram27_right.bind (run row27785Orientation.signs 16 0x6371a041a1b881b4ba84b193ba73b490b3847384b0849143b043904380434031))).map Grid.toRows)
private def box27785_13_gram37_run0 : Option (Grid 12) := box27785_13_gram37_run0Rows.map Grid.ofRows
private theorem box27785_13_gram37_run0_eq : (box27785_13_gram27_right.bind (run row27785Orientation.signs 16 0x6371a041a1b881b4ba84b193ba73b490b3847384b0849143b043904380434031)) = box27785_13_gram37_run0 := by decide +kernel

private theorem box27785_13_gram37_run : box27785_13_gram27_right.bind (run row27785Orientation.signs 16 0x6371a041a1b881b4ba84b193ba73b490b3847384b0849143b043904380434031) = box27785_13_gram37_run0 :=
  box27785_13_gram37_run0_eq

private def box27785_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram37_run0 0 0 4 8 (-98982568175426) false).map Grid.toRows)
private def box27785_13_gram37_left : Option (Grid 12) := box27785_13_gram37_leftRows.map Grid.ofRows
private theorem box27785_13_gram37_left_eq : splitChild? row27785Orientation.signs box27785_13_gram37_run0 0 0 4 8 (-98982568175426) false = box27785_13_gram37_left := by decide +kernel

private def box27785_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram37_run0 0 0 4 8 (-98982568175426) true).map Grid.toRows)
private def box27785_13_gram37_right : Option (Grid 12) := box27785_13_gram37_rightRows.map Grid.ofRows
private theorem box27785_13_gram37_right_eq : splitChild? row27785Orientation.signs box27785_13_gram37_run0 0 0 4 8 (-98982568175426) true = box27785_13_gram37_right := by decide +kernel

private def box27785_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram37_left.bind (run row27785Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27785_13_gram38_run0 : Option (Grid 12) := box27785_13_gram38_run0Rows.map Grid.ofRows
private theorem box27785_13_gram38_run0_eq : (box27785_13_gram37_left.bind (run row27785Orientation.signs 1 0x8043)) = box27785_13_gram38_run0 := by decide +kernel

private theorem box27785_13_gram38_run : box27785_13_gram37_left.bind (run row27785Orientation.signs 1 0x8043) = box27785_13_gram38_run0 :=
  box27785_13_gram38_run0_eq

def box27785_13_gram38 : Tree 12 := .close 1 0x8043
private theorem box27785_13_gram38_checked : box27785_13_gram38.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram37_left = true :=
  Tree.checkToFrom_close_eq box27785_13_gram38_run (by decide +kernel)

private def box27785_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram37_right.bind (run row27785Orientation.signs 15 0xa27332a064b7a084a2733270a3b8b7a8a28780b470b4ba84b784a7847384))).map Grid.toRows)
private def box27785_13_gram39_run0 : Option (Grid 12) := box27785_13_gram39_run0Rows.map Grid.ofRows
private theorem box27785_13_gram39_run0_eq : (box27785_13_gram37_right.bind (run row27785Orientation.signs 15 0xa27332a064b7a084a2733270a3b8b7a8a28780b470b4ba84b784a7847384)) = box27785_13_gram39_run0 := by decide +kernel

private theorem box27785_13_gram39_run : box27785_13_gram37_right.bind (run row27785Orientation.signs 15 0xa27332a064b7a084a2733270a3b8b7a8a28780b470b4ba84b784a7847384) = box27785_13_gram39_run0 :=
  box27785_13_gram39_run0_eq

private def box27785_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram39_run0 0 0 3 4 (115942314118781) false).map Grid.toRows)
private def box27785_13_gram39_left : Option (Grid 12) := box27785_13_gram39_leftRows.map Grid.ofRows
private theorem box27785_13_gram39_left_eq : splitChild? row27785Orientation.signs box27785_13_gram39_run0 0 0 3 4 (115942314118781) false = box27785_13_gram39_left := by decide +kernel

private def box27785_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram39_run0 0 0 3 4 (115942314118781) true).map Grid.toRows)
private def box27785_13_gram39_right : Option (Grid 12) := box27785_13_gram39_rightRows.map Grid.ofRows
private theorem box27785_13_gram39_right_eq : splitChild? row27785Orientation.signs box27785_13_gram39_run0 0 0 3 4 (115942314118781) true = box27785_13_gram39_right := by decide +kernel

private def box27785_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram39_left.bind (run row27785Orientation.signs 32 0x706276b1b7a8617570b460b471a475a3a1937632753232a0ba40a940a3b8a1b8b7a864b763b752b673b463b4a08475a3b273a27332a0ba407620a3b8b7a873b481b480b470b460b4a084a27360726481b54132a0b490ba4061b773b481b480b470a4738454a352a3b193b083a2739143b043a04390438043403132a0))).map Grid.toRows)
private def box27785_13_gram40_run0 : Option (Grid 12) := box27785_13_gram40_run0Rows.map Grid.ofRows
private theorem box27785_13_gram40_run0_eq : (box27785_13_gram39_left.bind (run row27785Orientation.signs 32 0x706276b1b7a8617570b460b471a475a3a1937632753232a0ba40a940a3b8a1b8b7a864b763b752b673b463b4a08475a3b273a27332a0ba407620a3b8b7a873b481b480b470b460b4a084a27360726481b54132a0b490ba4061b773b481b480b470a4738454a352a3b193b083a2739143b043a04390438043403132a0)) = box27785_13_gram40_run0 := by decide +kernel

private def box27785_13_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram40_run0.bind (run row27785Orientation.signs 30 0x706276b1b7a8617570b460b471a475a3a1937632753232a0ba40a940a3b8a1b8b7a864b763b752b673b463b4a08475a3b273a27332a0ba407620a3b8))).map Grid.toRows)
private def box27785_13_gram40_run32 : Option (Grid 12) := box27785_13_gram40_run32Rows.map Grid.ofRows
private theorem box27785_13_gram40_run32_eq : (box27785_13_gram40_run0.bind (run row27785Orientation.signs 30 0x706276b1b7a8617570b460b471a475a3a1937632753232a0ba40a940a3b8a1b8b7a864b763b752b673b463b4a08475a3b273a27332a0ba407620a3b8)) = box27785_13_gram40_run32 := by decide +kernel

private theorem box27785_13_gram40_run : box27785_13_gram39_left.bind (run row27785Orientation.signs 62 0x706276b1b7a8617570b460b471a475a3a1937632753232a0ba40a940a3b8a1b8b7a864b763b752b673b463b4a08475a3b273a27332a0ba407620a3b8b7a873b481b480b470b460b4a084a27360726481b54132a0b490ba4061b773b481b480b470a4738454a352a3b193b083a2739143b043a04390438043403132a0) = box27785_13_gram40_run32 :=
  run_from_eq row27785Orientation.signs 32 30 0x706276b1b7a8617570b460b471a475a3a1937632753232a0ba40a940a3b8a1b8b7a864b763b752b673b463b4a08475a3b273a27332a0ba407620a3b8b7a873b481b480b470b460b4a084a27360726481b54132a0b490ba4061b773b481b480b470a4738454a352a3b193b083a2739143b043a04390438043403132a0 box27785_13_gram40_run0_eq (box27785_13_gram40_run32_eq)

def box27785_13_gram40 : Tree 12 := .close 62 0x706276b1b7a8617570b460b471a475a3a1937632753232a0ba40a940a3b8a1b8b7a864b763b752b673b463b4a08475a3b273a27332a0ba407620a3b8b7a873b481b480b470b460b4a084a27360726481b54132a0b490ba4061b773b481b480b470a4738454a352a3b193b083a2739143b043a04390438043403132a0
private theorem box27785_13_gram40_checked : box27785_13_gram40.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram39_left = true :=
  Tree.checkToFrom_close_eq box27785_13_gram40_run (by decide +kernel)

private def box27785_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram39_right.bind (run row27785Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27785_13_gram41_run0 : Option (Grid 12) := box27785_13_gram41_run0Rows.map Grid.ofRows
private theorem box27785_13_gram41_run0_eq : (box27785_13_gram39_right.bind (run row27785Orientation.signs 1 0x8043)) = box27785_13_gram41_run0 := by decide +kernel

private theorem box27785_13_gram41_run : box27785_13_gram39_right.bind (run row27785Orientation.signs 1 0x8043) = box27785_13_gram41_run0 :=
  box27785_13_gram41_run0_eq

def box27785_13_gram41 : Tree 12 := .close 1 0x8043
private theorem box27785_13_gram41_checked : box27785_13_gram41.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram39_right = true :=
  Tree.checkToFrom_close_eq box27785_13_gram41_run (by decide +kernel)

def box27785_13_gram39 : Tree 12 := .split 15 0xa27332a064b7a084a2733270a3b8b7a8a28780b470b4ba84b784a7847384 3 4 (115942314118781) box27785_13_gram40 box27785_13_gram41
private theorem box27785_13_gram39_checked : box27785_13_gram39.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram37_right = true :=
  Tree.checkToFrom_split_eq box27785_13_gram39_run box27785_13_gram39_left_eq box27785_13_gram39_right_eq box27785_13_gram40_checked box27785_13_gram41_checked

def box27785_13_gram37 : Tree 12 := .split 16 0x6371a041a1b881b4ba84b193ba73b490b3847384b0849143b043904380434031 4 8 (-98982568175426) box27785_13_gram38 box27785_13_gram39
private theorem box27785_13_gram37_checked : box27785_13_gram37.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram27_right = true :=
  Tree.checkToFrom_split_eq box27785_13_gram37_run box27785_13_gram37_left_eq box27785_13_gram37_right_eq box27785_13_gram38_checked box27785_13_gram39_checked

def box27785_13_gram27 : Tree 12 := .split 7 0xb490b083b043b384b08380436481 3 4 (106609948696894) box27785_13_gram28 box27785_13_gram37
theorem box27785_13_gram27_checked : box27785_13_gram27.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram26_left = true :=
  Tree.checkToFrom_split_eq box27785_13_gram27_run box27785_13_gram27_left_eq box27785_13_gram27_right_eq box27785_13_gram28_checked box27785_13_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
