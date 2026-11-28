module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box14.Bounds

/-! # Gram checks for row 27785 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram26_left.bind (run row27785Orientation.signs 4 0xb490b083b3848043))).map Grid.toRows)
private def box27785_14_gram27_run0 : Option (Grid 12) := box27785_14_gram27_run0Rows.map Grid.ofRows
private theorem box27785_14_gram27_run0_eq : (box27785_14_gram26_left.bind (run row27785Orientation.signs 4 0xb490b083b3848043)) = box27785_14_gram27_run0 := by decide +kernel

private theorem box27785_14_gram27_run : box27785_14_gram26_left.bind (run row27785Orientation.signs 4 0xb490b083b3848043) = box27785_14_gram27_run0 :=
  box27785_14_gram27_run0_eq

private def box27785_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram27_run0 0 0 3 4 (106746258602763) false).map Grid.toRows)
private def box27785_14_gram27_left : Option (Grid 12) := box27785_14_gram27_leftRows.map Grid.ofRows
private theorem box27785_14_gram27_left_eq : splitChild? row27785Orientation.signs box27785_14_gram27_run0 0 0 3 4 (106746258602763) false = box27785_14_gram27_left := by decide +kernel

private def box27785_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram27_run0 0 0 3 4 (106746258602763) true).map Grid.toRows)
private def box27785_14_gram27_right : Option (Grid 12) := box27785_14_gram27_rightRows.map Grid.ofRows
private theorem box27785_14_gram27_right_eq : splitChild? row27785Orientation.signs box27785_14_gram27_run0 0 0 3 4 (106746258602763) true = box27785_14_gram27_right := by decide +kernel

private def box27785_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram27_left.bind (run row27785Orientation.signs 5 0x97b49143b04354314031))).map Grid.toRows)
private def box27785_14_gram28_run0 : Option (Grid 12) := box27785_14_gram28_run0Rows.map Grid.ofRows
private theorem box27785_14_gram28_run0_eq : (box27785_14_gram27_left.bind (run row27785Orientation.signs 5 0x97b49143b04354314031)) = box27785_14_gram28_run0 := by decide +kernel

private theorem box27785_14_gram28_run : box27785_14_gram27_left.bind (run row27785Orientation.signs 5 0x97b49143b04354314031) = box27785_14_gram28_run0 :=
  box27785_14_gram28_run0_eq

private def box27785_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram28_run0 0 0 4 8 (-99326419919549) false).map Grid.toRows)
private def box27785_14_gram28_left : Option (Grid 12) := box27785_14_gram28_leftRows.map Grid.ofRows
private theorem box27785_14_gram28_left_eq : splitChild? row27785Orientation.signs box27785_14_gram28_run0 0 0 4 8 (-99326419919549) false = box27785_14_gram28_left := by decide +kernel

private def box27785_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram28_run0 0 0 4 8 (-99326419919549) true).map Grid.toRows)
private def box27785_14_gram28_right : Option (Grid 12) := box27785_14_gram28_rightRows.map Grid.ofRows
private theorem box27785_14_gram28_right_eq : splitChild? row27785Orientation.signs box27785_14_gram28_run0 0 0 4 8 (-99326419919549) true = box27785_14_gram28_right := by decide +kernel

private def box27785_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram28_left.bind (run row27785Orientation.signs 28 0x6072a3b8b7a8ba4075a470a4ba84a084a043b49064b7a08780b470b4b784b083ba73b49061b7a197a784b3847384b184a184b08480436481))).map Grid.toRows)
private def box27785_14_gram29_run0 : Option (Grid 12) := box27785_14_gram29_run0Rows.map Grid.ofRows
private theorem box27785_14_gram29_run0_eq : (box27785_14_gram28_left.bind (run row27785Orientation.signs 28 0x6072a3b8b7a8ba4075a470a4ba84a084a043b49064b7a08780b470b4b784b083ba73b49061b7a197a784b3847384b184a184b08480436481)) = box27785_14_gram29_run0 := by decide +kernel

private theorem box27785_14_gram29_run : box27785_14_gram28_left.bind (run row27785Orientation.signs 28 0x6072a3b8b7a8ba4075a470a4ba84a084a043b49064b7a08780b470b4b784b083ba73b49061b7a197a784b3847384b184a184b08480436481) = box27785_14_gram29_run0 :=
  box27785_14_gram29_run0_eq

private def box27785_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram29_run0 0 0 3 4 (97520553502399) false).map Grid.toRows)
private def box27785_14_gram29_left : Option (Grid 12) := box27785_14_gram29_leftRows.map Grid.ofRows
private theorem box27785_14_gram29_left_eq : splitChild? row27785Orientation.signs box27785_14_gram29_run0 0 0 3 4 (97520553502399) false = box27785_14_gram29_left := by decide +kernel

private def box27785_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram29_run0 0 0 3 4 (97520553502399) true).map Grid.toRows)
private def box27785_14_gram29_right : Option (Grid 12) := box27785_14_gram29_rightRows.map Grid.ofRows
private theorem box27785_14_gram29_right_eq : splitChild? row27785Orientation.signs box27785_14_gram29_run0 0 0 3 4 (97520553502399) true = box27785_14_gram29_right := by decide +kernel

private def box27785_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram29_left.bind (run row27785Orientation.signs 24 0x706276b1b7a8617560b4ba84b490ba40762060b475a471a470a454a3b193b083a1439143b043a0439043804354314031))).map Grid.toRows)
private def box27785_14_gram30_run0 : Option (Grid 12) := box27785_14_gram30_run0Rows.map Grid.ofRows
private theorem box27785_14_gram30_run0_eq : (box27785_14_gram29_left.bind (run row27785Orientation.signs 24 0x706276b1b7a8617560b4ba84b490ba40762060b475a471a470a454a3b193b083a1439143b043a0439043804354314031)) = box27785_14_gram30_run0 := by decide +kernel

private theorem box27785_14_gram30_run : box27785_14_gram29_left.bind (run row27785Orientation.signs 24 0x706276b1b7a8617560b4ba84b490ba40762060b475a471a470a454a3b193b083a1439143b043a0439043804354314031) = box27785_14_gram30_run0 :=
  box27785_14_gram30_run0_eq

def box27785_14_gram30 : Tree 12 := .close 24 0x706276b1b7a8617560b4ba84b490ba40762060b475a471a470a454a3b193b083a1439143b043a0439043804354314031
private theorem box27785_14_gram30_checked : box27785_14_gram30.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram29_left = true :=
  Tree.checkToFrom_close_eq box27785_14_gram30_run (by decide +kernel)

private def box27785_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram29_right.bind (run row27785Orientation.signs 32 0x7652753276b1b7a852b6617575a471a475a354a352a3b193a273b541b490b2703270ba407620a3b8a1b8b7a873b481b460b470a4ba84b3847384b084a084b193b4839143b043904380434031))).map Grid.toRows)
private def box27785_14_gram31_run0 : Option (Grid 12) := box27785_14_gram31_run0Rows.map Grid.ofRows
private theorem box27785_14_gram31_run0_eq : (box27785_14_gram29_right.bind (run row27785Orientation.signs 32 0x7652753276b1b7a852b6617575a471a475a354a352a3b193a273b541b490b2703270ba407620a3b8a1b8b7a873b481b460b470a4ba84b3847384b084a084b193b4839143b043904380434031)) = box27785_14_gram31_run0 := by decide +kernel

private def box27785_14_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram31_run0.bind (run row27785Orientation.signs 6 0x7652753276b1b7a852b66175))).map Grid.toRows)
private def box27785_14_gram31_run32 : Option (Grid 12) := box27785_14_gram31_run32Rows.map Grid.ofRows
private theorem box27785_14_gram31_run32_eq : (box27785_14_gram31_run0.bind (run row27785Orientation.signs 6 0x7652753276b1b7a852b66175)) = box27785_14_gram31_run32 := by decide +kernel

private theorem box27785_14_gram31_run : box27785_14_gram29_right.bind (run row27785Orientation.signs 38 0x7652753276b1b7a852b6617575a471a475a354a352a3b193a273b541b490b2703270ba407620a3b8a1b8b7a873b481b460b470a4ba84b3847384b084a084b193b4839143b043904380434031) = box27785_14_gram31_run32 :=
  run_from_eq row27785Orientation.signs 32 6 0x7652753276b1b7a852b6617575a471a475a354a352a3b193a273b541b490b2703270ba407620a3b8a1b8b7a873b481b460b470a4ba84b3847384b084a084b193b4839143b043904380434031 box27785_14_gram31_run0_eq (box27785_14_gram31_run32_eq)

def box27785_14_gram31 : Tree 12 := .close 38 0x7652753276b1b7a852b6617575a471a475a354a352a3b193a273b541b490b2703270ba407620a3b8a1b8b7a873b481b460b470a4ba84b3847384b084a084b193b4839143b043904380434031
private theorem box27785_14_gram31_checked : box27785_14_gram31.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram29_right = true :=
  Tree.checkToFrom_close_eq box27785_14_gram31_run (by decide +kernel)

def box27785_14_gram29 : Tree 12 := .split 28 0x6072a3b8b7a8ba4075a470a4ba84a084a043b49064b7a08780b470b4b784b083ba73b49061b7a197a784b3847384b184a184b08480436481 3 4 (97520553502399) box27785_14_gram30 box27785_14_gram31
private theorem box27785_14_gram29_checked : box27785_14_gram29.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram28_left = true :=
  Tree.checkToFrom_split_eq box27785_14_gram29_run box27785_14_gram29_left_eq box27785_14_gram29_right_eq box27785_14_gram30_checked box27785_14_gram31_checked

private def box27785_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram28_right.bind (run row27785Orientation.signs 7 0x8671a184b490a197a287a784b184))).map Grid.toRows)
private def box27785_14_gram32_run0 : Option (Grid 12) := box27785_14_gram32_run0Rows.map Grid.ofRows
private theorem box27785_14_gram32_run0_eq : (box27785_14_gram28_right.bind (run row27785Orientation.signs 7 0x8671a184b490a197a287a784b184)) = box27785_14_gram32_run0 := by decide +kernel

private theorem box27785_14_gram32_run : box27785_14_gram28_right.bind (run row27785Orientation.signs 7 0x8671a184b490a197a287a784b184) = box27785_14_gram32_run0 :=
  box27785_14_gram32_run0_eq

private def box27785_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram32_run0 0 0 3 4 (97520553502399) false).map Grid.toRows)
private def box27785_14_gram32_left : Option (Grid 12) := box27785_14_gram32_leftRows.map Grid.ofRows
private theorem box27785_14_gram32_left_eq : splitChild? row27785Orientation.signs box27785_14_gram32_run0 0 0 3 4 (97520553502399) false = box27785_14_gram32_left := by decide +kernel

private def box27785_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram32_run0 0 0 3 4 (97520553502399) true).map Grid.toRows)
private def box27785_14_gram32_right : Option (Grid 12) := box27785_14_gram32_rightRows.map Grid.ofRows
private theorem box27785_14_gram32_right_eq : splitChild? row27785Orientation.signs box27785_14_gram32_run0 0 0 3 4 (97520553502399) true = box27785_14_gram32_right := by decide +kernel

private def box27785_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram32_left.bind (run row27785Orientation.signs 28 0x762060b464b761b754a3a384607264818130a3b8b7a870a4ba84a0848043b490ba4080b4b084b1939143b043a04390438043a04154314031))).map Grid.toRows)
private def box27785_14_gram33_run0 : Option (Grid 12) := box27785_14_gram33_run0Rows.map Grid.ofRows
private theorem box27785_14_gram33_run0_eq : (box27785_14_gram32_left.bind (run row27785Orientation.signs 28 0x762060b464b761b754a3a384607264818130a3b8b7a870a4ba84a0848043b490ba4080b4b084b1939143b043a04390438043a04154314031)) = box27785_14_gram33_run0 := by decide +kernel

private theorem box27785_14_gram33_run : box27785_14_gram32_left.bind (run row27785Orientation.signs 28 0x762060b464b761b754a3a384607264818130a3b8b7a870a4ba84a0848043b490ba4080b4b084b1939143b043a04390438043a04154314031) = box27785_14_gram33_run0 :=
  box27785_14_gram33_run0_eq

private def box27785_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram33_run0 0 0 4 8 (-94287272943775) false).map Grid.toRows)
private def box27785_14_gram33_left : Option (Grid 12) := box27785_14_gram33_leftRows.map Grid.ofRows
private theorem box27785_14_gram33_left_eq : splitChild? row27785Orientation.signs box27785_14_gram33_run0 0 0 4 8 (-94287272943775) false = box27785_14_gram33_left := by decide +kernel

private def box27785_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram33_run0 0 0 4 8 (-94287272943775) true).map Grid.toRows)
private def box27785_14_gram33_right : Option (Grid 12) := box27785_14_gram33_rightRows.map Grid.ofRows
private theorem box27785_14_gram33_right_eq : splitChild? row27785Orientation.signs box27785_14_gram33_run0 0 0 4 8 (-94287272943775) true = box27785_14_gram33_right := by decide +kernel

private def box27785_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram33_left.bind (run row27785Orientation.signs 22 0x706276b1b7a8617560b475a4ba8454a37621b49021808270617575a471a470a4a784a384a184b08481438043))).map Grid.toRows)
private def box27785_14_gram34_run0 : Option (Grid 12) := box27785_14_gram34_run0Rows.map Grid.ofRows
private theorem box27785_14_gram34_run0_eq : (box27785_14_gram33_left.bind (run row27785Orientation.signs 22 0x706276b1b7a8617560b475a4ba8454a37621b49021808270617575a471a470a4a784a384a184b08481438043)) = box27785_14_gram34_run0 := by decide +kernel

private theorem box27785_14_gram34_run : box27785_14_gram33_left.bind (run row27785Orientation.signs 22 0x706276b1b7a8617560b475a4ba8454a37621b49021808270617575a471a470a4a784a384a184b08481438043) = box27785_14_gram34_run0 :=
  box27785_14_gram34_run0_eq

def box27785_14_gram34 : Tree 12 := .close 22 0x706276b1b7a8617560b475a4ba8454a37621b49021808270617575a471a470a4a784a384a184b08481438043
private theorem box27785_14_gram34_checked : box27785_14_gram34.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram33_left = true :=
  Tree.checkToFrom_close_eq box27785_14_gram34_run (by decide +kernel)

private def box27785_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram33_right.bind (run row27785Orientation.signs 28 0x40b6607276b164b1648186717621b7a8617575a470a4ba8454a3a0517621b49021808270615071a450a4a784a384a184a084b08381438043))).map Grid.toRows)
private def box27785_14_gram35_run0 : Option (Grid 12) := box27785_14_gram35_run0Rows.map Grid.ofRows
private theorem box27785_14_gram35_run0_eq : (box27785_14_gram33_right.bind (run row27785Orientation.signs 28 0x40b6607276b164b1648186717621b7a8617575a470a4ba8454a3a0517621b49021808270615071a450a4a784a384a184a084b08381438043)) = box27785_14_gram35_run0 := by decide +kernel

private theorem box27785_14_gram35_run : box27785_14_gram33_right.bind (run row27785Orientation.signs 28 0x40b6607276b164b1648186717621b7a8617575a470a4ba8454a3a0517621b49021808270615071a450a4a784a384a184a084b08381438043) = box27785_14_gram35_run0 :=
  box27785_14_gram35_run0_eq

def box27785_14_gram35 : Tree 12 := .close 28 0x40b6607276b164b1648186717621b7a8617575a470a4ba8454a3a0517621b49021808270615071a450a4a784a384a184a084b08381438043
private theorem box27785_14_gram35_checked : box27785_14_gram35.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram33_right = true :=
  Tree.checkToFrom_close_eq box27785_14_gram35_run (by decide +kernel)

def box27785_14_gram33 : Tree 12 := .split 28 0x762060b464b761b754a3a384607264818130a3b8b7a870a4ba84a0848043b490ba4080b4b084b1939143b043a04390438043a04154314031 4 8 (-94287272943775) box27785_14_gram34 box27785_14_gram35
private theorem box27785_14_gram33_checked : box27785_14_gram33.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram32_left = true :=
  Tree.checkToFrom_split_eq box27785_14_gram33_run box27785_14_gram33_left_eq box27785_14_gram33_right_eq box27785_14_gram34_checked box27785_14_gram35_checked

private def box27785_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram32_right.bind (run row27785Orientation.signs 32 0x60b4648586b164b76175762060b464b761a5a620762060b485a475a471a470a475a354a3a273a143a0436072534132a0a3b8b7a864b754a3a27332a0ba40762073b460b470a4a273a043607232a0a3b8b7a864b7ba407620b7a873b460b475a470a4ba84a273a04360726481b4903270ba40a3b8b7a864b773b470b470a4ba84b784a084b193b083ba90b49080b4b3847384b084b4939143b043a04390438043a0414031))).map Grid.toRows)
private def box27785_14_gram36_run0 : Option (Grid 12) := box27785_14_gram36_run0Rows.map Grid.ofRows
private theorem box27785_14_gram36_run0_eq : (box27785_14_gram32_right.bind (run row27785Orientation.signs 32 0x60b4648586b164b76175762060b464b761a5a620762060b485a475a471a470a475a354a3a273a143a0436072534132a0a3b8b7a864b754a3a27332a0ba40762073b460b470a4a273a043607232a0a3b8b7a864b7ba407620b7a873b460b475a470a4ba84a273a04360726481b4903270ba40a3b8b7a864b773b470b470a4ba84b784a084b193b083ba90b49080b4b3847384b084b4939143b043a04390438043a0414031)) = box27785_14_gram36_run0 := by decide +kernel

private def box27785_14_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram36_run0.bind (run row27785Orientation.signs 32 0x60b4648586b164b76175762060b464b761a5a620762060b485a475a471a470a475a354a3a273a143a0436072534132a0a3b8b7a864b754a3a27332a0ba40762073b460b470a4a273a043607232a0a3b8b7a864b7ba407620b7a873b460b475a470a4ba84))).map Grid.toRows)
private def box27785_14_gram36_run32 : Option (Grid 12) := box27785_14_gram36_run32Rows.map Grid.ofRows
private theorem box27785_14_gram36_run32_eq : (box27785_14_gram36_run0.bind (run row27785Orientation.signs 32 0x60b4648586b164b76175762060b464b761a5a620762060b485a475a471a470a475a354a3a273a143a0436072534132a0a3b8b7a864b754a3a27332a0ba40762073b460b470a4a273a043607232a0a3b8b7a864b7ba407620b7a873b460b475a470a4ba84)) = box27785_14_gram36_run32 := by decide +kernel

private def box27785_14_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram36_run32.bind (run row27785Orientation.signs 18 0x60b4648586b164b76175762060b464b761a5a620762060b485a475a471a470a475a354a3))).map Grid.toRows)
private def box27785_14_gram36_run64 : Option (Grid 12) := box27785_14_gram36_run64Rows.map Grid.ofRows
private theorem box27785_14_gram36_run64_eq : (box27785_14_gram36_run32.bind (run row27785Orientation.signs 18 0x60b4648586b164b76175762060b464b761a5a620762060b485a475a471a470a475a354a3)) = box27785_14_gram36_run64 := by decide +kernel

private theorem box27785_14_gram36_run : box27785_14_gram32_right.bind (run row27785Orientation.signs 82 0x60b4648586b164b76175762060b464b761a5a620762060b485a475a471a470a475a354a3a273a143a0436072534132a0a3b8b7a864b754a3a27332a0ba40762073b460b470a4a273a043607232a0a3b8b7a864b7ba407620b7a873b460b475a470a4ba84a273a04360726481b4903270ba40a3b8b7a864b773b470b470a4ba84b784a084b193b083ba90b49080b4b3847384b084b4939143b043a04390438043a0414031) = box27785_14_gram36_run64 :=
  run_from_eq row27785Orientation.signs 32 50 0x60b4648586b164b76175762060b464b761a5a620762060b485a475a471a470a475a354a3a273a143a0436072534132a0a3b8b7a864b754a3a27332a0ba40762073b460b470a4a273a043607232a0a3b8b7a864b7ba407620b7a873b460b475a470a4ba84a273a04360726481b4903270ba40a3b8b7a864b773b470b470a4ba84b784a084b193b083ba90b49080b4b3847384b084b4939143b043a04390438043a0414031 box27785_14_gram36_run0_eq (run_from_eq row27785Orientation.signs 32 18 0x60b4648586b164b76175762060b464b761a5a620762060b485a475a471a470a475a354a3a273a143a0436072534132a0a3b8b7a864b754a3a27332a0ba40762073b460b470a4a273a043607232a0a3b8b7a864b7ba407620b7a873b460b475a470a4ba84 box27785_14_gram36_run32_eq (box27785_14_gram36_run64_eq))

private def box27785_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram36_run64 0 0 4 8 (-94287272943775) false).map Grid.toRows)
private def box27785_14_gram36_left : Option (Grid 12) := box27785_14_gram36_leftRows.map Grid.ofRows
private theorem box27785_14_gram36_left_eq : splitChild? row27785Orientation.signs box27785_14_gram36_run64 0 0 4 8 (-94287272943775) false = box27785_14_gram36_left := by decide +kernel

private def box27785_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram36_run64 0 0 4 8 (-94287272943775) true).map Grid.toRows)
private def box27785_14_gram36_right : Option (Grid 12) := box27785_14_gram36_rightRows.map Grid.ofRows
private theorem box27785_14_gram36_right_eq : splitChild? row27785Orientation.signs box27785_14_gram36_run64 0 0 4 8 (-94287272943775) true = box27785_14_gram36_right := by decide +kernel

private def box27785_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram36_left.bind (run row27785Orientation.signs 8 0x706276b1b7a8617575a471a470a4a784))).map Grid.toRows)
private def box27785_14_gram37_run0 : Option (Grid 12) := box27785_14_gram37_run0Rows.map Grid.ofRows
private theorem box27785_14_gram37_run0_eq : (box27785_14_gram36_left.bind (run row27785Orientation.signs 8 0x706276b1b7a8617575a471a470a4a784)) = box27785_14_gram37_run0 := by decide +kernel

private theorem box27785_14_gram37_run : box27785_14_gram36_left.bind (run row27785Orientation.signs 8 0x706276b1b7a8617575a471a470a4a784) = box27785_14_gram37_run0 :=
  box27785_14_gram37_run0_eq

def box27785_14_gram37 : Tree 12 := .close 8 0x706276b1b7a8617575a471a470a4a784
private theorem box27785_14_gram37_checked : box27785_14_gram37.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram36_left = true :=
  Tree.checkToFrom_close_eq box27785_14_gram37_run (by decide +kernel)

private def box27785_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram36_right.bind (run row27785Orientation.signs 20 0xb760762060b4b0646072706276b164b1b7a861b76485617585a475a471a470a4ba84a784a1847620))).map Grid.toRows)
private def box27785_14_gram38_run0 : Option (Grid 12) := box27785_14_gram38_run0Rows.map Grid.ofRows
private theorem box27785_14_gram38_run0_eq : (box27785_14_gram36_right.bind (run row27785Orientation.signs 20 0xb760762060b4b0646072706276b164b1b7a861b76485617585a475a471a470a4ba84a784a1847620)) = box27785_14_gram38_run0 := by decide +kernel

private theorem box27785_14_gram38_run : box27785_14_gram36_right.bind (run row27785Orientation.signs 20 0xb760762060b4b0646072706276b164b1b7a861b76485617585a475a471a470a4ba84a784a1847620) = box27785_14_gram38_run0 :=
  box27785_14_gram38_run0_eq

def box27785_14_gram38 : Tree 12 := .close 20 0xb760762060b4b0646072706276b164b1b7a861b76485617585a475a471a470a4ba84a784a1847620
private theorem box27785_14_gram38_checked : box27785_14_gram38.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram36_right = true :=
  Tree.checkToFrom_close_eq box27785_14_gram38_run (by decide +kernel)

def box27785_14_gram36 : Tree 12 := .split 82 0x60b4648586b164b76175762060b464b761a5a620762060b485a475a471a470a475a354a3a273a143a0436072534132a0a3b8b7a864b754a3a27332a0ba40762073b460b470a4a273a043607232a0a3b8b7a864b7ba407620b7a873b460b475a470a4ba84a273a04360726481b4903270ba40a3b8b7a864b773b470b470a4ba84b784a084b193b083ba90b49080b4b3847384b084b4939143b043a04390438043a0414031 4 8 (-94287272943775) box27785_14_gram37 box27785_14_gram38
private theorem box27785_14_gram36_checked : box27785_14_gram36.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram32_right = true :=
  Tree.checkToFrom_split_eq box27785_14_gram36_run box27785_14_gram36_left_eq box27785_14_gram36_right_eq box27785_14_gram37_checked box27785_14_gram38_checked

def box27785_14_gram32 : Tree 12 := .split 7 0x8671a184b490a197a287a784b184 3 4 (97520553502399) box27785_14_gram33 box27785_14_gram36
private theorem box27785_14_gram32_checked : box27785_14_gram32.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram28_right = true :=
  Tree.checkToFrom_split_eq box27785_14_gram32_run box27785_14_gram32_left_eq box27785_14_gram32_right_eq box27785_14_gram33_checked box27785_14_gram36_checked

def box27785_14_gram28 : Tree 12 := .split 5 0x97b49143b04354314031 4 8 (-99326419919549) box27785_14_gram29 box27785_14_gram32
private theorem box27785_14_gram28_checked : box27785_14_gram28.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram27_left = true :=
  Tree.checkToFrom_split_eq box27785_14_gram28_run box27785_14_gram28_left_eq box27785_14_gram28_right_eq box27785_14_gram29_checked box27785_14_gram32_checked

private def box27785_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram27_right.bind (run row27785Orientation.signs 15 0xa0414031a1b881b4ba84b193ba73b490b3847384b0849143b04390438043))).map Grid.toRows)
private def box27785_14_gram39_run0 : Option (Grid 12) := box27785_14_gram39_run0Rows.map Grid.ofRows
private theorem box27785_14_gram39_run0_eq : (box27785_14_gram27_right.bind (run row27785Orientation.signs 15 0xa0414031a1b881b4ba84b193ba73b490b3847384b0849143b04390438043)) = box27785_14_gram39_run0 := by decide +kernel

private theorem box27785_14_gram39_run : box27785_14_gram27_right.bind (run row27785Orientation.signs 15 0xa0414031a1b881b4ba84b193ba73b490b3847384b0849143b04390438043) = box27785_14_gram39_run0 :=
  box27785_14_gram39_run0_eq

private def box27785_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram39_run0 0 0 4 8 (-99326419919549) false).map Grid.toRows)
private def box27785_14_gram39_left : Option (Grid 12) := box27785_14_gram39_leftRows.map Grid.ofRows
private theorem box27785_14_gram39_left_eq : splitChild? row27785Orientation.signs box27785_14_gram39_run0 0 0 4 8 (-99326419919549) false = box27785_14_gram39_left := by decide +kernel

private def box27785_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram39_run0 0 0 4 8 (-99326419919549) true).map Grid.toRows)
private def box27785_14_gram39_right : Option (Grid 12) := box27785_14_gram39_rightRows.map Grid.ofRows
private theorem box27785_14_gram39_right_eq : splitChild? row27785Orientation.signs box27785_14_gram39_run0 0 0 4 8 (-99326419919549) true = box27785_14_gram39_right := by decide +kernel

private def box27785_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram39_left.bind (run row27785Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27785_14_gram40_run0 : Option (Grid 12) := box27785_14_gram40_run0Rows.map Grid.ofRows
private theorem box27785_14_gram40_run0_eq : (box27785_14_gram39_left.bind (run row27785Orientation.signs 1 0x8043)) = box27785_14_gram40_run0 := by decide +kernel

private theorem box27785_14_gram40_run : box27785_14_gram39_left.bind (run row27785Orientation.signs 1 0x8043) = box27785_14_gram40_run0 :=
  box27785_14_gram40_run0_eq

def box27785_14_gram40 : Tree 12 := .close 1 0x8043
private theorem box27785_14_gram40_checked : box27785_14_gram40.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram39_left = true :=
  Tree.checkToFrom_close_eq box27785_14_gram40_run (by decide +kernel)

private def box27785_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram39_right.bind (run row27785Orientation.signs 22 0xa27332a0a27332a0a27332a0a27332a0a08480b4b490a3b873b8b7a864b7a287ba84a784738490438043b490))).map Grid.toRows)
private def box27785_14_gram41_run0 : Option (Grid 12) := box27785_14_gram41_run0Rows.map Grid.ofRows
private theorem box27785_14_gram41_run0_eq : (box27785_14_gram39_right.bind (run row27785Orientation.signs 22 0xa27332a0a27332a0a27332a0a27332a0a08480b4b490a3b873b8b7a864b7a287ba84a784738490438043b490)) = box27785_14_gram41_run0 := by decide +kernel

private theorem box27785_14_gram41_run : box27785_14_gram39_right.bind (run row27785Orientation.signs 22 0xa27332a0a27332a0a27332a0a27332a0a08480b4b490a3b873b8b7a864b7a287ba84a784738490438043b490) = box27785_14_gram41_run0 :=
  box27785_14_gram41_run0_eq

private def box27785_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram41_run0 0 0 3 4 (115851185298364) false).map Grid.toRows)
private def box27785_14_gram41_left : Option (Grid 12) := box27785_14_gram41_leftRows.map Grid.ofRows
private theorem box27785_14_gram41_left_eq : splitChild? row27785Orientation.signs box27785_14_gram41_run0 0 0 3 4 (115851185298364) false = box27785_14_gram41_left := by decide +kernel

private def box27785_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram41_run0 0 0 3 4 (115851185298364) true).map Grid.toRows)
private def box27785_14_gram41_right : Option (Grid 12) := box27785_14_gram41_rightRows.map Grid.ofRows
private theorem box27785_14_gram41_right_eq : splitChild? row27785Orientation.signs box27785_14_gram41_run0 0 0 3 4 (115851185298364) true = box27785_14_gram41_right := by decide +kernel

private def box27785_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram41_left.bind (run row27785Orientation.signs 32 0x706276b1617570b460b471a475a37632753264b132a0a3b8a1b8b7a864b763b752b6617573b463b471a4a08475a3b273a273753232a0ba407620a3b8a1b8b7a852b673b481b480b470b460b4ba84a08452a3b273a27360726481b54132a0b490ba40a3b8b7a861b773b481b480b475a470a4ba84738454a3b493b193b0839143b043a043904380434031))).map Grid.toRows)
private def box27785_14_gram42_run0 : Option (Grid 12) := box27785_14_gram42_run0Rows.map Grid.ofRows
private theorem box27785_14_gram42_run0_eq : (box27785_14_gram41_left.bind (run row27785Orientation.signs 32 0x706276b1617570b460b471a475a37632753264b132a0a3b8a1b8b7a864b763b752b6617573b463b471a4a08475a3b273a273753232a0ba407620a3b8a1b8b7a852b673b481b480b470b460b4ba84a08452a3b273a27360726481b54132a0b490ba40a3b8b7a861b773b481b480b475a470a4ba84738454a3b493b193b0839143b043a043904380434031)) = box27785_14_gram42_run0 := by decide +kernel

private def box27785_14_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram42_run0.bind (run row27785Orientation.signs 32 0x706276b1617570b460b471a475a37632753264b132a0a3b8a1b8b7a864b763b752b6617573b463b471a4a08475a3b273a273753232a0ba407620a3b8a1b8b7a852b673b481b480b470b4))).map Grid.toRows)
private def box27785_14_gram42_run32 : Option (Grid 12) := box27785_14_gram42_run32Rows.map Grid.ofRows
private theorem box27785_14_gram42_run32_eq : (box27785_14_gram42_run0.bind (run row27785Orientation.signs 32 0x706276b1617570b460b471a475a37632753264b132a0a3b8a1b8b7a864b763b752b6617573b463b471a4a08475a3b273a273753232a0ba407620a3b8a1b8b7a852b673b481b480b470b4)) = box27785_14_gram42_run32 := by decide +kernel

private def box27785_14_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram42_run32.bind (run row27785Orientation.signs 5 0x706276b1617570b460b4))).map Grid.toRows)
private def box27785_14_gram42_run64 : Option (Grid 12) := box27785_14_gram42_run64Rows.map Grid.ofRows
private theorem box27785_14_gram42_run64_eq : (box27785_14_gram42_run32.bind (run row27785Orientation.signs 5 0x706276b1617570b460b4)) = box27785_14_gram42_run64 := by decide +kernel

private theorem box27785_14_gram42_run : box27785_14_gram41_left.bind (run row27785Orientation.signs 69 0x706276b1617570b460b471a475a37632753264b132a0a3b8a1b8b7a864b763b752b6617573b463b471a4a08475a3b273a273753232a0ba407620a3b8a1b8b7a852b673b481b480b470b460b4ba84a08452a3b273a27360726481b54132a0b490ba40a3b8b7a861b773b481b480b475a470a4ba84738454a3b493b193b0839143b043a043904380434031) = box27785_14_gram42_run64 :=
  run_from_eq row27785Orientation.signs 32 37 0x706276b1617570b460b471a475a37632753264b132a0a3b8a1b8b7a864b763b752b6617573b463b471a4a08475a3b273a273753232a0ba407620a3b8a1b8b7a852b673b481b480b470b460b4ba84a08452a3b273a27360726481b54132a0b490ba40a3b8b7a861b773b481b480b475a470a4ba84738454a3b493b193b0839143b043a043904380434031 box27785_14_gram42_run0_eq (run_from_eq row27785Orientation.signs 32 5 0x706276b1617570b460b471a475a37632753264b132a0a3b8a1b8b7a864b763b752b6617573b463b471a4a08475a3b273a273753232a0ba407620a3b8a1b8b7a852b673b481b480b470b4 box27785_14_gram42_run32_eq (box27785_14_gram42_run64_eq))

def box27785_14_gram42 : Tree 12 := .close 69 0x706276b1617570b460b471a475a37632753264b132a0a3b8a1b8b7a864b763b752b6617573b463b471a4a08475a3b273a273753232a0ba407620a3b8a1b8b7a852b673b481b480b470b460b4ba84a08452a3b273a27360726481b54132a0b490ba40a3b8b7a861b773b481b480b475a470a4ba84738454a3b493b193b0839143b043a043904380434031
private theorem box27785_14_gram42_checked : box27785_14_gram42.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram41_left = true :=
  Tree.checkToFrom_close_eq box27785_14_gram42_run (by decide +kernel)

private def box27785_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram41_right.bind (run row27785Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27785_14_gram43_run0 : Option (Grid 12) := box27785_14_gram43_run0Rows.map Grid.ofRows
private theorem box27785_14_gram43_run0_eq : (box27785_14_gram41_right.bind (run row27785Orientation.signs 1 0x8043)) = box27785_14_gram43_run0 := by decide +kernel

private theorem box27785_14_gram43_run : box27785_14_gram41_right.bind (run row27785Orientation.signs 1 0x8043) = box27785_14_gram43_run0 :=
  box27785_14_gram43_run0_eq

def box27785_14_gram43 : Tree 12 := .close 1 0x8043
private theorem box27785_14_gram43_checked : box27785_14_gram43.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram41_right = true :=
  Tree.checkToFrom_close_eq box27785_14_gram43_run (by decide +kernel)

def box27785_14_gram41 : Tree 12 := .split 22 0xa27332a0a27332a0a27332a0a27332a0a08480b4b490a3b873b8b7a864b7a287ba84a784738490438043b490 3 4 (115851185298364) box27785_14_gram42 box27785_14_gram43
private theorem box27785_14_gram41_checked : box27785_14_gram41.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram39_right = true :=
  Tree.checkToFrom_split_eq box27785_14_gram41_run box27785_14_gram41_left_eq box27785_14_gram41_right_eq box27785_14_gram42_checked box27785_14_gram43_checked

def box27785_14_gram39 : Tree 12 := .split 15 0xa0414031a1b881b4ba84b193ba73b490b3847384b0849143b04390438043 4 8 (-99326419919549) box27785_14_gram40 box27785_14_gram41
private theorem box27785_14_gram39_checked : box27785_14_gram39.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram27_right = true :=
  Tree.checkToFrom_split_eq box27785_14_gram39_run box27785_14_gram39_left_eq box27785_14_gram39_right_eq box27785_14_gram40_checked box27785_14_gram41_checked

def box27785_14_gram27 : Tree 12 := .split 4 0xb490b083b3848043 3 4 (106746258602763) box27785_14_gram28 box27785_14_gram39
theorem box27785_14_gram27_checked : box27785_14_gram27.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram26_left = true :=
  Tree.checkToFrom_split_eq box27785_14_gram27_run box27785_14_gram27_left_eq box27785_14_gram27_right_eq box27785_14_gram28_checked box27785_14_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
