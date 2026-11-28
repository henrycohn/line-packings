module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.Bounds

/-! # Gram checks for row 12133 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_15_gram287_run : box12133_15_gram286_left.bind (run row12133Orientation.signs 0 0x0) = box12133_15_gram286_left :=
  run_from_zero row12133Orientation.signs 0 box12133_15_gram286_left

private def box12133_15_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram286_left 0 0 4 8 (104701788894059) false).map Grid.toRows)
private def box12133_15_gram287_left : Option (Grid 12) := box12133_15_gram287_leftRows.map Grid.ofRows
private theorem box12133_15_gram287_left_eq : splitChild? row12133Orientation.signs box12133_15_gram286_left 0 0 4 8 (104701788894059) false = box12133_15_gram287_left := by decide +kernel

private def box12133_15_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram286_left 0 0 4 8 (104701788894059) true).map Grid.toRows)
private def box12133_15_gram287_right : Option (Grid 12) := box12133_15_gram287_rightRows.map Grid.ofRows
private theorem box12133_15_gram287_right_eq : splitChild? row12133Orientation.signs box12133_15_gram286_left 0 0 4 8 (104701788894059) true = box12133_15_gram287_right := by decide +kernel

private def box12133_15_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram287_left.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_15_gram288_run0 : Option (Grid 12) := box12133_15_gram288_run0Rows.map Grid.ofRows
private theorem box12133_15_gram288_run0_eq : (box12133_15_gram287_left.bind (run row12133Orientation.signs 1 0xb498)) = box12133_15_gram288_run0 := by decide +kernel

private theorem box12133_15_gram288_run : box12133_15_gram287_left.bind (run row12133Orientation.signs 1 0xb498) = box12133_15_gram288_run0 :=
  box12133_15_gram288_run0_eq

private def box12133_15_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram288_run0 0 0 1 10 (164743236225479) false).map Grid.toRows)
private def box12133_15_gram288_left : Option (Grid 12) := box12133_15_gram288_leftRows.map Grid.ofRows
private theorem box12133_15_gram288_left_eq : splitChild? row12133Orientation.signs box12133_15_gram288_run0 0 0 1 10 (164743236225479) false = box12133_15_gram288_left := by decide +kernel

private def box12133_15_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram288_run0 0 0 1 10 (164743236225479) true).map Grid.toRows)
private def box12133_15_gram288_right : Option (Grid 12) := box12133_15_gram288_rightRows.map Grid.ofRows
private theorem box12133_15_gram288_right_eq : splitChild? row12133Orientation.signs box12133_15_gram288_run0 0 0 1 10 (164743236225479) true = box12133_15_gram288_right := by decide +kernel

private theorem box12133_15_gram289_run : box12133_15_gram288_left.bind (run row12133Orientation.signs 0 0x0) = box12133_15_gram288_left :=
  run_from_zero row12133Orientation.signs 0 box12133_15_gram288_left

private def box12133_15_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram288_left 0 0 1 8 (77740127095028) false).map Grid.toRows)
private def box12133_15_gram289_left : Option (Grid 12) := box12133_15_gram289_leftRows.map Grid.ofRows
private theorem box12133_15_gram289_left_eq : splitChild? row12133Orientation.signs box12133_15_gram288_left 0 0 1 8 (77740127095028) false = box12133_15_gram289_left := by decide +kernel

private def box12133_15_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram288_left 0 0 1 8 (77740127095028) true).map Grid.toRows)
private def box12133_15_gram289_right : Option (Grid 12) := box12133_15_gram289_rightRows.map Grid.ofRows
private theorem box12133_15_gram289_right_eq : splitChild? row12133Orientation.signs box12133_15_gram288_left 0 0 1 8 (77740127095028) true = box12133_15_gram289_right := by decide +kernel

private def box12133_15_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram289_left.bind (run row12133Orientation.signs 5 0xa0414310618343814081))).map Grid.toRows)
private def box12133_15_gram290_run0 : Option (Grid 12) := box12133_15_gram290_run0Rows.map Grid.ofRows
private theorem box12133_15_gram290_run0_eq : (box12133_15_gram289_left.bind (run row12133Orientation.signs 5 0xa0414310618343814081)) = box12133_15_gram290_run0 := by decide +kernel

private theorem box12133_15_gram290_run : box12133_15_gram289_left.bind (run row12133Orientation.signs 5 0xa0414310618343814081) = box12133_15_gram290_run0 :=
  box12133_15_gram290_run0_eq

private def box12133_15_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram290_run0 0 0 4 8 (67289080423830) false).map Grid.toRows)
private def box12133_15_gram290_left : Option (Grid 12) := box12133_15_gram290_leftRows.map Grid.ofRows
private theorem box12133_15_gram290_left_eq : splitChild? row12133Orientation.signs box12133_15_gram290_run0 0 0 4 8 (67289080423830) false = box12133_15_gram290_left := by decide +kernel

private def box12133_15_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram290_run0 0 0 4 8 (67289080423830) true).map Grid.toRows)
private def box12133_15_gram290_right : Option (Grid 12) := box12133_15_gram290_rightRows.map Grid.ofRows
private theorem box12133_15_gram290_right_eq : splitChild? row12133Orientation.signs box12133_15_gram290_run0 0 0 4 8 (67289080423830) true = box12133_15_gram290_right := by decide +kernel

private def box12133_15_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram290_left.bind (run row12133Orientation.signs 2 0x64a7b498))).map Grid.toRows)
private def box12133_15_gram291_run0 : Option (Grid 12) := box12133_15_gram291_run0Rows.map Grid.ofRows
private theorem box12133_15_gram291_run0_eq : (box12133_15_gram290_left.bind (run row12133Orientation.signs 2 0x64a7b498)) = box12133_15_gram291_run0 := by decide +kernel

private theorem box12133_15_gram291_run : box12133_15_gram290_left.bind (run row12133Orientation.signs 2 0x64a7b498) = box12133_15_gram291_run0 :=
  box12133_15_gram291_run0_eq

private def box12133_15_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram291_run0 0 0 1 10 (142265425513499) false).map Grid.toRows)
private def box12133_15_gram291_left : Option (Grid 12) := box12133_15_gram291_leftRows.map Grid.ofRows
private theorem box12133_15_gram291_left_eq : splitChild? row12133Orientation.signs box12133_15_gram291_run0 0 0 1 10 (142265425513499) false = box12133_15_gram291_left := by decide +kernel

private def box12133_15_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram291_run0 0 0 1 10 (142265425513499) true).map Grid.toRows)
private def box12133_15_gram291_right : Option (Grid 12) := box12133_15_gram291_rightRows.map Grid.ofRows
private theorem box12133_15_gram291_right_eq : splitChild? row12133Orientation.signs box12133_15_gram291_run0 0 0 1 10 (142265425513499) true = box12133_15_gram291_right := by decide +kernel

private def box12133_15_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram291_left.bind (run row12133Orientation.signs 1 0xa041))).map Grid.toRows)
private def box12133_15_gram292_run0 : Option (Grid 12) := box12133_15_gram292_run0Rows.map Grid.ofRows
private theorem box12133_15_gram292_run0_eq : (box12133_15_gram291_left.bind (run row12133Orientation.signs 1 0xa041)) = box12133_15_gram292_run0 := by decide +kernel

private theorem box12133_15_gram292_run : box12133_15_gram291_left.bind (run row12133Orientation.signs 1 0xa041) = box12133_15_gram292_run0 :=
  box12133_15_gram292_run0_eq

private def box12133_15_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram292_run0 0 0 1 8 (55747005335960) false).map Grid.toRows)
private def box12133_15_gram292_left : Option (Grid 12) := box12133_15_gram292_leftRows.map Grid.ofRows
private theorem box12133_15_gram292_left_eq : splitChild? row12133Orientation.signs box12133_15_gram292_run0 0 0 1 8 (55747005335960) false = box12133_15_gram292_left := by decide +kernel

private def box12133_15_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram292_run0 0 0 1 8 (55747005335960) true).map Grid.toRows)
private def box12133_15_gram292_right : Option (Grid 12) := box12133_15_gram292_rightRows.map Grid.ofRows
private theorem box12133_15_gram292_right_eq : splitChild? row12133Orientation.signs box12133_15_gram292_run0 0 0 1 8 (55747005335960) true = box12133_15_gram292_right := by decide +kernel

private def box12133_15_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram292_left.bind (run row12133Orientation.signs 24 0x40b3b043b06260818671b2712130612043103210608472b1b78140818671873121a0b183718361834381a081a8418041))).map Grid.toRows)
private def box12133_15_gram293_run0 : Option (Grid 12) := box12133_15_gram293_run0Rows.map Grid.ofRows
private theorem box12133_15_gram293_run0_eq : (box12133_15_gram292_left.bind (run row12133Orientation.signs 24 0x40b3b043b06260818671b2712130612043103210608472b1b78140818671873121a0b183718361834381a081a8418041)) = box12133_15_gram293_run0 := by decide +kernel

private theorem box12133_15_gram293_run : box12133_15_gram292_left.bind (run row12133Orientation.signs 24 0x40b3b043b06260818671b2712130612043103210608472b1b78140818671873121a0b183718361834381a081a8418041) = box12133_15_gram293_run0 :=
  box12133_15_gram293_run0_eq

def box12133_15_gram293 : Tree 12 := .close 24 0x40b3b043b06260818671b2712130612043103210608472b1b78140818671873121a0b183718361834381a081a8418041
private theorem box12133_15_gram293_checked : box12133_15_gram293.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram292_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram293_run (by decide +kernel)

private def box12133_15_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram292_right.bind (run row12133Orientation.signs 28 0x8671324061204210213032404210213092a4324042102130324042a0b580a940ba81a041904143104210b198b08490844081a84187318031))).map Grid.toRows)
private def box12133_15_gram294_run0 : Option (Grid 12) := box12133_15_gram294_run0Rows.map Grid.ofRows
private theorem box12133_15_gram294_run0_eq : (box12133_15_gram292_right.bind (run row12133Orientation.signs 28 0x8671324061204210213032404210213092a4324042102130324042a0b580a940ba81a041904143104210b198b08490844081a84187318031)) = box12133_15_gram294_run0 := by decide +kernel

private theorem box12133_15_gram294_run : box12133_15_gram292_right.bind (run row12133Orientation.signs 28 0x8671324061204210213032404210213092a4324042102130324042a0b580a940ba81a041904143104210b198b08490844081a84187318031) = box12133_15_gram294_run0 :=
  box12133_15_gram294_run0_eq

private def box12133_15_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram294_run0 0 0 4 8 (48582726188716) false).map Grid.toRows)
private def box12133_15_gram294_left : Option (Grid 12) := box12133_15_gram294_leftRows.map Grid.ofRows
private theorem box12133_15_gram294_left_eq : splitChild? row12133Orientation.signs box12133_15_gram294_run0 0 0 4 8 (48582726188716) false = box12133_15_gram294_left := by decide +kernel

private def box12133_15_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram294_run0 0 0 4 8 (48582726188716) true).map Grid.toRows)
private def box12133_15_gram294_right : Option (Grid 12) := box12133_15_gram294_rightRows.map Grid.ofRows
private theorem box12133_15_gram294_right_eq : splitChild? row12133Orientation.signs box12133_15_gram294_run0 0 0 4 8 (48582726188716) true = box12133_15_gram294_right := by decide +kernel

private def box12133_15_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram294_left.bind (run row12133Orientation.signs 32 0xba21b1a0ba402130ba20321021baa285a0b2b0626032b2a121308210321021baa285ba408295b062b2a192a1ba40ba85a2856084b062b2a1b580ba402130642050a98295b184b0846084b062b2a192a1ba40a940324064204210b498ba85a2859184b08490846084a841a840824021306420))).map Grid.toRows)
private def box12133_15_gram295_run0 : Option (Grid 12) := box12133_15_gram295_run0Rows.map Grid.ofRows
private theorem box12133_15_gram295_run0_eq : (box12133_15_gram294_left.bind (run row12133Orientation.signs 32 0xba21b1a0ba402130ba20321021baa285a0b2b0626032b2a121308210321021baa285ba408295b062b2a192a1ba40ba85a2856084b062b2a1b580ba402130642050a98295b184b0846084b062b2a192a1ba40a940324064204210b498ba85a2859184b08490846084a841a840824021306420)) = box12133_15_gram295_run0 := by decide +kernel

private def box12133_15_gram295_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram295_run0.bind (run row12133Orientation.signs 25 0xba21b1a0ba402130ba20321021baa285a0b2b0626032b2a121308210321021baa285ba408295b062b2a192a1ba40ba85a285))).map Grid.toRows)
private def box12133_15_gram295_run32 : Option (Grid 12) := box12133_15_gram295_run32Rows.map Grid.ofRows
private theorem box12133_15_gram295_run32_eq : (box12133_15_gram295_run0.bind (run row12133Orientation.signs 25 0xba21b1a0ba402130ba20321021baa285a0b2b0626032b2a121308210321021baa285ba408295b062b2a192a1ba40ba85a285)) = box12133_15_gram295_run32 := by decide +kernel

private theorem box12133_15_gram295_run : box12133_15_gram294_left.bind (run row12133Orientation.signs 57 0xba21b1a0ba402130ba20321021baa285a0b2b0626032b2a121308210321021baa285ba408295b062b2a192a1ba40ba85a2856084b062b2a1b580ba402130642050a98295b184b0846084b062b2a192a1ba40a940324064204210b498ba85a2859184b08490846084a841a840824021306420) = box12133_15_gram295_run32 :=
  run_from_eq row12133Orientation.signs 32 25 0xba21b1a0ba402130ba20321021baa285a0b2b0626032b2a121308210321021baa285ba408295b062b2a192a1ba40ba85a2856084b062b2a1b580ba402130642050a98295b184b0846084b062b2a192a1ba40a940324064204210b498ba85a2859184b08490846084a841a840824021306420 box12133_15_gram295_run0_eq (box12133_15_gram295_run32_eq)

def box12133_15_gram295 : Tree 12 := .close 57 0xba21b1a0ba402130ba20321021baa285a0b2b0626032b2a121308210321021baa285ba408295b062b2a192a1ba40ba85a2856084b062b2a1b580ba402130642050a98295b184b0846084b062b2a192a1ba40a940324064204210b498ba85a2859184b08490846084a841a840824021306420
private theorem box12133_15_gram295_checked : box12133_15_gram295.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram294_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram295_run (by decide +kernel)

private def box12133_15_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram294_right.bind (run row12133Orientation.signs 18 0xa052a2b1b2a1ba4050a9b498b198ba85a2859184b084908480434381a0814081a8408240))).map Grid.toRows)
private def box12133_15_gram296_run0 : Option (Grid 12) := box12133_15_gram296_run0Rows.map Grid.ofRows
private theorem box12133_15_gram296_run0_eq : (box12133_15_gram294_right.bind (run row12133Orientation.signs 18 0xa052a2b1b2a1ba4050a9b498b198ba85a2859184b084908480434381a0814081a8408240)) = box12133_15_gram296_run0 := by decide +kernel

private theorem box12133_15_gram296_run : box12133_15_gram294_right.bind (run row12133Orientation.signs 18 0xa052a2b1b2a1ba4050a9b498b198ba85a2859184b084908480434381a0814081a8408240) = box12133_15_gram296_run0 :=
  box12133_15_gram296_run0_eq

def box12133_15_gram296 : Tree 12 := .close 18 0xa052a2b1b2a1ba4050a9b498b198ba85a2859184b084908480434381a0814081a8408240
private theorem box12133_15_gram296_checked : box12133_15_gram296.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram294_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram296_run (by decide +kernel)

def box12133_15_gram294 : Tree 12 := .split 28 0x8671324061204210213032404210213092a4324042102130324042a0b580a940ba81a041904143104210b198b08490844081a84187318031 4 8 (48582726188716) box12133_15_gram295 box12133_15_gram296
private theorem box12133_15_gram294_checked : box12133_15_gram294.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram292_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram294_run box12133_15_gram294_left_eq box12133_15_gram294_right_eq box12133_15_gram295_checked box12133_15_gram296_checked

def box12133_15_gram292 : Tree 12 := .split 1 0xa041 1 8 (55747005335960) box12133_15_gram293 box12133_15_gram294
private theorem box12133_15_gram292_checked : box12133_15_gram292.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram291_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram292_run box12133_15_gram292_left_eq box12133_15_gram292_right_eq box12133_15_gram293_checked box12133_15_gram294_checked

private def box12133_15_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram291_right.bind (run row12133Orientation.signs 5 0x9041b19891a4a341a041))).map Grid.toRows)
private def box12133_15_gram297_run0 : Option (Grid 12) := box12133_15_gram297_run0Rows.map Grid.ofRows
private theorem box12133_15_gram297_run0_eq : (box12133_15_gram291_right.bind (run row12133Orientation.signs 5 0x9041b19891a4a341a041)) = box12133_15_gram297_run0 := by decide +kernel

private theorem box12133_15_gram297_run : box12133_15_gram291_right.bind (run row12133Orientation.signs 5 0x9041b19891a4a341a041) = box12133_15_gram297_run0 :=
  box12133_15_gram297_run0_eq

private def box12133_15_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram297_run0 0 0 1 8 (55747005335960) false).map Grid.toRows)
private def box12133_15_gram297_left : Option (Grid 12) := box12133_15_gram297_leftRows.map Grid.ofRows
private theorem box12133_15_gram297_left_eq : splitChild? row12133Orientation.signs box12133_15_gram297_run0 0 0 1 8 (55747005335960) false = box12133_15_gram297_left := by decide +kernel

private def box12133_15_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram297_run0 0 0 1 8 (55747005335960) true).map Grid.toRows)
private def box12133_15_gram297_right : Option (Grid 12) := box12133_15_gram297_rightRows.map Grid.ofRows
private theorem box12133_15_gram297_right_eq : splitChild? row12133Orientation.signs box12133_15_gram297_run0 0 0 1 8 (55747005335960) true = box12133_15_gram297_right := by decide +kernel

private def box12133_15_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram297_left.bind (run row12133Orientation.signs 32 0xb0a2a052a2b1b2a1a271a2b0b1a0ba40213050a9b498b098ba859084b5a3ba73a043b06272b1b7814081b271a34190418431ba40a940a84032404310421053a8b0849084608442a3b1837183a043ba81b781438140818671a84180418731))).map Grid.toRows)
private def box12133_15_gram298_run0 : Option (Grid 12) := box12133_15_gram298_run0Rows.map Grid.ofRows
private theorem box12133_15_gram298_run0_eq : (box12133_15_gram297_left.bind (run row12133Orientation.signs 32 0xb0a2a052a2b1b2a1a271a2b0b1a0ba40213050a9b498b098ba859084b5a3ba73a043b06272b1b7814081b271a34190418431ba40a940a84032404310421053a8b0849084608442a3b1837183a043ba81b781438140818671a84180418731)) = box12133_15_gram298_run0 := by decide +kernel

private def box12133_15_gram298_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram298_run0.bind (run row12133Orientation.signs 15 0xb0a2a052a2b1b2a1a271a2b0b1a0ba40213050a9b498b098ba859084b5a3))).map Grid.toRows)
private def box12133_15_gram298_run32 : Option (Grid 12) := box12133_15_gram298_run32Rows.map Grid.ofRows
private theorem box12133_15_gram298_run32_eq : (box12133_15_gram298_run0.bind (run row12133Orientation.signs 15 0xb0a2a052a2b1b2a1a271a2b0b1a0ba40213050a9b498b098ba859084b5a3)) = box12133_15_gram298_run32 := by decide +kernel

private theorem box12133_15_gram298_run : box12133_15_gram297_left.bind (run row12133Orientation.signs 47 0xb0a2a052a2b1b2a1a271a2b0b1a0ba40213050a9b498b098ba859084b5a3ba73a043b06272b1b7814081b271a34190418431ba40a940a84032404310421053a8b0849084608442a3b1837183a043ba81b781438140818671a84180418731) = box12133_15_gram298_run32 :=
  run_from_eq row12133Orientation.signs 32 15 0xb0a2a052a2b1b2a1a271a2b0b1a0ba40213050a9b498b098ba859084b5a3ba73a043b06272b1b7814081b271a34190418431ba40a940a84032404310421053a8b0849084608442a3b1837183a043ba81b781438140818671a84180418731 box12133_15_gram298_run0_eq (box12133_15_gram298_run32_eq)

def box12133_15_gram298 : Tree 12 := .close 47 0xb0a2a052a2b1b2a1a271a2b0b1a0ba40213050a9b498b098ba859084b5a3ba73a043b06272b1b7814081b271a34190418431ba40a940a84032404310421053a8b0849084608442a3b1837183a043ba81b781438140818671a84180418731
private theorem box12133_15_gram298_checked : box12133_15_gram298.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram297_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram298_run (by decide +kernel)

private def box12133_15_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram297_right.bind (run row12133Orientation.signs 22 0xba85b5a3ba85b5a3a94053a8ba85ba81a341a041b580a84043104210b1989084b043a04343814081a8418031))).map Grid.toRows)
private def box12133_15_gram299_run0 : Option (Grid 12) := box12133_15_gram299_run0Rows.map Grid.ofRows
private theorem box12133_15_gram299_run0_eq : (box12133_15_gram297_right.bind (run row12133Orientation.signs 22 0xba85b5a3ba85b5a3a94053a8ba85ba81a341a041b580a84043104210b1989084b043a04343814081a8418031)) = box12133_15_gram299_run0 := by decide +kernel

private theorem box12133_15_gram299_run : box12133_15_gram297_right.bind (run row12133Orientation.signs 22 0xba85b5a3ba85b5a3a94053a8ba85ba81a341a041b580a84043104210b1989084b043a04343814081a8418031) = box12133_15_gram299_run0 :=
  box12133_15_gram299_run0_eq

private def box12133_15_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram299_run0 0 0 4 8 (48582726188716) false).map Grid.toRows)
private def box12133_15_gram299_left : Option (Grid 12) := box12133_15_gram299_leftRows.map Grid.ofRows
private theorem box12133_15_gram299_left_eq : splitChild? row12133Orientation.signs box12133_15_gram299_run0 0 0 4 8 (48582726188716) false = box12133_15_gram299_left := by decide +kernel

private def box12133_15_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram299_run0 0 0 4 8 (48582726188716) true).map Grid.toRows)
private def box12133_15_gram299_right : Option (Grid 12) := box12133_15_gram299_rightRows.map Grid.ofRows
private theorem box12133_15_gram299_right_eq : splitChild? row12133Orientation.signs box12133_15_gram299_run0 0 0 4 8 (48582726188716) true = box12133_15_gram299_right := by decide +kernel

private def box12133_15_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram299_left.bind (run row12133Orientation.signs 12 0x312032ba21baba85a285b5a3824042a554b8b498ba81a841))).map Grid.toRows)
private def box12133_15_gram300_run0 : Option (Grid 12) := box12133_15_gram300_run0Rows.map Grid.ofRows
private theorem box12133_15_gram300_run0_eq : (box12133_15_gram299_left.bind (run row12133Orientation.signs 12 0x312032ba21baba85a285b5a3824042a554b8b498ba81a841)) = box12133_15_gram300_run0 := by decide +kernel

private theorem box12133_15_gram300_run : box12133_15_gram299_left.bind (run row12133Orientation.signs 12 0x312032ba21baba85a285b5a3824042a554b8b498ba81a841) = box12133_15_gram300_run0 :=
  box12133_15_gram300_run0_eq

def box12133_15_gram300 : Tree 12 := .close 12 0x312032ba21baba85a285b5a3824042a554b8b498ba81a841
private theorem box12133_15_gram300_checked : box12133_15_gram300.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram299_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram300_run (by decide +kernel)

private def box12133_15_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram299_right.bind (run row12133Orientation.signs 13 0x54a050a954b8b49850989084b5a3a0438043ba8143814081a841))).map Grid.toRows)
private def box12133_15_gram301_run0 : Option (Grid 12) := box12133_15_gram301_run0Rows.map Grid.ofRows
private theorem box12133_15_gram301_run0_eq : (box12133_15_gram299_right.bind (run row12133Orientation.signs 13 0x54a050a954b8b49850989084b5a3a0438043ba8143814081a841)) = box12133_15_gram301_run0 := by decide +kernel

private theorem box12133_15_gram301_run : box12133_15_gram299_right.bind (run row12133Orientation.signs 13 0x54a050a954b8b49850989084b5a3a0438043ba8143814081a841) = box12133_15_gram301_run0 :=
  box12133_15_gram301_run0_eq

def box12133_15_gram301 : Tree 12 := .close 13 0x54a050a954b8b49850989084b5a3a0438043ba8143814081a841
private theorem box12133_15_gram301_checked : box12133_15_gram301.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram299_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram301_run (by decide +kernel)

def box12133_15_gram299 : Tree 12 := .split 22 0xba85b5a3ba85b5a3a94053a8ba85ba81a341a041b580a84043104210b1989084b043a04343814081a8418031 4 8 (48582726188716) box12133_15_gram300 box12133_15_gram301
private theorem box12133_15_gram299_checked : box12133_15_gram299.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram297_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram299_run box12133_15_gram299_left_eq box12133_15_gram299_right_eq box12133_15_gram300_checked box12133_15_gram301_checked

def box12133_15_gram297 : Tree 12 := .split 5 0x9041b19891a4a341a041 1 8 (55747005335960) box12133_15_gram298 box12133_15_gram299
private theorem box12133_15_gram297_checked : box12133_15_gram297.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram291_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram297_run box12133_15_gram297_left_eq box12133_15_gram297_right_eq box12133_15_gram298_checked box12133_15_gram299_checked

def box12133_15_gram291 : Tree 12 := .split 2 0x64a7b498 1 10 (142265425513499) box12133_15_gram292 box12133_15_gram297
private theorem box12133_15_gram291_checked : box12133_15_gram291.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram290_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram291_run box12133_15_gram291_left_eq box12133_15_gram291_right_eq box12133_15_gram292_checked box12133_15_gram297_checked

private def box12133_15_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram290_right.bind (run row12133Orientation.signs 32 0xa2b1b2a1a27121b0ba40b076ba85b08472b1b2717031b580a84071b372b1b081a081b2718041ba31b731b0314031a8404310b498b1989184a0434381708140818041))).map Grid.toRows)
private def box12133_15_gram302_run0 : Option (Grid 12) := box12133_15_gram302_run0Rows.map Grid.ofRows
private theorem box12133_15_gram302_run0_eq : (box12133_15_gram290_right.bind (run row12133Orientation.signs 32 0xa2b1b2a1a27121b0ba40b076ba85b08472b1b2717031b580a84071b372b1b081a081b2718041ba31b731b0314031a8404310b498b1989184a0434381708140818041)) = box12133_15_gram302_run0 := by decide +kernel

private def box12133_15_gram302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram302_run0.bind (run row12133Orientation.signs 1 0xa2b1))).map Grid.toRows)
private def box12133_15_gram302_run32 : Option (Grid 12) := box12133_15_gram302_run32Rows.map Grid.ofRows
private theorem box12133_15_gram302_run32_eq : (box12133_15_gram302_run0.bind (run row12133Orientation.signs 1 0xa2b1)) = box12133_15_gram302_run32 := by decide +kernel

private theorem box12133_15_gram302_run : box12133_15_gram290_right.bind (run row12133Orientation.signs 33 0xa2b1b2a1a27121b0ba40b076ba85b08472b1b2717031b580a84071b372b1b081a081b2718041ba31b731b0314031a8404310b498b1989184a0434381708140818041) = box12133_15_gram302_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0xa2b1b2a1a27121b0ba40b076ba85b08472b1b2717031b580a84071b372b1b081a081b2718041ba31b731b0314031a8404310b498b1989184a0434381708140818041 box12133_15_gram302_run0_eq (box12133_15_gram302_run32_eq)

def box12133_15_gram302 : Tree 12 := .close 33 0xa2b1b2a1a27121b0ba40b076ba85b08472b1b2717031b580a84071b372b1b081a081b2718041ba31b731b0314031a8404310b498b1989184a0434381708140818041
private theorem box12133_15_gram302_checked : box12133_15_gram302.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram290_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram302_run (by decide +kernel)

def box12133_15_gram290 : Tree 12 := .split 5 0xa0414310618343814081 4 8 (67289080423830) box12133_15_gram291 box12133_15_gram302
private theorem box12133_15_gram290_checked : box12133_15_gram290.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram289_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram290_run box12133_15_gram290_left_eq box12133_15_gram290_right_eq box12133_15_gram291_checked box12133_15_gram302_checked

private def box12133_15_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram289_right.bind (run row12133Orientation.signs 3 0x904140818031))).map Grid.toRows)
private def box12133_15_gram303_run0 : Option (Grid 12) := box12133_15_gram303_run0Rows.map Grid.ofRows
private theorem box12133_15_gram303_run0_eq : (box12133_15_gram289_right.bind (run row12133Orientation.signs 3 0x904140818031)) = box12133_15_gram303_run0 := by decide +kernel

private theorem box12133_15_gram303_run : box12133_15_gram289_right.bind (run row12133Orientation.signs 3 0x904140818031) = box12133_15_gram303_run0 :=
  box12133_15_gram303_run0_eq

private def box12133_15_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram303_run0 0 0 4 8 (67289080423830) false).map Grid.toRows)
private def box12133_15_gram303_left : Option (Grid 12) := box12133_15_gram303_leftRows.map Grid.ofRows
private theorem box12133_15_gram303_left_eq : splitChild? row12133Orientation.signs box12133_15_gram303_run0 0 0 4 8 (67289080423830) false = box12133_15_gram303_left := by decide +kernel

private def box12133_15_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram303_run0 0 0 4 8 (67289080423830) true).map Grid.toRows)
private def box12133_15_gram303_right : Option (Grid 12) := box12133_15_gram303_rightRows.map Grid.ofRows
private theorem box12133_15_gram303_right_eq : splitChild? row12133Orientation.signs box12133_15_gram303_run0 0 0 4 8 (67289080423830) true = box12133_15_gram303_right := by decide +kernel

private def box12133_15_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram303_left.bind (run row12133Orientation.signs 2 0xb4989184))).map Grid.toRows)
private def box12133_15_gram304_run0 : Option (Grid 12) := box12133_15_gram304_run0Rows.map Grid.ofRows
private theorem box12133_15_gram304_run0_eq : (box12133_15_gram303_left.bind (run row12133Orientation.signs 2 0xb4989184)) = box12133_15_gram304_run0 := by decide +kernel

private theorem box12133_15_gram304_run : box12133_15_gram303_left.bind (run row12133Orientation.signs 2 0xb4989184) = box12133_15_gram304_run0 :=
  box12133_15_gram304_run0_eq

private def box12133_15_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram304_run0 0 0 1 10 (142265425513499) false).map Grid.toRows)
private def box12133_15_gram304_left : Option (Grid 12) := box12133_15_gram304_leftRows.map Grid.ofRows
private theorem box12133_15_gram304_left_eq : splitChild? row12133Orientation.signs box12133_15_gram304_run0 0 0 1 10 (142265425513499) false = box12133_15_gram304_left := by decide +kernel

private def box12133_15_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram304_run0 0 0 1 10 (142265425513499) true).map Grid.toRows)
private def box12133_15_gram304_right : Option (Grid 12) := box12133_15_gram304_rightRows.map Grid.ofRows
private theorem box12133_15_gram304_right_eq : splitChild? row12133Orientation.signs box12133_15_gram304_run0 0 0 1 10 (142265425513499) true = box12133_15_gram304_right := by decide +kernel

private theorem box12133_15_gram305_run : box12133_15_gram304_left.bind (run row12133Orientation.signs 0 0x0) = box12133_15_gram304_left :=
  run_from_zero row12133Orientation.signs 0 box12133_15_gram304_left

private def box12133_15_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram304_left 0 0 1 8 (99733248854096) false).map Grid.toRows)
private def box12133_15_gram305_left : Option (Grid 12) := box12133_15_gram305_leftRows.map Grid.ofRows
private theorem box12133_15_gram305_left_eq : splitChild? row12133Orientation.signs box12133_15_gram304_left 0 0 1 8 (99733248854096) false = box12133_15_gram305_left := by decide +kernel

private def box12133_15_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram304_left 0 0 1 8 (99733248854096) true).map Grid.toRows)
private def box12133_15_gram305_right : Option (Grid 12) := box12133_15_gram305_rightRows.map Grid.ofRows
private theorem box12133_15_gram305_right_eq : splitChild? row12133Orientation.signs box12133_15_gram304_left 0 0 1 8 (99733248854096) true = box12133_15_gram305_right := by decide +kernel

private def box12133_15_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram305_left.bind (run row12133Orientation.signs 7 0xa041b5805098b084908140818031))).map Grid.toRows)
private def box12133_15_gram306_run0 : Option (Grid 12) := box12133_15_gram306_run0Rows.map Grid.ofRows
private theorem box12133_15_gram306_run0_eq : (box12133_15_gram305_left.bind (run row12133Orientation.signs 7 0xa041b5805098b084908140818031)) = box12133_15_gram306_run0 := by decide +kernel

private theorem box12133_15_gram306_run : box12133_15_gram305_left.bind (run row12133Orientation.signs 7 0xa041b5805098b084908140818031) = box12133_15_gram306_run0 :=
  box12133_15_gram306_run0_eq

private def box12133_15_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram306_run0 0 0 4 8 (48582726188716) false).map Grid.toRows)
private def box12133_15_gram306_left : Option (Grid 12) := box12133_15_gram306_leftRows.map Grid.ofRows
private theorem box12133_15_gram306_left_eq : splitChild? row12133Orientation.signs box12133_15_gram306_run0 0 0 4 8 (48582726188716) false = box12133_15_gram306_left := by decide +kernel

private def box12133_15_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram306_run0 0 0 4 8 (48582726188716) true).map Grid.toRows)
private def box12133_15_gram306_right : Option (Grid 12) := box12133_15_gram306_rightRows.map Grid.ofRows
private theorem box12133_15_gram306_right_eq : splitChild? row12133Orientation.signs box12133_15_gram306_run0 0 0 4 8 (48582726188716) true = box12133_15_gram306_right := by decide +kernel

private def box12133_15_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram306_left.bind (run row12133Orientation.signs 6 0xb084b498b198918490844381))).map Grid.toRows)
private def box12133_15_gram307_run0 : Option (Grid 12) := box12133_15_gram307_run0Rows.map Grid.ofRows
private theorem box12133_15_gram307_run0_eq : (box12133_15_gram306_left.bind (run row12133Orientation.signs 6 0xb084b498b198918490844381)) = box12133_15_gram307_run0 := by decide +kernel

private theorem box12133_15_gram307_run : box12133_15_gram306_left.bind (run row12133Orientation.signs 6 0xb084b498b198918490844381) = box12133_15_gram307_run0 :=
  box12133_15_gram307_run0_eq

private def box12133_15_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram307_run0 0 0 1 10 (131026520157509) false).map Grid.toRows)
private def box12133_15_gram307_left : Option (Grid 12) := box12133_15_gram307_leftRows.map Grid.ofRows
private theorem box12133_15_gram307_left_eq : splitChild? row12133Orientation.signs box12133_15_gram307_run0 0 0 1 10 (131026520157509) false = box12133_15_gram307_left := by decide +kernel

private def box12133_15_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram307_run0 0 0 1 10 (131026520157509) true).map Grid.toRows)
private def box12133_15_gram307_right : Option (Grid 12) := box12133_15_gram307_rightRows.map Grid.ofRows
private theorem box12133_15_gram307_right_eq : splitChild? row12133Orientation.signs box12133_15_gram307_run0 0 0 1 10 (131026520157509) true = box12133_15_gram307_right := by decide +kernel

private def box12133_15_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram307_left.bind (run row12133Orientation.signs 20 0xa2858240421021303240421021303240421021303240421042a554b8ba85b58050a9a941a841a041))).map Grid.toRows)
private def box12133_15_gram308_run0 : Option (Grid 12) := box12133_15_gram308_run0Rows.map Grid.ofRows
private theorem box12133_15_gram308_run0_eq : (box12133_15_gram307_left.bind (run row12133Orientation.signs 20 0xa2858240421021303240421021303240421021303240421042a554b8ba85b58050a9a941a841a041)) = box12133_15_gram308_run0 := by decide +kernel

private theorem box12133_15_gram308_run : box12133_15_gram307_left.bind (run row12133Orientation.signs 20 0xa2858240421021303240421021303240421021303240421042a554b8ba85b58050a9a941a841a041) = box12133_15_gram308_run0 :=
  box12133_15_gram308_run0_eq

private def box12133_15_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram308_run0 0 0 1 8 (88736687974562) false).map Grid.toRows)
private def box12133_15_gram308_left : Option (Grid 12) := box12133_15_gram308_leftRows.map Grid.ofRows
private theorem box12133_15_gram308_left_eq : splitChild? row12133Orientation.signs box12133_15_gram308_run0 0 0 1 8 (88736687974562) false = box12133_15_gram308_left := by decide +kernel

private def box12133_15_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram308_run0 0 0 1 8 (88736687974562) true).map Grid.toRows)
private def box12133_15_gram308_right : Option (Grid 12) := box12133_15_gram308_rightRows.map Grid.ofRows
private theorem box12133_15_gram308_right_eq : splitChild? row12133Orientation.signs box12133_15_gram308_run0 0 0 1 8 (88736687974562) true = box12133_15_gram308_right := by decide +kernel

private def box12133_15_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram308_left.bind (run row12133Orientation.signs 17 0x312032ba21baba85a285ba81a341b580a84082404210b198b09843814081a8418031))).map Grid.toRows)
private def box12133_15_gram309_run0 : Option (Grid 12) := box12133_15_gram309_run0Rows.map Grid.ofRows
private theorem box12133_15_gram309_run0_eq : (box12133_15_gram308_left.bind (run row12133Orientation.signs 17 0x312032ba21baba85a285ba81a341b580a84082404210b198b09843814081a8418031)) = box12133_15_gram309_run0 := by decide +kernel

private theorem box12133_15_gram309_run : box12133_15_gram308_left.bind (run row12133Orientation.signs 17 0x312032ba21baba85a285ba81a341b580a84082404210b198b09843814081a8418031) = box12133_15_gram309_run0 :=
  box12133_15_gram309_run0_eq

def box12133_15_gram309 : Tree 12 := .close 17 0x312032ba21baba85a285ba81a341b580a84082404210b198b09843814081a8418031
private theorem box12133_15_gram309_checked : box12133_15_gram309.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram308_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram309_run (by decide +kernel)

private def box12133_15_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram308_right.bind (run row12133Orientation.signs 20 0xa052a2b1ba81a0412130321021ba50a9b198ba85a28591849084b2a1ba81a08190814081a8418031))).map Grid.toRows)
private def box12133_15_gram310_run0 : Option (Grid 12) := box12133_15_gram310_run0Rows.map Grid.ofRows
private theorem box12133_15_gram310_run0_eq : (box12133_15_gram308_right.bind (run row12133Orientation.signs 20 0xa052a2b1ba81a0412130321021ba50a9b198ba85a28591849084b2a1ba81a08190814081a8418031)) = box12133_15_gram310_run0 := by decide +kernel

private theorem box12133_15_gram310_run : box12133_15_gram308_right.bind (run row12133Orientation.signs 20 0xa052a2b1ba81a0412130321021ba50a9b198ba85a28591849084b2a1ba81a08190814081a8418031) = box12133_15_gram310_run0 :=
  box12133_15_gram310_run0_eq

def box12133_15_gram310 : Tree 12 := .close 20 0xa052a2b1ba81a0412130321021ba50a9b198ba85a28591849084b2a1ba81a08190814081a8418031
private theorem box12133_15_gram310_checked : box12133_15_gram310.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram308_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram310_run (by decide +kernel)

def box12133_15_gram308 : Tree 12 := .split 20 0xa2858240421021303240421021303240421021303240421042a554b8ba85b58050a9a941a841a041 1 8 (88736687974562) box12133_15_gram309 box12133_15_gram310
private theorem box12133_15_gram308_checked : box12133_15_gram308.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram307_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram308_run box12133_15_gram308_left_eq box12133_15_gram308_right_eq box12133_15_gram309_checked box12133_15_gram310_checked

private def box12133_15_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram307_right.bind (run row12133Orientation.signs 28 0x812082a521a5a2b0a095ba8551a4b052b2a1b58050a954b8b0985098a095ba85ba819081a941b58050a951b8b198a28591a4a941a841a041))).map Grid.toRows)
private def box12133_15_gram311_run0 : Option (Grid 12) := box12133_15_gram311_run0Rows.map Grid.ofRows
private theorem box12133_15_gram311_run0_eq : (box12133_15_gram307_right.bind (run row12133Orientation.signs 28 0x812082a521a5a2b0a095ba8551a4b052b2a1b58050a954b8b0985098a095ba85ba819081a941b58050a951b8b198a28591a4a941a841a041)) = box12133_15_gram311_run0 := by decide +kernel

private theorem box12133_15_gram311_run : box12133_15_gram307_right.bind (run row12133Orientation.signs 28 0x812082a521a5a2b0a095ba8551a4b052b2a1b58050a954b8b0985098a095ba85ba819081a941b58050a951b8b198a28591a4a941a841a041) = box12133_15_gram311_run0 :=
  box12133_15_gram311_run0_eq

def box12133_15_gram311 : Tree 12 := .close 28 0x812082a521a5a2b0a095ba8551a4b052b2a1b58050a954b8b0985098a095ba85ba819081a941b58050a951b8b198a28591a4a941a841a041
private theorem box12133_15_gram311_checked : box12133_15_gram311.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram307_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram311_run (by decide +kernel)

def box12133_15_gram307 : Tree 12 := .split 6 0xb084b498b198918490844381 1 10 (131026520157509) box12133_15_gram308 box12133_15_gram311
private theorem box12133_15_gram307_checked : box12133_15_gram307.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram306_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram307_run box12133_15_gram307_left_eq box12133_15_gram307_right_eq box12133_15_gram308_checked box12133_15_gram311_checked

private def box12133_15_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram306_right.bind (run row12133Orientation.signs 29 0xa052a2b1b2a1a2b021a0b280a250ba40824050a942a5a095ba85b1a450a4b084a940a840b540421054b8b4985098ba85b08490844081a841a840))).map Grid.toRows)
private def box12133_15_gram312_run0 : Option (Grid 12) := box12133_15_gram312_run0Rows.map Grid.ofRows
private theorem box12133_15_gram312_run0_eq : (box12133_15_gram306_right.bind (run row12133Orientation.signs 29 0xa052a2b1b2a1a2b021a0b280a250ba40824050a942a5a095ba85b1a450a4b084a940a840b540421054b8b4985098ba85b08490844081a841a840)) = box12133_15_gram312_run0 := by decide +kernel

private theorem box12133_15_gram312_run : box12133_15_gram306_right.bind (run row12133Orientation.signs 29 0xa052a2b1b2a1a2b021a0b280a250ba40824050a942a5a095ba85b1a450a4b084a940a840b540421054b8b4985098ba85b08490844081a841a840) = box12133_15_gram312_run0 :=
  box12133_15_gram312_run0_eq

def box12133_15_gram312 : Tree 12 := .close 29 0xa052a2b1b2a1a2b021a0b280a250ba40824050a942a5a095ba85b1a450a4b084a940a840b540421054b8b4985098ba85b08490844081a841a840
private theorem box12133_15_gram312_checked : box12133_15_gram312.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram306_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram312_run (by decide +kernel)

def box12133_15_gram306 : Tree 12 := .split 7 0xa041b5805098b084908140818031 4 8 (48582726188716) box12133_15_gram307 box12133_15_gram312
private theorem box12133_15_gram306_checked : box12133_15_gram306.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram305_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram306_run box12133_15_gram306_left_eq box12133_15_gram306_right_eq box12133_15_gram307_checked box12133_15_gram312_checked

private def box12133_15_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram305_right.bind (run row12133Orientation.signs 9 0xa041b580b198b09850989084908140818031))).map Grid.toRows)
private def box12133_15_gram313_run0 : Option (Grid 12) := box12133_15_gram313_run0Rows.map Grid.ofRows
private theorem box12133_15_gram313_run0_eq : (box12133_15_gram305_right.bind (run row12133Orientation.signs 9 0xa041b580b198b09850989084908140818031)) = box12133_15_gram313_run0 := by decide +kernel

private theorem box12133_15_gram313_run : box12133_15_gram305_right.bind (run row12133Orientation.signs 9 0xa041b580b198b09850989084908140818031) = box12133_15_gram313_run0 :=
  box12133_15_gram313_run0_eq

private def box12133_15_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram313_run0 0 0 4 8 (48582726188716) false).map Grid.toRows)
private def box12133_15_gram313_left : Option (Grid 12) := box12133_15_gram313_leftRows.map Grid.ofRows
private theorem box12133_15_gram313_left_eq : splitChild? row12133Orientation.signs box12133_15_gram313_run0 0 0 4 8 (48582726188716) false = box12133_15_gram313_left := by decide +kernel

private def box12133_15_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram313_run0 0 0 4 8 (48582726188716) true).map Grid.toRows)
private def box12133_15_gram313_right : Option (Grid 12) := box12133_15_gram313_rightRows.map Grid.ofRows
private theorem box12133_15_gram313_right_eq : splitChild? row12133Orientation.signs box12133_15_gram313_run0 0 0 4 8 (48582726188716) true = box12133_15_gram313_right := by decide +kernel

private def box12133_15_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram313_left.bind (run row12133Orientation.signs 32 0xb32121b02130b120b210321021a5b2a1a251a2b02130b098b052324050a990b8ba85b052b2a1b581a2514251a89050a942a5a095ba8551a4a05154b851a454a1b58154b851a4b58050a954b8b3989381a941b58051b8b498b198b098938491849084ba814381a841))).map Grid.toRows)
private def box12133_15_gram314_run0 : Option (Grid 12) := box12133_15_gram314_run0Rows.map Grid.ofRows
private theorem box12133_15_gram314_run0_eq : (box12133_15_gram313_left.bind (run row12133Orientation.signs 32 0xb32121b02130b120b210321021a5b2a1a251a2b02130b098b052324050a990b8ba85b052b2a1b581a2514251a89050a942a5a095ba8551a4a05154b851a454a1b58154b851a4b58050a954b8b3989381a941b58051b8b498b198b098938491849084ba814381a841)) = box12133_15_gram314_run0 := by decide +kernel

private def box12133_15_gram314_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram314_run0.bind (run row12133Orientation.signs 20 0xb32121b02130b120b210321021a5b2a1a251a2b02130b098b052324050a990b8ba85b052b2a1b581))).map Grid.toRows)
private def box12133_15_gram314_run32 : Option (Grid 12) := box12133_15_gram314_run32Rows.map Grid.ofRows
private theorem box12133_15_gram314_run32_eq : (box12133_15_gram314_run0.bind (run row12133Orientation.signs 20 0xb32121b02130b120b210321021a5b2a1a251a2b02130b098b052324050a990b8ba85b052b2a1b581)) = box12133_15_gram314_run32 := by decide +kernel

private theorem box12133_15_gram314_run : box12133_15_gram313_left.bind (run row12133Orientation.signs 52 0xb32121b02130b120b210321021a5b2a1a251a2b02130b098b052324050a990b8ba85b052b2a1b581a2514251a89050a942a5a095ba8551a4a05154b851a454a1b58154b851a4b58050a954b8b3989381a941b58051b8b498b198b098938491849084ba814381a841) = box12133_15_gram314_run32 :=
  run_from_eq row12133Orientation.signs 32 20 0xb32121b02130b120b210321021a5b2a1a251a2b02130b098b052324050a990b8ba85b052b2a1b581a2514251a89050a942a5a095ba8551a4a05154b851a454a1b58154b851a4b58050a954b8b3989381a941b58051b8b498b198b098938491849084ba814381a841 box12133_15_gram314_run0_eq (box12133_15_gram314_run32_eq)

def box12133_15_gram314 : Tree 12 := .close 52 0xb32121b02130b120b210321021a5b2a1a251a2b02130b098b052324050a990b8ba85b052b2a1b581a2514251a89050a942a5a095ba8551a4a05154b851a454a1b58154b851a4b58050a954b8b3989381a941b58051b8b498b198b098938491849084ba814381a841
private theorem box12133_15_gram314_checked : box12133_15_gram314.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram313_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram314_run (by decide +kernel)

private def box12133_15_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram313_right.bind (run row12133Orientation.signs 7 0xb581b1a451a454b8b498ba85a841))).map Grid.toRows)
private def box12133_15_gram315_run0 : Option (Grid 12) := box12133_15_gram315_run0Rows.map Grid.ofRows
private theorem box12133_15_gram315_run0_eq : (box12133_15_gram313_right.bind (run row12133Orientation.signs 7 0xb581b1a451a454b8b498ba85a841)) = box12133_15_gram315_run0 := by decide +kernel

private theorem box12133_15_gram315_run : box12133_15_gram313_right.bind (run row12133Orientation.signs 7 0xb581b1a451a454b8b498ba85a841) = box12133_15_gram315_run0 :=
  box12133_15_gram315_run0_eq

def box12133_15_gram315 : Tree 12 := .close 7 0xb581b1a451a454b8b498ba85a841
private theorem box12133_15_gram315_checked : box12133_15_gram315.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram313_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram315_run (by decide +kernel)

def box12133_15_gram313 : Tree 12 := .split 9 0xa041b580b198b09850989084908140818031 4 8 (48582726188716) box12133_15_gram314 box12133_15_gram315
private theorem box12133_15_gram313_checked : box12133_15_gram313.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram305_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram313_run box12133_15_gram313_left_eq box12133_15_gram313_right_eq box12133_15_gram314_checked box12133_15_gram315_checked

def box12133_15_gram305 : Tree 12 := .split 0 0x0 1 8 (99733248854096) box12133_15_gram306 box12133_15_gram313
private theorem box12133_15_gram305_checked : box12133_15_gram305.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram304_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram305_run box12133_15_gram305_left_eq box12133_15_gram305_right_eq box12133_15_gram306_checked box12133_15_gram313_checked

private def box12133_15_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram304_right.bind (run row12133Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12133_15_gram316_run0 : Option (Grid 12) := box12133_15_gram316_run0Rows.map Grid.ofRows
private theorem box12133_15_gram316_run0_eq : (box12133_15_gram304_right.bind (run row12133Orientation.signs 1 0x91a4)) = box12133_15_gram316_run0 := by decide +kernel

private theorem box12133_15_gram316_run : box12133_15_gram304_right.bind (run row12133Orientation.signs 1 0x91a4) = box12133_15_gram316_run0 :=
  box12133_15_gram316_run0_eq

private def box12133_15_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram316_run0 0 0 1 8 (99733248854096) false).map Grid.toRows)
private def box12133_15_gram316_left : Option (Grid 12) := box12133_15_gram316_leftRows.map Grid.ofRows
private theorem box12133_15_gram316_left_eq : splitChild? row12133Orientation.signs box12133_15_gram316_run0 0 0 1 8 (99733248854096) false = box12133_15_gram316_left := by decide +kernel

private def box12133_15_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram316_run0 0 0 1 8 (99733248854096) true).map Grid.toRows)
private def box12133_15_gram316_right : Option (Grid 12) := box12133_15_gram316_rightRows.map Grid.ofRows
private theorem box12133_15_gram316_right_eq : splitChild? row12133Orientation.signs box12133_15_gram316_run0 0 0 1 8 (99733248854096) true = box12133_15_gram316_right := by decide +kernel

private def box12133_15_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram316_left.bind (run row12133Orientation.signs 9 0xb58151a45490b19850989084908140818031))).map Grid.toRows)
private def box12133_15_gram317_run0 : Option (Grid 12) := box12133_15_gram317_run0Rows.map Grid.ofRows
private theorem box12133_15_gram317_run0_eq : (box12133_15_gram316_left.bind (run row12133Orientation.signs 9 0xb58151a45490b19850989084908140818031)) = box12133_15_gram317_run0 := by decide +kernel

private theorem box12133_15_gram317_run : box12133_15_gram316_left.bind (run row12133Orientation.signs 9 0xb58151a45490b19850989084908140818031) = box12133_15_gram317_run0 :=
  box12133_15_gram317_run0_eq

private def box12133_15_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram317_run0 0 0 4 8 (48582726188716) false).map Grid.toRows)
private def box12133_15_gram317_left : Option (Grid 12) := box12133_15_gram317_leftRows.map Grid.ofRows
private theorem box12133_15_gram317_left_eq : splitChild? row12133Orientation.signs box12133_15_gram317_run0 0 0 4 8 (48582726188716) false = box12133_15_gram317_left := by decide +kernel

private def box12133_15_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram317_run0 0 0 4 8 (48582726188716) true).map Grid.toRows)
private def box12133_15_gram317_right : Option (Grid 12) := box12133_15_gram317_rightRows.map Grid.ofRows
private theorem box12133_15_gram317_right_eq : splitChild? row12133Orientation.signs box12133_15_gram317_run0 0 0 4 8 (48582726188716) true = box12133_15_gram317_right := by decide +kernel

private def box12133_15_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram317_left.bind (run row12133Orientation.signs 4 0x108551a454b8b481))).map Grid.toRows)
private def box12133_15_gram318_run0 : Option (Grid 12) := box12133_15_gram318_run0Rows.map Grid.ofRows
private theorem box12133_15_gram318_run0_eq : (box12133_15_gram317_left.bind (run row12133Orientation.signs 4 0x108551a454b8b481)) = box12133_15_gram318_run0 := by decide +kernel

private theorem box12133_15_gram318_run : box12133_15_gram317_left.bind (run row12133Orientation.signs 4 0x108551a454b8b481) = box12133_15_gram318_run0 :=
  box12133_15_gram318_run0_eq

def box12133_15_gram318 : Tree 12 := .close 4 0x108551a454b8b481
private theorem box12133_15_gram318_checked : box12133_15_gram318.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram317_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram318_run (by decide +kernel)

private def box12133_15_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram317_right.bind (run row12133Orientation.signs 7 0x50a4a04154b8b498509890844081))).map Grid.toRows)
private def box12133_15_gram319_run0 : Option (Grid 12) := box12133_15_gram319_run0Rows.map Grid.ofRows
private theorem box12133_15_gram319_run0_eq : (box12133_15_gram317_right.bind (run row12133Orientation.signs 7 0x50a4a04154b8b498509890844081)) = box12133_15_gram319_run0 := by decide +kernel

private theorem box12133_15_gram319_run : box12133_15_gram317_right.bind (run row12133Orientation.signs 7 0x50a4a04154b8b498509890844081) = box12133_15_gram319_run0 :=
  box12133_15_gram319_run0_eq

def box12133_15_gram319 : Tree 12 := .close 7 0x50a4a04154b8b498509890844081
private theorem box12133_15_gram319_checked : box12133_15_gram319.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram317_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram319_run (by decide +kernel)

def box12133_15_gram317 : Tree 12 := .split 9 0xb58151a45490b19850989084908140818031 4 8 (48582726188716) box12133_15_gram318 box12133_15_gram319
private theorem box12133_15_gram317_checked : box12133_15_gram317.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram316_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram317_run box12133_15_gram317_left_eq box12133_15_gram317_right_eq box12133_15_gram318_checked box12133_15_gram319_checked

private def box12133_15_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram316_right.bind (run row12133Orientation.signs 23 0x90b8b052b2a1b5815081a25151a9ba8551a454b8ba81b481a941b580b1985198b0985098918490849081a8418031))).map Grid.toRows)
private def box12133_15_gram320_run0 : Option (Grid 12) := box12133_15_gram320_run0Rows.map Grid.ofRows
private theorem box12133_15_gram320_run0_eq : (box12133_15_gram316_right.bind (run row12133Orientation.signs 23 0x90b8b052b2a1b5815081a25151a9ba8551a454b8ba81b481a941b580b1985198b0985098918490849081a8418031)) = box12133_15_gram320_run0 := by decide +kernel

private theorem box12133_15_gram320_run : box12133_15_gram316_right.bind (run row12133Orientation.signs 23 0x90b8b052b2a1b5815081a25151a9ba8551a454b8ba81b481a941b580b1985198b0985098918490849081a8418031) = box12133_15_gram320_run0 :=
  box12133_15_gram320_run0_eq

def box12133_15_gram320 : Tree 12 := .close 23 0x90b8b052b2a1b5815081a25151a9ba8551a454b8ba81b481a941b580b1985198b0985098918490849081a8418031
private theorem box12133_15_gram320_checked : box12133_15_gram320.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram316_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram320_run (by decide +kernel)

def box12133_15_gram316 : Tree 12 := .split 1 0x91a4 1 8 (99733248854096) box12133_15_gram317 box12133_15_gram320
private theorem box12133_15_gram316_checked : box12133_15_gram316.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram304_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram316_run box12133_15_gram316_left_eq box12133_15_gram316_right_eq box12133_15_gram317_checked box12133_15_gram320_checked

def box12133_15_gram304 : Tree 12 := .split 2 0xb4989184 1 10 (142265425513499) box12133_15_gram305 box12133_15_gram316
private theorem box12133_15_gram304_checked : box12133_15_gram304.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram303_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram304_run box12133_15_gram304_left_eq box12133_15_gram304_right_eq box12133_15_gram305_checked box12133_15_gram316_checked

private def box12133_15_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram303_right.bind (run row12133Orientation.signs 8 0xb580b184b0849041b498b19891844081))).map Grid.toRows)
private def box12133_15_gram321_run0 : Option (Grid 12) := box12133_15_gram321_run0Rows.map Grid.ofRows
private theorem box12133_15_gram321_run0_eq : (box12133_15_gram303_right.bind (run row12133Orientation.signs 8 0xb580b184b0849041b498b19891844081)) = box12133_15_gram321_run0 := by decide +kernel

private theorem box12133_15_gram321_run : box12133_15_gram303_right.bind (run row12133Orientation.signs 8 0xb580b184b0849041b498b19891844081) = box12133_15_gram321_run0 :=
  box12133_15_gram321_run0_eq

private def box12133_15_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram321_run0 0 0 1 10 (142265425513499) false).map Grid.toRows)
private def box12133_15_gram321_left : Option (Grid 12) := box12133_15_gram321_leftRows.map Grid.ofRows
private theorem box12133_15_gram321_left_eq : splitChild? row12133Orientation.signs box12133_15_gram321_run0 0 0 1 10 (142265425513499) false = box12133_15_gram321_left := by decide +kernel

private def box12133_15_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram321_run0 0 0 1 10 (142265425513499) true).map Grid.toRows)
private def box12133_15_gram321_right : Option (Grid 12) := box12133_15_gram321_rightRows.map Grid.ofRows
private theorem box12133_15_gram321_right_eq : splitChild? row12133Orientation.signs box12133_15_gram321_run0 0 0 1 10 (142265425513499) true = box12133_15_gram321_right := by decide +kernel

private def box12133_15_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram321_left.bind (run row12133Orientation.signs 4 0xba41ba84a841a041))).map Grid.toRows)
private def box12133_15_gram322_run0 : Option (Grid 12) := box12133_15_gram322_run0Rows.map Grid.ofRows
private theorem box12133_15_gram322_run0_eq : (box12133_15_gram321_left.bind (run row12133Orientation.signs 4 0xba41ba84a841a041)) = box12133_15_gram322_run0 := by decide +kernel

private theorem box12133_15_gram322_run : box12133_15_gram321_left.bind (run row12133Orientation.signs 4 0xba41ba84a841a041) = box12133_15_gram322_run0 :=
  box12133_15_gram322_run0_eq

private def box12133_15_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram322_run0 0 0 1 8 (99733248854096) false).map Grid.toRows)
private def box12133_15_gram322_left : Option (Grid 12) := box12133_15_gram322_leftRows.map Grid.ofRows
private theorem box12133_15_gram322_left_eq : splitChild? row12133Orientation.signs box12133_15_gram322_run0 0 0 1 8 (99733248854096) false = box12133_15_gram322_left := by decide +kernel

private def box12133_15_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram322_run0 0 0 1 8 (99733248854096) true).map Grid.toRows)
private def box12133_15_gram322_right : Option (Grid 12) := box12133_15_gram322_rightRows.map Grid.ofRows
private theorem box12133_15_gram322_right_eq : splitChild? row12133Orientation.signs box12133_15_gram322_run0 0 0 1 8 (99733248854096) true = box12133_15_gram322_right := by decide +kernel

private def box12133_15_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram322_left.bind (run row12133Orientation.signs 32 0xba2121b02150ba40b240a2105098a0b4b1a451a49054b052b27154a0425054b8b598ba85a0b4b731b5809580b280a8404210b1985098ba859184b0849084a0814081a8418031))).map Grid.toRows)
private def box12133_15_gram323_run0 : Option (Grid 12) := box12133_15_gram323_run0Rows.map Grid.ofRows
private theorem box12133_15_gram323_run0_eq : (box12133_15_gram322_left.bind (run row12133Orientation.signs 32 0xba2121b02150ba40b240a2105098a0b4b1a451a49054b052b27154a0425054b8b598ba85a0b4b731b5809580b280a8404210b1985098ba859184b0849084a0814081a8418031)) = box12133_15_gram323_run0 := by decide +kernel

private def box12133_15_gram323_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram323_run0.bind (run row12133Orientation.signs 3 0xba2121b02150))).map Grid.toRows)
private def box12133_15_gram323_run32 : Option (Grid 12) := box12133_15_gram323_run32Rows.map Grid.ofRows
private theorem box12133_15_gram323_run32_eq : (box12133_15_gram323_run0.bind (run row12133Orientation.signs 3 0xba2121b02150)) = box12133_15_gram323_run32 := by decide +kernel

private theorem box12133_15_gram323_run : box12133_15_gram322_left.bind (run row12133Orientation.signs 35 0xba2121b02150ba40b240a2105098a0b4b1a451a49054b052b27154a0425054b8b598ba85a0b4b731b5809580b280a8404210b1985098ba859184b0849084a0814081a8418031) = box12133_15_gram323_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0xba2121b02150ba40b240a2105098a0b4b1a451a49054b052b27154a0425054b8b598ba85a0b4b731b5809580b280a8404210b1985098ba859184b0849084a0814081a8418031 box12133_15_gram323_run0_eq (box12133_15_gram323_run32_eq)

def box12133_15_gram323 : Tree 12 := .close 35 0xba2121b02150ba40b240a2105098a0b4b1a451a49054b052b27154a0425054b8b598ba85a0b4b731b5809580b280a8404210b1985098ba859184b0849084a0814081a8418031
private theorem box12133_15_gram323_checked : box12133_15_gram323.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram322_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram323_run (by decide +kernel)

private def box12133_15_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram322_right.bind (run row12133Orientation.signs 27 0xa2b1b2a1a25121b02150ba40a0b4b1a451a4b052b271b73154b8b5985198ba85b1a4b5809580b2805098ba85b08490844081a8418031))).map Grid.toRows)
private def box12133_15_gram324_run0 : Option (Grid 12) := box12133_15_gram324_run0Rows.map Grid.ofRows
private theorem box12133_15_gram324_run0_eq : (box12133_15_gram322_right.bind (run row12133Orientation.signs 27 0xa2b1b2a1a25121b02150ba40a0b4b1a451a4b052b271b73154b8b5985198ba85b1a4b5809580b2805098ba85b08490844081a8418031)) = box12133_15_gram324_run0 := by decide +kernel

private theorem box12133_15_gram324_run : box12133_15_gram322_right.bind (run row12133Orientation.signs 27 0xa2b1b2a1a25121b02150ba40a0b4b1a451a4b052b271b73154b8b5985198ba85b1a4b5809580b2805098ba85b08490844081a8418031) = box12133_15_gram324_run0 :=
  box12133_15_gram324_run0_eq

def box12133_15_gram324 : Tree 12 := .close 27 0xa2b1b2a1a25121b02150ba40a0b4b1a451a4b052b271b73154b8b5985198ba85b1a4b5809580b2805098ba85b08490844081a8418031
private theorem box12133_15_gram324_checked : box12133_15_gram324.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram322_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram324_run (by decide +kernel)

def box12133_15_gram322 : Tree 12 := .split 4 0xba41ba84a841a041 1 8 (99733248854096) box12133_15_gram323 box12133_15_gram324
private theorem box12133_15_gram322_checked : box12133_15_gram322.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram321_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram322_run box12133_15_gram322_left_eq box12133_15_gram322_right_eq box12133_15_gram323_checked box12133_15_gram324_checked

private def box12133_15_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram321_right.bind (run row12133Orientation.signs 20 0xa2b1a2712130321021a771b372b1b2a1a271ba41b731b1a471b3ba85b1a4a840ba85ba81a841a041))).map Grid.toRows)
private def box12133_15_gram325_run0 : Option (Grid 12) := box12133_15_gram325_run0Rows.map Grid.ofRows
private theorem box12133_15_gram325_run0_eq : (box12133_15_gram321_right.bind (run row12133Orientation.signs 20 0xa2b1a2712130321021a771b372b1b2a1a271ba41b731b1a471b3ba85b1a4a840ba85ba81a841a041)) = box12133_15_gram325_run0 := by decide +kernel

private theorem box12133_15_gram325_run : box12133_15_gram321_right.bind (run row12133Orientation.signs 20 0xa2b1a2712130321021a771b372b1b2a1a271ba41b731b1a471b3ba85b1a4a840ba85ba81a841a041) = box12133_15_gram325_run0 :=
  box12133_15_gram325_run0_eq

def box12133_15_gram325 : Tree 12 := .close 20 0xa2b1a2712130321021a771b372b1b2a1a271ba41b731b1a471b3ba85b1a4a840ba85ba81a841a041
private theorem box12133_15_gram325_checked : box12133_15_gram325.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram321_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram325_run (by decide +kernel)

def box12133_15_gram321 : Tree 12 := .split 8 0xb580b184b0849041b498b19891844081 1 10 (142265425513499) box12133_15_gram322 box12133_15_gram325
private theorem box12133_15_gram321_checked : box12133_15_gram321.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram303_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram321_run box12133_15_gram321_left_eq box12133_15_gram321_right_eq box12133_15_gram322_checked box12133_15_gram325_checked

def box12133_15_gram303 : Tree 12 := .split 3 0x904140818031 4 8 (67289080423830) box12133_15_gram304 box12133_15_gram321
private theorem box12133_15_gram303_checked : box12133_15_gram303.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram289_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram303_run box12133_15_gram303_left_eq box12133_15_gram303_right_eq box12133_15_gram304_checked box12133_15_gram321_checked

def box12133_15_gram289 : Tree 12 := .split 0 0x0 1 8 (77740127095028) box12133_15_gram290 box12133_15_gram303
private theorem box12133_15_gram289_checked : box12133_15_gram289.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram288_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram289_run box12133_15_gram289_left_eq box12133_15_gram289_right_eq box12133_15_gram290_checked box12133_15_gram303_checked

private def box12133_15_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram288_right.bind (run row12133Orientation.signs 19 0xa1b4a1b3b4a3b1a3ba32ba71a371a271ba3121303210b19821a791a471a3a98343a1a371a831))).map Grid.toRows)
private def box12133_15_gram326_run0 : Option (Grid 12) := box12133_15_gram326_run0Rows.map Grid.ofRows
private theorem box12133_15_gram326_run0_eq : (box12133_15_gram288_right.bind (run row12133Orientation.signs 19 0xa1b4a1b3b4a3b1a3ba32ba71a371a271ba3121303210b19821a791a471a3a98343a1a371a831)) = box12133_15_gram326_run0 := by decide +kernel

private theorem box12133_15_gram326_run : box12133_15_gram288_right.bind (run row12133Orientation.signs 19 0xa1b4a1b3b4a3b1a3ba32ba71a371a271ba3121303210b19821a791a471a3a98343a1a371a831) = box12133_15_gram326_run0 :=
  box12133_15_gram326_run0_eq

def box12133_15_gram326 : Tree 12 := .close 19 0xa1b4a1b3b4a3b1a3ba32ba71a371a271ba3121303210b19821a791a471a3a98343a1a371a831
private theorem box12133_15_gram326_checked : box12133_15_gram326.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram288_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram326_run (by decide +kernel)

def box12133_15_gram288 : Tree 12 := .split 1 0xb498 1 10 (164743236225479) box12133_15_gram289 box12133_15_gram326
private theorem box12133_15_gram288_checked : box12133_15_gram288.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram287_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram288_run box12133_15_gram288_left_eq box12133_15_gram288_right_eq box12133_15_gram289_checked box12133_15_gram326_checked

private def box12133_15_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram287_right.bind (run row12133Orientation.signs 8 0x84b9b49884b9b49884b9b49884b9b498))).map Grid.toRows)
private def box12133_15_gram327_run0 : Option (Grid 12) := box12133_15_gram327_run0Rows.map Grid.ofRows
private theorem box12133_15_gram327_run0_eq : (box12133_15_gram287_right.bind (run row12133Orientation.signs 8 0x84b9b49884b9b49884b9b49884b9b498)) = box12133_15_gram327_run0 := by decide +kernel

private theorem box12133_15_gram327_run : box12133_15_gram287_right.bind (run row12133Orientation.signs 8 0x84b9b49884b9b49884b9b49884b9b498) = box12133_15_gram327_run0 :=
  box12133_15_gram327_run0_eq

def box12133_15_gram327 : Tree 12 := .close 8 0x84b9b49884b9b49884b9b49884b9b498
private theorem box12133_15_gram327_checked : box12133_15_gram327.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram287_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram327_run (by decide +kernel)

def box12133_15_gram287 : Tree 12 := .split 0 0x0 4 8 (104701788894059) box12133_15_gram288 box12133_15_gram327
theorem box12133_15_gram287_checked : box12133_15_gram287.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram286_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram287_run box12133_15_gram287_left_eq box12133_15_gram287_right_eq box12133_15_gram288_checked box12133_15_gram327_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
