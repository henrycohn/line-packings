module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram985_right.bind (run row17503Orientation.signs 2 0x93818031))).map Grid.toRows)
private def box17503_14_gram999_run0 : Option (Grid 11) := box17503_14_gram999_run0Rows.map Grid.ofRows
private theorem box17503_14_gram999_run0_eq : (box17503_14_gram985_right.bind (run row17503Orientation.signs 2 0x93818031)) = box17503_14_gram999_run0 := by decide +kernel

private theorem box17503_14_gram999_run : box17503_14_gram985_right.bind (run row17503Orientation.signs 2 0x93818031) = box17503_14_gram999_run0 :=
  box17503_14_gram999_run0_eq

private def box17503_14_gram999_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram999_run0 0 0 1 10 (114367572421611) false).map Grid.toRows)
private def box17503_14_gram999_left : Option (Grid 11) := box17503_14_gram999_leftRows.map Grid.ofRows
private theorem box17503_14_gram999_left_eq : splitChild? row17503Orientation.signs box17503_14_gram999_run0 0 0 1 10 (114367572421611) false = box17503_14_gram999_left := by decide +kernel

private def box17503_14_gram999_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram999_run0 0 0 1 10 (114367572421611) true).map Grid.toRows)
private def box17503_14_gram999_right : Option (Grid 11) := box17503_14_gram999_rightRows.map Grid.ofRows
private theorem box17503_14_gram999_right_eq : splitChild? row17503Orientation.signs box17503_14_gram999_run0 0 0 1 10 (114367572421611) true = box17503_14_gram999_right := by decide +kernel

private theorem box17503_14_gram1000_run : box17503_14_gram999_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram999_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram999_left

private def box17503_14_gram1000_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram999_left 0 0 8 10 (-139024183135517) false).map Grid.toRows)
private def box17503_14_gram1000_left : Option (Grid 11) := box17503_14_gram1000_leftRows.map Grid.ofRows
private theorem box17503_14_gram1000_left_eq : splitChild? row17503Orientation.signs box17503_14_gram999_left 0 0 8 10 (-139024183135517) false = box17503_14_gram1000_left := by decide +kernel

private def box17503_14_gram1000_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram999_left 0 0 8 10 (-139024183135517) true).map Grid.toRows)
private def box17503_14_gram1000_right : Option (Grid 11) := box17503_14_gram1000_rightRows.map Grid.ofRows
private theorem box17503_14_gram1000_right_eq : splitChild? row17503Orientation.signs box17503_14_gram999_left 0 0 8 10 (-139024183135517) true = box17503_14_gram1000_right := by decide +kernel

private def box17503_14_gram1001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1000_left.bind (run row17503Orientation.signs 8 0x90a1a941903195a891a882a5a285718387a184a1a081))).map Grid.toRows)
private def box17503_14_gram1001_run0 : Option (Grid 11) := box17503_14_gram1001_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1001_run0_eq : (box17503_14_gram1000_left.bind (run row17503Orientation.signs 8 0x90a1a941903195a891a882a5a285718387a184a1a081)) = box17503_14_gram1001_run0 := by decide +kernel

private def box17503_14_gram1001_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1001_run0.bind (run row17503Orientation.signs 3 0x90a1a9419031))).map Grid.toRows)
private def box17503_14_gram1001_run8 : Option (Grid 11) := box17503_14_gram1001_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1001_run8_eq : (box17503_14_gram1001_run0.bind (run row17503Orientation.signs 3 0x90a1a9419031)) = box17503_14_gram1001_run8 := by decide +kernel

private theorem box17503_14_gram1001_run : box17503_14_gram1000_left.bind (run row17503Orientation.signs 11 0x90a1a941903195a891a882a5a285718387a184a1a081) = box17503_14_gram1001_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x90a1a941903195a891a882a5a285718387a184a1a081 box17503_14_gram1001_run0_eq (box17503_14_gram1001_run8_eq)

private def box17503_14_gram1001_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1001_run8 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram1001_left : Option (Grid 11) := box17503_14_gram1001_leftRows.map Grid.ofRows
private theorem box17503_14_gram1001_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1001_run8 0 0 1 8 (140773561118213) false = box17503_14_gram1001_left := by decide +kernel

private def box17503_14_gram1001_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1001_run8 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram1001_right : Option (Grid 11) := box17503_14_gram1001_rightRows.map Grid.ofRows
private theorem box17503_14_gram1001_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1001_run8 0 0 1 8 (140773561118213) true = box17503_14_gram1001_right := by decide +kernel

private def box17503_14_gram1002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1001_left.bind (run row17503Orientation.signs 8 0x321021766194918064a7729690a2a692905292a172a12180a28582a0213032a8a28582a0a980958050a8a081a03174a17481a38190818031))).map Grid.toRows)
private def box17503_14_gram1002_run0 : Option (Grid 11) := box17503_14_gram1002_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1002_run0_eq : (box17503_14_gram1001_left.bind (run row17503Orientation.signs 8 0x321021766194918064a7729690a2a692905292a172a12180a28582a0213032a8a28582a0a980958050a8a081a03174a17481a38190818031)) = box17503_14_gram1002_run0 := by decide +kernel

private def box17503_14_gram1002_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1002_run0.bind (run row17503Orientation.signs 8 0x321021766194918064a7729690a2a692905292a172a12180a28582a0213032a8a28582a0a9809580))).map Grid.toRows)
private def box17503_14_gram1002_run8 : Option (Grid 11) := box17503_14_gram1002_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1002_run8_eq : (box17503_14_gram1002_run0.bind (run row17503Orientation.signs 8 0x321021766194918064a7729690a2a692905292a172a12180a28582a0213032a8a28582a0a9809580)) = box17503_14_gram1002_run8 := by decide +kernel

private def box17503_14_gram1002_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1002_run8.bind (run row17503Orientation.signs 8 0x321021766194918064a7729690a2a692905292a172a12180))).map Grid.toRows)
private def box17503_14_gram1002_run16 : Option (Grid 11) := box17503_14_gram1002_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1002_run16_eq : (box17503_14_gram1002_run8.bind (run row17503Orientation.signs 8 0x321021766194918064a7729690a2a692905292a172a12180)) = box17503_14_gram1002_run16 := by decide +kernel

private def box17503_14_gram1002_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1002_run16.bind (run row17503Orientation.signs 4 0x3210217661949180))).map Grid.toRows)
private def box17503_14_gram1002_run24 : Option (Grid 11) := box17503_14_gram1002_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1002_run24_eq : (box17503_14_gram1002_run16.bind (run row17503Orientation.signs 4 0x3210217661949180)) = box17503_14_gram1002_run24 := by decide +kernel

private theorem box17503_14_gram1002_run : box17503_14_gram1001_left.bind (run row17503Orientation.signs 28 0x321021766194918064a7729690a2a692905292a172a12180a28582a0213032a8a28582a0a980958050a8a081a03174a17481a38190818031) = box17503_14_gram1002_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x321021766194918064a7729690a2a692905292a172a12180a28582a0213032a8a28582a0a980958050a8a081a03174a17481a38190818031 box17503_14_gram1002_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x321021766194918064a7729690a2a692905292a172a12180a28582a0213032a8a28582a0a9809580 box17503_14_gram1002_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x321021766194918064a7729690a2a692905292a172a12180 box17503_14_gram1002_run16_eq (box17503_14_gram1002_run24_eq)))

def box17503_14_gram1002 : Tree 11 := .close 28 0x321021766194918064a7729690a2a692905292a172a12180a28582a0213032a8a28582a0a980958050a8a081a03174a17481a38190818031
private theorem box17503_14_gram1002_checked : box17503_14_gram1002.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1001_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1002_run (by decide +kernel)

private def box17503_14_gram1003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1001_right.bind (run row17503Orientation.signs 8 0x938153a891a87483718387a1a38143818031))).map Grid.toRows)
private def box17503_14_gram1003_run0 : Option (Grid 11) := box17503_14_gram1003_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1003_run0_eq : (box17503_14_gram1001_right.bind (run row17503Orientation.signs 8 0x938153a891a87483718387a1a38143818031)) = box17503_14_gram1003_run0 := by decide +kernel

private def box17503_14_gram1003_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1003_run0.bind (run row17503Orientation.signs 1 0x9381))).map Grid.toRows)
private def box17503_14_gram1003_run8 : Option (Grid 11) := box17503_14_gram1003_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1003_run8_eq : (box17503_14_gram1003_run0.bind (run row17503Orientation.signs 1 0x9381)) = box17503_14_gram1003_run8 := by decide +kernel

private theorem box17503_14_gram1003_run : box17503_14_gram1001_right.bind (run row17503Orientation.signs 9 0x938153a891a87483718387a1a38143818031) = box17503_14_gram1003_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x938153a891a87483718387a1a38143818031 box17503_14_gram1003_run0_eq (box17503_14_gram1003_run8_eq)

private def box17503_14_gram1003_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1003_run8 0 0 1 10 (108203419743134) false).map Grid.toRows)
private def box17503_14_gram1003_left : Option (Grid 11) := box17503_14_gram1003_leftRows.map Grid.ofRows
private theorem box17503_14_gram1003_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1003_run8 0 0 1 10 (108203419743134) false = box17503_14_gram1003_left := by decide +kernel

private def box17503_14_gram1003_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1003_run8 0 0 1 10 (108203419743134) true).map Grid.toRows)
private def box17503_14_gram1003_right : Option (Grid 11) := box17503_14_gram1003_rightRows.map Grid.ofRows
private theorem box17503_14_gram1003_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1003_run8 0 0 1 10 (108203419743134) true = box17503_14_gram1003_right := by decide +kernel

private def box17503_14_gram1004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1003_left.bind (run row17503Orientation.signs 8 0x75a1752121808240512021a972964296927692a172a142a1a251425121a051a850a85198954354a140a14381a081a03153a851a864a797a184a174a1a381a941))).map Grid.toRows)
private def box17503_14_gram1004_run0 : Option (Grid 11) := box17503_14_gram1004_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1004_run0_eq : (box17503_14_gram1003_left.bind (run row17503Orientation.signs 8 0x75a1752121808240512021a972964296927692a172a142a1a251425121a051a850a85198954354a140a14381a081a03153a851a864a797a184a174a1a381a941)) = box17503_14_gram1004_run0 := by decide +kernel

private def box17503_14_gram1004_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1004_run0.bind (run row17503Orientation.signs 8 0x75a1752121808240512021a972964296927692a172a142a1a251425121a051a850a85198954354a140a14381a081a031))).map Grid.toRows)
private def box17503_14_gram1004_run8 : Option (Grid 11) := box17503_14_gram1004_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1004_run8_eq : (box17503_14_gram1004_run0.bind (run row17503Orientation.signs 8 0x75a1752121808240512021a972964296927692a172a142a1a251425121a051a850a85198954354a140a14381a081a031)) = box17503_14_gram1004_run8 := by decide +kernel

private def box17503_14_gram1004_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1004_run8.bind (run row17503Orientation.signs 8 0x75a1752121808240512021a972964296927692a172a142a1a251425121a051a8))).map Grid.toRows)
private def box17503_14_gram1004_run16 : Option (Grid 11) := box17503_14_gram1004_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1004_run16_eq : (box17503_14_gram1004_run8.bind (run row17503Orientation.signs 8 0x75a1752121808240512021a972964296927692a172a142a1a251425121a051a8)) = box17503_14_gram1004_run16 := by decide +kernel

private def box17503_14_gram1004_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1004_run16.bind (run row17503Orientation.signs 8 0x75a1752121808240512021a972964296))).map Grid.toRows)
private def box17503_14_gram1004_run24 : Option (Grid 11) := box17503_14_gram1004_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1004_run24_eq : (box17503_14_gram1004_run16.bind (run row17503Orientation.signs 8 0x75a1752121808240512021a972964296)) = box17503_14_gram1004_run24 := by decide +kernel

private theorem box17503_14_gram1004_run : box17503_14_gram1003_left.bind (run row17503Orientation.signs 32 0x75a1752121808240512021a972964296927692a172a142a1a251425121a051a850a85198954354a140a14381a081a03153a851a864a797a184a174a1a381a941) = box17503_14_gram1004_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x75a1752121808240512021a972964296927692a172a142a1a251425121a051a850a85198954354a140a14381a081a03153a851a864a797a184a174a1a381a941 box17503_14_gram1004_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x75a1752121808240512021a972964296927692a172a142a1a251425121a051a850a85198954354a140a14381a081a031 box17503_14_gram1004_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x75a1752121808240512021a972964296927692a172a142a1a251425121a051a8 box17503_14_gram1004_run16_eq (box17503_14_gram1004_run24_eq)))

def box17503_14_gram1004 : Tree 11 := .close 32 0x75a1752121808240512021a972964296927692a172a142a1a251425121a051a850a85198954354a140a14381a081a03153a851a864a797a184a174a1a381a941
private theorem box17503_14_gram1004_checked : box17503_14_gram1004.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1003_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1004_run (by decide +kernel)

private def box17503_14_gram1005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1003_right.bind (run row17503Orientation.signs 8 0x763063206310321061a921a970a960a7a0967096927690766052a6716571a251725121a0519861945084954375a154a1a041403164a961a953a851a85198a697954397a154a170a1938143819081a371a941703191a851a8519891a495a3718387a184a140a1a381a081a941))).map Grid.toRows)
private def box17503_14_gram1005_run0 : Option (Grid 11) := box17503_14_gram1005_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1005_run0_eq : (box17503_14_gram1003_right.bind (run row17503Orientation.signs 8 0x763063206310321061a921a970a960a7a0967096927690766052a6716571a251725121a0519861945084954375a154a1a041403164a961a953a851a85198a697954397a154a170a1938143819081a371a941703191a851a8519891a495a3718387a184a140a1a381a081a941)) = box17503_14_gram1005_run0 := by decide +kernel

private def box17503_14_gram1005_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1005_run0.bind (run row17503Orientation.signs 8 0x763063206310321061a921a970a960a7a0967096927690766052a6716571a251725121a0519861945084954375a154a1a041403164a961a953a851a85198a697954397a154a170a1938143819081a371a941703191a851a8519891a4))).map Grid.toRows)
private def box17503_14_gram1005_run8 : Option (Grid 11) := box17503_14_gram1005_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1005_run8_eq : (box17503_14_gram1005_run0.bind (run row17503Orientation.signs 8 0x763063206310321061a921a970a960a7a0967096927690766052a6716571a251725121a0519861945084954375a154a1a041403164a961a953a851a85198a697954397a154a170a1938143819081a371a941703191a851a8519891a4)) = box17503_14_gram1005_run8 := by decide +kernel

private def box17503_14_gram1005_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1005_run8.bind (run row17503Orientation.signs 8 0x763063206310321061a921a970a960a7a0967096927690766052a6716571a251725121a0519861945084954375a154a1a041403164a961a953a851a85198a697954397a154a170a193814381))).map Grid.toRows)
private def box17503_14_gram1005_run16 : Option (Grid 11) := box17503_14_gram1005_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1005_run16_eq : (box17503_14_gram1005_run8.bind (run row17503Orientation.signs 8 0x763063206310321061a921a970a960a7a0967096927690766052a6716571a251725121a0519861945084954375a154a1a041403164a961a953a851a85198a697954397a154a170a193814381)) = box17503_14_gram1005_run16 := by decide +kernel

private def box17503_14_gram1005_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1005_run16.bind (run row17503Orientation.signs 8 0x763063206310321061a921a970a960a7a0967096927690766052a6716571a251725121a0519861945084954375a154a1a041403164a961a953a851a8))).map Grid.toRows)
private def box17503_14_gram1005_run24 : Option (Grid 11) := box17503_14_gram1005_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1005_run24_eq : (box17503_14_gram1005_run16.bind (run row17503Orientation.signs 8 0x763063206310321061a921a970a960a7a0967096927690766052a6716571a251725121a0519861945084954375a154a1a041403164a961a953a851a8)) = box17503_14_gram1005_run24 := by decide +kernel

private def box17503_14_gram1005_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1005_run24.bind (run row17503Orientation.signs 8 0x763063206310321061a921a970a960a7a0967096927690766052a6716571a251725121a05198619450849543))).map Grid.toRows)
private def box17503_14_gram1005_run32 : Option (Grid 11) := box17503_14_gram1005_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1005_run32_eq : (box17503_14_gram1005_run24.bind (run row17503Orientation.signs 8 0x763063206310321061a921a970a960a7a0967096927690766052a6716571a251725121a05198619450849543)) = box17503_14_gram1005_run32 := by decide +kernel

private def box17503_14_gram1005_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1005_run32.bind (run row17503Orientation.signs 8 0x763063206310321061a921a970a960a7a0967096927690766052a671))).map Grid.toRows)
private def box17503_14_gram1005_run40 : Option (Grid 11) := box17503_14_gram1005_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1005_run40_eq : (box17503_14_gram1005_run32.bind (run row17503Orientation.signs 8 0x763063206310321061a921a970a960a7a0967096927690766052a671)) = box17503_14_gram1005_run40 := by decide +kernel

private def box17503_14_gram1005_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1005_run40.bind (run row17503Orientation.signs 6 0x763063206310321061a921a9))).map Grid.toRows)
private def box17503_14_gram1005_run48 : Option (Grid 11) := box17503_14_gram1005_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1005_run48_eq : (box17503_14_gram1005_run40.bind (run row17503Orientation.signs 6 0x763063206310321061a921a9)) = box17503_14_gram1005_run48 := by decide +kernel

private theorem box17503_14_gram1005_run : box17503_14_gram1003_right.bind (run row17503Orientation.signs 54 0x763063206310321061a921a970a960a7a0967096927690766052a6716571a251725121a0519861945084954375a154a1a041403164a961a953a851a85198a697954397a154a170a1938143819081a371a941703191a851a8519891a495a3718387a184a140a1a381a081a941) = box17503_14_gram1005_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x763063206310321061a921a970a960a7a0967096927690766052a6716571a251725121a0519861945084954375a154a1a041403164a961a953a851a85198a697954397a154a170a1938143819081a371a941703191a851a8519891a495a3718387a184a140a1a381a081a941 box17503_14_gram1005_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x763063206310321061a921a970a960a7a0967096927690766052a6716571a251725121a0519861945084954375a154a1a041403164a961a953a851a85198a697954397a154a170a1938143819081a371a941703191a851a8519891a4 box17503_14_gram1005_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x763063206310321061a921a970a960a7a0967096927690766052a6716571a251725121a0519861945084954375a154a1a041403164a961a953a851a85198a697954397a154a170a193814381 box17503_14_gram1005_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x763063206310321061a921a970a960a7a0967096927690766052a6716571a251725121a0519861945084954375a154a1a041403164a961a953a851a8 box17503_14_gram1005_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x763063206310321061a921a970a960a7a0967096927690766052a6716571a251725121a05198619450849543 box17503_14_gram1005_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x763063206310321061a921a970a960a7a0967096927690766052a671 box17503_14_gram1005_run40_eq (box17503_14_gram1005_run48_eq))))))

def box17503_14_gram1005 : Tree 11 := .close 54 0x763063206310321061a921a970a960a7a0967096927690766052a6716571a251725121a0519861945084954375a154a1a041403164a961a953a851a85198a697954397a154a170a1938143819081a371a941703191a851a8519891a495a3718387a184a140a1a381a081a941
private theorem box17503_14_gram1005_checked : box17503_14_gram1005.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1003_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1005_run (by decide +kernel)

def box17503_14_gram1003 : Tree 11 := .split 9 0x938153a891a87483718387a1a38143818031 1 10 (108203419743134) box17503_14_gram1004 box17503_14_gram1005
private theorem box17503_14_gram1003_checked : box17503_14_gram1003.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1001_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1003_run box17503_14_gram1003_left_eq box17503_14_gram1003_right_eq box17503_14_gram1004_checked box17503_14_gram1005_checked

def box17503_14_gram1001 : Tree 11 := .split 11 0x90a1a941903195a891a882a5a285718387a184a1a081 1 8 (140773561118213) box17503_14_gram1002 box17503_14_gram1003
private theorem box17503_14_gram1001_checked : box17503_14_gram1001.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1000_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1001_run box17503_14_gram1001_left_eq box17503_14_gram1001_right_eq box17503_14_gram1002_checked box17503_14_gram1003_checked

private def box17503_14_gram1006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1000_right.bind (run row17503Orientation.signs 5 0x90839381a03191a8a381))).map Grid.toRows)
private def box17503_14_gram1006_run0 : Option (Grid 11) := box17503_14_gram1006_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1006_run0_eq : (box17503_14_gram1000_right.bind (run row17503Orientation.signs 5 0x90839381a03191a8a381)) = box17503_14_gram1006_run0 := by decide +kernel

private theorem box17503_14_gram1006_run : box17503_14_gram1000_right.bind (run row17503Orientation.signs 5 0x90839381a03191a8a381) = box17503_14_gram1006_run0 :=
  box17503_14_gram1006_run0_eq

private def box17503_14_gram1006_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1006_run0 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram1006_left : Option (Grid 11) := box17503_14_gram1006_leftRows.map Grid.ofRows
private theorem box17503_14_gram1006_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1006_run0 0 0 1 8 (140773561118213) false = box17503_14_gram1006_left := by decide +kernel

private def box17503_14_gram1006_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1006_run0 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram1006_right : Option (Grid 11) := box17503_14_gram1006_rightRows.map Grid.ofRows
private theorem box17503_14_gram1006_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1006_run0 0 0 1 8 (140773561118213) true = box17503_14_gram1006_right := by decide +kernel

private def box17503_14_gram1007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1006_left.bind (run row17503Orientation.signs 8 0x9642643292a142a1a980a9403240214043104298409863a732a77296927690a2a6929762905292a172a142a142a021a0a28582a0a285408182a0a980958050a8908484a190a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_14_gram1007_run0 : Option (Grid 11) := box17503_14_gram1007_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1007_run0_eq : (box17503_14_gram1006_left.bind (run row17503Orientation.signs 8 0x9642643292a142a1a980a9403240214043104298409863a732a77296927690a2a6929762905292a172a142a142a021a0a28582a0a285408182a0a980958050a8908484a190a140a1a981a381a0818031)) = box17503_14_gram1007_run0 := by decide +kernel

private def box17503_14_gram1007_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1007_run0.bind (run row17503Orientation.signs 8 0x9642643292a142a1a980a9403240214043104298409863a732a77296927690a2a6929762905292a172a142a142a021a0a28582a0a285408182a0a980958050a8))).map Grid.toRows)
private def box17503_14_gram1007_run8 : Option (Grid 11) := box17503_14_gram1007_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1007_run8_eq : (box17503_14_gram1007_run0.bind (run row17503Orientation.signs 8 0x9642643292a142a1a980a9403240214043104298409863a732a77296927690a2a6929762905292a172a142a142a021a0a28582a0a285408182a0a980958050a8)) = box17503_14_gram1007_run8 := by decide +kernel

private def box17503_14_gram1007_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1007_run8.bind (run row17503Orientation.signs 8 0x9642643292a142a1a980a9403240214043104298409863a732a77296927690a2a6929762905292a172a142a142a021a0))).map Grid.toRows)
private def box17503_14_gram1007_run16 : Option (Grid 11) := box17503_14_gram1007_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1007_run16_eq : (box17503_14_gram1007_run8.bind (run row17503Orientation.signs 8 0x9642643292a142a1a980a9403240214043104298409863a732a77296927690a2a6929762905292a172a142a142a021a0)) = box17503_14_gram1007_run16 := by decide +kernel

private def box17503_14_gram1007_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1007_run16.bind (run row17503Orientation.signs 8 0x9642643292a142a1a980a9403240214043104298409863a732a77296927690a2))).map Grid.toRows)
private def box17503_14_gram1007_run24 : Option (Grid 11) := box17503_14_gram1007_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1007_run24_eq : (box17503_14_gram1007_run16.bind (run row17503Orientation.signs 8 0x9642643292a142a1a980a9403240214043104298409863a732a77296927690a2)) = box17503_14_gram1007_run24 := by decide +kernel

private def box17503_14_gram1007_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1007_run24.bind (run row17503Orientation.signs 8 0x9642643292a142a1a980a94032402140))).map Grid.toRows)
private def box17503_14_gram1007_run32 : Option (Grid 11) := box17503_14_gram1007_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1007_run32_eq : (box17503_14_gram1007_run24.bind (run row17503Orientation.signs 8 0x9642643292a142a1a980a94032402140)) = box17503_14_gram1007_run32 := by decide +kernel

private theorem box17503_14_gram1007_run : box17503_14_gram1006_left.bind (run row17503Orientation.signs 40 0x9642643292a142a1a980a9403240214043104298409863a732a77296927690a2a6929762905292a172a142a142a021a0a28582a0a285408182a0a980958050a8908484a190a140a1a981a381a0818031) = box17503_14_gram1007_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x9642643292a142a1a980a9403240214043104298409863a732a77296927690a2a6929762905292a172a142a142a021a0a28582a0a285408182a0a980958050a8908484a190a140a1a981a381a0818031 box17503_14_gram1007_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x9642643292a142a1a980a9403240214043104298409863a732a77296927690a2a6929762905292a172a142a142a021a0a28582a0a285408182a0a980958050a8 box17503_14_gram1007_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x9642643292a142a1a980a9403240214043104298409863a732a77296927690a2a6929762905292a172a142a142a021a0 box17503_14_gram1007_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x9642643292a142a1a980a9403240214043104298409863a732a77296927690a2 box17503_14_gram1007_run24_eq (box17503_14_gram1007_run32_eq))))

def box17503_14_gram1007 : Tree 11 := .close 40 0x9642643292a142a1a980a9403240214043104298409863a732a77296927690a2a6929762905292a172a142a142a021a0a28582a0a285408182a0a980958050a8908484a190a140a1a981a381a0818031
private theorem box17503_14_gram1007_checked : box17503_14_gram1007.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1006_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1007_run (by decide +kernel)

private def box17503_14_gram1008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1006_right.bind (run row17503Orientation.signs 8 0x718387a5a28582a0a28575a182a0a98051a8a2857183908182a042a0512091a850a887a190a140a1a981a0818031))).map Grid.toRows)
private def box17503_14_gram1008_run0 : Option (Grid 11) := box17503_14_gram1008_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1008_run0_eq : (box17503_14_gram1006_right.bind (run row17503Orientation.signs 8 0x718387a5a28582a0a28575a182a0a98051a8a2857183908182a042a0512091a850a887a190a140a1a981a0818031)) = box17503_14_gram1008_run0 := by decide +kernel

private def box17503_14_gram1008_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1008_run0.bind (run row17503Orientation.signs 8 0x718387a5a28582a0a28575a182a0a98051a8a2857183908182a042a05120))).map Grid.toRows)
private def box17503_14_gram1008_run8 : Option (Grid 11) := box17503_14_gram1008_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1008_run8_eq : (box17503_14_gram1008_run0.bind (run row17503Orientation.signs 8 0x718387a5a28582a0a28575a182a0a98051a8a2857183908182a042a05120)) = box17503_14_gram1008_run8 := by decide +kernel

private def box17503_14_gram1008_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1008_run8.bind (run row17503Orientation.signs 7 0x718387a5a28582a0a28575a182a0))).map Grid.toRows)
private def box17503_14_gram1008_run16 : Option (Grid 11) := box17503_14_gram1008_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1008_run16_eq : (box17503_14_gram1008_run8.bind (run row17503Orientation.signs 7 0x718387a5a28582a0a28575a182a0)) = box17503_14_gram1008_run16 := by decide +kernel

private theorem box17503_14_gram1008_run : box17503_14_gram1006_right.bind (run row17503Orientation.signs 23 0x718387a5a28582a0a28575a182a0a98051a8a2857183908182a042a0512091a850a887a190a140a1a981a0818031) = box17503_14_gram1008_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x718387a5a28582a0a28575a182a0a98051a8a2857183908182a042a0512091a850a887a190a140a1a981a0818031 box17503_14_gram1008_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x718387a5a28582a0a28575a182a0a98051a8a2857183908182a042a05120 box17503_14_gram1008_run8_eq (box17503_14_gram1008_run16_eq))

private def box17503_14_gram1008_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1008_run16 0 0 1 10 (108203419743134) false).map Grid.toRows)
private def box17503_14_gram1008_left : Option (Grid 11) := box17503_14_gram1008_leftRows.map Grid.ofRows
private theorem box17503_14_gram1008_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1008_run16 0 0 1 10 (108203419743134) false = box17503_14_gram1008_left := by decide +kernel

private def box17503_14_gram1008_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1008_run16 0 0 1 10 (108203419743134) true).map Grid.toRows)
private def box17503_14_gram1008_right : Option (Grid 11) := box17503_14_gram1008_rightRows.map Grid.ofRows
private theorem box17503_14_gram1008_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1008_run16 0 0 1 10 (108203419743134) true = box17503_14_gram1008_right := by decide +kernel

private def box17503_14_gram1009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1008_left.bind (run row17503Orientation.signs 8 0x52a1a24121805120821021a950a8429882a721a7729692769184718397a187a184a192a172a1a08121a0))).map Grid.toRows)
private def box17503_14_gram1009_run0 : Option (Grid 11) := box17503_14_gram1009_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1009_run0_eq : (box17503_14_gram1008_left.bind (run row17503Orientation.signs 8 0x52a1a24121805120821021a950a8429882a721a7729692769184718397a187a184a192a172a1a08121a0)) = box17503_14_gram1009_run0 := by decide +kernel

private def box17503_14_gram1009_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1009_run0.bind (run row17503Orientation.signs 8 0x52a1a24121805120821021a950a8429882a721a7729692769184))).map Grid.toRows)
private def box17503_14_gram1009_run8 : Option (Grid 11) := box17503_14_gram1009_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1009_run8_eq : (box17503_14_gram1009_run0.bind (run row17503Orientation.signs 8 0x52a1a24121805120821021a950a8429882a721a7729692769184)) = box17503_14_gram1009_run8 := by decide +kernel

private def box17503_14_gram1009_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1009_run8.bind (run row17503Orientation.signs 5 0x52a1a241218051208210))).map Grid.toRows)
private def box17503_14_gram1009_run16 : Option (Grid 11) := box17503_14_gram1009_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1009_run16_eq : (box17503_14_gram1009_run8.bind (run row17503Orientation.signs 5 0x52a1a241218051208210)) = box17503_14_gram1009_run16 := by decide +kernel

private theorem box17503_14_gram1009_run : box17503_14_gram1008_left.bind (run row17503Orientation.signs 21 0x52a1a24121805120821021a950a8429882a721a7729692769184718397a187a184a192a172a1a08121a0) = box17503_14_gram1009_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x52a1a24121805120821021a950a8429882a721a7729692769184718397a187a184a192a172a1a08121a0 box17503_14_gram1009_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x52a1a24121805120821021a950a8429882a721a7729692769184 box17503_14_gram1009_run8_eq (box17503_14_gram1009_run16_eq))

def box17503_14_gram1009 : Tree 11 := .close 21 0x52a1a24121805120821021a950a8429882a721a7729692769184718397a187a184a192a172a1a08121a0
private theorem box17503_14_gram1009_checked : box17503_14_gram1009.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1008_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1009_run (by decide +kernel)

private def box17503_14_gram1010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1008_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a94121a091a891a4718387a1))).map Grid.toRows)
private def box17503_14_gram1010_run0 : Option (Grid 11) := box17503_14_gram1010_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1010_run0_eq : (box17503_14_gram1008_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a94121a091a891a4718387a1)) = box17503_14_gram1010_run0 := by decide +kernel

private def box17503_14_gram1010_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1010_run0.bind (run row17503Orientation.signs 2 0x927697a1))).map Grid.toRows)
private def box17503_14_gram1010_run8 : Option (Grid 11) := box17503_14_gram1010_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1010_run8_eq : (box17503_14_gram1010_run0.bind (run row17503Orientation.signs 2 0x927697a1)) = box17503_14_gram1010_run8 := by decide +kernel

private theorem box17503_14_gram1010_run : box17503_14_gram1008_right.bind (run row17503Orientation.signs 10 0x927697a192a172a1a94121a091a891a4718387a1) = box17503_14_gram1010_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x927697a192a172a1a94121a091a891a4718387a1 box17503_14_gram1010_run0_eq (box17503_14_gram1010_run8_eq)

def box17503_14_gram1010 : Tree 11 := .close 10 0x927697a192a172a1a94121a091a891a4718387a1
private theorem box17503_14_gram1010_checked : box17503_14_gram1010.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1008_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1010_run (by decide +kernel)

def box17503_14_gram1008 : Tree 11 := .split 23 0x718387a5a28582a0a28575a182a0a98051a8a2857183908182a042a0512091a850a887a190a140a1a981a0818031 1 10 (108203419743134) box17503_14_gram1009 box17503_14_gram1010
private theorem box17503_14_gram1008_checked : box17503_14_gram1008.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1006_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1008_run box17503_14_gram1008_left_eq box17503_14_gram1008_right_eq box17503_14_gram1009_checked box17503_14_gram1010_checked

def box17503_14_gram1006 : Tree 11 := .split 5 0x90839381a03191a8a381 1 8 (140773561118213) box17503_14_gram1007 box17503_14_gram1008
private theorem box17503_14_gram1006_checked : box17503_14_gram1006.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1000_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1006_run box17503_14_gram1006_left_eq box17503_14_gram1006_right_eq box17503_14_gram1007_checked box17503_14_gram1008_checked

def box17503_14_gram1000 : Tree 11 := .split 0 0x0 8 10 (-139024183135517) box17503_14_gram1001 box17503_14_gram1006
private theorem box17503_14_gram1000_checked : box17503_14_gram1000.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram999_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1000_run box17503_14_gram1000_left_eq box17503_14_gram1000_right_eq box17503_14_gram1001_checked box17503_14_gram1006_checked

private def box17503_14_gram1011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram999_right.bind (run row17503Orientation.signs 7 0x903191a891a451a4718387a1a081))).map Grid.toRows)
private def box17503_14_gram1011_run0 : Option (Grid 11) := box17503_14_gram1011_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1011_run0_eq : (box17503_14_gram999_right.bind (run row17503Orientation.signs 7 0x903191a891a451a4718387a1a081)) = box17503_14_gram1011_run0 := by decide +kernel

private theorem box17503_14_gram1011_run : box17503_14_gram999_right.bind (run row17503Orientation.signs 7 0x903191a891a451a4718387a1a081) = box17503_14_gram1011_run0 :=
  box17503_14_gram1011_run0_eq

private def box17503_14_gram1011_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1011_run0 0 0 8 10 (-139024183135517) false).map Grid.toRows)
private def box17503_14_gram1011_left : Option (Grid 11) := box17503_14_gram1011_leftRows.map Grid.ofRows
private theorem box17503_14_gram1011_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1011_run0 0 0 8 10 (-139024183135517) false = box17503_14_gram1011_left := by decide +kernel

private def box17503_14_gram1011_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1011_run0 0 0 8 10 (-139024183135517) true).map Grid.toRows)
private def box17503_14_gram1011_right : Option (Grid 11) := box17503_14_gram1011_rightRows.map Grid.ofRows
private theorem box17503_14_gram1011_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1011_run0 0 0 8 10 (-139024183135517) true = box17503_14_gram1011_right := by decide +kernel

private def box17503_14_gram1012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1011_left.bind (run row17503Orientation.signs 7 0xa94195a891a882a5a285718387a1))).map Grid.toRows)
private def box17503_14_gram1012_run0 : Option (Grid 11) := box17503_14_gram1012_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1012_run0_eq : (box17503_14_gram1011_left.bind (run row17503Orientation.signs 7 0xa94195a891a882a5a285718387a1)) = box17503_14_gram1012_run0 := by decide +kernel

private theorem box17503_14_gram1012_run : box17503_14_gram1011_left.bind (run row17503Orientation.signs 7 0xa94195a891a882a5a285718387a1) = box17503_14_gram1012_run0 :=
  box17503_14_gram1012_run0_eq

private def box17503_14_gram1012_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1012_run0 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram1012_left : Option (Grid 11) := box17503_14_gram1012_leftRows.map Grid.ofRows
private theorem box17503_14_gram1012_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1012_run0 0 0 1 8 (140773561118213) false = box17503_14_gram1012_left := by decide +kernel

private def box17503_14_gram1012_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1012_run0 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram1012_right : Option (Grid 11) := box17503_14_gram1012_rightRows.map Grid.ofRows
private theorem box17503_14_gram1012_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1012_run0 0 0 1 8 (140773561118213) true = box17503_14_gram1012_right := by decide +kernel

private def box17503_14_gram1013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1012_left.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a1438184905198954354a14381408193a853a851a884a1a381938190818031))).map Grid.toRows)
private def box17503_14_gram1013_run0 : Option (Grid 11) := box17503_14_gram1013_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1013_run0_eq : (box17503_14_gram1012_left.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a1438184905198954354a14381408193a853a851a884a1a381938190818031)) = box17503_14_gram1013_run0 := by decide +kernel

private def box17503_14_gram1013_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1013_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a1438184905198954354a143814081))).map Grid.toRows)
private def box17503_14_gram1013_run8 : Option (Grid 11) := box17503_14_gram1013_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1013_run8_eq : (box17503_14_gram1013_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a1438184905198954354a143814081)) = box17503_14_gram1013_run8 := by decide +kernel

private def box17503_14_gram1013_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1013_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a151989543))).map Grid.toRows)
private def box17503_14_gram1013_run16 : Option (Grid 11) := box17503_14_gram1013_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1013_run16_eq : (box17503_14_gram1013_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a151989543)) = box17503_14_gram1013_run16 := by decide +kernel

private def box17503_14_gram1013_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1013_run16.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a1))).map Grid.toRows)
private def box17503_14_gram1013_run24 : Option (Grid 11) := box17503_14_gram1013_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1013_run24_eq : (box17503_14_gram1013_run16.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a1)) = box17503_14_gram1013_run24 := by decide +kernel

private def box17503_14_gram1013_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1013_run24.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198))).map Grid.toRows)
private def box17503_14_gram1013_run32 : Option (Grid 11) := box17503_14_gram1013_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1013_run32_eq : (box17503_14_gram1013_run24.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198)) = box17503_14_gram1013_run32 := by decide +kernel

private def box17503_14_gram1013_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1013_run32.bind (run row17503Orientation.signs 5 0x5198954354a151989543))).map Grid.toRows)
private def box17503_14_gram1013_run40 : Option (Grid 11) := box17503_14_gram1013_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1013_run40_eq : (box17503_14_gram1013_run32.bind (run row17503Orientation.signs 5 0x5198954354a151989543)) = box17503_14_gram1013_run40 := by decide +kernel

private theorem box17503_14_gram1013_run : box17503_14_gram1012_left.bind (run row17503Orientation.signs 45 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a1438184905198954354a14381408193a853a851a884a1a381938190818031) = box17503_14_gram1013_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a1438184905198954354a14381408193a853a851a884a1a381938190818031 box17503_14_gram1013_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a1438184905198954354a143814081 box17503_14_gram1013_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a151989543 box17503_14_gram1013_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a1 box17503_14_gram1013_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x5198954354a15198954354a15198954354a15198954354a15198 box17503_14_gram1013_run32_eq (box17503_14_gram1013_run40_eq)))))

private def box17503_14_gram1013_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1013_run40 0 0 1 10 (120531725100087) false).map Grid.toRows)
private def box17503_14_gram1013_left : Option (Grid 11) := box17503_14_gram1013_leftRows.map Grid.ofRows
private theorem box17503_14_gram1013_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1013_run40 0 0 1 10 (120531725100087) false = box17503_14_gram1013_left := by decide +kernel

private def box17503_14_gram1013_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1013_run40 0 0 1 10 (120531725100087) true).map Grid.toRows)
private def box17503_14_gram1013_right : Option (Grid 11) := box17503_14_gram1013_rightRows.map Grid.ofRows
private theorem box17503_14_gram1013_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1013_run40 0 0 1 10 (120531725100087) true = box17503_14_gram1013_right := by decide +kernel

private def box17503_14_gram1014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1013_left.bind (run row17503Orientation.signs 8 0xa9212180824021a942969276a28592a142a1a2517251425182a021a064a951a897a175a140a1a081a941a041))).map Grid.toRows)
private def box17503_14_gram1014_run0 : Option (Grid 11) := box17503_14_gram1014_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1014_run0_eq : (box17503_14_gram1013_left.bind (run row17503Orientation.signs 8 0xa9212180824021a942969276a28592a142a1a2517251425182a021a064a951a897a175a140a1a081a941a041)) = box17503_14_gram1014_run0 := by decide +kernel

private def box17503_14_gram1014_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1014_run0.bind (run row17503Orientation.signs 8 0xa9212180824021a942969276a28592a142a1a2517251425182a021a0))).map Grid.toRows)
private def box17503_14_gram1014_run8 : Option (Grid 11) := box17503_14_gram1014_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1014_run8_eq : (box17503_14_gram1014_run0.bind (run row17503Orientation.signs 8 0xa9212180824021a942969276a28592a142a1a2517251425182a021a0)) = box17503_14_gram1014_run8 := by decide +kernel

private def box17503_14_gram1014_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1014_run8.bind (run row17503Orientation.signs 6 0xa9212180824021a942969276))).map Grid.toRows)
private def box17503_14_gram1014_run16 : Option (Grid 11) := box17503_14_gram1014_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1014_run16_eq : (box17503_14_gram1014_run8.bind (run row17503Orientation.signs 6 0xa9212180824021a942969276)) = box17503_14_gram1014_run16 := by decide +kernel

private theorem box17503_14_gram1014_run : box17503_14_gram1013_left.bind (run row17503Orientation.signs 22 0xa9212180824021a942969276a28592a142a1a2517251425182a021a064a951a897a175a140a1a081a941a041) = box17503_14_gram1014_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa9212180824021a942969276a28592a142a1a2517251425182a021a064a951a897a175a140a1a081a941a041 box17503_14_gram1014_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa9212180824021a942969276a28592a142a1a2517251425182a021a0 box17503_14_gram1014_run8_eq (box17503_14_gram1014_run16_eq))

def box17503_14_gram1014 : Tree 11 := .close 22 0xa9212180824021a942969276a28592a142a1a2517251425182a021a064a951a897a175a140a1a081a941a041
private theorem box17503_14_gram1014_checked : box17503_14_gram1014.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1013_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1014_run (by decide +kernel)

private def box17503_14_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1013_right.bind (run row17503Orientation.signs 8 0x506260816571869061205098907661946084605275a18671657121a0849064a961a995a85198a09861949543504397a175a154a1938190814081a941703164a953a891a851a8519891a495a3718387a1a381a081a941))).map Grid.toRows)
private def box17503_14_gram1015_run0 : Option (Grid 11) := box17503_14_gram1015_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1015_run0_eq : (box17503_14_gram1013_right.bind (run row17503Orientation.signs 8 0x506260816571869061205098907661946084605275a18671657121a0849064a961a995a85198a09861949543504397a175a154a1938190814081a941703164a953a891a851a8519891a495a3718387a1a381a081a941)) = box17503_14_gram1015_run0 := by decide +kernel

private def box17503_14_gram1015_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1015_run0.bind (run row17503Orientation.signs 8 0x506260816571869061205098907661946084605275a18671657121a0849064a961a995a85198a09861949543504397a175a154a1938190814081a941703164a953a891a851a8))).map Grid.toRows)
private def box17503_14_gram1015_run8 : Option (Grid 11) := box17503_14_gram1015_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1015_run8_eq : (box17503_14_gram1015_run0.bind (run row17503Orientation.signs 8 0x506260816571869061205098907661946084605275a18671657121a0849064a961a995a85198a09861949543504397a175a154a1938190814081a941703164a953a891a851a8)) = box17503_14_gram1015_run8 := by decide +kernel

private def box17503_14_gram1015_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1015_run8.bind (run row17503Orientation.signs 8 0x506260816571869061205098907661946084605275a18671657121a0849064a961a995a85198a09861949543504397a175a154a19381))).map Grid.toRows)
private def box17503_14_gram1015_run16 : Option (Grid 11) := box17503_14_gram1015_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1015_run16_eq : (box17503_14_gram1015_run8.bind (run row17503Orientation.signs 8 0x506260816571869061205098907661946084605275a18671657121a0849064a961a995a85198a09861949543504397a175a154a19381)) = box17503_14_gram1015_run16 := by decide +kernel

private def box17503_14_gram1015_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1015_run16.bind (run row17503Orientation.signs 8 0x506260816571869061205098907661946084605275a18671657121a0849064a961a995a85198))).map Grid.toRows)
private def box17503_14_gram1015_run24 : Option (Grid 11) := box17503_14_gram1015_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1015_run24_eq : (box17503_14_gram1015_run16.bind (run row17503Orientation.signs 8 0x506260816571869061205098907661946084605275a18671657121a0849064a961a995a85198)) = box17503_14_gram1015_run24 := by decide +kernel

private def box17503_14_gram1015_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1015_run24.bind (run row17503Orientation.signs 8 0x506260816571869061205098907661946084605275a1))).map Grid.toRows)
private def box17503_14_gram1015_run32 : Option (Grid 11) := box17503_14_gram1015_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1015_run32_eq : (box17503_14_gram1015_run24.bind (run row17503Orientation.signs 8 0x506260816571869061205098907661946084605275a1)) = box17503_14_gram1015_run32 := by decide +kernel

private def box17503_14_gram1015_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1015_run32.bind (run row17503Orientation.signs 3 0x506260816571))).map Grid.toRows)
private def box17503_14_gram1015_run40 : Option (Grid 11) := box17503_14_gram1015_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1015_run40_eq : (box17503_14_gram1015_run32.bind (run row17503Orientation.signs 3 0x506260816571)) = box17503_14_gram1015_run40 := by decide +kernel

private theorem box17503_14_gram1015_run : box17503_14_gram1013_right.bind (run row17503Orientation.signs 43 0x506260816571869061205098907661946084605275a18671657121a0849064a961a995a85198a09861949543504397a175a154a1938190814081a941703164a953a891a851a8519891a495a3718387a1a381a081a941) = box17503_14_gram1015_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x506260816571869061205098907661946084605275a18671657121a0849064a961a995a85198a09861949543504397a175a154a1938190814081a941703164a953a891a851a8519891a495a3718387a1a381a081a941 box17503_14_gram1015_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x506260816571869061205098907661946084605275a18671657121a0849064a961a995a85198a09861949543504397a175a154a1938190814081a941703164a953a891a851a8 box17503_14_gram1015_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x506260816571869061205098907661946084605275a18671657121a0849064a961a995a85198a09861949543504397a175a154a19381 box17503_14_gram1015_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x506260816571869061205098907661946084605275a18671657121a0849064a961a995a85198 box17503_14_gram1015_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x506260816571869061205098907661946084605275a1 box17503_14_gram1015_run32_eq (box17503_14_gram1015_run40_eq)))))

def box17503_14_gram1015 : Tree 11 := .close 43 0x506260816571869061205098907661946084605275a18671657121a0849064a961a995a85198a09861949543504397a175a154a1938190814081a941703164a953a891a851a8519891a495a3718387a1a381a081a941
private theorem box17503_14_gram1015_checked : box17503_14_gram1015.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1013_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1015_run (by decide +kernel)

def box17503_14_gram1013 : Tree 11 := .split 45 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a1438184905198954354a14381408193a853a851a884a1a381938190818031 1 10 (120531725100087) box17503_14_gram1014 box17503_14_gram1015
private theorem box17503_14_gram1013_checked : box17503_14_gram1013.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1012_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1013_run box17503_14_gram1013_left_eq box17503_14_gram1013_right_eq box17503_14_gram1014_checked box17503_14_gram1015_checked

private def box17503_14_gram1016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1012_right.bind (run row17503Orientation.signs 8 0x10a7a096709690766052a6716571619475a164a961a95198a69795a397a1a941703153a891a851a850a8a098718387a1a3819381a08190818031))).map Grid.toRows)
private def box17503_14_gram1016_run0 : Option (Grid 11) := box17503_14_gram1016_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1016_run0_eq : (box17503_14_gram1012_right.bind (run row17503Orientation.signs 8 0x10a7a096709690766052a6716571619475a164a961a95198a69795a397a1a941703153a891a851a850a8a098718387a1a3819381a08190818031)) = box17503_14_gram1016_run0 := by decide +kernel

private def box17503_14_gram1016_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1016_run0.bind (run row17503Orientation.signs 8 0x10a7a096709690766052a6716571619475a164a961a95198a69795a397a1a941703153a891a851a850a8))).map Grid.toRows)
private def box17503_14_gram1016_run8 : Option (Grid 11) := box17503_14_gram1016_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1016_run8_eq : (box17503_14_gram1016_run0.bind (run row17503Orientation.signs 8 0x10a7a096709690766052a6716571619475a164a961a95198a69795a397a1a941703153a891a851a850a8)) = box17503_14_gram1016_run8 := by decide +kernel

private def box17503_14_gram1016_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1016_run8.bind (run row17503Orientation.signs 8 0x10a7a096709690766052a6716571619475a164a961a95198a697))).map Grid.toRows)
private def box17503_14_gram1016_run16 : Option (Grid 11) := box17503_14_gram1016_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1016_run16_eq : (box17503_14_gram1016_run8.bind (run row17503Orientation.signs 8 0x10a7a096709690766052a6716571619475a164a961a95198a697)) = box17503_14_gram1016_run16 := by decide +kernel

private def box17503_14_gram1016_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1016_run16.bind (run row17503Orientation.signs 5 0x10a7a096709690766052))).map Grid.toRows)
private def box17503_14_gram1016_run24 : Option (Grid 11) := box17503_14_gram1016_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1016_run24_eq : (box17503_14_gram1016_run16.bind (run row17503Orientation.signs 5 0x10a7a096709690766052)) = box17503_14_gram1016_run24 := by decide +kernel

private theorem box17503_14_gram1016_run : box17503_14_gram1012_right.bind (run row17503Orientation.signs 29 0x10a7a096709690766052a6716571619475a164a961a95198a69795a397a1a941703153a891a851a850a8a098718387a1a3819381a08190818031) = box17503_14_gram1016_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x10a7a096709690766052a6716571619475a164a961a95198a69795a397a1a941703153a891a851a850a8a098718387a1a3819381a08190818031 box17503_14_gram1016_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x10a7a096709690766052a6716571619475a164a961a95198a69795a397a1a941703153a891a851a850a8 box17503_14_gram1016_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x10a7a096709690766052a6716571619475a164a961a95198a697 box17503_14_gram1016_run16_eq (box17503_14_gram1016_run24_eq)))

def box17503_14_gram1016 : Tree 11 := .close 29 0x10a7a096709690766052a6716571619475a164a961a95198a69795a397a1a941703153a891a851a850a8a098718387a1a3819381a08190818031
private theorem box17503_14_gram1016_checked : box17503_14_gram1016.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1012_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1016_run (by decide +kernel)

def box17503_14_gram1012 : Tree 11 := .split 7 0xa94195a891a882a5a285718387a1 1 8 (140773561118213) box17503_14_gram1013 box17503_14_gram1016
private theorem box17503_14_gram1012_checked : box17503_14_gram1012.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1011_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1012_run box17503_14_gram1012_left_eq box17503_14_gram1012_right_eq box17503_14_gram1013_checked box17503_14_gram1016_checked

private def box17503_14_gram1017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1011_right.bind (run row17503Orientation.signs 2 0x90a1a941))).map Grid.toRows)
private def box17503_14_gram1017_run0 : Option (Grid 11) := box17503_14_gram1017_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1017_run0_eq : (box17503_14_gram1011_right.bind (run row17503Orientation.signs 2 0x90a1a941)) = box17503_14_gram1017_run0 := by decide +kernel

private theorem box17503_14_gram1017_run : box17503_14_gram1011_right.bind (run row17503Orientation.signs 2 0x90a1a941) = box17503_14_gram1017_run0 :=
  box17503_14_gram1017_run0_eq

private def box17503_14_gram1017_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1017_run0 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram1017_left : Option (Grid 11) := box17503_14_gram1017_leftRows.map Grid.ofRows
private theorem box17503_14_gram1017_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1017_run0 0 0 1 8 (140773561118213) false = box17503_14_gram1017_left := by decide +kernel

private def box17503_14_gram1017_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1017_run0 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram1017_right : Option (Grid 11) := box17503_14_gram1017_rightRows.map Grid.ofRows
private theorem box17503_14_gram1017_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1017_run0 0 0 1 8 (140773561118213) true = box17503_14_gram1017_right := by decide +kernel

private def box17503_14_gram1018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1017_left.bind (run row17503Orientation.signs 8 0x321032a92176619464a7a69292a19381a9419180612090a2905292a172a12180a28582a021a0a285605282a050a8954374a154a174814381a081a031a98053a851a884a1a3819381a08190818031))).map Grid.toRows)
private def box17503_14_gram1018_run0 : Option (Grid 11) := box17503_14_gram1018_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1018_run0_eq : (box17503_14_gram1017_left.bind (run row17503Orientation.signs 8 0x321032a92176619464a7a69292a19381a9419180612090a2905292a172a12180a28582a021a0a285605282a050a8954374a154a174814381a081a031a98053a851a884a1a3819381a08190818031)) = box17503_14_gram1018_run0 := by decide +kernel

private def box17503_14_gram1018_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1018_run0.bind (run row17503Orientation.signs 8 0x321032a92176619464a7a69292a19381a9419180612090a2905292a172a12180a28582a021a0a285605282a050a8954374a154a174814381a081a031a980))).map Grid.toRows)
private def box17503_14_gram1018_run8 : Option (Grid 11) := box17503_14_gram1018_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1018_run8_eq : (box17503_14_gram1018_run0.bind (run row17503Orientation.signs 8 0x321032a92176619464a7a69292a19381a9419180612090a2905292a172a12180a28582a021a0a285605282a050a8954374a154a174814381a081a031a980)) = box17503_14_gram1018_run8 := by decide +kernel

private def box17503_14_gram1018_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1018_run8.bind (run row17503Orientation.signs 8 0x321032a92176619464a7a69292a19381a9419180612090a2905292a172a12180a28582a021a0a285605282a050a8))).map Grid.toRows)
private def box17503_14_gram1018_run16 : Option (Grid 11) := box17503_14_gram1018_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1018_run16_eq : (box17503_14_gram1018_run8.bind (run row17503Orientation.signs 8 0x321032a92176619464a7a69292a19381a9419180612090a2905292a172a12180a28582a021a0a285605282a050a8)) = box17503_14_gram1018_run16 := by decide +kernel

private def box17503_14_gram1018_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1018_run16.bind (run row17503Orientation.signs 8 0x321032a92176619464a7a69292a19381a9419180612090a2905292a172a1))).map Grid.toRows)
private def box17503_14_gram1018_run24 : Option (Grid 11) := box17503_14_gram1018_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1018_run24_eq : (box17503_14_gram1018_run16.bind (run row17503Orientation.signs 8 0x321032a92176619464a7a69292a19381a9419180612090a2905292a172a1)) = box17503_14_gram1018_run24 := by decide +kernel

private def box17503_14_gram1018_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1018_run24.bind (run row17503Orientation.signs 7 0x321032a92176619464a7a69292a1))).map Grid.toRows)
private def box17503_14_gram1018_run32 : Option (Grid 11) := box17503_14_gram1018_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1018_run32_eq : (box17503_14_gram1018_run24.bind (run row17503Orientation.signs 7 0x321032a92176619464a7a69292a1)) = box17503_14_gram1018_run32 := by decide +kernel

private theorem box17503_14_gram1018_run : box17503_14_gram1017_left.bind (run row17503Orientation.signs 39 0x321032a92176619464a7a69292a19381a9419180612090a2905292a172a12180a28582a021a0a285605282a050a8954374a154a174814381a081a031a98053a851a884a1a3819381a08190818031) = box17503_14_gram1018_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x321032a92176619464a7a69292a19381a9419180612090a2905292a172a12180a28582a021a0a285605282a050a8954374a154a174814381a081a031a98053a851a884a1a3819381a08190818031 box17503_14_gram1018_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x321032a92176619464a7a69292a19381a9419180612090a2905292a172a12180a28582a021a0a285605282a050a8954374a154a174814381a081a031a980 box17503_14_gram1018_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x321032a92176619464a7a69292a19381a9419180612090a2905292a172a12180a28582a021a0a285605282a050a8 box17503_14_gram1018_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a92176619464a7a69292a19381a9419180612090a2905292a172a1 box17503_14_gram1018_run24_eq (box17503_14_gram1018_run32_eq))))

def box17503_14_gram1018 : Tree 11 := .close 39 0x321032a92176619464a7a69292a19381a9419180612090a2905292a172a12180a28582a021a0a285605282a050a8954374a154a174814381a081a031a98053a851a884a1a3819381a08190818031
private theorem box17503_14_gram1018_checked : box17503_14_gram1018.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1017_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1018_run (by decide +kernel)

private def box17503_14_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1017_right.bind (run row17503Orientation.signs 8 0x5198954354a19381438153a891a851a8718387a184a1a3818031))).map Grid.toRows)
private def box17503_14_gram1019_run0 : Option (Grid 11) := box17503_14_gram1019_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1019_run0_eq : (box17503_14_gram1017_right.bind (run row17503Orientation.signs 8 0x5198954354a19381438153a891a851a8718387a184a1a3818031)) = box17503_14_gram1019_run0 := by decide +kernel

private def box17503_14_gram1019_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1019_run0.bind (run row17503Orientation.signs 5 0x5198954354a193814381))).map Grid.toRows)
private def box17503_14_gram1019_run8 : Option (Grid 11) := box17503_14_gram1019_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1019_run8_eq : (box17503_14_gram1019_run0.bind (run row17503Orientation.signs 5 0x5198954354a193814381)) = box17503_14_gram1019_run8 := by decide +kernel

private theorem box17503_14_gram1019_run : box17503_14_gram1017_right.bind (run row17503Orientation.signs 13 0x5198954354a19381438153a891a851a8718387a184a1a3818031) = box17503_14_gram1019_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x5198954354a19381438153a891a851a8718387a184a1a3818031 box17503_14_gram1019_run0_eq (box17503_14_gram1019_run8_eq)

private def box17503_14_gram1019_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1019_run8 0 0 1 10 (120531725100087) false).map Grid.toRows)
private def box17503_14_gram1019_left : Option (Grid 11) := box17503_14_gram1019_leftRows.map Grid.ofRows
private theorem box17503_14_gram1019_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1019_run8 0 0 1 10 (120531725100087) false = box17503_14_gram1019_left := by decide +kernel

private def box17503_14_gram1019_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1019_run8 0 0 1 10 (120531725100087) true).map Grid.toRows)
private def box17503_14_gram1019_right : Option (Grid 11) := box17503_14_gram1019_rightRows.map Grid.ofRows
private theorem box17503_14_gram1019_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1019_run8 0 0 1 10 (120531725100087) true = box17503_14_gram1019_right := by decide +kernel

private def box17503_14_gram1020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1019_left.bind (run row17503Orientation.signs 8 0x312032a921a9927697a1a251725121a075a1a081a251a03151a8a381a941))).map Grid.toRows)
private def box17503_14_gram1020_run0 : Option (Grid 11) := box17503_14_gram1020_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1020_run0_eq : (box17503_14_gram1019_left.bind (run row17503Orientation.signs 8 0x312032a921a9927697a1a251725121a075a1a081a251a03151a8a381a941)) = box17503_14_gram1020_run0 := by decide +kernel

private def box17503_14_gram1020_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1020_run0.bind (run row17503Orientation.signs 7 0x312032a921a9927697a1a2517251))).map Grid.toRows)
private def box17503_14_gram1020_run8 : Option (Grid 11) := box17503_14_gram1020_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1020_run8_eq : (box17503_14_gram1020_run0.bind (run row17503Orientation.signs 7 0x312032a921a9927697a1a2517251)) = box17503_14_gram1020_run8 := by decide +kernel

private theorem box17503_14_gram1020_run : box17503_14_gram1019_left.bind (run row17503Orientation.signs 15 0x312032a921a9927697a1a251725121a075a1a081a251a03151a8a381a941) = box17503_14_gram1020_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x312032a921a9927697a1a251725121a075a1a081a251a03151a8a381a941 box17503_14_gram1020_run0_eq (box17503_14_gram1020_run8_eq)

def box17503_14_gram1020 : Tree 11 := .close 15 0x312032a921a9927697a1a251725121a075a1a081a251a03151a8a381a941
private theorem box17503_14_gram1020_checked : box17503_14_gram1020.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1019_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1020_run (by decide +kernel)

private def box17503_14_gram1021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1019_right.bind (run row17503Orientation.signs 8 0x512050982176907661947183615260526571725121a06480612087a56194605275a186716571a25121a064a961a995a8519861949543504397a175a154a1438190814081a941a031703164a953a891a851a8519891a47183954387a184a154a140a1a381a081a941))).map Grid.toRows)
private def box17503_14_gram1021_run0 : Option (Grid 11) := box17503_14_gram1021_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1021_run0_eq : (box17503_14_gram1019_right.bind (run row17503Orientation.signs 8 0x512050982176907661947183615260526571725121a06480612087a56194605275a186716571a25121a064a961a995a8519861949543504397a175a154a1438190814081a941a031703164a953a891a851a8519891a47183954387a184a154a140a1a381a081a941)) = box17503_14_gram1021_run0 := by decide +kernel

private def box17503_14_gram1021_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1021_run0.bind (run row17503Orientation.signs 8 0x512050982176907661947183615260526571725121a06480612087a56194605275a186716571a25121a064a961a995a8519861949543504397a175a154a1438190814081a941a031703164a953a891a851a8519891a47183))).map Grid.toRows)
private def box17503_14_gram1021_run8 : Option (Grid 11) := box17503_14_gram1021_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1021_run8_eq : (box17503_14_gram1021_run0.bind (run row17503Orientation.signs 8 0x512050982176907661947183615260526571725121a06480612087a56194605275a186716571a25121a064a961a995a8519861949543504397a175a154a1438190814081a941a031703164a953a891a851a8519891a47183)) = box17503_14_gram1021_run8 := by decide +kernel

private def box17503_14_gram1021_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1021_run8.bind (run row17503Orientation.signs 8 0x512050982176907661947183615260526571725121a06480612087a56194605275a186716571a25121a064a961a995a8519861949543504397a175a154a1438190814081a941a031))).map Grid.toRows)
private def box17503_14_gram1021_run16 : Option (Grid 11) := box17503_14_gram1021_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1021_run16_eq : (box17503_14_gram1021_run8.bind (run row17503Orientation.signs 8 0x512050982176907661947183615260526571725121a06480612087a56194605275a186716571a25121a064a961a995a8519861949543504397a175a154a1438190814081a941a031)) = box17503_14_gram1021_run16 := by decide +kernel

private def box17503_14_gram1021_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1021_run16.bind (run row17503Orientation.signs 8 0x512050982176907661947183615260526571725121a06480612087a56194605275a186716571a25121a064a961a995a85198619495435043))).map Grid.toRows)
private def box17503_14_gram1021_run24 : Option (Grid 11) := box17503_14_gram1021_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1021_run24_eq : (box17503_14_gram1021_run16.bind (run row17503Orientation.signs 8 0x512050982176907661947183615260526571725121a06480612087a56194605275a186716571a25121a064a961a995a85198619495435043)) = box17503_14_gram1021_run24 := by decide +kernel

private def box17503_14_gram1021_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1021_run24.bind (run row17503Orientation.signs 8 0x512050982176907661947183615260526571725121a06480612087a56194605275a186716571a251))).map Grid.toRows)
private def box17503_14_gram1021_run32 : Option (Grid 11) := box17503_14_gram1021_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1021_run32_eq : (box17503_14_gram1021_run24.bind (run row17503Orientation.signs 8 0x512050982176907661947183615260526571725121a06480612087a56194605275a186716571a251)) = box17503_14_gram1021_run32 := by decide +kernel

private def box17503_14_gram1021_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1021_run32.bind (run row17503Orientation.signs 8 0x512050982176907661947183615260526571725121a06480))).map Grid.toRows)
private def box17503_14_gram1021_run40 : Option (Grid 11) := box17503_14_gram1021_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1021_run40_eq : (box17503_14_gram1021_run32.bind (run row17503Orientation.signs 8 0x512050982176907661947183615260526571725121a06480)) = box17503_14_gram1021_run40 := by decide +kernel

private def box17503_14_gram1021_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1021_run40.bind (run row17503Orientation.signs 4 0x5120509821769076))).map Grid.toRows)
private def box17503_14_gram1021_run48 : Option (Grid 11) := box17503_14_gram1021_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1021_run48_eq : (box17503_14_gram1021_run40.bind (run row17503Orientation.signs 4 0x5120509821769076)) = box17503_14_gram1021_run48 := by decide +kernel

private theorem box17503_14_gram1021_run : box17503_14_gram1019_right.bind (run row17503Orientation.signs 52 0x512050982176907661947183615260526571725121a06480612087a56194605275a186716571a25121a064a961a995a8519861949543504397a175a154a1438190814081a941a031703164a953a891a851a8519891a47183954387a184a154a140a1a381a081a941) = box17503_14_gram1021_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x512050982176907661947183615260526571725121a06480612087a56194605275a186716571a25121a064a961a995a8519861949543504397a175a154a1438190814081a941a031703164a953a891a851a8519891a47183954387a184a154a140a1a381a081a941 box17503_14_gram1021_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x512050982176907661947183615260526571725121a06480612087a56194605275a186716571a25121a064a961a995a8519861949543504397a175a154a1438190814081a941a031703164a953a891a851a8519891a47183 box17503_14_gram1021_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x512050982176907661947183615260526571725121a06480612087a56194605275a186716571a25121a064a961a995a8519861949543504397a175a154a1438190814081a941a031 box17503_14_gram1021_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x512050982176907661947183615260526571725121a06480612087a56194605275a186716571a25121a064a961a995a85198619495435043 box17503_14_gram1021_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x512050982176907661947183615260526571725121a06480612087a56194605275a186716571a251 box17503_14_gram1021_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x512050982176907661947183615260526571725121a06480 box17503_14_gram1021_run40_eq (box17503_14_gram1021_run48_eq))))))

def box17503_14_gram1021 : Tree 11 := .close 52 0x512050982176907661947183615260526571725121a06480612087a56194605275a186716571a25121a064a961a995a8519861949543504397a175a154a1438190814081a941a031703164a953a891a851a8519891a47183954387a184a154a140a1a381a081a941
private theorem box17503_14_gram1021_checked : box17503_14_gram1021.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1019_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1021_run (by decide +kernel)

def box17503_14_gram1019 : Tree 11 := .split 13 0x5198954354a19381438153a891a851a8718387a184a1a3818031 1 10 (120531725100087) box17503_14_gram1020 box17503_14_gram1021
private theorem box17503_14_gram1019_checked : box17503_14_gram1019.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1017_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1019_run box17503_14_gram1019_left_eq box17503_14_gram1019_right_eq box17503_14_gram1020_checked box17503_14_gram1021_checked

def box17503_14_gram1017 : Tree 11 := .split 2 0x90a1a941 1 8 (140773561118213) box17503_14_gram1018 box17503_14_gram1019
private theorem box17503_14_gram1017_checked : box17503_14_gram1017.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1011_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1017_run box17503_14_gram1017_left_eq box17503_14_gram1017_right_eq box17503_14_gram1018_checked box17503_14_gram1019_checked

def box17503_14_gram1011 : Tree 11 := .split 7 0x903191a891a451a4718387a1a081 8 10 (-139024183135517) box17503_14_gram1012 box17503_14_gram1017
private theorem box17503_14_gram1011_checked : box17503_14_gram1011.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram999_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1011_run box17503_14_gram1011_left_eq box17503_14_gram1011_right_eq box17503_14_gram1012_checked box17503_14_gram1017_checked

def box17503_14_gram999 : Tree 11 := .split 2 0x93818031 1 10 (114367572421611) box17503_14_gram1000 box17503_14_gram1011
theorem box17503_14_gram999_checked : box17503_14_gram999.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram985_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram999_run box17503_14_gram999_left_eq box17503_14_gram999_right_eq box17503_14_gram1000_checked box17503_14_gram1011_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
