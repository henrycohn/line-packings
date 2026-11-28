module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box12.Bounds

/-! # Gram checks for row 12133 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_12_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram88_right.bind (run row12133Orientation.signs 3 0xba84b4984081))).map Grid.toRows)
private def box12133_12_gram134_run0 : Option (Grid 12) := box12133_12_gram134_run0Rows.map Grid.ofRows
private theorem box12133_12_gram134_run0_eq : (box12133_12_gram88_right.bind (run row12133Orientation.signs 3 0xba84b4984081)) = box12133_12_gram134_run0 := by decide +kernel

private theorem box12133_12_gram134_run : box12133_12_gram88_right.bind (run row12133Orientation.signs 3 0xba84b4984081) = box12133_12_gram134_run0 :=
  box12133_12_gram134_run0_eq

private def box12133_12_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram134_run0 0 0 1 10 (49338460039980) false).map Grid.toRows)
private def box12133_12_gram134_left : Option (Grid 12) := box12133_12_gram134_leftRows.map Grid.ofRows
private theorem box12133_12_gram134_left_eq : splitChild? row12133Orientation.signs box12133_12_gram134_run0 0 0 1 10 (49338460039980) false = box12133_12_gram134_left := by decide +kernel

private def box12133_12_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram134_run0 0 0 1 10 (49338460039980) true).map Grid.toRows)
private def box12133_12_gram134_right : Option (Grid 12) := box12133_12_gram134_rightRows.map Grid.ofRows
private theorem box12133_12_gram134_right_eq : splitChild? row12133Orientation.signs box12133_12_gram134_run0 0 0 1 10 (49338460039980) true = box12133_12_gram134_right := by decide +kernel

private def box12133_12_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram134_left.bind (run row12133Orientation.signs 2 0x42a1a041))).map Grid.toRows)
private def box12133_12_gram135_run0 : Option (Grid 12) := box12133_12_gram135_run0Rows.map Grid.ofRows
private theorem box12133_12_gram135_run0_eq : (box12133_12_gram134_left.bind (run row12133Orientation.signs 2 0x42a1a041)) = box12133_12_gram135_run0 := by decide +kernel

private theorem box12133_12_gram135_run : box12133_12_gram134_left.bind (run row12133Orientation.signs 2 0x42a1a041) = box12133_12_gram135_run0 :=
  box12133_12_gram135_run0_eq

private def box12133_12_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram135_run0 0 0 1 8 (141863825270063) false).map Grid.toRows)
private def box12133_12_gram135_left : Option (Grid 12) := box12133_12_gram135_leftRows.map Grid.ofRows
private theorem box12133_12_gram135_left_eq : splitChild? row12133Orientation.signs box12133_12_gram135_run0 0 0 1 8 (141863825270063) false = box12133_12_gram135_left := by decide +kernel

private def box12133_12_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram135_run0 0 0 1 8 (141863825270063) true).map Grid.toRows)
private def box12133_12_gram135_right : Option (Grid 12) := box12133_12_gram135_rightRows.map Grid.ofRows
private theorem box12133_12_gram135_right_eq : splitChild? row12133Orientation.signs box12133_12_gram135_run0 0 0 1 8 (141863825270063) true = box12133_12_gram135_right := by decide +kernel

private def box12133_12_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram135_left.bind (run row12133Orientation.signs 27 0xb0626032b271321021b772b6b7a1ba71b271213072b6ba84b243b7a1ba41b731a85032404210b1989184b0844381a0814081a8418031))).map Grid.toRows)
private def box12133_12_gram136_run0 : Option (Grid 12) := box12133_12_gram136_run0Rows.map Grid.ofRows
private theorem box12133_12_gram136_run0_eq : (box12133_12_gram135_left.bind (run row12133Orientation.signs 27 0xb0626032b271321021b772b6b7a1ba71b271213072b6ba84b243b7a1ba41b731a85032404210b1989184b0844381a0814081a8418031)) = box12133_12_gram136_run0 := by decide +kernel

private theorem box12133_12_gram136_run : box12133_12_gram135_left.bind (run row12133Orientation.signs 27 0xb0626032b271321021b772b6b7a1ba71b271213072b6ba84b243b7a1ba41b731a85032404210b1989184b0844381a0814081a8418031) = box12133_12_gram136_run0 :=
  box12133_12_gram136_run0_eq

def box12133_12_gram136 : Tree 12 := .close 27 0xb0626032b271321021b772b6b7a1ba71b271213072b6ba84b243b7a1ba41b731a85032404210b1989184b0844381a0814081a8418031
private theorem box12133_12_gram136_checked : box12133_12_gram136.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram135_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram136_run (by decide +kernel)

private def box12133_12_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram135_right.bind (run row12133Orientation.signs 2 0x40818031))).map Grid.toRows)
private def box12133_12_gram137_run0 : Option (Grid 12) := box12133_12_gram137_run0Rows.map Grid.ofRows
private theorem box12133_12_gram137_run0_eq : (box12133_12_gram135_right.bind (run row12133Orientation.signs 2 0x40818031)) = box12133_12_gram137_run0 := by decide +kernel

private theorem box12133_12_gram137_run : box12133_12_gram135_right.bind (run row12133Orientation.signs 2 0x40818031) = box12133_12_gram137_run0 :=
  box12133_12_gram137_run0_eq

private def box12133_12_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram137_run0 0 0 4 8 (83381185136534) false).map Grid.toRows)
private def box12133_12_gram137_left : Option (Grid 12) := box12133_12_gram137_leftRows.map Grid.ofRows
private theorem box12133_12_gram137_left_eq : splitChild? row12133Orientation.signs box12133_12_gram137_run0 0 0 4 8 (83381185136534) false = box12133_12_gram137_left := by decide +kernel

private def box12133_12_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram137_run0 0 0 4 8 (83381185136534) true).map Grid.toRows)
private def box12133_12_gram137_right : Option (Grid 12) := box12133_12_gram137_rightRows.map Grid.ofRows
private theorem box12133_12_gram137_right_eq : splitChild? row12133Orientation.signs box12133_12_gram137_run0 0 0 4 8 (83381185136534) true = box12133_12_gram137_right := by decide +kernel

private def box12133_12_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram137_left.bind (run row12133Orientation.signs 32 0x72b6b27154b8a6b772b6b5a1b27172b6b27172b6b27172b6b271213072b6b243b7a1ba51324042105183ba71ba41b73153805098b384b18490849031b580b4985398b19893849184b0434381))).map Grid.toRows)
private def box12133_12_gram138_run0 : Option (Grid 12) := box12133_12_gram138_run0Rows.map Grid.ofRows
private theorem box12133_12_gram138_run0_eq : (box12133_12_gram137_left.bind (run row12133Orientation.signs 32 0x72b6b27154b8a6b772b6b5a1b27172b6b27172b6b27172b6b271213072b6b243b7a1ba51324042105183ba71ba41b73153805098b384b18490849031b580b4985398b19893849184b0434381)) = box12133_12_gram138_run0 := by decide +kernel

private def box12133_12_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram138_run0.bind (run row12133Orientation.signs 6 0x72b6b27154b8a6b772b6b5a1))).map Grid.toRows)
private def box12133_12_gram138_run32 : Option (Grid 12) := box12133_12_gram138_run32Rows.map Grid.ofRows
private theorem box12133_12_gram138_run32_eq : (box12133_12_gram138_run0.bind (run row12133Orientation.signs 6 0x72b6b27154b8a6b772b6b5a1)) = box12133_12_gram138_run32 := by decide +kernel

private theorem box12133_12_gram138_run : box12133_12_gram137_left.bind (run row12133Orientation.signs 38 0x72b6b27154b8a6b772b6b5a1b27172b6b27172b6b27172b6b271213072b6b243b7a1ba51324042105183ba71ba41b73153805098b384b18490849031b580b4985398b19893849184b0434381) = box12133_12_gram138_run32 :=
  run_from_eq row12133Orientation.signs 32 6 0x72b6b27154b8a6b772b6b5a1b27172b6b27172b6b27172b6b271213072b6b243b7a1ba51324042105183ba71ba41b73153805098b384b18490849031b580b4985398b19893849184b0434381 box12133_12_gram138_run0_eq (box12133_12_gram138_run32_eq)

private def box12133_12_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram138_run32 0 0 1 10 (37963310762219) false).map Grid.toRows)
private def box12133_12_gram138_left : Option (Grid 12) := box12133_12_gram138_leftRows.map Grid.ofRows
private theorem box12133_12_gram138_left_eq : splitChild? row12133Orientation.signs box12133_12_gram138_run32 0 0 1 10 (37963310762219) false = box12133_12_gram138_left := by decide +kernel

private def box12133_12_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram138_run32 0 0 1 10 (37963310762219) true).map Grid.toRows)
private def box12133_12_gram138_right : Option (Grid 12) := box12133_12_gram138_rightRows.map Grid.ofRows
private theorem box12133_12_gram138_right_eq : splitChild? row12133Orientation.signs box12133_12_gram138_run32 0 0 1 10 (37963310762219) true = box12133_12_gram138_right := by decide +kernel

private def box12133_12_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram138_left.bind (run row12133Orientation.signs 23 0x7185517272b187a175a1a871b2312130321021b7518772b6b7a687b471b374b1b7a175a174a1ba71b271ba41a841))).map Grid.toRows)
private def box12133_12_gram139_run0 : Option (Grid 12) := box12133_12_gram139_run0Rows.map Grid.ofRows
private theorem box12133_12_gram139_run0_eq : (box12133_12_gram138_left.bind (run row12133Orientation.signs 23 0x7185517272b187a175a1a871b2312130321021b7518772b6b7a687b471b374b1b7a175a174a1ba71b271ba41a841)) = box12133_12_gram139_run0 := by decide +kernel

private theorem box12133_12_gram139_run : box12133_12_gram138_left.bind (run row12133Orientation.signs 23 0x7185517272b187a175a1a871b2312130321021b7518772b6b7a687b471b374b1b7a175a174a1ba71b271ba41a841) = box12133_12_gram139_run0 :=
  box12133_12_gram139_run0_eq

def box12133_12_gram139 : Tree 12 := .close 23 0x7185517272b187a175a1a871b2312130321021b7518772b6b7a687b471b374b1b7a175a174a1ba71b271ba41a841
private theorem box12133_12_gram139_checked : box12133_12_gram139.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram138_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram139_run (by decide +kernel)

private def box12133_12_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram138_right.bind (run row12133Orientation.signs 19 0xb3212130321021a551a4a2b12130321054b821b772b6b7a1b5a1b27172b6ba8551a4b271a841))).map Grid.toRows)
private def box12133_12_gram140_run0 : Option (Grid 12) := box12133_12_gram140_run0Rows.map Grid.ofRows
private theorem box12133_12_gram140_run0_eq : (box12133_12_gram138_right.bind (run row12133Orientation.signs 19 0xb3212130321021a551a4a2b12130321054b821b772b6b7a1b5a1b27172b6ba8551a4b271a841)) = box12133_12_gram140_run0 := by decide +kernel

private theorem box12133_12_gram140_run : box12133_12_gram138_right.bind (run row12133Orientation.signs 19 0xb3212130321021a551a4a2b12130321054b821b772b6b7a1b5a1b27172b6ba8551a4b271a841) = box12133_12_gram140_run0 :=
  box12133_12_gram140_run0_eq

def box12133_12_gram140 : Tree 12 := .close 19 0xb3212130321021a551a4a2b12130321054b821b772b6b7a1b5a1b27172b6ba8551a4b271a841
private theorem box12133_12_gram140_checked : box12133_12_gram140.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram138_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram140_run (by decide +kernel)

def box12133_12_gram138 : Tree 12 := .split 38 0x72b6b27154b8a6b772b6b5a1b27172b6b27172b6b27172b6b271213072b6b243b7a1ba51324042105183ba71ba41b73153805098b384b18490849031b580b4985398b19893849184b0434381 1 10 (37963310762219) box12133_12_gram139 box12133_12_gram140
private theorem box12133_12_gram138_checked : box12133_12_gram138.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram137_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram138_run box12133_12_gram138_left_eq box12133_12_gram138_right_eq box12133_12_gram139_checked box12133_12_gram140_checked

private def box12133_12_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram137_right.bind (run row12133Orientation.signs 31 0xb152b13232b1b5a1b2a1a2512130321021b772b6b38471b35183b243b7a1ba71ba41b731538032404210b4985398b1989384918450a24381a0814081a841))).map Grid.toRows)
private def box12133_12_gram141_run0 : Option (Grid 12) := box12133_12_gram141_run0Rows.map Grid.ofRows
private theorem box12133_12_gram141_run0_eq : (box12133_12_gram137_right.bind (run row12133Orientation.signs 31 0xb152b13232b1b5a1b2a1a2512130321021b772b6b38471b35183b243b7a1ba71ba41b731538032404210b4985398b1989384918450a24381a0814081a841)) = box12133_12_gram141_run0 := by decide +kernel

private theorem box12133_12_gram141_run : box12133_12_gram137_right.bind (run row12133Orientation.signs 31 0xb152b13232b1b5a1b2a1a2512130321021b772b6b38471b35183b243b7a1ba71ba41b731538032404210b4985398b1989384918450a24381a0814081a841) = box12133_12_gram141_run0 :=
  box12133_12_gram141_run0_eq

def box12133_12_gram141 : Tree 12 := .close 31 0xb152b13232b1b5a1b2a1a2512130321021b772b6b38471b35183b243b7a1ba71ba41b731538032404210b4985398b1989384918450a24381a0814081a841
private theorem box12133_12_gram141_checked : box12133_12_gram141.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram137_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram141_run (by decide +kernel)

def box12133_12_gram137 : Tree 12 := .split 2 0x40818031 4 8 (83381185136534) box12133_12_gram138 box12133_12_gram141
private theorem box12133_12_gram137_checked : box12133_12_gram137.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram135_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram137_run box12133_12_gram137_left_eq box12133_12_gram137_right_eq box12133_12_gram138_checked box12133_12_gram141_checked

def box12133_12_gram135 : Tree 12 := .split 2 0x42a1a041 1 8 (141863825270063) box12133_12_gram136 box12133_12_gram137
private theorem box12133_12_gram135_checked : box12133_12_gram135.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram134_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram135_run box12133_12_gram135_left_eq box12133_12_gram135_right_eq box12133_12_gram136_checked box12133_12_gram137_checked

private def box12133_12_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram134_right.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_12_gram142_run0 : Option (Grid 12) := box12133_12_gram142_run0Rows.map Grid.ofRows
private theorem box12133_12_gram142_run0_eq : (box12133_12_gram134_right.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_12_gram142_run0 := by decide +kernel

private theorem box12133_12_gram142_run : box12133_12_gram134_right.bind (run row12133Orientation.signs 1 0x42a1) = box12133_12_gram142_run0 :=
  box12133_12_gram142_run0_eq

private def box12133_12_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram142_run0 0 0 1 8 (141863825270063) false).map Grid.toRows)
private def box12133_12_gram142_left : Option (Grid 12) := box12133_12_gram142_leftRows.map Grid.ofRows
private theorem box12133_12_gram142_left_eq : splitChild? row12133Orientation.signs box12133_12_gram142_run0 0 0 1 8 (141863825270063) false = box12133_12_gram142_left := by decide +kernel

private def box12133_12_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram142_run0 0 0 1 8 (141863825270063) true).map Grid.toRows)
private def box12133_12_gram142_right : Option (Grid 12) := box12133_12_gram142_rightRows.map Grid.ofRows
private theorem box12133_12_gram142_right_eq : splitChild? row12133Orientation.signs box12133_12_gram142_run0 0 0 1 8 (141863825270063) true = box12133_12_gram142_right := by decide +kernel

private def box12133_12_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram142_left.bind (run row12133Orientation.signs 10 0x421021303240421060b3b580b084438140818031))).map Grid.toRows)
private def box12133_12_gram143_run0 : Option (Grid 12) := box12133_12_gram143_run0Rows.map Grid.ofRows
private theorem box12133_12_gram143_run0_eq : (box12133_12_gram142_left.bind (run row12133Orientation.signs 10 0x421021303240421060b3b580b084438140818031)) = box12133_12_gram143_run0 := by decide +kernel

private theorem box12133_12_gram143_run : box12133_12_gram142_left.bind (run row12133Orientation.signs 10 0x421021303240421060b3b580b084438140818031) = box12133_12_gram143_run0 :=
  box12133_12_gram143_run0_eq

private def box12133_12_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram143_run0 0 0 4 8 (83381185136534) false).map Grid.toRows)
private def box12133_12_gram143_left : Option (Grid 12) := box12133_12_gram143_leftRows.map Grid.ofRows
private theorem box12133_12_gram143_left_eq : splitChild? row12133Orientation.signs box12133_12_gram143_run0 0 0 4 8 (83381185136534) false = box12133_12_gram143_left := by decide +kernel

private def box12133_12_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram143_run0 0 0 4 8 (83381185136534) true).map Grid.toRows)
private def box12133_12_gram143_right : Option (Grid 12) := box12133_12_gram143_rightRows.map Grid.ofRows
private theorem box12133_12_gram143_right_eq : splitChild? row12133Orientation.signs box12133_12_gram143_run0 0 0 4 8 (83381185136534) true = box12133_12_gram143_right := by decide +kernel

private def box12133_12_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram143_left.bind (run row12133Orientation.signs 25 0xb3212130b120321021b772b6b384b184b243b062b7a1ba71b7313240b498b198ba85ba84b384b1849184b24342a14381a841))).map Grid.toRows)
private def box12133_12_gram144_run0 : Option (Grid 12) := box12133_12_gram144_run0Rows.map Grid.ofRows
private theorem box12133_12_gram144_run0_eq : (box12133_12_gram143_left.bind (run row12133Orientation.signs 25 0xb3212130b120321021b772b6b384b184b243b062b7a1ba71b7313240b498b198ba85ba84b384b1849184b24342a14381a841)) = box12133_12_gram144_run0 := by decide +kernel

private theorem box12133_12_gram144_run : box12133_12_gram143_left.bind (run row12133Orientation.signs 25 0xb3212130b120321021b772b6b384b184b243b062b7a1ba71b7313240b498b198ba85ba84b384b1849184b24342a14381a841) = box12133_12_gram144_run0 :=
  box12133_12_gram144_run0_eq

def box12133_12_gram144 : Tree 12 := .close 25 0xb3212130b120321021b772b6b384b184b243b062b7a1ba71b7313240b498b198ba85ba84b384b1849184b24342a14381a841
private theorem box12133_12_gram144_checked : box12133_12_gram144.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram143_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram144_run (by decide +kernel)

private def box12133_12_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram143_right.bind (run row12133Orientation.signs 10 0xa072a2b172b1b2a1ba71ba41b731b198ba849184))).map Grid.toRows)
private def box12133_12_gram145_run0 : Option (Grid 12) := box12133_12_gram145_run0Rows.map Grid.ofRows
private theorem box12133_12_gram145_run0_eq : (box12133_12_gram143_right.bind (run row12133Orientation.signs 10 0xa072a2b172b1b2a1ba71ba41b731b198ba849184)) = box12133_12_gram145_run0 := by decide +kernel

private theorem box12133_12_gram145_run : box12133_12_gram143_right.bind (run row12133Orientation.signs 10 0xa072a2b172b1b2a1ba71ba41b731b198ba849184) = box12133_12_gram145_run0 :=
  box12133_12_gram145_run0_eq

def box12133_12_gram145 : Tree 12 := .close 10 0xa072a2b172b1b2a1ba71ba41b731b198ba849184
private theorem box12133_12_gram145_checked : box12133_12_gram145.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram143_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram145_run (by decide +kernel)

def box12133_12_gram143 : Tree 12 := .split 10 0x421021303240421060b3b580b084438140818031 4 8 (83381185136534) box12133_12_gram144 box12133_12_gram145
private theorem box12133_12_gram143_checked : box12133_12_gram143.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram142_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram143_run box12133_12_gram143_left_eq box12133_12_gram143_right_eq box12133_12_gram144_checked box12133_12_gram145_checked

private def box12133_12_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram142_right.bind (run row12133Orientation.signs 8 0x9031b58093849184b084438140818031))).map Grid.toRows)
private def box12133_12_gram146_run0 : Option (Grid 12) := box12133_12_gram146_run0Rows.map Grid.ofRows
private theorem box12133_12_gram146_run0_eq : (box12133_12_gram142_right.bind (run row12133Orientation.signs 8 0x9031b58093849184b084438140818031)) = box12133_12_gram146_run0 := by decide +kernel

private theorem box12133_12_gram146_run : box12133_12_gram142_right.bind (run row12133Orientation.signs 8 0x9031b58093849184b084438140818031) = box12133_12_gram146_run0 :=
  box12133_12_gram146_run0_eq

private def box12133_12_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram146_run0 0 0 4 8 (83381185136534) false).map Grid.toRows)
private def box12133_12_gram146_left : Option (Grid 12) := box12133_12_gram146_leftRows.map Grid.ofRows
private theorem box12133_12_gram146_left_eq : splitChild? row12133Orientation.signs box12133_12_gram146_run0 0 0 4 8 (83381185136534) false = box12133_12_gram146_left := by decide +kernel

private def box12133_12_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram146_run0 0 0 4 8 (83381185136534) true).map Grid.toRows)
private def box12133_12_gram146_right : Option (Grid 12) := box12133_12_gram146_rightRows.map Grid.ofRows
private theorem box12133_12_gram146_right_eq : splitChild? row12133Orientation.signs box12133_12_gram146_run0 0 0 4 8 (83381185136534) true = box12133_12_gram146_right := by decide +kernel

private def box12133_12_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram146_left.bind (run row12133Orientation.signs 32 0xb13232b1b2a1a2512130321021bab1a2b2a1ba51a2512130321021ba51a4ba51a25154b851a4b5a1ba5154b851a4b5a154b8ba8551a4b5a154b8ba8551a4b5a1ba4154b8ba8551a4b384b1845183b58054b8b4985398b198ba849384b0844381a841))).map Grid.toRows)
private def box12133_12_gram147_run0 : Option (Grid 12) := box12133_12_gram147_run0Rows.map Grid.ofRows
private theorem box12133_12_gram147_run0_eq : (box12133_12_gram146_left.bind (run row12133Orientation.signs 32 0xb13232b1b2a1a2512130321021bab1a2b2a1ba51a2512130321021ba51a4ba51a25154b851a4b5a1ba5154b851a4b5a154b8ba8551a4b5a154b8ba8551a4b5a1ba4154b8ba8551a4b384b1845183b58054b8b4985398b198ba849384b0844381a841)) = box12133_12_gram147_run0 := by decide +kernel

private def box12133_12_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram147_run0.bind (run row12133Orientation.signs 17 0xb13232b1b2a1a2512130321021bab1a2b2a1ba51a2512130321021ba51a4ba51a251))).map Grid.toRows)
private def box12133_12_gram147_run32 : Option (Grid 12) := box12133_12_gram147_run32Rows.map Grid.ofRows
private theorem box12133_12_gram147_run32_eq : (box12133_12_gram147_run0.bind (run row12133Orientation.signs 17 0xb13232b1b2a1a2512130321021bab1a2b2a1ba51a2512130321021ba51a4ba51a251)) = box12133_12_gram147_run32 := by decide +kernel

private theorem box12133_12_gram147_run : box12133_12_gram146_left.bind (run row12133Orientation.signs 49 0xb13232b1b2a1a2512130321021bab1a2b2a1ba51a2512130321021ba51a4ba51a25154b851a4b5a1ba5154b851a4b5a154b8ba8551a4b5a154b8ba8551a4b5a1ba4154b8ba8551a4b384b1845183b58054b8b4985398b198ba849384b0844381a841) = box12133_12_gram147_run32 :=
  run_from_eq row12133Orientation.signs 32 17 0xb13232b1b2a1a2512130321021bab1a2b2a1ba51a2512130321021ba51a4ba51a25154b851a4b5a1ba5154b851a4b5a154b8ba8551a4b5a154b8ba8551a4b5a1ba4154b8ba8551a4b384b1845183b58054b8b4985398b198ba849384b0844381a841 box12133_12_gram147_run0_eq (box12133_12_gram147_run32_eq)

def box12133_12_gram147 : Tree 12 := .close 49 0xb13232b1b2a1a2512130321021bab1a2b2a1ba51a2512130321021ba51a4ba51a25154b851a4b5a1ba5154b851a4b5a154b8ba8551a4b5a154b8ba8551a4b5a1ba4154b8ba8551a4b384b1845183b58054b8b4985398b198ba849384b0844381a841
private theorem box12133_12_gram147_checked : box12133_12_gram147.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram146_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram147_run (by decide +kernel)

private def box12133_12_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram146_right.bind (run row12133Orientation.signs 32 0xb13232b1b2a1a251ba212130321021b772b671b3b243b7a1ba51a2513240421042b651a4b243213054b8b598519864a7b38474b1ba71ba41b7319580b5403240421064b954b8b498b1985098ba8491849084b04343814081))).map Grid.toRows)
private def box12133_12_gram148_run0 : Option (Grid 12) := box12133_12_gram148_run0Rows.map Grid.ofRows
private theorem box12133_12_gram148_run0_eq : (box12133_12_gram146_right.bind (run row12133Orientation.signs 32 0xb13232b1b2a1a251ba212130321021b772b671b3b243b7a1ba51a2513240421042b651a4b243213054b8b598519864a7b38474b1ba71ba41b7319580b5403240421064b954b8b498b1985098ba8491849084b04343814081)) = box12133_12_gram148_run0 := by decide +kernel

private def box12133_12_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram148_run0.bind (run row12133Orientation.signs 12 0xb13232b1b2a1a251ba212130321021b772b671b3b243b7a1))).map Grid.toRows)
private def box12133_12_gram148_run32 : Option (Grid 12) := box12133_12_gram148_run32Rows.map Grid.ofRows
private theorem box12133_12_gram148_run32_eq : (box12133_12_gram148_run0.bind (run row12133Orientation.signs 12 0xb13232b1b2a1a251ba212130321021b772b671b3b243b7a1)) = box12133_12_gram148_run32 := by decide +kernel

private theorem box12133_12_gram148_run : box12133_12_gram146_right.bind (run row12133Orientation.signs 44 0xb13232b1b2a1a251ba212130321021b772b671b3b243b7a1ba51a2513240421042b651a4b243213054b8b598519864a7b38474b1ba71ba41b7319580b5403240421064b954b8b498b1985098ba8491849084b04343814081) = box12133_12_gram148_run32 :=
  run_from_eq row12133Orientation.signs 32 12 0xb13232b1b2a1a251ba212130321021b772b671b3b243b7a1ba51a2513240421042b651a4b243213054b8b598519864a7b38474b1ba71ba41b7319580b5403240421064b954b8b498b1985098ba8491849084b04343814081 box12133_12_gram148_run0_eq (box12133_12_gram148_run32_eq)

def box12133_12_gram148 : Tree 12 := .close 44 0xb13232b1b2a1a251ba212130321021b772b671b3b243b7a1ba51a2513240421042b651a4b243213054b8b598519864a7b38474b1ba71ba41b7319580b5403240421064b954b8b498b1985098ba8491849084b04343814081
private theorem box12133_12_gram148_checked : box12133_12_gram148.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram146_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram148_run (by decide +kernel)

def box12133_12_gram146 : Tree 12 := .split 8 0x9031b58093849184b084438140818031 4 8 (83381185136534) box12133_12_gram147 box12133_12_gram148
private theorem box12133_12_gram146_checked : box12133_12_gram146.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram142_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram146_run box12133_12_gram146_left_eq box12133_12_gram146_right_eq box12133_12_gram147_checked box12133_12_gram148_checked

def box12133_12_gram142 : Tree 12 := .split 1 0x42a1 1 8 (141863825270063) box12133_12_gram143 box12133_12_gram146
private theorem box12133_12_gram142_checked : box12133_12_gram142.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram134_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram142_run box12133_12_gram142_left_eq box12133_12_gram142_right_eq box12133_12_gram143_checked box12133_12_gram146_checked

def box12133_12_gram134 : Tree 12 := .split 3 0xba84b4984081 1 10 (49338460039980) box12133_12_gram135 box12133_12_gram142
theorem box12133_12_gram134_checked : box12133_12_gram134.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram88_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram134_run box12133_12_gram134_left_eq box12133_12_gram134_right_eq box12133_12_gram135_checked box12133_12_gram142_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
