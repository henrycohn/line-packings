module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box13.Bounds

/-! # Gram checks for row 12133 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_13_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram88_right.bind (run row12133Orientation.signs 2 0xb4984081))).map Grid.toRows)
private def box12133_13_gram134_run0 : Option (Grid 12) := box12133_13_gram134_run0Rows.map Grid.ofRows
private theorem box12133_13_gram134_run0_eq : (box12133_13_gram88_right.bind (run row12133Orientation.signs 2 0xb4984081)) = box12133_13_gram134_run0 := by decide +kernel

private theorem box12133_13_gram134_run : box12133_13_gram88_right.bind (run row12133Orientation.signs 2 0xb4984081) = box12133_13_gram134_run0 :=
  box12133_13_gram134_run0_eq

private def box12133_13_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram134_run0 0 0 1 10 (50342003818983) false).map Grid.toRows)
private def box12133_13_gram134_left : Option (Grid 12) := box12133_13_gram134_leftRows.map Grid.ofRows
private theorem box12133_13_gram134_left_eq : splitChild? row12133Orientation.signs box12133_13_gram134_run0 0 0 1 10 (50342003818983) false = box12133_13_gram134_left := by decide +kernel

private def box12133_13_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram134_run0 0 0 1 10 (50342003818983) true).map Grid.toRows)
private def box12133_13_gram134_right : Option (Grid 12) := box12133_13_gram134_rightRows.map Grid.ofRows
private theorem box12133_13_gram134_right_eq : splitChild? row12133Orientation.signs box12133_13_gram134_run0 0 0 1 10 (50342003818983) true = box12133_13_gram134_right := by decide +kernel

private def box12133_13_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram134_left.bind (run row12133Orientation.signs 2 0x42a1a041))).map Grid.toRows)
private def box12133_13_gram135_run0 : Option (Grid 12) := box12133_13_gram135_run0Rows.map Grid.ofRows
private theorem box12133_13_gram135_run0_eq : (box12133_13_gram134_left.bind (run row12133Orientation.signs 2 0x42a1a041)) = box12133_13_gram135_run0 := by decide +kernel

private theorem box12133_13_gram135_run : box12133_13_gram134_left.bind (run row12133Orientation.signs 2 0x42a1a041) = box12133_13_gram135_run0 :=
  box12133_13_gram135_run0_eq

private def box12133_13_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram135_run0 0 0 1 8 (142481401950508) false).map Grid.toRows)
private def box12133_13_gram135_left : Option (Grid 12) := box12133_13_gram135_leftRows.map Grid.ofRows
private theorem box12133_13_gram135_left_eq : splitChild? row12133Orientation.signs box12133_13_gram135_run0 0 0 1 8 (142481401950508) false = box12133_13_gram135_left := by decide +kernel

private def box12133_13_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram135_run0 0 0 1 8 (142481401950508) true).map Grid.toRows)
private def box12133_13_gram135_right : Option (Grid 12) := box12133_13_gram135_rightRows.map Grid.ofRows
private theorem box12133_13_gram135_right_eq : splitChild? row12133Orientation.signs box12133_13_gram135_run0 0 0 1 8 (142481401950508) true = box12133_13_gram135_right := by decide +kernel

private def box12133_13_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram135_left.bind (run row12133Orientation.signs 28 0xb07670b36032b7212130321021b772b6b7a1b2a1ba712130a210ba84ba41a041b731a85032404210b1989184b0844381a0814081a8418031))).map Grid.toRows)
private def box12133_13_gram136_run0 : Option (Grid 12) := box12133_13_gram136_run0Rows.map Grid.ofRows
private theorem box12133_13_gram136_run0_eq : (box12133_13_gram135_left.bind (run row12133Orientation.signs 28 0xb07670b36032b7212130321021b772b6b7a1b2a1ba712130a210ba84ba41a041b731a85032404210b1989184b0844381a0814081a8418031)) = box12133_13_gram136_run0 := by decide +kernel

private theorem box12133_13_gram136_run : box12133_13_gram135_left.bind (run row12133Orientation.signs 28 0xb07670b36032b7212130321021b772b6b7a1b2a1ba712130a210ba84ba41a041b731a85032404210b1989184b0844381a0814081a8418031) = box12133_13_gram136_run0 :=
  box12133_13_gram136_run0_eq

def box12133_13_gram136 : Tree 12 := .close 28 0xb07670b36032b7212130321021b772b6b7a1b2a1ba712130a210ba84ba41a041b731a85032404210b1989184b0844381a0814081a8418031
private theorem box12133_13_gram136_checked : box12133_13_gram136.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram135_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram136_run (by decide +kernel)

private def box12133_13_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram135_right.bind (run row12133Orientation.signs 3 0x421040818031))).map Grid.toRows)
private def box12133_13_gram137_run0 : Option (Grid 12) := box12133_13_gram137_run0Rows.map Grid.ofRows
private theorem box12133_13_gram137_run0_eq : (box12133_13_gram135_right.bind (run row12133Orientation.signs 3 0x421040818031)) = box12133_13_gram137_run0 := by decide +kernel

private theorem box12133_13_gram137_run : box12133_13_gram135_right.bind (run row12133Orientation.signs 3 0x421040818031) = box12133_13_gram137_run0 :=
  box12133_13_gram137_run0_eq

private def box12133_13_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram137_run0 0 0 4 8 (84251251600417) false).map Grid.toRows)
private def box12133_13_gram137_left : Option (Grid 12) := box12133_13_gram137_leftRows.map Grid.ofRows
private theorem box12133_13_gram137_left_eq : splitChild? row12133Orientation.signs box12133_13_gram137_run0 0 0 4 8 (84251251600417) false = box12133_13_gram137_left := by decide +kernel

private def box12133_13_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram137_run0 0 0 4 8 (84251251600417) true).map Grid.toRows)
private def box12133_13_gram137_right : Option (Grid 12) := box12133_13_gram137_rightRows.map Grid.ofRows
private theorem box12133_13_gram137_right_eq : splitChild? row12133Orientation.signs box12133_13_gram137_run0 0 0 4 8 (84251251600417) true = box12133_13_gram137_right := by decide +kernel

private def box12133_13_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram137_left.bind (run row12133Orientation.signs 32 0xb24332404210213032404210213032404210213032404210213054b887b474b1b7a1b5a1ba513240421060b35183ba71ba41b731b580538021305098b384b184b084908490313240b4985398b198ba84938491844381))).map Grid.toRows)
private def box12133_13_gram138_run0 : Option (Grid 12) := box12133_13_gram138_run0Rows.map Grid.ofRows
private theorem box12133_13_gram138_run0_eq : (box12133_13_gram137_left.bind (run row12133Orientation.signs 32 0xb24332404210213032404210213032404210213032404210213054b887b474b1b7a1b5a1ba513240421060b35183ba71ba41b731b580538021305098b384b184b084908490313240b4985398b198ba84938491844381)) = box12133_13_gram138_run0 := by decide +kernel

private def box12133_13_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram138_run0.bind (run row12133Orientation.signs 11 0xb2433240421021303240421021303240421021303240))).map Grid.toRows)
private def box12133_13_gram138_run32 : Option (Grid 12) := box12133_13_gram138_run32Rows.map Grid.ofRows
private theorem box12133_13_gram138_run32_eq : (box12133_13_gram138_run0.bind (run row12133Orientation.signs 11 0xb2433240421021303240421021303240421021303240)) = box12133_13_gram138_run32 := by decide +kernel

private theorem box12133_13_gram138_run : box12133_13_gram137_left.bind (run row12133Orientation.signs 43 0xb24332404210213032404210213032404210213032404210213054b887b474b1b7a1b5a1ba513240421060b35183ba71ba41b731b580538021305098b384b184b084908490313240b4985398b198ba84938491844381) = box12133_13_gram138_run32 :=
  run_from_eq row12133Orientation.signs 32 11 0xb24332404210213032404210213032404210213032404210213054b887b474b1b7a1b5a1ba513240421060b35183ba71ba41b731b580538021305098b384b184b084908490313240b4985398b198ba84938491844381 box12133_13_gram138_run0_eq (box12133_13_gram138_run32_eq)

private def box12133_13_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram138_run32 0 0 1 10 (39012147960655) false).map Grid.toRows)
private def box12133_13_gram138_left : Option (Grid 12) := box12133_13_gram138_leftRows.map Grid.ofRows
private theorem box12133_13_gram138_left_eq : splitChild? row12133Orientation.signs box12133_13_gram138_run32 0 0 1 10 (39012147960655) false = box12133_13_gram138_left := by decide +kernel

private def box12133_13_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram138_run32 0 0 1 10 (39012147960655) true).map Grid.toRows)
private def box12133_13_gram138_right : Option (Grid 12) := box12133_13_gram138_rightRows.map Grid.ofRows
private theorem box12133_13_gram138_right_eq : splitChild? row12133Orientation.signs box12133_13_gram138_run32 0 0 1 10 (39012147960655) true = box12133_13_gram138_right := by decide +kernel

private def box12133_13_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram138_left.bind (run row12133Orientation.signs 32 0x703272b132b172a1a251b731b1302130321021b7518772b6b7a6b07671837083b7a187a175a1ba71b271a6b7518772b6b7a6ba8587b451a4b7a175a174a1ba71a871ba41a841))).map Grid.toRows)
private def box12133_13_gram139_run0 : Option (Grid 12) := box12133_13_gram139_run0Rows.map Grid.ofRows
private theorem box12133_13_gram139_run0_eq : (box12133_13_gram138_left.bind (run row12133Orientation.signs 32 0x703272b132b172a1a251b731b1302130321021b7518772b6b7a6b07671837083b7a187a175a1ba71b271a6b7518772b6b7a6ba8587b451a4b7a175a174a1ba71a871ba41a841)) = box12133_13_gram139_run0 := by decide +kernel

private def box12133_13_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram139_run0.bind (run row12133Orientation.signs 3 0x703272b132b1))).map Grid.toRows)
private def box12133_13_gram139_run32 : Option (Grid 12) := box12133_13_gram139_run32Rows.map Grid.ofRows
private theorem box12133_13_gram139_run32_eq : (box12133_13_gram139_run0.bind (run row12133Orientation.signs 3 0x703272b132b1)) = box12133_13_gram139_run32 := by decide +kernel

private theorem box12133_13_gram139_run : box12133_13_gram138_left.bind (run row12133Orientation.signs 35 0x703272b132b172a1a251b731b1302130321021b7518772b6b7a6b07671837083b7a187a175a1ba71b271a6b7518772b6b7a6ba8587b451a4b7a175a174a1ba71a871ba41a841) = box12133_13_gram139_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0x703272b132b172a1a251b731b1302130321021b7518772b6b7a6b07671837083b7a187a175a1ba71b271a6b7518772b6b7a6ba8587b451a4b7a175a174a1ba71a871ba41a841 box12133_13_gram139_run0_eq (box12133_13_gram139_run32_eq)

def box12133_13_gram139 : Tree 12 := .close 35 0x703272b132b172a1a251b731b1302130321021b7518772b6b7a6b07671837083b7a187a175a1ba71b271a6b7518772b6b7a6ba8587b451a4b7a175a174a1ba71a871ba41a841
private theorem box12133_13_gram139_checked : box12133_13_gram139.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram138_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram139_run (by decide +kernel)

private def box12133_13_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram138_right.bind (run row12133Orientation.signs 32 0xb07660b26072b062603272b1b2a1a251b7212130321072b621a551a4a2b1b2312130321054b821b772b6b27172b670b3b7a1b5a1b2a1a251ba8551a4a8412130))).map Grid.toRows)
private def box12133_13_gram140_run0 : Option (Grid 12) := box12133_13_gram140_run0Rows.map Grid.ofRows
private theorem box12133_13_gram140_run0_eq : (box12133_13_gram138_right.bind (run row12133Orientation.signs 32 0xb07660b26072b062603272b1b2a1a251b7212130321072b621a551a4a2b1b2312130321054b821b772b6b27172b670b3b7a1b5a1b2a1a251ba8551a4a8412130)) = box12133_13_gram140_run0 := by decide +kernel

private theorem box12133_13_gram140_run : box12133_13_gram138_right.bind (run row12133Orientation.signs 32 0xb07660b26072b062603272b1b2a1a251b7212130321072b621a551a4a2b1b2312130321054b821b772b6b27172b670b3b7a1b5a1b2a1a251ba8551a4a8412130) = box12133_13_gram140_run0 :=
  box12133_13_gram140_run0_eq

def box12133_13_gram140 : Tree 12 := .close 32 0xb07660b26072b062603272b1b2a1a251b7212130321072b621a551a4a2b1b2312130321054b821b772b6b27172b670b3b7a1b5a1b2a1a251ba8551a4a8412130
private theorem box12133_13_gram140_checked : box12133_13_gram140.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram138_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram140_run (by decide +kernel)

def box12133_13_gram138 : Tree 12 := .split 43 0xb24332404210213032404210213032404210213032404210213054b887b474b1b7a1b5a1ba513240421060b35183ba71ba41b731b580538021305098b384b184b084908490313240b4985398b198ba84938491844381 1 10 (39012147960655) box12133_13_gram139 box12133_13_gram140
private theorem box12133_13_gram138_checked : box12133_13_gram138.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram137_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram138_run box12133_13_gram138_left_eq box12133_13_gram138_right_eq box12133_13_gram139_checked box12133_13_gram140_checked

private def box12133_13_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram137_right.bind (run row12133Orientation.signs 32 0x71855172713272b132b187a175a1a871b271b7212130321021b772b687b4b38471b35183b24374b1b7a1ba71ba41b73132404210b4985398b198ba84b3849384918443814081a841))).map Grid.toRows)
private def box12133_13_gram141_run0 : Option (Grid 12) := box12133_13_gram141_run0Rows.map Grid.ofRows
private theorem box12133_13_gram141_run0_eq : (box12133_13_gram137_right.bind (run row12133Orientation.signs 32 0x71855172713272b132b187a175a1a871b271b7212130321021b772b687b4b38471b35183b24374b1b7a1ba71ba41b73132404210b4985398b198ba84b3849384918443814081a841)) = box12133_13_gram141_run0 := by decide +kernel

private def box12133_13_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram141_run0.bind (run row12133Orientation.signs 4 0x71855172713272b1))).map Grid.toRows)
private def box12133_13_gram141_run32 : Option (Grid 12) := box12133_13_gram141_run32Rows.map Grid.ofRows
private theorem box12133_13_gram141_run32_eq : (box12133_13_gram141_run0.bind (run row12133Orientation.signs 4 0x71855172713272b1)) = box12133_13_gram141_run32 := by decide +kernel

private theorem box12133_13_gram141_run : box12133_13_gram137_right.bind (run row12133Orientation.signs 36 0x71855172713272b132b187a175a1a871b271b7212130321021b772b687b4b38471b35183b24374b1b7a1ba71ba41b73132404210b4985398b198ba84b3849384918443814081a841) = box12133_13_gram141_run32 :=
  run_from_eq row12133Orientation.signs 32 4 0x71855172713272b132b187a175a1a871b271b7212130321021b772b687b4b38471b35183b24374b1b7a1ba71ba41b73132404210b4985398b198ba84b3849384918443814081a841 box12133_13_gram141_run0_eq (box12133_13_gram141_run32_eq)

def box12133_13_gram141 : Tree 12 := .close 36 0x71855172713272b132b187a175a1a871b271b7212130321021b772b687b4b38471b35183b24374b1b7a1ba71ba41b73132404210b4985398b198ba84b3849384918443814081a841
private theorem box12133_13_gram141_checked : box12133_13_gram141.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram137_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram141_run (by decide +kernel)

def box12133_13_gram137 : Tree 12 := .split 3 0x421040818031 4 8 (84251251600417) box12133_13_gram138 box12133_13_gram141
private theorem box12133_13_gram137_checked : box12133_13_gram137.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram135_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram137_run box12133_13_gram137_left_eq box12133_13_gram137_right_eq box12133_13_gram138_checked box12133_13_gram141_checked

def box12133_13_gram135 : Tree 12 := .split 2 0x42a1a041 1 8 (142481401950508) box12133_13_gram136 box12133_13_gram137
private theorem box12133_13_gram135_checked : box12133_13_gram135.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram134_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram135_run box12133_13_gram135_left_eq box12133_13_gram135_right_eq box12133_13_gram136_checked box12133_13_gram137_checked

private def box12133_13_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram134_right.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_13_gram142_run0 : Option (Grid 12) := box12133_13_gram142_run0Rows.map Grid.ofRows
private theorem box12133_13_gram142_run0_eq : (box12133_13_gram134_right.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_13_gram142_run0 := by decide +kernel

private theorem box12133_13_gram142_run : box12133_13_gram134_right.bind (run row12133Orientation.signs 1 0x42a1) = box12133_13_gram142_run0 :=
  box12133_13_gram142_run0_eq

private def box12133_13_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram142_run0 0 0 1 8 (142481401950508) false).map Grid.toRows)
private def box12133_13_gram142_left : Option (Grid 12) := box12133_13_gram142_leftRows.map Grid.ofRows
private theorem box12133_13_gram142_left_eq : splitChild? row12133Orientation.signs box12133_13_gram142_run0 0 0 1 8 (142481401950508) false = box12133_13_gram142_left := by decide +kernel

private def box12133_13_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram142_run0 0 0 1 8 (142481401950508) true).map Grid.toRows)
private def box12133_13_gram142_right : Option (Grid 12) := box12133_13_gram142_rightRows.map Grid.ofRows
private theorem box12133_13_gram142_right_eq : splitChild? row12133Orientation.signs box12133_13_gram142_run0 0 0 1 8 (142481401950508) true = box12133_13_gram142_right := by decide +kernel

private def box12133_13_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram142_left.bind (run row12133Orientation.signs 22 0x3240421042a121303240421042a121303240421042a1213060b3b5803240421090b4b384b084438140818031))).map Grid.toRows)
private def box12133_13_gram143_run0 : Option (Grid 12) := box12133_13_gram143_run0Rows.map Grid.ofRows
private theorem box12133_13_gram143_run0_eq : (box12133_13_gram142_left.bind (run row12133Orientation.signs 22 0x3240421042a121303240421042a121303240421042a1213060b3b5803240421090b4b384b084438140818031)) = box12133_13_gram143_run0 := by decide +kernel

private theorem box12133_13_gram143_run : box12133_13_gram142_left.bind (run row12133Orientation.signs 22 0x3240421042a121303240421042a121303240421042a1213060b3b5803240421090b4b384b084438140818031) = box12133_13_gram143_run0 :=
  box12133_13_gram143_run0_eq

private def box12133_13_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram143_run0 0 0 4 8 (84251251600417) false).map Grid.toRows)
private def box12133_13_gram143_left : Option (Grid 12) := box12133_13_gram143_leftRows.map Grid.ofRows
private theorem box12133_13_gram143_left_eq : splitChild? row12133Orientation.signs box12133_13_gram143_run0 0 0 4 8 (84251251600417) false = box12133_13_gram143_left := by decide +kernel

private def box12133_13_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram143_run0 0 0 4 8 (84251251600417) true).map Grid.toRows)
private def box12133_13_gram143_right : Option (Grid 12) := box12133_13_gram143_rightRows.map Grid.ofRows
private theorem box12133_13_gram143_right_eq : splitChild? row12133Orientation.signs box12133_13_gram143_run0 0 0 4 8 (84251251600417) true = box12133_13_gram143_right := by decide +kernel

private def box12133_13_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram143_left.bind (run row12133Orientation.signs 32 0xb13232b1b2313240214021304320b120321042b882a542a521a5829551a4b384b184b0845183b243b062a2b1ba71b7319231958092803240421054b8b4985398b198ba85ba84b3849384b18491849084b2434381a8412130))).map Grid.toRows)
private def box12133_13_gram144_run0 : Option (Grid 12) := box12133_13_gram144_run0Rows.map Grid.ofRows
private theorem box12133_13_gram144_run0_eq : (box12133_13_gram143_left.bind (run row12133Orientation.signs 32 0xb13232b1b2313240214021304320b120321042b882a542a521a5829551a4b384b184b0845183b243b062a2b1ba71b7319231958092803240421054b8b4985398b198ba85ba84b3849384b18491849084b2434381a8412130)) = box12133_13_gram144_run0 := by decide +kernel

private def box12133_13_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram144_run0.bind (run row12133Orientation.signs 12 0xb13232b1b2313240214021304320b120321042b882a542a5))).map Grid.toRows)
private def box12133_13_gram144_run32 : Option (Grid 12) := box12133_13_gram144_run32Rows.map Grid.ofRows
private theorem box12133_13_gram144_run32_eq : (box12133_13_gram144_run0.bind (run row12133Orientation.signs 12 0xb13232b1b2313240214021304320b120321042b882a542a5)) = box12133_13_gram144_run32 := by decide +kernel

private theorem box12133_13_gram144_run : box12133_13_gram143_left.bind (run row12133Orientation.signs 44 0xb13232b1b2313240214021304320b120321042b882a542a521a5829551a4b384b184b0845183b243b062a2b1ba71b7319231958092803240421054b8b4985398b198ba85ba84b3849384b18491849084b2434381a8412130) = box12133_13_gram144_run32 :=
  run_from_eq row12133Orientation.signs 32 12 0xb13232b1b2313240214021304320b120321042b882a542a521a5829551a4b384b184b0845183b243b062a2b1ba71b7319231958092803240421054b8b4985398b198ba85ba84b3849384b18491849084b2434381a8412130 box12133_13_gram144_run0_eq (box12133_13_gram144_run32_eq)

def box12133_13_gram144 : Tree 12 := .close 44 0xb13232b1b2313240214021304320b120321042b882a542a521a5829551a4b384b184b0845183b243b062a2b1ba71b7319231958092803240421054b8b4985398b198ba85ba84b3849384b18491849084b2434381a8412130
private theorem box12133_13_gram144_checked : box12133_13_gram144.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram143_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram144_run (by decide +kernel)

private def box12133_13_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram143_right.bind (run row12133Orientation.signs 10 0xa072a2b172b1b2a1ba71ba41b731b198ba849184))).map Grid.toRows)
private def box12133_13_gram145_run0 : Option (Grid 12) := box12133_13_gram145_run0Rows.map Grid.ofRows
private theorem box12133_13_gram145_run0_eq : (box12133_13_gram143_right.bind (run row12133Orientation.signs 10 0xa072a2b172b1b2a1ba71ba41b731b198ba849184)) = box12133_13_gram145_run0 := by decide +kernel

private theorem box12133_13_gram145_run : box12133_13_gram143_right.bind (run row12133Orientation.signs 10 0xa072a2b172b1b2a1ba71ba41b731b198ba849184) = box12133_13_gram145_run0 :=
  box12133_13_gram145_run0_eq

def box12133_13_gram145 : Tree 12 := .close 10 0xa072a2b172b1b2a1ba71ba41b731b198ba849184
private theorem box12133_13_gram145_checked : box12133_13_gram145.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram143_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram145_run (by decide +kernel)

def box12133_13_gram143 : Tree 12 := .split 22 0x3240421042a121303240421042a121303240421042a1213060b3b5803240421090b4b384b084438140818031 4 8 (84251251600417) box12133_13_gram144 box12133_13_gram145
private theorem box12133_13_gram143_checked : box12133_13_gram143.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram142_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram143_run box12133_13_gram143_left_eq box12133_13_gram143_right_eq box12133_13_gram144_checked box12133_13_gram145_checked

private def box12133_13_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram142_right.bind (run row12133Orientation.signs 5 0x90839384438140818031))).map Grid.toRows)
private def box12133_13_gram146_run0 : Option (Grid 12) := box12133_13_gram146_run0Rows.map Grid.ofRows
private theorem box12133_13_gram146_run0_eq : (box12133_13_gram142_right.bind (run row12133Orientation.signs 5 0x90839384438140818031)) = box12133_13_gram146_run0 := by decide +kernel

private theorem box12133_13_gram146_run : box12133_13_gram142_right.bind (run row12133Orientation.signs 5 0x90839384438140818031) = box12133_13_gram146_run0 :=
  box12133_13_gram146_run0_eq

private def box12133_13_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram146_run0 0 0 4 8 (84251251600417) false).map Grid.toRows)
private def box12133_13_gram146_left : Option (Grid 12) := box12133_13_gram146_leftRows.map Grid.ofRows
private theorem box12133_13_gram146_left_eq : splitChild? row12133Orientation.signs box12133_13_gram146_run0 0 0 4 8 (84251251600417) false = box12133_13_gram146_left := by decide +kernel

private def box12133_13_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram146_run0 0 0 4 8 (84251251600417) true).map Grid.toRows)
private def box12133_13_gram146_right : Option (Grid 12) := box12133_13_gram146_rightRows.map Grid.ofRows
private theorem box12133_13_gram146_right_eq : splitChild? row12133Orientation.signs box12133_13_gram146_run0 0 0 4 8 (84251251600417) true = box12133_13_gram146_right := by decide +kernel

private def box12133_13_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram146_left.bind (run row12133Orientation.signs 32 0x51a43240421054b8b5a1ba51213051a43240421054b842a5b5a1ba8551a454b8b5a1ba8551a4ba41b73154b8b1845183b580b4985398b198ba849384b0844381a841))).map Grid.toRows)
private def box12133_13_gram147_run0 : Option (Grid 12) := box12133_13_gram147_run0Rows.map Grid.ofRows
private theorem box12133_13_gram147_run0_eq : (box12133_13_gram146_left.bind (run row12133Orientation.signs 32 0x51a43240421054b8b5a1ba51213051a43240421054b842a5b5a1ba8551a454b8b5a1ba8551a4ba41b73154b8b1845183b580b4985398b198ba849384b0844381a841)) = box12133_13_gram147_run0 := by decide +kernel

private def box12133_13_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram147_run0.bind (run row12133Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box12133_13_gram147_run32 : Option (Grid 12) := box12133_13_gram147_run32Rows.map Grid.ofRows
private theorem box12133_13_gram147_run32_eq : (box12133_13_gram147_run0.bind (run row12133Orientation.signs 1 0x51a4)) = box12133_13_gram147_run32 := by decide +kernel

private theorem box12133_13_gram147_run : box12133_13_gram146_left.bind (run row12133Orientation.signs 33 0x51a43240421054b8b5a1ba51213051a43240421054b842a5b5a1ba8551a454b8b5a1ba8551a4ba41b73154b8b1845183b580b4985398b198ba849384b0844381a841) = box12133_13_gram147_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0x51a43240421054b8b5a1ba51213051a43240421054b842a5b5a1ba8551a454b8b5a1ba8551a4ba41b73154b8b1845183b580b4985398b198ba849384b0844381a841 box12133_13_gram147_run0_eq (box12133_13_gram147_run32_eq)

private def box12133_13_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram147_run32 0 0 1 10 (61671859677311) false).map Grid.toRows)
private def box12133_13_gram147_left : Option (Grid 12) := box12133_13_gram147_leftRows.map Grid.ofRows
private theorem box12133_13_gram147_left_eq : splitChild? row12133Orientation.signs box12133_13_gram147_run32 0 0 1 10 (61671859677311) false = box12133_13_gram147_left := by decide +kernel

private def box12133_13_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram147_run32 0 0 1 10 (61671859677311) true).map Grid.toRows)
private def box12133_13_gram147_right : Option (Grid 12) := box12133_13_gram147_rightRows.map Grid.ofRows
private theorem box12133_13_gram147_right_eq : splitChild? row12133Orientation.signs box12133_13_gram147_run32 0 0 1 10 (61671859677311) true = box12133_13_gram147_right := by decide +kernel

private def box12133_13_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram147_left.bind (run row12133Orientation.signs 18 0x715272b17251b7212130321021ba72b6ba85b7a1b5a175a1b2a1ba51a251ba41a8412130))).map Grid.toRows)
private def box12133_13_gram148_run0 : Option (Grid 12) := box12133_13_gram148_run0Rows.map Grid.ofRows
private theorem box12133_13_gram148_run0_eq : (box12133_13_gram147_left.bind (run row12133Orientation.signs 18 0x715272b17251b7212130321021ba72b6ba85b7a1b5a175a1b2a1ba51a251ba41a8412130)) = box12133_13_gram148_run0 := by decide +kernel

private theorem box12133_13_gram148_run : box12133_13_gram147_left.bind (run row12133Orientation.signs 18 0x715272b17251b7212130321021ba72b6ba85b7a1b5a175a1b2a1ba51a251ba41a8412130) = box12133_13_gram148_run0 :=
  box12133_13_gram148_run0_eq

def box12133_13_gram148 : Tree 12 := .close 18 0x715272b17251b7212130321021ba72b6ba85b7a1b5a175a1b2a1ba51a251ba41a8412130
private theorem box12133_13_gram148_checked : box12133_13_gram148.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram147_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram148_run (by decide +kernel)

private def box12133_13_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram147_right.bind (run row12133Orientation.signs 12 0xb2a1a251ba212130321021baba8551a4a251ba41a8412130))).map Grid.toRows)
private def box12133_13_gram149_run0 : Option (Grid 12) := box12133_13_gram149_run0Rows.map Grid.ofRows
private theorem box12133_13_gram149_run0_eq : (box12133_13_gram147_right.bind (run row12133Orientation.signs 12 0xb2a1a251ba212130321021baba8551a4a251ba41a8412130)) = box12133_13_gram149_run0 := by decide +kernel

private theorem box12133_13_gram149_run : box12133_13_gram147_right.bind (run row12133Orientation.signs 12 0xb2a1a251ba212130321021baba8551a4a251ba41a8412130) = box12133_13_gram149_run0 :=
  box12133_13_gram149_run0_eq

def box12133_13_gram149 : Tree 12 := .close 12 0xb2a1a251ba212130321021baba8551a4a251ba41a8412130
private theorem box12133_13_gram149_checked : box12133_13_gram149.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram147_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram149_run (by decide +kernel)

def box12133_13_gram147 : Tree 12 := .split 33 0x51a43240421054b8b5a1ba51213051a43240421054b842a5b5a1ba8551a454b8b5a1ba8551a4ba41b73154b8b1845183b580b4985398b198ba849384b0844381a841 1 10 (61671859677311) box12133_13_gram148 box12133_13_gram149
private theorem box12133_13_gram147_checked : box12133_13_gram147.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram146_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram147_run box12133_13_gram147_left_eq box12133_13_gram147_right_eq box12133_13_gram148_checked box12133_13_gram149_checked

private def box12133_13_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram146_right.bind (run row12133Orientation.signs 32 0xb731b721b3212130b120321021b772b6b2a1a2512130321021b772b6b243a2b1b7a1ba513240421042b651a4b243b052213054b8b598519864a7b384b08474b1ba71ba41b7319580b5403240421064b954b8b498b1985098ba8491849084b04343814081))).map Grid.toRows)
private def box12133_13_gram150_run0 : Option (Grid 12) := box12133_13_gram150_run0Rows.map Grid.ofRows
private theorem box12133_13_gram150_run0_eq : (box12133_13_gram146_right.bind (run row12133Orientation.signs 32 0xb731b721b3212130b120321021b772b6b2a1a2512130321021b772b6b243a2b1b7a1ba513240421042b651a4b243b052213054b8b598519864a7b384b08474b1ba71ba41b7319580b5403240421064b954b8b498b1985098ba8491849084b04343814081)) = box12133_13_gram150_run0 := by decide +kernel

private def box12133_13_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram150_run0.bind (run row12133Orientation.signs 18 0xb731b721b3212130b120321021b772b6b2a1a2512130321021b772b6b243a2b1b7a1ba51))).map Grid.toRows)
private def box12133_13_gram150_run32 : Option (Grid 12) := box12133_13_gram150_run32Rows.map Grid.ofRows
private theorem box12133_13_gram150_run32_eq : (box12133_13_gram150_run0.bind (run row12133Orientation.signs 18 0xb731b721b3212130b120321021b772b6b2a1a2512130321021b772b6b243a2b1b7a1ba51)) = box12133_13_gram150_run32 := by decide +kernel

private theorem box12133_13_gram150_run : box12133_13_gram146_right.bind (run row12133Orientation.signs 50 0xb731b721b3212130b120321021b772b6b2a1a2512130321021b772b6b243a2b1b7a1ba513240421042b651a4b243b052213054b8b598519864a7b384b08474b1ba71ba41b7319580b5403240421064b954b8b498b1985098ba8491849084b04343814081) = box12133_13_gram150_run32 :=
  run_from_eq row12133Orientation.signs 32 18 0xb731b721b3212130b120321021b772b6b2a1a2512130321021b772b6b243a2b1b7a1ba513240421042b651a4b243b052213054b8b598519864a7b384b08474b1ba71ba41b7319580b5403240421064b954b8b498b1985098ba8491849084b04343814081 box12133_13_gram150_run0_eq (box12133_13_gram150_run32_eq)

def box12133_13_gram150 : Tree 12 := .close 50 0xb731b721b3212130b120321021b772b6b2a1a2512130321021b772b6b243a2b1b7a1ba513240421042b651a4b243b052213054b8b598519864a7b384b08474b1ba71ba41b7319580b5403240421064b954b8b498b1985098ba8491849084b04343814081
private theorem box12133_13_gram150_checked : box12133_13_gram150.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram146_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram150_run (by decide +kernel)

def box12133_13_gram146 : Tree 12 := .split 5 0x90839384438140818031 4 8 (84251251600417) box12133_13_gram147 box12133_13_gram150
private theorem box12133_13_gram146_checked : box12133_13_gram146.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram142_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram146_run box12133_13_gram146_left_eq box12133_13_gram146_right_eq box12133_13_gram147_checked box12133_13_gram150_checked

def box12133_13_gram142 : Tree 12 := .split 1 0x42a1 1 8 (142481401950508) box12133_13_gram143 box12133_13_gram146
private theorem box12133_13_gram142_checked : box12133_13_gram142.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram134_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram142_run box12133_13_gram142_left_eq box12133_13_gram142_right_eq box12133_13_gram143_checked box12133_13_gram146_checked

def box12133_13_gram134 : Tree 12 := .split 2 0xb4984081 1 10 (50342003818983) box12133_13_gram135 box12133_13_gram142
theorem box12133_13_gram134_checked : box12133_13_gram134.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram88_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram134_run box12133_13_gram134_left_eq box12133_13_gram134_right_eq box12133_13_gram135_checked box12133_13_gram142_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
