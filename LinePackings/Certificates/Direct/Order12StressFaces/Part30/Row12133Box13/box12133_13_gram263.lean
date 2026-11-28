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
private theorem box12133_13_gram263_run : box12133_13_gram262_left.bind (run row12133Orientation.signs 0 0x0) = box12133_13_gram262_left :=
  run_from_zero row12133Orientation.signs 0 box12133_13_gram262_left

private def box12133_13_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram262_left 0 0 4 8 (103107571433114) false).map Grid.toRows)
private def box12133_13_gram263_left : Option (Grid 12) := box12133_13_gram263_leftRows.map Grid.ofRows
private theorem box12133_13_gram263_left_eq : splitChild? row12133Orientation.signs box12133_13_gram262_left 0 0 4 8 (103107571433114) false = box12133_13_gram263_left := by decide +kernel

private def box12133_13_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram262_left 0 0 4 8 (103107571433114) true).map Grid.toRows)
private def box12133_13_gram263_right : Option (Grid 12) := box12133_13_gram263_rightRows.map Grid.ofRows
private theorem box12133_13_gram263_right_eq : splitChild? row12133Orientation.signs box12133_13_gram262_left 0 0 4 8 (103107571433114) true = box12133_13_gram263_right := by decide +kernel

private theorem box12133_13_gram264_run : box12133_13_gram263_left.bind (run row12133Orientation.signs 0 0x0) = box12133_13_gram263_left :=
  run_from_zero row12133Orientation.signs 0 box12133_13_gram263_left

private def box12133_13_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram263_left 0 0 1 10 (163640562402261) false).map Grid.toRows)
private def box12133_13_gram264_left : Option (Grid 12) := box12133_13_gram264_leftRows.map Grid.ofRows
private theorem box12133_13_gram264_left_eq : splitChild? row12133Orientation.signs box12133_13_gram263_left 0 0 1 10 (163640562402261) false = box12133_13_gram264_left := by decide +kernel

private def box12133_13_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram263_left 0 0 1 10 (163640562402261) true).map Grid.toRows)
private def box12133_13_gram264_right : Option (Grid 12) := box12133_13_gram264_rightRows.map Grid.ofRows
private theorem box12133_13_gram264_right_eq : splitChild? row12133Orientation.signs box12133_13_gram263_left 0 0 1 10 (163640562402261) true = box12133_13_gram264_right := by decide +kernel

private theorem box12133_13_gram265_run : box12133_13_gram264_left.bind (run row12133Orientation.signs 0 0x0) = box12133_13_gram264_left :=
  run_from_zero row12133Orientation.signs 0 box12133_13_gram264_left

private def box12133_13_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram264_left 0 0 1 8 (76002818065444) false).map Grid.toRows)
private def box12133_13_gram265_left : Option (Grid 12) := box12133_13_gram265_leftRows.map Grid.ofRows
private theorem box12133_13_gram265_left_eq : splitChild? row12133Orientation.signs box12133_13_gram264_left 0 0 1 8 (76002818065444) false = box12133_13_gram265_left := by decide +kernel

private def box12133_13_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram264_left 0 0 1 8 (76002818065444) true).map Grid.toRows)
private def box12133_13_gram265_right : Option (Grid 12) := box12133_13_gram265_rightRows.map Grid.ofRows
private theorem box12133_13_gram265_right_eq : splitChild? row12133Orientation.signs box12133_13_gram264_left 0 0 1 8 (76002818065444) true = box12133_13_gram265_right := by decide +kernel

private def box12133_13_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram265_left.bind (run row12133Orientation.signs 4 0xa041431061834081))).map Grid.toRows)
private def box12133_13_gram266_run0 : Option (Grid 12) := box12133_13_gram266_run0Rows.map Grid.ofRows
private theorem box12133_13_gram266_run0_eq : (box12133_13_gram265_left.bind (run row12133Orientation.signs 4 0xa041431061834081)) = box12133_13_gram266_run0 := by decide +kernel

private theorem box12133_13_gram266_run : box12133_13_gram265_left.bind (run row12133Orientation.signs 4 0xa041431061834081) = box12133_13_gram266_run0 :=
  box12133_13_gram266_run0_eq

private def box12133_13_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram266_run0 0 0 4 8 (65394931767721) false).map Grid.toRows)
private def box12133_13_gram266_left : Option (Grid 12) := box12133_13_gram266_leftRows.map Grid.ofRows
private theorem box12133_13_gram266_left_eq : splitChild? row12133Orientation.signs box12133_13_gram266_run0 0 0 4 8 (65394931767721) false = box12133_13_gram266_left := by decide +kernel

private def box12133_13_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram266_run0 0 0 4 8 (65394931767721) true).map Grid.toRows)
private def box12133_13_gram266_right : Option (Grid 12) := box12133_13_gram266_rightRows.map Grid.ofRows
private theorem box12133_13_gram266_right_eq : splitChild? row12133Orientation.signs box12133_13_gram266_run0 0 0 4 8 (65394931767721) true = box12133_13_gram266_right := by decide +kernel

private def box12133_13_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram266_left.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_13_gram267_run0 : Option (Grid 12) := box12133_13_gram267_run0Rows.map Grid.ofRows
private theorem box12133_13_gram267_run0_eq : (box12133_13_gram266_left.bind (run row12133Orientation.signs 1 0xb498)) = box12133_13_gram267_run0 := by decide +kernel

private theorem box12133_13_gram267_run : box12133_13_gram266_left.bind (run row12133Orientation.signs 1 0xb498) = box12133_13_gram267_run0 :=
  box12133_13_gram267_run0_eq

private def box12133_13_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram267_run0 0 0 1 10 (140980850685605) false).map Grid.toRows)
private def box12133_13_gram267_left : Option (Grid 12) := box12133_13_gram267_leftRows.map Grid.ofRows
private theorem box12133_13_gram267_left_eq : splitChild? row12133Orientation.signs box12133_13_gram267_run0 0 0 1 10 (140980850685605) false = box12133_13_gram267_left := by decide +kernel

private def box12133_13_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram267_run0 0 0 1 10 (140980850685605) true).map Grid.toRows)
private def box12133_13_gram267_right : Option (Grid 12) := box12133_13_gram267_rightRows.map Grid.ofRows
private theorem box12133_13_gram267_right_eq : splitChild? row12133Orientation.signs box12133_13_gram267_run0 0 0 1 10 (140980850685605) true = box12133_13_gram267_right := by decide +kernel

private def box12133_13_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram267_left.bind (run row12133Orientation.signs 1 0xa041))).map Grid.toRows)
private def box12133_13_gram268_run0 : Option (Grid 12) := box12133_13_gram268_run0Rows.map Grid.ofRows
private theorem box12133_13_gram268_run0_eq : (box12133_13_gram267_left.bind (run row12133Orientation.signs 1 0xa041)) = box12133_13_gram268_run0 := by decide +kernel

private theorem box12133_13_gram268_run : box12133_13_gram267_left.bind (run row12133Orientation.signs 1 0xa041) = box12133_13_gram268_run0 :=
  box12133_13_gram268_run0_eq

private def box12133_13_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram268_run0 0 0 1 8 (53843290103756) false).map Grid.toRows)
private def box12133_13_gram268_left : Option (Grid 12) := box12133_13_gram268_leftRows.map Grid.ofRows
private theorem box12133_13_gram268_left_eq : splitChild? row12133Orientation.signs box12133_13_gram268_run0 0 0 1 8 (53843290103756) false = box12133_13_gram268_left := by decide +kernel

private def box12133_13_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram268_run0 0 0 1 8 (53843290103756) true).map Grid.toRows)
private def box12133_13_gram268_right : Option (Grid 12) := box12133_13_gram268_rightRows.map Grid.ofRows
private theorem box12133_13_gram268_right_eq : splitChild? row12133Orientation.signs box12133_13_gram268_run0 0 0 1 8 (53843290103756) true = box12133_13_gram268_right := by decide +kernel

private def box12133_13_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram268_left.bind (run row12133Orientation.signs 27 0x40b3b043b06260818671b2712130612043103210608472b1b7818431403121a04310b183718361834381a08140818671a84180418731))).map Grid.toRows)
private def box12133_13_gram269_run0 : Option (Grid 12) := box12133_13_gram269_run0Rows.map Grid.ofRows
private theorem box12133_13_gram269_run0_eq : (box12133_13_gram268_left.bind (run row12133Orientation.signs 27 0x40b3b043b06260818671b2712130612043103210608472b1b7818431403121a04310b183718361834381a08140818671a84180418731)) = box12133_13_gram269_run0 := by decide +kernel

private theorem box12133_13_gram269_run : box12133_13_gram268_left.bind (run row12133Orientation.signs 27 0x40b3b043b06260818671b2712130612043103210608472b1b7818431403121a04310b183718361834381a08140818671a84180418731) = box12133_13_gram269_run0 :=
  box12133_13_gram269_run0_eq

def box12133_13_gram269 : Tree 12 := .close 27 0x40b3b043b06260818671b2712130612043103210608472b1b7818431403121a04310b183718361834381a08140818671a84180418731
private theorem box12133_13_gram269_checked : box12133_13_gram269.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram268_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram269_run (by decide +kernel)

private def box12133_13_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram268_right.bind (run row12133Orientation.signs 23 0x92a4608486713240642042102130324042a0b580a940b043ba81a041904143104210b19890844081a84187318031))).map Grid.toRows)
private def box12133_13_gram270_run0 : Option (Grid 12) := box12133_13_gram270_run0Rows.map Grid.ofRows
private theorem box12133_13_gram270_run0_eq : (box12133_13_gram268_right.bind (run row12133Orientation.signs 23 0x92a4608486713240642042102130324042a0b580a940b043ba81a041904143104210b19890844081a84187318031)) = box12133_13_gram270_run0 := by decide +kernel

private theorem box12133_13_gram270_run : box12133_13_gram268_right.bind (run row12133Orientation.signs 23 0x92a4608486713240642042102130324042a0b580a940b043ba81a041904143104210b19890844081a84187318031) = box12133_13_gram270_run0 :=
  box12133_13_gram270_run0_eq

private def box12133_13_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram270_run0 0 0 4 8 (46538611935024) false).map Grid.toRows)
private def box12133_13_gram270_left : Option (Grid 12) := box12133_13_gram270_leftRows.map Grid.ofRows
private theorem box12133_13_gram270_left_eq : splitChild? row12133Orientation.signs box12133_13_gram270_run0 0 0 4 8 (46538611935024) false = box12133_13_gram270_left := by decide +kernel

private def box12133_13_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram270_run0 0 0 4 8 (46538611935024) true).map Grid.toRows)
private def box12133_13_gram270_right : Option (Grid 12) := box12133_13_gram270_rightRows.map Grid.ofRows
private theorem box12133_13_gram270_right_eq : splitChild? row12133Orientation.signs box12133_13_gram270_run0 0 0 4 8 (46538611935024) true = box12133_13_gram270_right := by decide +kernel

private def box12133_13_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram270_left.bind (run row12133Orientation.signs 32 0xb0a2a052a2b1ba402130ba20321021ba50a9ba85a285a0b2b062b2a1b580ba4050a98295ba85a285b184b0846084b062b2a192a18671b580ba40a9408240642061204210b498b198ba85a2859184b08490846084a841a840824021306420))).map Grid.toRows)
private def box12133_13_gram271_run0 : Option (Grid 12) := box12133_13_gram271_run0Rows.map Grid.ofRows
private theorem box12133_13_gram271_run0_eq : (box12133_13_gram270_left.bind (run row12133Orientation.signs 32 0xb0a2a052a2b1ba402130ba20321021ba50a9ba85a285a0b2b062b2a1b580ba4050a98295ba85a285b184b0846084b062b2a192a18671b580ba40a9408240642061204210b498b198ba85a2859184b08490846084a841a840824021306420)) = box12133_13_gram271_run0 := by decide +kernel

private def box12133_13_gram271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram271_run0.bind (run row12133Orientation.signs 15 0xb0a2a052a2b1ba402130ba20321021ba50a9ba85a285a0b2b062b2a1b580))).map Grid.toRows)
private def box12133_13_gram271_run32 : Option (Grid 12) := box12133_13_gram271_run32Rows.map Grid.ofRows
private theorem box12133_13_gram271_run32_eq : (box12133_13_gram271_run0.bind (run row12133Orientation.signs 15 0xb0a2a052a2b1ba402130ba20321021ba50a9ba85a285a0b2b062b2a1b580)) = box12133_13_gram271_run32 := by decide +kernel

private theorem box12133_13_gram271_run : box12133_13_gram270_left.bind (run row12133Orientation.signs 47 0xb0a2a052a2b1ba402130ba20321021ba50a9ba85a285a0b2b062b2a1b580ba4050a98295ba85a285b184b0846084b062b2a192a18671b580ba40a9408240642061204210b498b198ba85a2859184b08490846084a841a840824021306420) = box12133_13_gram271_run32 :=
  run_from_eq row12133Orientation.signs 32 15 0xb0a2a052a2b1ba402130ba20321021ba50a9ba85a285a0b2b062b2a1b580ba4050a98295ba85a285b184b0846084b062b2a192a18671b580ba40a9408240642061204210b498b198ba85a2859184b08490846084a841a840824021306420 box12133_13_gram271_run0_eq (box12133_13_gram271_run32_eq)

def box12133_13_gram271 : Tree 12 := .close 47 0xb0a2a052a2b1ba402130ba20321021ba50a9ba85a285a0b2b062b2a1b580ba4050a98295ba85a285b184b0846084b062b2a192a18671b580ba40a9408240642061204210b498b198ba85a2859184b08490846084a841a840824021306420
private theorem box12133_13_gram271_checked : box12133_13_gram271.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram270_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram271_run (by decide +kernel)

private def box12133_13_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram270_right.bind (run row12133Orientation.signs 14 0xa052a2b1a081b271b731ba4050a9b498b198ba859184b0849084a840))).map Grid.toRows)
private def box12133_13_gram272_run0 : Option (Grid 12) := box12133_13_gram272_run0Rows.map Grid.ofRows
private theorem box12133_13_gram272_run0_eq : (box12133_13_gram270_right.bind (run row12133Orientation.signs 14 0xa052a2b1a081b271b731ba4050a9b498b198ba859184b0849084a840)) = box12133_13_gram272_run0 := by decide +kernel

private theorem box12133_13_gram272_run : box12133_13_gram270_right.bind (run row12133Orientation.signs 14 0xa052a2b1a081b271b731ba4050a9b498b198ba859184b0849084a840) = box12133_13_gram272_run0 :=
  box12133_13_gram272_run0_eq

def box12133_13_gram272 : Tree 12 := .close 14 0xa052a2b1a081b271b731ba4050a9b498b198ba859184b0849084a840
private theorem box12133_13_gram272_checked : box12133_13_gram272.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram270_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram272_run (by decide +kernel)

def box12133_13_gram270 : Tree 12 := .split 23 0x92a4608486713240642042102130324042a0b580a940b043ba81a041904143104210b19890844081a84187318031 4 8 (46538611935024) box12133_13_gram271 box12133_13_gram272
private theorem box12133_13_gram270_checked : box12133_13_gram270.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram268_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram270_run box12133_13_gram270_left_eq box12133_13_gram270_right_eq box12133_13_gram271_checked box12133_13_gram272_checked

def box12133_13_gram268 : Tree 12 := .split 1 0xa041 1 8 (53843290103756) box12133_13_gram269 box12133_13_gram270
private theorem box12133_13_gram268_checked : box12133_13_gram268.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram267_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram268_run box12133_13_gram268_left_eq box12133_13_gram268_right_eq box12133_13_gram269_checked box12133_13_gram270_checked

private def box12133_13_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram267_right.bind (run row12133Orientation.signs 3 0xb19891a4a041))).map Grid.toRows)
private def box12133_13_gram273_run0 : Option (Grid 12) := box12133_13_gram273_run0Rows.map Grid.ofRows
private theorem box12133_13_gram273_run0_eq : (box12133_13_gram267_right.bind (run row12133Orientation.signs 3 0xb19891a4a041)) = box12133_13_gram273_run0 := by decide +kernel

private theorem box12133_13_gram273_run : box12133_13_gram267_right.bind (run row12133Orientation.signs 3 0xb19891a4a041) = box12133_13_gram273_run0 :=
  box12133_13_gram273_run0_eq

private def box12133_13_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram273_run0 0 0 1 8 (53843290103756) false).map Grid.toRows)
private def box12133_13_gram273_left : Option (Grid 12) := box12133_13_gram273_leftRows.map Grid.ofRows
private theorem box12133_13_gram273_left_eq : splitChild? row12133Orientation.signs box12133_13_gram273_run0 0 0 1 8 (53843290103756) false = box12133_13_gram273_left := by decide +kernel

private def box12133_13_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram273_run0 0 0 1 8 (53843290103756) true).map Grid.toRows)
private def box12133_13_gram273_right : Option (Grid 12) := box12133_13_gram273_rightRows.map Grid.ofRows
private theorem box12133_13_gram273_right_eq : splitChild? row12133Orientation.signs box12133_13_gram273_run0 0 0 1 8 (53843290103756) true = box12133_13_gram273_right := by decide +kernel

private def box12133_13_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram273_left.bind (run row12133Orientation.signs 32 0x40b3b062b271b4a0ba404310b498ba85b084608472a372b1b78140818671a841a34187318431b580a840642043104210b084b18371836183a043ba8143814081a8418041))).map Grid.toRows)
private def box12133_13_gram274_run0 : Option (Grid 12) := box12133_13_gram274_run0Rows.map Grid.ofRows
private theorem box12133_13_gram274_run0_eq : (box12133_13_gram273_left.bind (run row12133Orientation.signs 32 0x40b3b062b271b4a0ba404310b498ba85b084608472a372b1b78140818671a841a34187318431b580a840642043104210b084b18371836183a043ba8143814081a8418041)) = box12133_13_gram274_run0 := by decide +kernel

private def box12133_13_gram274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram274_run0.bind (run row12133Orientation.signs 2 0x40b3b062))).map Grid.toRows)
private def box12133_13_gram274_run32 : Option (Grid 12) := box12133_13_gram274_run32Rows.map Grid.ofRows
private theorem box12133_13_gram274_run32_eq : (box12133_13_gram274_run0.bind (run row12133Orientation.signs 2 0x40b3b062)) = box12133_13_gram274_run32 := by decide +kernel

private theorem box12133_13_gram274_run : box12133_13_gram273_left.bind (run row12133Orientation.signs 34 0x40b3b062b271b4a0ba404310b498ba85b084608472a372b1b78140818671a841a34187318431b580a840642043104210b084b18371836183a043ba8143814081a8418041) = box12133_13_gram274_run32 :=
  run_from_eq row12133Orientation.signs 32 2 0x40b3b062b271b4a0ba404310b498ba85b084608472a372b1b78140818671a841a34187318431b580a840642043104210b084b18371836183a043ba8143814081a8418041 box12133_13_gram274_run0_eq (box12133_13_gram274_run32_eq)

def box12133_13_gram274 : Tree 12 := .close 34 0x40b3b062b271b4a0ba404310b498ba85b084608472a372b1b78140818671a841a34187318431b580a840642043104210b084b18371836183a043ba8143814081a8418041
private theorem box12133_13_gram274_checked : box12133_13_gram274.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram273_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram274_run (by decide +kernel)

private def box12133_13_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram273_right.bind (run row12133Orientation.signs 32 0xba2121b0b1a0ba90a940213090852153b052b2a1b580a250324051a9b0a950a9a095ba859085b5a342a0a940a840531051a950a990a5a095a94090a5a095ba8551a4b5a3a940a840a095549050a9a94053a85098ba85ba81a341a0419041b58043104210b1989184b084908443814081a8418031))).map Grid.toRows)
private def box12133_13_gram275_run0 : Option (Grid 12) := box12133_13_gram275_run0Rows.map Grid.ofRows
private theorem box12133_13_gram275_run0_eq : (box12133_13_gram273_right.bind (run row12133Orientation.signs 32 0xba2121b0b1a0ba90a940213090852153b052b2a1b580a250324051a9b0a950a9a095ba859085b5a342a0a940a840531051a950a990a5a095a94090a5a095ba8551a4b5a3a940a840a095549050a9a94053a85098ba85ba81a341a0419041b58043104210b1989184b084908443814081a8418031)) = box12133_13_gram275_run0 := by decide +kernel

private def box12133_13_gram275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram275_run0.bind (run row12133Orientation.signs 26 0xba2121b0b1a0ba90a940213090852153b052b2a1b580a250324051a9b0a950a9a095ba859085b5a342a0a940a840531051a950a9))).map Grid.toRows)
private def box12133_13_gram275_run32 : Option (Grid 12) := box12133_13_gram275_run32Rows.map Grid.ofRows
private theorem box12133_13_gram275_run32_eq : (box12133_13_gram275_run0.bind (run row12133Orientation.signs 26 0xba2121b0b1a0ba90a940213090852153b052b2a1b580a250324051a9b0a950a9a095ba859085b5a342a0a940a840531051a950a9)) = box12133_13_gram275_run32 := by decide +kernel

private theorem box12133_13_gram275_run : box12133_13_gram273_right.bind (run row12133Orientation.signs 58 0xba2121b0b1a0ba90a940213090852153b052b2a1b580a250324051a9b0a950a9a095ba859085b5a342a0a940a840531051a950a990a5a095a94090a5a095ba8551a4b5a3a940a840a095549050a9a94053a85098ba85ba81a341a0419041b58043104210b1989184b084908443814081a8418031) = box12133_13_gram275_run32 :=
  run_from_eq row12133Orientation.signs 32 26 0xba2121b0b1a0ba90a940213090852153b052b2a1b580a250324051a9b0a950a9a095ba859085b5a342a0a940a840531051a950a990a5a095a94090a5a095ba8551a4b5a3a940a840a095549050a9a94053a85098ba85ba81a341a0419041b58043104210b1989184b084908443814081a8418031 box12133_13_gram275_run0_eq (box12133_13_gram275_run32_eq)

def box12133_13_gram275 : Tree 12 := .close 58 0xba2121b0b1a0ba90a940213090852153b052b2a1b580a250324051a9b0a950a9a095ba859085b5a342a0a940a840531051a950a990a5a095a94090a5a095ba8551a4b5a3a940a840a095549050a9a94053a85098ba85ba81a341a0419041b58043104210b1989184b084908443814081a8418031
private theorem box12133_13_gram275_checked : box12133_13_gram275.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram273_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram275_run (by decide +kernel)

def box12133_13_gram273 : Tree 12 := .split 3 0xb19891a4a041 1 8 (53843290103756) box12133_13_gram274 box12133_13_gram275
private theorem box12133_13_gram273_checked : box12133_13_gram273.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram267_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram273_run box12133_13_gram273_left_eq box12133_13_gram273_right_eq box12133_13_gram274_checked box12133_13_gram275_checked

def box12133_13_gram267 : Tree 12 := .split 1 0xb498 1 10 (140980850685605) box12133_13_gram268 box12133_13_gram273
private theorem box12133_13_gram267_checked : box12133_13_gram267.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram266_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram267_run box12133_13_gram267_left_eq box12133_13_gram267_right_eq box12133_13_gram268_checked box12133_13_gram273_checked

private def box12133_13_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram266_right.bind (run row12133Orientation.signs 32 0xa2b1b2a1a27121b0ba40b198b076ba85b084814372b1a081b271804170314031b580a8404310ba84b08471b372b1b73140314310b498b1989184a043438170814081a8418041))).map Grid.toRows)
private def box12133_13_gram276_run0 : Option (Grid 12) := box12133_13_gram276_run0Rows.map Grid.ofRows
private theorem box12133_13_gram276_run0_eq : (box12133_13_gram266_right.bind (run row12133Orientation.signs 32 0xa2b1b2a1a27121b0ba40b198b076ba85b084814372b1a081b271804170314031b580a8404310ba84b08471b372b1b73140314310b498b1989184a043438170814081a8418041)) = box12133_13_gram276_run0 := by decide +kernel

private def box12133_13_gram276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram276_run0.bind (run row12133Orientation.signs 3 0xa2b1b2a1a271))).map Grid.toRows)
private def box12133_13_gram276_run32 : Option (Grid 12) := box12133_13_gram276_run32Rows.map Grid.ofRows
private theorem box12133_13_gram276_run32_eq : (box12133_13_gram276_run0.bind (run row12133Orientation.signs 3 0xa2b1b2a1a271)) = box12133_13_gram276_run32 := by decide +kernel

private theorem box12133_13_gram276_run : box12133_13_gram266_right.bind (run row12133Orientation.signs 35 0xa2b1b2a1a27121b0ba40b198b076ba85b084814372b1a081b271804170314031b580a8404310ba84b08471b372b1b73140314310b498b1989184a043438170814081a8418041) = box12133_13_gram276_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0xa2b1b2a1a27121b0ba40b198b076ba85b084814372b1a081b271804170314031b580a8404310ba84b08471b372b1b73140314310b498b1989184a043438170814081a8418041 box12133_13_gram276_run0_eq (box12133_13_gram276_run32_eq)

def box12133_13_gram276 : Tree 12 := .close 35 0xa2b1b2a1a27121b0ba40b198b076ba85b084814372b1a081b271804170314031b580a8404310ba84b08471b372b1b73140314310b498b1989184a043438170814081a8418041
private theorem box12133_13_gram276_checked : box12133_13_gram276.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram266_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram276_run (by decide +kernel)

def box12133_13_gram266 : Tree 12 := .split 4 0xa041431061834081 4 8 (65394931767721) box12133_13_gram267 box12133_13_gram276
private theorem box12133_13_gram266_checked : box12133_13_gram266.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram265_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram266_run box12133_13_gram266_left_eq box12133_13_gram266_right_eq box12133_13_gram267_checked box12133_13_gram276_checked

private def box12133_13_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram265_right.bind (run row12133Orientation.signs 3 0x904140818031))).map Grid.toRows)
private def box12133_13_gram277_run0 : Option (Grid 12) := box12133_13_gram277_run0Rows.map Grid.ofRows
private theorem box12133_13_gram277_run0_eq : (box12133_13_gram265_right.bind (run row12133Orientation.signs 3 0x904140818031)) = box12133_13_gram277_run0 := by decide +kernel

private theorem box12133_13_gram277_run : box12133_13_gram265_right.bind (run row12133Orientation.signs 3 0x904140818031) = box12133_13_gram277_run0 :=
  box12133_13_gram277_run0_eq

private def box12133_13_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram277_run0 0 0 4 8 (65394931767721) false).map Grid.toRows)
private def box12133_13_gram277_left : Option (Grid 12) := box12133_13_gram277_leftRows.map Grid.ofRows
private theorem box12133_13_gram277_left_eq : splitChild? row12133Orientation.signs box12133_13_gram277_run0 0 0 4 8 (65394931767721) false = box12133_13_gram277_left := by decide +kernel

private def box12133_13_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram277_run0 0 0 4 8 (65394931767721) true).map Grid.toRows)
private def box12133_13_gram277_right : Option (Grid 12) := box12133_13_gram277_rightRows.map Grid.ofRows
private theorem box12133_13_gram277_right_eq : splitChild? row12133Orientation.signs box12133_13_gram277_run0 0 0 4 8 (65394931767721) true = box12133_13_gram277_right := by decide +kernel

private def box12133_13_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram277_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_13_gram278_run0 : Option (Grid 12) := box12133_13_gram278_run0Rows.map Grid.ofRows
private theorem box12133_13_gram278_run0_eq : (box12133_13_gram277_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_13_gram278_run0 := by decide +kernel

private theorem box12133_13_gram278_run : box12133_13_gram277_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_13_gram278_run0 :=
  box12133_13_gram278_run0_eq

private def box12133_13_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram278_run0 0 0 1 10 (140980850685605) false).map Grid.toRows)
private def box12133_13_gram278_left : Option (Grid 12) := box12133_13_gram278_leftRows.map Grid.ofRows
private theorem box12133_13_gram278_left_eq : splitChild? row12133Orientation.signs box12133_13_gram278_run0 0 0 1 10 (140980850685605) false = box12133_13_gram278_left := by decide +kernel

private def box12133_13_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram278_run0 0 0 1 10 (140980850685605) true).map Grid.toRows)
private def box12133_13_gram278_right : Option (Grid 12) := box12133_13_gram278_rightRows.map Grid.ofRows
private theorem box12133_13_gram278_right_eq : splitChild? row12133Orientation.signs box12133_13_gram278_run0 0 0 1 10 (140980850685605) true = box12133_13_gram278_right := by decide +kernel

private theorem box12133_13_gram279_run : box12133_13_gram278_left.bind (run row12133Orientation.signs 0 0x0) = box12133_13_gram278_left :=
  run_from_zero row12133Orientation.signs 0 box12133_13_gram278_left

private def box12133_13_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram278_left 0 0 1 8 (98162346027132) false).map Grid.toRows)
private def box12133_13_gram279_left : Option (Grid 12) := box12133_13_gram279_leftRows.map Grid.ofRows
private theorem box12133_13_gram279_left_eq : splitChild? row12133Orientation.signs box12133_13_gram278_left 0 0 1 8 (98162346027132) false = box12133_13_gram279_left := by decide +kernel

private def box12133_13_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram278_left 0 0 1 8 (98162346027132) true).map Grid.toRows)
private def box12133_13_gram279_right : Option (Grid 12) := box12133_13_gram279_rightRows.map Grid.ofRows
private theorem box12133_13_gram279_right_eq : splitChild? row12133Orientation.signs box12133_13_gram278_left 0 0 1 8 (98162346027132) true = box12133_13_gram279_right := by decide +kernel

private def box12133_13_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram279_left.bind (run row12133Orientation.signs 5 0xa0415098908140818031))).map Grid.toRows)
private def box12133_13_gram280_run0 : Option (Grid 12) := box12133_13_gram280_run0Rows.map Grid.ofRows
private theorem box12133_13_gram280_run0_eq : (box12133_13_gram279_left.bind (run row12133Orientation.signs 5 0xa0415098908140818031)) = box12133_13_gram280_run0 := by decide +kernel

private theorem box12133_13_gram280_run : box12133_13_gram279_left.bind (run row12133Orientation.signs 5 0xa0415098908140818031) = box12133_13_gram280_run0 :=
  box12133_13_gram280_run0_eq

private def box12133_13_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram280_run0 0 0 4 8 (46538611935024) false).map Grid.toRows)
private def box12133_13_gram280_left : Option (Grid 12) := box12133_13_gram280_leftRows.map Grid.ofRows
private theorem box12133_13_gram280_left_eq : splitChild? row12133Orientation.signs box12133_13_gram280_run0 0 0 4 8 (46538611935024) false = box12133_13_gram280_left := by decide +kernel

private def box12133_13_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram280_run0 0 0 4 8 (46538611935024) true).map Grid.toRows)
private def box12133_13_gram280_right : Option (Grid 12) := box12133_13_gram280_rightRows.map Grid.ofRows
private theorem box12133_13_gram280_right_eq : splitChild? row12133Orientation.signs box12133_13_gram280_run0 0 0 4 8 (46538611935024) true = box12133_13_gram280_right := by decide +kernel

private def box12133_13_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram280_left.bind (run row12133Orientation.signs 23 0xa28592a44210824021303240421021303240421042a554b8ba85b58050a9b084a941b498b198918490844381a841))).map Grid.toRows)
private def box12133_13_gram281_run0 : Option (Grid 12) := box12133_13_gram281_run0Rows.map Grid.ofRows
private theorem box12133_13_gram281_run0_eq : (box12133_13_gram280_left.bind (run row12133Orientation.signs 23 0xa28592a44210824021303240421021303240421042a554b8ba85b58050a9b084a941b498b198918490844381a841)) = box12133_13_gram281_run0 := by decide +kernel

private theorem box12133_13_gram281_run : box12133_13_gram280_left.bind (run row12133Orientation.signs 23 0xa28592a44210824021303240421021303240421042a554b8ba85b58050a9b084a941b498b198918490844381a841) = box12133_13_gram281_run0 :=
  box12133_13_gram281_run0_eq

private def box12133_13_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram281_run0 0 0 1 10 (129650994827277) false).map Grid.toRows)
private def box12133_13_gram281_left : Option (Grid 12) := box12133_13_gram281_leftRows.map Grid.ofRows
private theorem box12133_13_gram281_left_eq : splitChild? row12133Orientation.signs box12133_13_gram281_run0 0 0 1 10 (129650994827277) false = box12133_13_gram281_left := by decide +kernel

private def box12133_13_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram281_run0 0 0 1 10 (129650994827277) true).map Grid.toRows)
private def box12133_13_gram281_right : Option (Grid 12) := box12133_13_gram281_rightRows.map Grid.ofRows
private theorem box12133_13_gram281_right_eq : splitChild? row12133Orientation.signs box12133_13_gram281_run0 0 0 1 10 (129650994827277) true = box12133_13_gram281_right := by decide +kernel

private def box12133_13_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram281_left.bind (run row12133Orientation.signs 18 0xb0a2a052a2b1b2a12130321021baba85a285b580a84050a9829592a1ba81a941a841a041))).map Grid.toRows)
private def box12133_13_gram282_run0 : Option (Grid 12) := box12133_13_gram282_run0Rows.map Grid.ofRows
private theorem box12133_13_gram282_run0_eq : (box12133_13_gram281_left.bind (run row12133Orientation.signs 18 0xb0a2a052a2b1b2a12130321021baba85a285b580a84050a9829592a1ba81a941a841a041)) = box12133_13_gram282_run0 := by decide +kernel

private theorem box12133_13_gram282_run : box12133_13_gram281_left.bind (run row12133Orientation.signs 18 0xb0a2a052a2b1b2a12130321021baba85a285b580a84050a9829592a1ba81a941a841a041) = box12133_13_gram282_run0 :=
  box12133_13_gram282_run0_eq

def box12133_13_gram282 : Tree 12 := .close 18 0xb0a2a052a2b1b2a12130321021baba85a285b580a84050a9829592a1ba81a941a841a041
private theorem box12133_13_gram282_checked : box12133_13_gram282.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram281_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram282_run (by decide +kernel)

private def box12133_13_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram281_right.bind (run row12133Orientation.signs 28 0xb120b21021bab09890a5a295ba8550b2b052b2a192a1ba819081a941b58050a992b8b19882a5ba85a28591a4b2a1ba81a941a841a0418240))).map Grid.toRows)
private def box12133_13_gram283_run0 : Option (Grid 12) := box12133_13_gram283_run0Rows.map Grid.ofRows
private theorem box12133_13_gram283_run0_eq : (box12133_13_gram281_right.bind (run row12133Orientation.signs 28 0xb120b21021bab09890a5a295ba8550b2b052b2a192a1ba819081a941b58050a992b8b19882a5ba85a28591a4b2a1ba81a941a841a0418240)) = box12133_13_gram283_run0 := by decide +kernel

private theorem box12133_13_gram283_run : box12133_13_gram281_right.bind (run row12133Orientation.signs 28 0xb120b21021bab09890a5a295ba8550b2b052b2a192a1ba819081a941b58050a992b8b19882a5ba85a28591a4b2a1ba81a941a841a0418240) = box12133_13_gram283_run0 :=
  box12133_13_gram283_run0_eq

def box12133_13_gram283 : Tree 12 := .close 28 0xb120b21021bab09890a5a295ba8550b2b052b2a192a1ba819081a941b58050a992b8b19882a5ba85a28591a4b2a1ba81a941a841a0418240
private theorem box12133_13_gram283_checked : box12133_13_gram283.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram281_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram283_run (by decide +kernel)

def box12133_13_gram281 : Tree 12 := .split 23 0xa28592a44210824021303240421021303240421042a554b8ba85b58050a9b084a941b498b198918490844381a841 1 10 (129650994827277) box12133_13_gram282 box12133_13_gram283
private theorem box12133_13_gram281_checked : box12133_13_gram281.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram280_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram281_run box12133_13_gram281_left_eq box12133_13_gram281_right_eq box12133_13_gram282_checked box12133_13_gram283_checked

private def box12133_13_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram280_right.bind (run row12133Orientation.signs 26 0xba21a2b0b2a021a0b280a250ba40824050a942a5a095ba8550a4b184b0845490b580a940a8404210b498b198b098509890844081))).map Grid.toRows)
private def box12133_13_gram284_run0 : Option (Grid 12) := box12133_13_gram284_run0Rows.map Grid.ofRows
private theorem box12133_13_gram284_run0_eq : (box12133_13_gram280_right.bind (run row12133Orientation.signs 26 0xba21a2b0b2a021a0b280a250ba40824050a942a5a095ba8550a4b184b0845490b580a940a8404210b498b198b098509890844081)) = box12133_13_gram284_run0 := by decide +kernel

private theorem box12133_13_gram284_run : box12133_13_gram280_right.bind (run row12133Orientation.signs 26 0xba21a2b0b2a021a0b280a250ba40824050a942a5a095ba8550a4b184b0845490b580a940a8404210b498b198b098509890844081) = box12133_13_gram284_run0 :=
  box12133_13_gram284_run0_eq

def box12133_13_gram284 : Tree 12 := .close 26 0xba21a2b0b2a021a0b280a250ba40824050a942a5a095ba8550a4b184b0845490b580a940a8404210b498b198b098509890844081
private theorem box12133_13_gram284_checked : box12133_13_gram284.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram280_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram284_run (by decide +kernel)

def box12133_13_gram280 : Tree 12 := .split 5 0xa0415098908140818031 4 8 (46538611935024) box12133_13_gram281 box12133_13_gram284
private theorem box12133_13_gram280_checked : box12133_13_gram280.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram279_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram280_run box12133_13_gram280_left_eq box12133_13_gram280_right_eq box12133_13_gram281_checked box12133_13_gram284_checked

private def box12133_13_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram279_right.bind (run row12133Orientation.signs 7 0xb580b198b0985098908490818031))).map Grid.toRows)
private def box12133_13_gram285_run0 : Option (Grid 12) := box12133_13_gram285_run0Rows.map Grid.ofRows
private theorem box12133_13_gram285_run0_eq : (box12133_13_gram279_right.bind (run row12133Orientation.signs 7 0xb580b198b0985098908490818031)) = box12133_13_gram285_run0 := by decide +kernel

private theorem box12133_13_gram285_run : box12133_13_gram279_right.bind (run row12133Orientation.signs 7 0xb580b198b0985098908490818031) = box12133_13_gram285_run0 :=
  box12133_13_gram285_run0_eq

private def box12133_13_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram285_run0 0 0 4 8 (46538611935024) false).map Grid.toRows)
private def box12133_13_gram285_left : Option (Grid 12) := box12133_13_gram285_leftRows.map Grid.ofRows
private theorem box12133_13_gram285_left_eq : splitChild? row12133Orientation.signs box12133_13_gram285_run0 0 0 4 8 (46538611935024) false = box12133_13_gram285_left := by decide +kernel

private def box12133_13_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram285_run0 0 0 4 8 (46538611935024) true).map Grid.toRows)
private def box12133_13_gram285_right : Option (Grid 12) := box12133_13_gram285_rightRows.map Grid.ofRows
private theorem box12133_13_gram285_right_eq : splitChild? row12133Orientation.signs box12133_13_gram285_run0 0 0 4 8 (46538611935024) true = box12133_13_gram285_right := by decide +kernel

private def box12133_13_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram285_left.bind (run row12133Orientation.signs 22 0x813080b990b8b052b2a1b5815081a251ba8551a454b8b58151a951a4a94154b851b8b498b1989184ba81a841))).map Grid.toRows)
private def box12133_13_gram286_run0 : Option (Grid 12) := box12133_13_gram286_run0Rows.map Grid.ofRows
private theorem box12133_13_gram286_run0_eq : (box12133_13_gram285_left.bind (run row12133Orientation.signs 22 0x813080b990b8b052b2a1b5815081a251ba8551a454b8b58151a951a4a94154b851b8b498b1989184ba81a841)) = box12133_13_gram286_run0 := by decide +kernel

private theorem box12133_13_gram286_run : box12133_13_gram285_left.bind (run row12133Orientation.signs 22 0x813080b990b8b052b2a1b5815081a251ba8551a454b8b58151a951a4a94154b851b8b498b1989184ba81a841) = box12133_13_gram286_run0 :=
  box12133_13_gram286_run0_eq

def box12133_13_gram286 : Tree 12 := .close 22 0x813080b990b8b052b2a1b5815081a251ba8551a454b8b58151a951a4a94154b851b8b498b1989184ba81a841
private theorem box12133_13_gram286_checked : box12133_13_gram286.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram285_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram286_run (by decide +kernel)

private def box12133_13_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram285_right.bind (run row12133Orientation.signs 32 0xba32a3b1a2b1b2a1ba51a251ba4121a0324051b8b19842a5a0959185a3b4a0b4b1a451a4b084ba41a941a041421054b851b8b498b1985098ba8591849084ba8143814081a841))).map Grid.toRows)
private def box12133_13_gram287_run0 : Option (Grid 12) := box12133_13_gram287_run0Rows.map Grid.ofRows
private theorem box12133_13_gram287_run0_eq : (box12133_13_gram285_right.bind (run row12133Orientation.signs 32 0xba32a3b1a2b1b2a1ba51a251ba4121a0324051b8b19842a5a0959185a3b4a0b4b1a451a4b084ba41a941a041421054b851b8b498b1985098ba8591849084ba8143814081a841)) = box12133_13_gram287_run0 := by decide +kernel

private def box12133_13_gram287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram287_run0.bind (run row12133Orientation.signs 3 0xba32a3b1a2b1))).map Grid.toRows)
private def box12133_13_gram287_run32 : Option (Grid 12) := box12133_13_gram287_run32Rows.map Grid.ofRows
private theorem box12133_13_gram287_run32_eq : (box12133_13_gram287_run0.bind (run row12133Orientation.signs 3 0xba32a3b1a2b1)) = box12133_13_gram287_run32 := by decide +kernel

private theorem box12133_13_gram287_run : box12133_13_gram285_right.bind (run row12133Orientation.signs 35 0xba32a3b1a2b1b2a1ba51a251ba4121a0324051b8b19842a5a0959185a3b4a0b4b1a451a4b084ba41a941a041421054b851b8b498b1985098ba8591849084ba8143814081a841) = box12133_13_gram287_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0xba32a3b1a2b1b2a1ba51a251ba4121a0324051b8b19842a5a0959185a3b4a0b4b1a451a4b084ba41a941a041421054b851b8b498b1985098ba8591849084ba8143814081a841 box12133_13_gram287_run0_eq (box12133_13_gram287_run32_eq)

def box12133_13_gram287 : Tree 12 := .close 35 0xba32a3b1a2b1b2a1ba51a251ba4121a0324051b8b19842a5a0959185a3b4a0b4b1a451a4b084ba41a941a041421054b851b8b498b1985098ba8591849084ba8143814081a841
private theorem box12133_13_gram287_checked : box12133_13_gram287.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram285_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram287_run (by decide +kernel)

def box12133_13_gram285 : Tree 12 := .split 7 0xb580b198b0985098908490818031 4 8 (46538611935024) box12133_13_gram286 box12133_13_gram287
private theorem box12133_13_gram285_checked : box12133_13_gram285.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram279_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram285_run box12133_13_gram285_left_eq box12133_13_gram285_right_eq box12133_13_gram286_checked box12133_13_gram287_checked

def box12133_13_gram279 : Tree 12 := .split 0 0x0 1 8 (98162346027132) box12133_13_gram280 box12133_13_gram285
private theorem box12133_13_gram279_checked : box12133_13_gram279.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram278_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram279_run box12133_13_gram279_left_eq box12133_13_gram279_right_eq box12133_13_gram280_checked box12133_13_gram285_checked

private def box12133_13_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram278_right.bind (run row12133Orientation.signs 2 0x91a4a041))).map Grid.toRows)
private def box12133_13_gram288_run0 : Option (Grid 12) := box12133_13_gram288_run0Rows.map Grid.ofRows
private theorem box12133_13_gram288_run0_eq : (box12133_13_gram278_right.bind (run row12133Orientation.signs 2 0x91a4a041)) = box12133_13_gram288_run0 := by decide +kernel

private theorem box12133_13_gram288_run : box12133_13_gram278_right.bind (run row12133Orientation.signs 2 0x91a4a041) = box12133_13_gram288_run0 :=
  box12133_13_gram288_run0_eq

private def box12133_13_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram288_run0 0 0 1 8 (98162346027132) false).map Grid.toRows)
private def box12133_13_gram288_left : Option (Grid 12) := box12133_13_gram288_leftRows.map Grid.ofRows
private theorem box12133_13_gram288_left_eq : splitChild? row12133Orientation.signs box12133_13_gram288_run0 0 0 1 8 (98162346027132) false = box12133_13_gram288_left := by decide +kernel

private def box12133_13_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram288_run0 0 0 1 8 (98162346027132) true).map Grid.toRows)
private def box12133_13_gram288_right : Option (Grid 12) := box12133_13_gram288_rightRows.map Grid.ofRows
private theorem box12133_13_gram288_right_eq : splitChild? row12133Orientation.signs box12133_13_gram288_run0 0 0 1 8 (98162346027132) true = box12133_13_gram288_right := by decide +kernel

private def box12133_13_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram288_left.bind (run row12133Orientation.signs 9 0xb58151a45490b19850989084908140818031))).map Grid.toRows)
private def box12133_13_gram289_run0 : Option (Grid 12) := box12133_13_gram289_run0Rows.map Grid.ofRows
private theorem box12133_13_gram289_run0_eq : (box12133_13_gram288_left.bind (run row12133Orientation.signs 9 0xb58151a45490b19850989084908140818031)) = box12133_13_gram289_run0 := by decide +kernel

private theorem box12133_13_gram289_run : box12133_13_gram288_left.bind (run row12133Orientation.signs 9 0xb58151a45490b19850989084908140818031) = box12133_13_gram289_run0 :=
  box12133_13_gram289_run0_eq

private def box12133_13_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram289_run0 0 0 4 8 (46538611935024) false).map Grid.toRows)
private def box12133_13_gram289_left : Option (Grid 12) := box12133_13_gram289_leftRows.map Grid.ofRows
private theorem box12133_13_gram289_left_eq : splitChild? row12133Orientation.signs box12133_13_gram289_run0 0 0 4 8 (46538611935024) false = box12133_13_gram289_left := by decide +kernel

private def box12133_13_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram289_run0 0 0 4 8 (46538611935024) true).map Grid.toRows)
private def box12133_13_gram289_right : Option (Grid 12) := box12133_13_gram289_rightRows.map Grid.ofRows
private theorem box12133_13_gram289_right_eq : splitChild? row12133Orientation.signs box12133_13_gram289_run0 0 0 4 8 (46538611935024) true = box12133_13_gram289_right := by decide +kernel

private def box12133_13_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram289_left.bind (run row12133Orientation.signs 4 0x108551a454b8b498))).map Grid.toRows)
private def box12133_13_gram290_run0 : Option (Grid 12) := box12133_13_gram290_run0Rows.map Grid.ofRows
private theorem box12133_13_gram290_run0_eq : (box12133_13_gram289_left.bind (run row12133Orientation.signs 4 0x108551a454b8b498)) = box12133_13_gram290_run0 := by decide +kernel

private theorem box12133_13_gram290_run : box12133_13_gram289_left.bind (run row12133Orientation.signs 4 0x108551a454b8b498) = box12133_13_gram290_run0 :=
  box12133_13_gram290_run0_eq

def box12133_13_gram290 : Tree 12 := .close 4 0x108551a454b8b498
private theorem box12133_13_gram290_checked : box12133_13_gram290.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram289_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram290_run (by decide +kernel)

private def box12133_13_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram289_right.bind (run row12133Orientation.signs 10 0xa054a04154a054b8b49850989084a04343814081))).map Grid.toRows)
private def box12133_13_gram291_run0 : Option (Grid 12) := box12133_13_gram291_run0Rows.map Grid.ofRows
private theorem box12133_13_gram291_run0_eq : (box12133_13_gram289_right.bind (run row12133Orientation.signs 10 0xa054a04154a054b8b49850989084a04343814081)) = box12133_13_gram291_run0 := by decide +kernel

private theorem box12133_13_gram291_run : box12133_13_gram289_right.bind (run row12133Orientation.signs 10 0xa054a04154a054b8b49850989084a04343814081) = box12133_13_gram291_run0 :=
  box12133_13_gram291_run0_eq

def box12133_13_gram291 : Tree 12 := .close 10 0xa054a04154a054b8b49850989084a04343814081
private theorem box12133_13_gram291_checked : box12133_13_gram291.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram289_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram291_run (by decide +kernel)

def box12133_13_gram289 : Tree 12 := .split 9 0xb58151a45490b19850989084908140818031 4 8 (46538611935024) box12133_13_gram290 box12133_13_gram291
private theorem box12133_13_gram289_checked : box12133_13_gram289.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram288_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram289_run box12133_13_gram289_left_eq box12133_13_gram289_right_eq box12133_13_gram290_checked box12133_13_gram291_checked

private def box12133_13_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram288_right.bind (run row12133Orientation.signs 25 0xb09890a5a0959084b052b2a1b5815081a251a05151a9ba8551a4ba81a941b580548051b8b198b098509891849081a8418031))).map Grid.toRows)
private def box12133_13_gram292_run0 : Option (Grid 12) := box12133_13_gram292_run0Rows.map Grid.ofRows
private theorem box12133_13_gram292_run0_eq : (box12133_13_gram288_right.bind (run row12133Orientation.signs 25 0xb09890a5a0959084b052b2a1b5815081a251a05151a9ba8551a4ba81a941b580548051b8b198b098509891849081a8418031)) = box12133_13_gram292_run0 := by decide +kernel

private theorem box12133_13_gram292_run : box12133_13_gram288_right.bind (run row12133Orientation.signs 25 0xb09890a5a0959084b052b2a1b5815081a251a05151a9ba8551a4ba81a941b580548051b8b198b098509891849081a8418031) = box12133_13_gram292_run0 :=
  box12133_13_gram292_run0_eq

def box12133_13_gram292 : Tree 12 := .close 25 0xb09890a5a0959084b052b2a1b5815081a251a05151a9ba8551a4ba81a941b580548051b8b198b098509891849081a8418031
private theorem box12133_13_gram292_checked : box12133_13_gram292.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram288_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram292_run (by decide +kernel)

def box12133_13_gram288 : Tree 12 := .split 2 0x91a4a041 1 8 (98162346027132) box12133_13_gram289 box12133_13_gram292
private theorem box12133_13_gram288_checked : box12133_13_gram288.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram278_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram288_run box12133_13_gram288_left_eq box12133_13_gram288_right_eq box12133_13_gram289_checked box12133_13_gram292_checked

def box12133_13_gram278 : Tree 12 := .split 1 0x9184 1 10 (140980850685605) box12133_13_gram279 box12133_13_gram288
private theorem box12133_13_gram278_checked : box12133_13_gram278.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram277_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram278_run box12133_13_gram278_left_eq box12133_13_gram278_right_eq box12133_13_gram279_checked box12133_13_gram288_checked

private def box12133_13_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram277_right.bind (run row12133Orientation.signs 8 0xb580b184b0849041b498b19891844081))).map Grid.toRows)
private def box12133_13_gram293_run0 : Option (Grid 12) := box12133_13_gram293_run0Rows.map Grid.ofRows
private theorem box12133_13_gram293_run0_eq : (box12133_13_gram277_right.bind (run row12133Orientation.signs 8 0xb580b184b0849041b498b19891844081)) = box12133_13_gram293_run0 := by decide +kernel

private theorem box12133_13_gram293_run : box12133_13_gram277_right.bind (run row12133Orientation.signs 8 0xb580b184b0849041b498b19891844081) = box12133_13_gram293_run0 :=
  box12133_13_gram293_run0_eq

private def box12133_13_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram293_run0 0 0 1 10 (140980850685605) false).map Grid.toRows)
private def box12133_13_gram293_left : Option (Grid 12) := box12133_13_gram293_leftRows.map Grid.ofRows
private theorem box12133_13_gram293_left_eq : splitChild? row12133Orientation.signs box12133_13_gram293_run0 0 0 1 10 (140980850685605) false = box12133_13_gram293_left := by decide +kernel

private def box12133_13_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram293_run0 0 0 1 10 (140980850685605) true).map Grid.toRows)
private def box12133_13_gram293_right : Option (Grid 12) := box12133_13_gram293_rightRows.map Grid.ofRows
private theorem box12133_13_gram293_right_eq : splitChild? row12133Orientation.signs box12133_13_gram293_run0 0 0 1 10 (140980850685605) true = box12133_13_gram293_right := by decide +kernel

private def box12133_13_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram293_left.bind (run row12133Orientation.signs 4 0xba41ba84a841a041))).map Grid.toRows)
private def box12133_13_gram294_run0 : Option (Grid 12) := box12133_13_gram294_run0Rows.map Grid.ofRows
private theorem box12133_13_gram294_run0_eq : (box12133_13_gram293_left.bind (run row12133Orientation.signs 4 0xba41ba84a841a041)) = box12133_13_gram294_run0 := by decide +kernel

private theorem box12133_13_gram294_run : box12133_13_gram293_left.bind (run row12133Orientation.signs 4 0xba41ba84a841a041) = box12133_13_gram294_run0 :=
  box12133_13_gram294_run0_eq

private def box12133_13_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram294_run0 0 0 1 8 (98162346027132) false).map Grid.toRows)
private def box12133_13_gram294_left : Option (Grid 12) := box12133_13_gram294_leftRows.map Grid.ofRows
private theorem box12133_13_gram294_left_eq : splitChild? row12133Orientation.signs box12133_13_gram294_run0 0 0 1 8 (98162346027132) false = box12133_13_gram294_left := by decide +kernel

private def box12133_13_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram294_run0 0 0 1 8 (98162346027132) true).map Grid.toRows)
private def box12133_13_gram294_right : Option (Grid 12) := box12133_13_gram294_rightRows.map Grid.ofRows
private theorem box12133_13_gram294_right_eq : splitChild? row12133Orientation.signs box12133_13_gram294_run0 0 0 1 8 (98162346027132) true = box12133_13_gram294_right := by decide +kernel

private def box12133_13_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram294_left.bind (run row12133Orientation.signs 32 0x402142b021b0b4a0b2a0a25042502150ba405098ba85a0b451a450a49054b052b271b73154a0a84054b8b5985098ba85a0b4b1a4905454a0b5809580b280a8505098ba85b0849084a0814081a8418031))).map Grid.toRows)
private def box12133_13_gram295_run0 : Option (Grid 12) := box12133_13_gram295_run0Rows.map Grid.ofRows
private theorem box12133_13_gram295_run0_eq : (box12133_13_gram294_left.bind (run row12133Orientation.signs 32 0x402142b021b0b4a0b2a0a25042502150ba405098ba85a0b451a450a49054b052b271b73154a0a84054b8b5985098ba85a0b4b1a4905454a0b5809580b280a8505098ba85b0849084a0814081a8418031)) = box12133_13_gram295_run0 := by decide +kernel

private def box12133_13_gram295_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram295_run0.bind (run row12133Orientation.signs 8 0x402142b021b0b4a0b2a0a25042502150))).map Grid.toRows)
private def box12133_13_gram295_run32 : Option (Grid 12) := box12133_13_gram295_run32Rows.map Grid.ofRows
private theorem box12133_13_gram295_run32_eq : (box12133_13_gram295_run0.bind (run row12133Orientation.signs 8 0x402142b021b0b4a0b2a0a25042502150)) = box12133_13_gram295_run32 := by decide +kernel

private theorem box12133_13_gram295_run : box12133_13_gram294_left.bind (run row12133Orientation.signs 40 0x402142b021b0b4a0b2a0a25042502150ba405098ba85a0b451a450a49054b052b271b73154a0a84054b8b5985098ba85a0b4b1a4905454a0b5809580b280a8505098ba85b0849084a0814081a8418031) = box12133_13_gram295_run32 :=
  run_from_eq row12133Orientation.signs 32 8 0x402142b021b0b4a0b2a0a25042502150ba405098ba85a0b451a450a49054b052b271b73154a0a84054b8b5985098ba85a0b4b1a4905454a0b5809580b280a8505098ba85b0849084a0814081a8418031 box12133_13_gram295_run0_eq (box12133_13_gram295_run32_eq)

def box12133_13_gram295 : Tree 12 := .close 40 0x402142b021b0b4a0b2a0a25042502150ba405098ba85a0b451a450a49054b052b271b73154a0a84054b8b5985098ba85a0b4b1a4905454a0b5809580b280a8505098ba85b0849084a0814081a8418031
private theorem box12133_13_gram295_checked : box12133_13_gram295.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram294_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram295_run (by decide +kernel)

private def box12133_13_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram294_right.bind (run row12133Orientation.signs 30 0xb2a1a251ba4121b021a051b8b1989185a0b4b1a451a4b052b271b73154b8b598ba85b1a4b5809580b2805180a8505098ba85b08490844081a8418031))).map Grid.toRows)
private def box12133_13_gram296_run0 : Option (Grid 12) := box12133_13_gram296_run0Rows.map Grid.ofRows
private theorem box12133_13_gram296_run0_eq : (box12133_13_gram294_right.bind (run row12133Orientation.signs 30 0xb2a1a251ba4121b021a051b8b1989185a0b4b1a451a4b052b271b73154b8b598ba85b1a4b5809580b2805180a8505098ba85b08490844081a8418031)) = box12133_13_gram296_run0 := by decide +kernel

private theorem box12133_13_gram296_run : box12133_13_gram294_right.bind (run row12133Orientation.signs 30 0xb2a1a251ba4121b021a051b8b1989185a0b4b1a451a4b052b271b73154b8b598ba85b1a4b5809580b2805180a8505098ba85b08490844081a8418031) = box12133_13_gram296_run0 :=
  box12133_13_gram296_run0_eq

def box12133_13_gram296 : Tree 12 := .close 30 0xb2a1a251ba4121b021a051b8b1989185a0b4b1a451a4b052b271b73154b8b598ba85b1a4b5809580b2805180a8505098ba85b08490844081a8418031
private theorem box12133_13_gram296_checked : box12133_13_gram296.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram294_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram296_run (by decide +kernel)

def box12133_13_gram294 : Tree 12 := .split 4 0xba41ba84a841a041 1 8 (98162346027132) box12133_13_gram295 box12133_13_gram296
private theorem box12133_13_gram294_checked : box12133_13_gram294.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram293_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram294_run box12133_13_gram294_left_eq box12133_13_gram294_right_eq box12133_13_gram295_checked box12133_13_gram296_checked

private def box12133_13_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram293_right.bind (run row12133Orientation.signs 16 0xa2b1a2712130321021a771b372b1b271b731b1a4ba85ba41a840ba81a841a041))).map Grid.toRows)
private def box12133_13_gram297_run0 : Option (Grid 12) := box12133_13_gram297_run0Rows.map Grid.ofRows
private theorem box12133_13_gram297_run0_eq : (box12133_13_gram293_right.bind (run row12133Orientation.signs 16 0xa2b1a2712130321021a771b372b1b271b731b1a4ba85ba41a840ba81a841a041)) = box12133_13_gram297_run0 := by decide +kernel

private theorem box12133_13_gram297_run : box12133_13_gram293_right.bind (run row12133Orientation.signs 16 0xa2b1a2712130321021a771b372b1b271b731b1a4ba85ba41a840ba81a841a041) = box12133_13_gram297_run0 :=
  box12133_13_gram297_run0_eq

def box12133_13_gram297 : Tree 12 := .close 16 0xa2b1a2712130321021a771b372b1b271b731b1a4ba85ba41a840ba81a841a041
private theorem box12133_13_gram297_checked : box12133_13_gram297.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram293_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram297_run (by decide +kernel)

def box12133_13_gram293 : Tree 12 := .split 8 0xb580b184b0849041b498b19891844081 1 10 (140980850685605) box12133_13_gram294 box12133_13_gram297
private theorem box12133_13_gram293_checked : box12133_13_gram293.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram277_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram293_run box12133_13_gram293_left_eq box12133_13_gram293_right_eq box12133_13_gram294_checked box12133_13_gram297_checked

def box12133_13_gram277 : Tree 12 := .split 3 0x904140818031 4 8 (65394931767721) box12133_13_gram278 box12133_13_gram293
private theorem box12133_13_gram277_checked : box12133_13_gram277.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram265_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram277_run box12133_13_gram277_left_eq box12133_13_gram277_right_eq box12133_13_gram278_checked box12133_13_gram293_checked

def box12133_13_gram265 : Tree 12 := .split 0 0x0 1 8 (76002818065444) box12133_13_gram266 box12133_13_gram277
private theorem box12133_13_gram265_checked : box12133_13_gram265.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram264_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram265_run box12133_13_gram265_left_eq box12133_13_gram265_right_eq box12133_13_gram266_checked box12133_13_gram277_checked

private def box12133_13_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram264_right.bind (run row12133Orientation.signs 4 0xba71a371a041a031))).map Grid.toRows)
private def box12133_13_gram298_run0 : Option (Grid 12) := box12133_13_gram298_run0Rows.map Grid.ofRows
private theorem box12133_13_gram298_run0_eq : (box12133_13_gram264_right.bind (run row12133Orientation.signs 4 0xba71a371a041a031)) = box12133_13_gram298_run0 := by decide +kernel

private theorem box12133_13_gram298_run : box12133_13_gram264_right.bind (run row12133Orientation.signs 4 0xba71a371a041a031) = box12133_13_gram298_run0 :=
  box12133_13_gram298_run0_eq

private def box12133_13_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram298_run0 0 0 1 8 (76002818065444) false).map Grid.toRows)
private def box12133_13_gram298_left : Option (Grid 12) := box12133_13_gram298_leftRows.map Grid.ofRows
private theorem box12133_13_gram298_left_eq : splitChild? row12133Orientation.signs box12133_13_gram298_run0 0 0 1 8 (76002818065444) false = box12133_13_gram298_left := by decide +kernel

private def box12133_13_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram298_run0 0 0 1 8 (76002818065444) true).map Grid.toRows)
private def box12133_13_gram298_right : Option (Grid 12) := box12133_13_gram298_rightRows.map Grid.ofRows
private theorem box12133_13_gram298_right_eq : splitChild? row12133Orientation.signs box12133_13_gram298_run0 0 0 1 8 (76002818065444) true = box12133_13_gram298_right := by decide +kernel

private def box12133_13_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram298_left.bind (run row12133Orientation.signs 24 0x21a771b372b1b271b73121303210b19821a791a471b371a3a341a980b19891a49041a98091a490a4a98343814081a831))).map Grid.toRows)
private def box12133_13_gram299_run0 : Option (Grid 12) := box12133_13_gram299_run0Rows.map Grid.ofRows
private theorem box12133_13_gram299_run0_eq : (box12133_13_gram298_left.bind (run row12133Orientation.signs 24 0x21a771b372b1b271b73121303210b19821a791a471b371a3a341a980b19891a49041a98091a490a4a98343814081a831)) = box12133_13_gram299_run0 := by decide +kernel

private theorem box12133_13_gram299_run : box12133_13_gram298_left.bind (run row12133Orientation.signs 24 0x21a771b372b1b271b73121303210b19821a791a471b371a3a341a980b19891a49041a98091a490a4a98343814081a831) = box12133_13_gram299_run0 :=
  box12133_13_gram299_run0_eq

def box12133_13_gram299 : Tree 12 := .close 24 0x21a771b372b1b271b73121303210b19821a791a471b371a3a341a980b19891a49041a98091a490a4a98343814081a831
private theorem box12133_13_gram299_checked : box12133_13_gram299.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram298_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram299_run (by decide +kernel)

private def box12133_13_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram298_right.bind (run row12133Orientation.signs 9 0x9081904191a4a94191a4a941918440818031))).map Grid.toRows)
private def box12133_13_gram300_run0 : Option (Grid 12) := box12133_13_gram300_run0Rows.map Grid.ofRows
private theorem box12133_13_gram300_run0_eq : (box12133_13_gram298_right.bind (run row12133Orientation.signs 9 0x9081904191a4a94191a4a941918440818031)) = box12133_13_gram300_run0 := by decide +kernel

private theorem box12133_13_gram300_run : box12133_13_gram298_right.bind (run row12133Orientation.signs 9 0x9081904191a4a94191a4a941918440818031) = box12133_13_gram300_run0 :=
  box12133_13_gram300_run0_eq

private def box12133_13_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram300_run0 0 0 4 8 (65394931767721) false).map Grid.toRows)
private def box12133_13_gram300_left : Option (Grid 12) := box12133_13_gram300_leftRows.map Grid.ofRows
private theorem box12133_13_gram300_left_eq : splitChild? row12133Orientation.signs box12133_13_gram300_run0 0 0 4 8 (65394931767721) false = box12133_13_gram300_left := by decide +kernel

private def box12133_13_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram300_run0 0 0 4 8 (65394931767721) true).map Grid.toRows)
private def box12133_13_gram300_right : Option (Grid 12) := box12133_13_gram300_rightRows.map Grid.ofRows
private theorem box12133_13_gram300_right_eq : splitChild? row12133Orientation.signs box12133_13_gram300_run0 0 0 4 8 (65394931767721) true = box12133_13_gram300_right := by decide +kernel

private def box12133_13_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram300_left.bind (run row12133Orientation.signs 31 0x321021a7327672b1b271b7312130321063a721a771b372a371a3a37121303210b198a6b721a791a471b3a941ba31b19891a4a94191a4a1949184a980a840))).map Grid.toRows)
private def box12133_13_gram301_run0 : Option (Grid 12) := box12133_13_gram301_run0Rows.map Grid.ofRows
private theorem box12133_13_gram301_run0_eq : (box12133_13_gram300_left.bind (run row12133Orientation.signs 31 0x321021a7327672b1b271b7312130321063a721a771b372a371a3a37121303210b198a6b721a791a471b3a941ba31b19891a4a94191a4a1949184a980a840)) = box12133_13_gram301_run0 := by decide +kernel

private theorem box12133_13_gram301_run : box12133_13_gram300_left.bind (run row12133Orientation.signs 31 0x321021a7327672b1b271b7312130321063a721a771b372a371a3a37121303210b198a6b721a791a471b3a941ba31b19891a4a94191a4a1949184a980a840) = box12133_13_gram301_run0 :=
  box12133_13_gram301_run0_eq

def box12133_13_gram301 : Tree 12 := .close 31 0x321021a7327672b1b271b7312130321063a721a771b372a371a3a37121303210b198a6b721a791a471b3a941ba31b19891a4a94191a4a1949184a980a840
private theorem box12133_13_gram301_checked : box12133_13_gram301.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram300_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram301_run (by decide +kernel)

private def box12133_13_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram300_right.bind (run row12133Orientation.signs 6 0x10a771b3b1a4ba31b498b198))).map Grid.toRows)
private def box12133_13_gram302_run0 : Option (Grid 12) := box12133_13_gram302_run0Rows.map Grid.ofRows
private theorem box12133_13_gram302_run0_eq : (box12133_13_gram300_right.bind (run row12133Orientation.signs 6 0x10a771b3b1a4ba31b498b198)) = box12133_13_gram302_run0 := by decide +kernel

private theorem box12133_13_gram302_run : box12133_13_gram300_right.bind (run row12133Orientation.signs 6 0x10a771b3b1a4ba31b498b198) = box12133_13_gram302_run0 :=
  box12133_13_gram302_run0_eq

def box12133_13_gram302 : Tree 12 := .close 6 0x10a771b3b1a4ba31b498b198
private theorem box12133_13_gram302_checked : box12133_13_gram302.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram300_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram302_run (by decide +kernel)

def box12133_13_gram300 : Tree 12 := .split 9 0x9081904191a4a94191a4a941918440818031 4 8 (65394931767721) box12133_13_gram301 box12133_13_gram302
private theorem box12133_13_gram300_checked : box12133_13_gram300.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram298_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram300_run box12133_13_gram300_left_eq box12133_13_gram300_right_eq box12133_13_gram301_checked box12133_13_gram302_checked

def box12133_13_gram298 : Tree 12 := .split 4 0xba71a371a041a031 1 8 (76002818065444) box12133_13_gram299 box12133_13_gram300
private theorem box12133_13_gram298_checked : box12133_13_gram298.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram264_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram298_run box12133_13_gram298_left_eq box12133_13_gram298_right_eq box12133_13_gram299_checked box12133_13_gram300_checked

def box12133_13_gram264 : Tree 12 := .split 0 0x0 1 10 (163640562402261) box12133_13_gram265 box12133_13_gram298
private theorem box12133_13_gram264_checked : box12133_13_gram264.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram263_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram264_run box12133_13_gram264_left_eq box12133_13_gram264_right_eq box12133_13_gram265_checked box12133_13_gram298_checked

private def box12133_13_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram263_right.bind (run row12133Orientation.signs 8 0x84b9b49884b9b49884b9b49884b9b498))).map Grid.toRows)
private def box12133_13_gram303_run0 : Option (Grid 12) := box12133_13_gram303_run0Rows.map Grid.ofRows
private theorem box12133_13_gram303_run0_eq : (box12133_13_gram263_right.bind (run row12133Orientation.signs 8 0x84b9b49884b9b49884b9b49884b9b498)) = box12133_13_gram303_run0 := by decide +kernel

private theorem box12133_13_gram303_run : box12133_13_gram263_right.bind (run row12133Orientation.signs 8 0x84b9b49884b9b49884b9b49884b9b498) = box12133_13_gram303_run0 :=
  box12133_13_gram303_run0_eq

def box12133_13_gram303 : Tree 12 := .close 8 0x84b9b49884b9b49884b9b49884b9b498
private theorem box12133_13_gram303_checked : box12133_13_gram303.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram263_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram303_run (by decide +kernel)

def box12133_13_gram263 : Tree 12 := .split 0 0x0 4 8 (103107571433114) box12133_13_gram264 box12133_13_gram303
theorem box12133_13_gram263_checked : box12133_13_gram263.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram262_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram263_run box12133_13_gram263_left_eq box12133_13_gram263_right_eq box12133_13_gram264_checked box12133_13_gram303_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
