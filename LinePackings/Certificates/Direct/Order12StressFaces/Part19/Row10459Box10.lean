module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10459 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10459_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10459Pattern row10459Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box10459_10_start : Option (Grid 12) := box10459_10_startRows.map Grid.ofRows
private theorem box10459_10_start_eq : (some (angleStart row10459Pattern row10459Cuts (207482242207841, 207851678114774))) = box10459_10_start := by decide +kernel

private def box10459_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_10_start.bind (run row10459Orientation.signs 3 0x2130b3a83270))).map Grid.toRows)
private def box10459_10_gram0_run0 : Option (Grid 12) := box10459_10_gram0_run0Rows.map Grid.ofRows
private theorem box10459_10_gram0_run0_eq : (box10459_10_start.bind (run row10459Orientation.signs 3 0x2130b3a83270)) = box10459_10_gram0_run0 := by decide +kernel

private theorem box10459_10_gram0_run : box10459_10_start.bind (run row10459Orientation.signs 3 0x2130b3a83270) = box10459_10_gram0_run0 :=
  box10459_10_gram0_run0_eq

private def box10459_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_10_gram0_run0 0 0 4 7 (-118752350593369) false).map Grid.toRows)
private def box10459_10_gram0_left : Option (Grid 12) := box10459_10_gram0_leftRows.map Grid.ofRows
private theorem box10459_10_gram0_left_eq : splitChild? row10459Orientation.signs box10459_10_gram0_run0 0 0 4 7 (-118752350593369) false = box10459_10_gram0_left := by decide +kernel

private def box10459_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_10_gram0_run0 0 0 4 7 (-118752350593369) true).map Grid.toRows)
private def box10459_10_gram0_right : Option (Grid 12) := box10459_10_gram0_rightRows.map Grid.ofRows
private theorem box10459_10_gram0_right_eq : splitChild? row10459Orientation.signs box10459_10_gram0_run0 0 0 4 7 (-118752350593369) true = box10459_10_gram0_right := by decide +kernel

private def box10459_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_10_gram0_left.bind (run row10459Orientation.signs 5 0x75a474a554a774a554a7))).map Grid.toRows)
private def box10459_10_gram1_run0 : Option (Grid 12) := box10459_10_gram1_run0Rows.map Grid.ofRows
private theorem box10459_10_gram1_run0_eq : (box10459_10_gram0_left.bind (run row10459Orientation.signs 5 0x75a474a554a774a554a7)) = box10459_10_gram1_run0 := by decide +kernel

private theorem box10459_10_gram1_run : box10459_10_gram0_left.bind (run row10459Orientation.signs 5 0x75a474a554a774a554a7) = box10459_10_gram1_run0 :=
  box10459_10_gram1_run0_eq

def box10459_10_gram1 : Tree 12 := .close 5 0x75a474a554a774a554a7
private theorem box10459_10_gram1_checked : box10459_10_gram1.checkToFrom row10459Orientation.signs (fun _ => false) box10459_10_gram0_left = true :=
  Tree.checkToFrom_close_eq box10459_10_gram1_run (by decide +kernel)

private def box10459_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_10_gram0_right.bind (run row10459Orientation.signs 11 0x749540314380431054a77495403143804031438054a7))).map Grid.toRows)
private def box10459_10_gram2_run0 : Option (Grid 12) := box10459_10_gram2_run0Rows.map Grid.ofRows
private theorem box10459_10_gram2_run0_eq : (box10459_10_gram0_right.bind (run row10459Orientation.signs 11 0x749540314380431054a77495403143804031438054a7)) = box10459_10_gram2_run0 := by decide +kernel

private theorem box10459_10_gram2_run : box10459_10_gram0_right.bind (run row10459Orientation.signs 11 0x749540314380431054a77495403143804031438054a7) = box10459_10_gram2_run0 :=
  box10459_10_gram2_run0_eq

private def box10459_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_10_gram2_run0 0 0 3 4 (96372400788563) false).map Grid.toRows)
private def box10459_10_gram2_left : Option (Grid 12) := box10459_10_gram2_leftRows.map Grid.ofRows
private theorem box10459_10_gram2_left_eq : splitChild? row10459Orientation.signs box10459_10_gram2_run0 0 0 3 4 (96372400788563) false = box10459_10_gram2_left := by decide +kernel

private def box10459_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_10_gram2_run0 0 0 3 4 (96372400788563) true).map Grid.toRows)
private def box10459_10_gram2_right : Option (Grid 12) := box10459_10_gram2_rightRows.map Grid.ofRows
private theorem box10459_10_gram2_right_eq : splitChild? row10459Orientation.signs box10459_10_gram2_run0 0 0 3 4 (96372400788563) true = box10459_10_gram2_right := by decide +kernel

private def box10459_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_10_gram2_left.bind (run row10459Orientation.signs 5 0x43804031438040314380))).map Grid.toRows)
private def box10459_10_gram3_run0 : Option (Grid 12) := box10459_10_gram3_run0Rows.map Grid.ofRows
private theorem box10459_10_gram3_run0_eq : (box10459_10_gram2_left.bind (run row10459Orientation.signs 5 0x43804031438040314380)) = box10459_10_gram3_run0 := by decide +kernel

private theorem box10459_10_gram3_run : box10459_10_gram2_left.bind (run row10459Orientation.signs 5 0x43804031438040314380) = box10459_10_gram3_run0 :=
  box10459_10_gram3_run0_eq

private def box10459_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_10_gram3_run0 0 0 4 7 (-81296091614512) false).map Grid.toRows)
private def box10459_10_gram3_left : Option (Grid 12) := box10459_10_gram3_leftRows.map Grid.ofRows
private theorem box10459_10_gram3_left_eq : splitChild? row10459Orientation.signs box10459_10_gram3_run0 0 0 4 7 (-81296091614512) false = box10459_10_gram3_left := by decide +kernel

private def box10459_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_10_gram3_run0 0 0 4 7 (-81296091614512) true).map Grid.toRows)
private def box10459_10_gram3_right : Option (Grid 12) := box10459_10_gram3_rightRows.map Grid.ofRows
private theorem box10459_10_gram3_right_eq : splitChild? row10459Orientation.signs box10459_10_gram3_run0 0 0 4 7 (-81296091614512) true = box10459_10_gram3_right := by decide +kernel

private def box10459_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_10_gram3_left.bind (run row10459Orientation.signs 4 0xa054705454a74271))).map Grid.toRows)
private def box10459_10_gram4_run0 : Option (Grid 12) := box10459_10_gram4_run0Rows.map Grid.ofRows
private theorem box10459_10_gram4_run0_eq : (box10459_10_gram3_left.bind (run row10459Orientation.signs 4 0xa054705454a74271)) = box10459_10_gram4_run0 := by decide +kernel

private theorem box10459_10_gram4_run : box10459_10_gram3_left.bind (run row10459Orientation.signs 4 0xa054705454a74271) = box10459_10_gram4_run0 :=
  box10459_10_gram4_run0_eq

private def box10459_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_10_gram4_run0 0 0 3 4 (72986266317584) false).map Grid.toRows)
private def box10459_10_gram4_left : Option (Grid 12) := box10459_10_gram4_leftRows.map Grid.ofRows
private theorem box10459_10_gram4_left_eq : splitChild? row10459Orientation.signs box10459_10_gram4_run0 0 0 3 4 (72986266317584) false = box10459_10_gram4_left := by decide +kernel

private def box10459_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_10_gram4_run0 0 0 3 4 (72986266317584) true).map Grid.toRows)
private def box10459_10_gram4_right : Option (Grid 12) := box10459_10_gram4_rightRows.map Grid.ofRows
private theorem box10459_10_gram4_right_eq : splitChild? row10459Orientation.signs box10459_10_gram4_run0 0 0 3 4 (72986266317584) true = box10459_10_gram4_right := by decide +kernel

private def box10459_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_10_gram4_left.bind (run row10459Orientation.signs 20 0x4210b4a8b3a8537480314380a84082302130b0738143a04380437043438053403240421040838043))).map Grid.toRows)
private def box10459_10_gram5_run0 : Option (Grid 12) := box10459_10_gram5_run0Rows.map Grid.ofRows
private theorem box10459_10_gram5_run0_eq : (box10459_10_gram4_left.bind (run row10459Orientation.signs 20 0x4210b4a8b3a8537480314380a84082302130b0738143a04380437043438053403240421040838043)) = box10459_10_gram5_run0 := by decide +kernel

private theorem box10459_10_gram5_run : box10459_10_gram4_left.bind (run row10459Orientation.signs 20 0x4210b4a8b3a8537480314380a84082302130b0738143a04380437043438053403240421040838043) = box10459_10_gram5_run0 :=
  box10459_10_gram5_run0_eq

private def box10459_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_10_gram5_run0 0 0 4 7 (-100024221103941) false).map Grid.toRows)
private def box10459_10_gram5_left : Option (Grid 12) := box10459_10_gram5_leftRows.map Grid.ofRows
private theorem box10459_10_gram5_left_eq : splitChild? row10459Orientation.signs box10459_10_gram5_run0 0 0 4 7 (-100024221103941) false = box10459_10_gram5_left := by decide +kernel

private def box10459_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_10_gram5_run0 0 0 4 7 (-100024221103941) true).map Grid.toRows)
private def box10459_10_gram5_right : Option (Grid 12) := box10459_10_gram5_rightRows.map Grid.ofRows
private theorem box10459_10_gram5_right_eq : splitChild? row10459Orientation.signs box10459_10_gram5_run0 0 0 4 7 (-100024221103941) true = box10459_10_gram5_right := by decide +kernel

private def box10459_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_10_gram5_left.bind (run row10459Orientation.signs 28 0x8241423142802180213082103210218782b5b2a3714382718740854032407130b3a854a7a397a974937450749354a2547083427387434380))).map Grid.toRows)
private def box10459_10_gram6_run0 : Option (Grid 12) := box10459_10_gram6_run0Rows.map Grid.ofRows
private theorem box10459_10_gram6_run0_eq : (box10459_10_gram5_left.bind (run row10459Orientation.signs 28 0x8241423142802180213082103210218782b5b2a3714382718740854032407130b3a854a7a397a974937450749354a2547083427387434380)) = box10459_10_gram6_run0 := by decide +kernel

private theorem box10459_10_gram6_run : box10459_10_gram5_left.bind (run row10459Orientation.signs 28 0x8241423142802180213082103210218782b5b2a3714382718740854032407130b3a854a7a397a974937450749354a2547083427387434380) = box10459_10_gram6_run0 :=
  box10459_10_gram6_run0_eq

def box10459_10_gram6 : Tree 12 := .close 28 0x8241423142802180213082103210218782b5b2a3714382718740854032407130b3a854a7a397a974937450749354a2547083427387434380
private theorem box10459_10_gram6_checked : box10459_10_gram6.checkToFrom row10459Orientation.signs (fun _ => false) box10459_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box10459_10_gram6_run (by decide +kernel)

private def box10459_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_10_gram5_right.bind (run row10459Orientation.signs 22 0x40b8b453b052b2712170b3a854a7a397b795b184a97495749374537450749354b4a371837083874370438740))).map Grid.toRows)
private def box10459_10_gram7_run0 : Option (Grid 12) := box10459_10_gram7_run0Rows.map Grid.ofRows
private theorem box10459_10_gram7_run0_eq : (box10459_10_gram5_right.bind (run row10459Orientation.signs 22 0x40b8b453b052b2712170b3a854a7a397b795b184a97495749374537450749354b4a371837083874370438740)) = box10459_10_gram7_run0 := by decide +kernel

private theorem box10459_10_gram7_run : box10459_10_gram5_right.bind (run row10459Orientation.signs 22 0x40b8b453b052b2712170b3a854a7a397b795b184a97495749374537450749354b4a371837083874370438740) = box10459_10_gram7_run0 :=
  box10459_10_gram7_run0_eq

def box10459_10_gram7 : Tree 12 := .close 22 0x40b8b453b052b2712170b3a854a7a397b795b184a97495749374537450749354b4a371837083874370438740
private theorem box10459_10_gram7_checked : box10459_10_gram7.checkToFrom row10459Orientation.signs (fun _ => false) box10459_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box10459_10_gram7_run (by decide +kernel)

def box10459_10_gram5 : Tree 12 := .split 20 0x4210b4a8b3a8537480314380a84082302130b0738143a04380437043438053403240421040838043 4 7 (-100024221103941) box10459_10_gram6 box10459_10_gram7
private theorem box10459_10_gram5_checked : box10459_10_gram5.checkToFrom row10459Orientation.signs (fun _ => false) box10459_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box10459_10_gram5_run box10459_10_gram5_left_eq box10459_10_gram5_right_eq box10459_10_gram6_checked box10459_10_gram7_checked

private def box10459_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_10_gram4_right.bind (run row10459Orientation.signs 20 0x42313240213082314231324021304231324042108230213032404210427387438143a04380434031))).map Grid.toRows)
private def box10459_10_gram8_run0 : Option (Grid 12) := box10459_10_gram8_run0Rows.map Grid.ofRows
private theorem box10459_10_gram8_run0_eq : (box10459_10_gram4_right.bind (run row10459Orientation.signs 20 0x42313240213082314231324021304231324042108230213032404210427387438143a04380434031)) = box10459_10_gram8_run0 := by decide +kernel

private theorem box10459_10_gram8_run : box10459_10_gram4_right.bind (run row10459Orientation.signs 20 0x42313240213082314231324021304231324042108230213032404210427387438143a04380434031) = box10459_10_gram8_run0 :=
  box10459_10_gram8_run0_eq

private def box10459_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_10_gram8_run0 0 0 4 7 (-100024221103941) false).map Grid.toRows)
private def box10459_10_gram8_left : Option (Grid 12) := box10459_10_gram8_leftRows.map Grid.ofRows
private theorem box10459_10_gram8_left_eq : splitChild? row10459Orientation.signs box10459_10_gram8_run0 0 0 4 7 (-100024221103941) false = box10459_10_gram8_left := by decide +kernel

private def box10459_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_10_gram8_run0 0 0 4 7 (-100024221103941) true).map Grid.toRows)
private def box10459_10_gram8_right : Option (Grid 12) := box10459_10_gram8_rightRows.map Grid.ofRows
private theorem box10459_10_gram8_right_eq : splitChild? row10459Orientation.signs box10459_10_gram8_run0 0 0 4 7 (-100024221103941) true = box10459_10_gram8_right := by decide +kernel

private def box10459_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_10_gram8_left.bind (run row10459Orientation.signs 32 0x40b3b453b3a2b482b38243824082b452b0525342504282413241423140314321a28042802130b3a8b2a854a7218782b574a5a254b2a387324231a840854082403240213054a7a274a0745074a2544273874370437032423132402130))).map Grid.toRows)
private def box10459_10_gram9_run0 : Option (Grid 12) := box10459_10_gram9_run0Rows.map Grid.ofRows
private theorem box10459_10_gram9_run0_eq : (box10459_10_gram8_left.bind (run row10459Orientation.signs 32 0x40b3b453b3a2b482b38243824082b452b0525342504282413241423140314321a28042802130b3a8b2a854a7218782b574a5a254b2a387324231a840854082403240213054a7a274a0745074a2544273874370437032423132402130)) = box10459_10_gram9_run0 := by decide +kernel

private def box10459_10_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_10_gram9_run0.bind (run row10459Orientation.signs 14 0x40b3b453b3a2b482b38243824082b452b05253425042824132414231))).map Grid.toRows)
private def box10459_10_gram9_run32 : Option (Grid 12) := box10459_10_gram9_run32Rows.map Grid.ofRows
private theorem box10459_10_gram9_run32_eq : (box10459_10_gram9_run0.bind (run row10459Orientation.signs 14 0x40b3b453b3a2b482b38243824082b452b05253425042824132414231)) = box10459_10_gram9_run32 := by decide +kernel

private theorem box10459_10_gram9_run : box10459_10_gram8_left.bind (run row10459Orientation.signs 46 0x40b3b453b3a2b482b38243824082b452b0525342504282413241423140314321a28042802130b3a8b2a854a7218782b574a5a254b2a387324231a840854082403240213054a7a274a0745074a2544273874370437032423132402130) = box10459_10_gram9_run32 :=
  run_from_eq row10459Orientation.signs 32 14 0x40b3b453b3a2b482b38243824082b452b0525342504282413241423140314321a28042802130b3a8b2a854a7218782b574a5a254b2a387324231a840854082403240213054a7a274a0745074a2544273874370437032423132402130 box10459_10_gram9_run0_eq (box10459_10_gram9_run32_eq)

def box10459_10_gram9 : Tree 12 := .close 46 0x40b3b453b3a2b482b38243824082b452b0525342504282413241423140314321a28042802130b3a8b2a854a7218782b574a5a254b2a387324231a840854082403240213054a7a274a0745074a2544273874370437032423132402130
private theorem box10459_10_gram9_checked : box10459_10_gram9.checkToFrom row10459Orientation.signs (fun _ => false) box10459_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box10459_10_gram9_run (by decide +kernel)

private def box10459_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_10_gram8_right.bind (run row10459Orientation.signs 32 0x42a34231a28032402130a074703242313240213042a34231a280a840a07470323240213042a34231a2803240213082b5b2a882b5a25442a382714231a28032402130b2a882b5a25442a382714231a280b2a882b5a28032402130b2a882b5a254b2a382714231854032402130b3a85074a2544231a84087403240213054a7a074b0737043))).map Grid.toRows)
private def box10459_10_gram10_run0 : Option (Grid 12) := box10459_10_gram10_run0Rows.map Grid.ofRows
private theorem box10459_10_gram10_run0_eq : (box10459_10_gram8_right.bind (run row10459Orientation.signs 32 0x42a34231a28032402130a074703242313240213042a34231a280a840a07470323240213042a34231a2803240213082b5b2a882b5a25442a382714231a28032402130b2a882b5a25442a382714231a280b2a882b5a28032402130b2a882b5a254b2a382714231854032402130b3a85074a2544231a84087403240213054a7a074b0737043)) = box10459_10_gram10_run0 := by decide +kernel

private def box10459_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_10_gram10_run0.bind (run row10459Orientation.signs 32 0x42a34231a28032402130a074703242313240213042a34231a280a840a07470323240213042a34231a2803240213082b5b2a882b5a25442a382714231a28032402130b2a8))).map Grid.toRows)
private def box10459_10_gram10_run32 : Option (Grid 12) := box10459_10_gram10_run32Rows.map Grid.ofRows
private theorem box10459_10_gram10_run32_eq : (box10459_10_gram10_run0.bind (run row10459Orientation.signs 32 0x42a34231a28032402130a074703242313240213042a34231a280a840a07470323240213042a34231a2803240213082b5b2a882b5a25442a382714231a28032402130b2a8)) = box10459_10_gram10_run32 := by decide +kernel

private def box10459_10_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_10_gram10_run32.bind (run row10459Orientation.signs 2 0x42a34231))).map Grid.toRows)
private def box10459_10_gram10_run64 : Option (Grid 12) := box10459_10_gram10_run64Rows.map Grid.ofRows
private theorem box10459_10_gram10_run64_eq : (box10459_10_gram10_run32.bind (run row10459Orientation.signs 2 0x42a34231)) = box10459_10_gram10_run64 := by decide +kernel

private theorem box10459_10_gram10_run : box10459_10_gram8_right.bind (run row10459Orientation.signs 66 0x42a34231a28032402130a074703242313240213042a34231a280a840a07470323240213042a34231a2803240213082b5b2a882b5a25442a382714231a28032402130b2a882b5a25442a382714231a280b2a882b5a28032402130b2a882b5a254b2a382714231854032402130b3a85074a2544231a84087403240213054a7a074b0737043) = box10459_10_gram10_run64 :=
  run_from_eq row10459Orientation.signs 32 34 0x42a34231a28032402130a074703242313240213042a34231a280a840a07470323240213042a34231a2803240213082b5b2a882b5a25442a382714231a28032402130b2a882b5a25442a382714231a280b2a882b5a28032402130b2a882b5a254b2a382714231854032402130b3a85074a2544231a84087403240213054a7a074b0737043 box10459_10_gram10_run0_eq (run_from_eq row10459Orientation.signs 32 2 0x42a34231a28032402130a074703242313240213042a34231a280a840a07470323240213042a34231a2803240213082b5b2a882b5a25442a382714231a28032402130b2a8 box10459_10_gram10_run32_eq (box10459_10_gram10_run64_eq))

private def box10459_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_10_gram10_run64 0 0 3 4 (84679333553073) false).map Grid.toRows)
private def box10459_10_gram10_left : Option (Grid 12) := box10459_10_gram10_leftRows.map Grid.ofRows
private theorem box10459_10_gram10_left_eq : splitChild? row10459Orientation.signs box10459_10_gram10_run64 0 0 3 4 (84679333553073) false = box10459_10_gram10_left := by decide +kernel

private def box10459_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_10_gram10_run64 0 0 3 4 (84679333553073) true).map Grid.toRows)
private def box10459_10_gram10_right : Option (Grid 12) := box10459_10_gram10_rightRows.map Grid.ofRows
private theorem box10459_10_gram10_right_eq : splitChild? row10459Orientation.signs box10459_10_gram10_run64 0 0 3 4 (84679333553073) true = box10459_10_gram10_right := by decide +kernel

private def box10459_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_10_gram10_left.bind (run row10459Orientation.signs 11 0x50b8b0a8b052a8408540a0745074a043804370434031))).map Grid.toRows)
private def box10459_10_gram11_run0 : Option (Grid 12) := box10459_10_gram11_run0Rows.map Grid.ofRows
private theorem box10459_10_gram11_run0_eq : (box10459_10_gram10_left.bind (run row10459Orientation.signs 11 0x50b8b0a8b052a8408540a0745074a043804370434031)) = box10459_10_gram11_run0 := by decide +kernel

private theorem box10459_10_gram11_run : box10459_10_gram10_left.bind (run row10459Orientation.signs 11 0x50b8b0a8b052a8408540a0745074a043804370434031) = box10459_10_gram11_run0 :=
  box10459_10_gram11_run0_eq

def box10459_10_gram11 : Tree 12 := .close 11 0x50b8b0a8b052a8408540a0745074a043804370434031
private theorem box10459_10_gram11_checked : box10459_10_gram11.checkToFrom row10459Orientation.signs (fun _ => false) box10459_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box10459_10_gram11_run (by decide +kernel)

private def box10459_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_10_gram10_right.bind (run row10459Orientation.signs 14 0x42314280213032102184428342738243814380434231403132402130))).map Grid.toRows)
private def box10459_10_gram12_run0 : Option (Grid 12) := box10459_10_gram12_run0Rows.map Grid.ofRows
private theorem box10459_10_gram12_run0_eq : (box10459_10_gram10_right.bind (run row10459Orientation.signs 14 0x42314280213032102184428342738243814380434231403132402130)) = box10459_10_gram12_run0 := by decide +kernel

private theorem box10459_10_gram12_run : box10459_10_gram10_right.bind (run row10459Orientation.signs 14 0x42314280213032102184428342738243814380434231403132402130) = box10459_10_gram12_run0 :=
  box10459_10_gram12_run0_eq

def box10459_10_gram12 : Tree 12 := .close 14 0x42314280213032102184428342738243814380434231403132402130
private theorem box10459_10_gram12_checked : box10459_10_gram12.checkToFrom row10459Orientation.signs (fun _ => false) box10459_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box10459_10_gram12_run (by decide +kernel)

def box10459_10_gram10 : Tree 12 := .split 66 0x42a34231a28032402130a074703242313240213042a34231a280a840a07470323240213042a34231a2803240213082b5b2a882b5a25442a382714231a28032402130b2a882b5a25442a382714231a280b2a882b5a28032402130b2a882b5a254b2a382714231854032402130b3a85074a2544231a84087403240213054a7a074b0737043 3 4 (84679333553073) box10459_10_gram11 box10459_10_gram12
private theorem box10459_10_gram10_checked : box10459_10_gram10.checkToFrom row10459Orientation.signs (fun _ => false) box10459_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box10459_10_gram10_run box10459_10_gram10_left_eq box10459_10_gram10_right_eq box10459_10_gram11_checked box10459_10_gram12_checked

def box10459_10_gram8 : Tree 12 := .split 20 0x42313240213082314231324021304231324042108230213032404210427387438143a04380434031 4 7 (-100024221103941) box10459_10_gram9 box10459_10_gram10
private theorem box10459_10_gram8_checked : box10459_10_gram8.checkToFrom row10459Orientation.signs (fun _ => false) box10459_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box10459_10_gram8_run box10459_10_gram8_left_eq box10459_10_gram8_right_eq box10459_10_gram9_checked box10459_10_gram10_checked

def box10459_10_gram4 : Tree 12 := .split 4 0xa054705454a74271 3 4 (72986266317584) box10459_10_gram5 box10459_10_gram8
private theorem box10459_10_gram4_checked : box10459_10_gram4.checkToFrom row10459Orientation.signs (fun _ => false) box10459_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box10459_10_gram4_run box10459_10_gram4_left_eq box10459_10_gram4_right_eq box10459_10_gram5_checked box10459_10_gram8_checked

private def box10459_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_10_gram3_right.bind (run row10459Orientation.signs 23 0xb795b29595a75397b095a974507493547495905495a7a9747495704395a790a4a97453745074a054705453405497))).map Grid.toRows)
private def box10459_10_gram13_run0 : Option (Grid 12) := box10459_10_gram13_run0Rows.map Grid.ofRows
private theorem box10459_10_gram13_run0_eq : (box10459_10_gram3_right.bind (run row10459Orientation.signs 23 0xb795b29595a75397b095a974507493547495905495a7a9747495704395a790a4a97453745074a054705453405497)) = box10459_10_gram13_run0 := by decide +kernel

private theorem box10459_10_gram13_run : box10459_10_gram3_right.bind (run row10459Orientation.signs 23 0xb795b29595a75397b095a974507493547495905495a7a9747495704395a790a4a97453745074a054705453405497) = box10459_10_gram13_run0 :=
  box10459_10_gram13_run0_eq

private def box10459_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_10_gram13_run0 0 0 3 4 (72986266317584) false).map Grid.toRows)
private def box10459_10_gram13_left : Option (Grid 12) := box10459_10_gram13_leftRows.map Grid.ofRows
private theorem box10459_10_gram13_left_eq : splitChild? row10459Orientation.signs box10459_10_gram13_run0 0 0 3 4 (72986266317584) false = box10459_10_gram13_left := by decide +kernel

private def box10459_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_10_gram13_run0 0 0 3 4 (72986266317584) true).map Grid.toRows)
private def box10459_10_gram13_right : Option (Grid 12) := box10459_10_gram13_rightRows.map Grid.ofRows
private theorem box10459_10_gram13_right_eq : splitChild? row10459Orientation.signs box10459_10_gram13_run0 0 0 3 4 (72986266317584) true = box10459_10_gram13_right := by decide +kernel

private def box10459_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_10_gram13_left.bind (run row10459Orientation.signs 17 0xa0b8a0747043b052b27143802170b184b0845074b4a3708340838743814380437043))).map Grid.toRows)
private def box10459_10_gram14_run0 : Option (Grid 12) := box10459_10_gram14_run0Rows.map Grid.ofRows
private theorem box10459_10_gram14_run0_eq : (box10459_10_gram13_left.bind (run row10459Orientation.signs 17 0xa0b8a0747043b052b27143802170b184b0845074b4a3708340838743814380437043)) = box10459_10_gram14_run0 := by decide +kernel

private theorem box10459_10_gram14_run : box10459_10_gram13_left.bind (run row10459Orientation.signs 17 0xa0b8a0747043b052b27143802170b184b0845074b4a3708340838743814380437043) = box10459_10_gram14_run0 :=
  box10459_10_gram14_run0_eq

def box10459_10_gram14 : Tree 12 := .close 17 0xa0b8a0747043b052b27143802170b184b0845074b4a3708340838743814380437043
private theorem box10459_10_gram14_checked : box10459_10_gram14.checkToFrom row10459Orientation.signs (fun _ => false) box10459_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box10459_10_gram14_run (by decide +kernel)

private def box10459_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_10_gram13_right.bind (run row10459Orientation.signs 32 0xa840a83080baa0b840b8a3979354b052b271b4a0ba80a840213080baa0b8b1845043b052b4a0a840a0b8b4a8b0a853979354718387435043b0523270a84087405397b09590a45374a074507493548143a043804370434031))).map Grid.toRows)
private def box10459_10_gram15_run0 : Option (Grid 12) := box10459_10_gram15_run0Rows.map Grid.ofRows
private theorem box10459_10_gram15_run0_eq : (box10459_10_gram13_right.bind (run row10459Orientation.signs 32 0xa840a83080baa0b840b8a3979354b052b271b4a0ba80a840213080baa0b8b1845043b052b4a0a840a0b8b4a8b0a853979354718387435043b0523270a84087405397b09590a45374a074507493548143a043804370434031)) = box10459_10_gram15_run0 := by decide +kernel

private def box10459_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_10_gram15_run0.bind (run row10459Orientation.signs 12 0xa840a83080baa0b840b8a3979354b052b271b4a0ba80a840))).map Grid.toRows)
private def box10459_10_gram15_run32 : Option (Grid 12) := box10459_10_gram15_run32Rows.map Grid.ofRows
private theorem box10459_10_gram15_run32_eq : (box10459_10_gram15_run0.bind (run row10459Orientation.signs 12 0xa840a83080baa0b840b8a3979354b052b271b4a0ba80a840)) = box10459_10_gram15_run32 := by decide +kernel

private theorem box10459_10_gram15_run : box10459_10_gram13_right.bind (run row10459Orientation.signs 44 0xa840a83080baa0b840b8a3979354b052b271b4a0ba80a840213080baa0b8b1845043b052b4a0a840a0b8b4a8b0a853979354718387435043b0523270a84087405397b09590a45374a074507493548143a043804370434031) = box10459_10_gram15_run32 :=
  run_from_eq row10459Orientation.signs 32 12 0xa840a83080baa0b840b8a3979354b052b271b4a0ba80a840213080baa0b8b1845043b052b4a0a840a0b8b4a8b0a853979354718387435043b0523270a84087405397b09590a45374a074507493548143a043804370434031 box10459_10_gram15_run0_eq (box10459_10_gram15_run32_eq)

def box10459_10_gram15 : Tree 12 := .close 44 0xa840a83080baa0b840b8a3979354b052b271b4a0ba80a840213080baa0b8b1845043b052b4a0a840a0b8b4a8b0a853979354718387435043b0523270a84087405397b09590a45374a074507493548143a043804370434031
private theorem box10459_10_gram15_checked : box10459_10_gram15.checkToFrom row10459Orientation.signs (fun _ => false) box10459_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box10459_10_gram15_run (by decide +kernel)

def box10459_10_gram13 : Tree 12 := .split 23 0xb795b29595a75397b095a974507493547495905495a7a9747495704395a790a4a97453745074a054705453405497 3 4 (72986266317584) box10459_10_gram14 box10459_10_gram15
private theorem box10459_10_gram13_checked : box10459_10_gram13.checkToFrom row10459Orientation.signs (fun _ => false) box10459_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box10459_10_gram13_run box10459_10_gram13_left_eq box10459_10_gram13_right_eq box10459_10_gram14_checked box10459_10_gram15_checked

def box10459_10_gram3 : Tree 12 := .split 5 0x43804031438040314380 4 7 (-81296091614512) box10459_10_gram4 box10459_10_gram13
private theorem box10459_10_gram3_checked : box10459_10_gram3.checkToFrom row10459Orientation.signs (fun _ => false) box10459_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box10459_10_gram3_run box10459_10_gram3_left_eq box10459_10_gram3_right_eq box10459_10_gram4_checked box10459_10_gram13_checked

private def box10459_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_10_gram2_right.bind (run row10459Orientation.signs 32 0x824082baa2b8b2a8429682b5a2b3b2a3a243804342314031a8408540824032409230213064204310b3a854974296927693a490a4a043804350436072743242314031a84032409230213064204310539793a490a4a974a043804370436072a0418231423140313240823021304310a18381437043423140313240431042104031431042a340314310))).map Grid.toRows)
private def box10459_10_gram16_run0 : Option (Grid 12) := box10459_10_gram16_run0Rows.map Grid.ofRows
private theorem box10459_10_gram16_run0_eq : (box10459_10_gram2_right.bind (run row10459Orientation.signs 32 0x824082baa2b8b2a8429682b5a2b3b2a3a243804342314031a8408540824032409230213064204310b3a854974296927693a490a4a043804350436072743242314031a84032409230213064204310539793a490a4a974a043804370436072a0418231423140313240823021304310a18381437043423140313240431042104031431042a340314310)) = box10459_10_gram16_run0 := by decide +kernel

private def box10459_10_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_10_gram16_run0.bind (run row10459Orientation.signs 32 0x824082baa2b8b2a8429682b5a2b3b2a3a243804342314031a8408540824032409230213064204310b3a854974296927693a490a4a043804350436072743242314031a84032409230))).map Grid.toRows)
private def box10459_10_gram16_run32 : Option (Grid 12) := box10459_10_gram16_run32Rows.map Grid.ofRows
private theorem box10459_10_gram16_run32_eq : (box10459_10_gram16_run0.bind (run row10459Orientation.signs 32 0x824082baa2b8b2a8429682b5a2b3b2a3a243804342314031a8408540824032409230213064204310b3a854974296927693a490a4a043804350436072743242314031a84032409230)) = box10459_10_gram16_run32 := by decide +kernel

private def box10459_10_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_10_gram16_run32.bind (run row10459Orientation.signs 4 0x824082baa2b8b2a8))).map Grid.toRows)
private def box10459_10_gram16_run64 : Option (Grid 12) := box10459_10_gram16_run64Rows.map Grid.ofRows
private theorem box10459_10_gram16_run64_eq : (box10459_10_gram16_run32.bind (run row10459Orientation.signs 4 0x824082baa2b8b2a8)) = box10459_10_gram16_run64 := by decide +kernel

private theorem box10459_10_gram16_run : box10459_10_gram2_right.bind (run row10459Orientation.signs 68 0x824082baa2b8b2a8429682b5a2b3b2a3a243804342314031a8408540824032409230213064204310b3a854974296927693a490a4a043804350436072743242314031a84032409230213064204310539793a490a4a974a043804370436072a0418231423140313240823021304310a18381437043423140313240431042104031431042a340314310) = box10459_10_gram16_run64 :=
  run_from_eq row10459Orientation.signs 32 36 0x824082baa2b8b2a8429682b5a2b3b2a3a243804342314031a8408540824032409230213064204310b3a854974296927693a490a4a043804350436072743242314031a84032409230213064204310539793a490a4a974a043804370436072a0418231423140313240823021304310a18381437043423140313240431042104031431042a340314310 box10459_10_gram16_run0_eq (run_from_eq row10459Orientation.signs 32 4 0x824082baa2b8b2a8429682b5a2b3b2a3a243804342314031a8408540824032409230213064204310b3a854974296927693a490a4a043804350436072743242314031a84032409230 box10459_10_gram16_run32_eq (box10459_10_gram16_run64_eq))

def box10459_10_gram16 : Tree 12 := .close 68 0x824082baa2b8b2a8429682b5a2b3b2a3a243804342314031a8408540824032409230213064204310b3a854974296927693a490a4a043804350436072743242314031a84032409230213064204310539793a490a4a974a043804370436072a0418231423140313240823021304310a18381437043423140313240431042104031431042a340314310
private theorem box10459_10_gram16_checked : box10459_10_gram16.checkToFrom row10459Orientation.signs (fun _ => false) box10459_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box10459_10_gram16_run (by decide +kernel)

def box10459_10_gram2 : Tree 12 := .split 11 0x749540314380431054a77495403143804031438054a7 3 4 (96372400788563) box10459_10_gram3 box10459_10_gram16
private theorem box10459_10_gram2_checked : box10459_10_gram2.checkToFrom row10459Orientation.signs (fun _ => false) box10459_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box10459_10_gram2_run box10459_10_gram2_left_eq box10459_10_gram2_right_eq box10459_10_gram3_checked box10459_10_gram16_checked

def box10459_10_gram0 : Tree 12 := .split 3 0x2130b3a83270 4 7 (-118752350593369) box10459_10_gram1 box10459_10_gram2
private theorem box10459_10_gram0_checked : box10459_10_gram0.checkToFrom row10459Orientation.signs (fun _ => false) box10459_10_start = true :=
  Tree.checkToFrom_split_eq box10459_10_gram0_run box10459_10_gram0_left_eq box10459_10_gram0_right_eq box10459_10_gram1_checked box10459_10_gram2_checked

def box10459_10 : CoherenceTree 12 := .box box10459_10_gram0

theorem box10459_10_checked : box10459_10.withAngles row10459Pattern row10459Orientation.signs row10459Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10459Pattern) (s := row10459Orientation.signs) (cuts := row10459Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box10459_10_gram0)
    box10459_10_start_eq box10459_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
