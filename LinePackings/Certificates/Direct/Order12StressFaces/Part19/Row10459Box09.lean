module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10459 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10459_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10459Pattern row10459Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box10459_9_start : Option (Grid 12) := box10459_9_startRows.map Grid.ofRows
private theorem box10459_9_start_eq : (some (angleStart row10459Pattern row10459Cuts (207112806300908, 207482242207841))) = box10459_9_start := by decide +kernel

private def box10459_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_9_start.bind (run row10459Orientation.signs 5 0x2130b0833270b3a85197))).map Grid.toRows)
private def box10459_9_gram0_run0 : Option (Grid 12) := box10459_9_gram0_run0Rows.map Grid.ofRows
private theorem box10459_9_gram0_run0_eq : (box10459_9_start.bind (run row10459Orientation.signs 5 0x2130b0833270b3a85197)) = box10459_9_gram0_run0 := by decide +kernel

private theorem box10459_9_gram0_run : box10459_9_start.bind (run row10459Orientation.signs 5 0x2130b0833270b3a85197) = box10459_9_gram0_run0 :=
  box10459_9_gram0_run0_eq

private def box10459_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_9_gram0_run0 0 0 4 7 (-118495073442121) false).map Grid.toRows)
private def box10459_9_gram0_left : Option (Grid 12) := box10459_9_gram0_leftRows.map Grid.ofRows
private theorem box10459_9_gram0_left_eq : splitChild? row10459Orientation.signs box10459_9_gram0_run0 0 0 4 7 (-118495073442121) false = box10459_9_gram0_left := by decide +kernel

private def box10459_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_9_gram0_run0 0 0 4 7 (-118495073442121) true).map Grid.toRows)
private def box10459_9_gram0_right : Option (Grid 12) := box10459_9_gram0_rightRows.map Grid.ofRows
private theorem box10459_9_gram0_right_eq : splitChild? row10459Orientation.signs box10459_9_gram0_run0 0 0 4 7 (-118495073442121) true = box10459_9_gram0_right := by decide +kernel

private def box10459_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_9_gram0_left.bind (run row10459Orientation.signs 5 0x75a474a554a774a554a7))).map Grid.toRows)
private def box10459_9_gram1_run0 : Option (Grid 12) := box10459_9_gram1_run0Rows.map Grid.ofRows
private theorem box10459_9_gram1_run0_eq : (box10459_9_gram0_left.bind (run row10459Orientation.signs 5 0x75a474a554a774a554a7)) = box10459_9_gram1_run0 := by decide +kernel

private theorem box10459_9_gram1_run : box10459_9_gram0_left.bind (run row10459Orientation.signs 5 0x75a474a554a774a554a7) = box10459_9_gram1_run0 :=
  box10459_9_gram1_run0_eq

def box10459_9_gram1 : Tree 12 := .close 5 0x75a474a554a774a554a7
private theorem box10459_9_gram1_checked : box10459_9_gram1.checkToFrom row10459Orientation.signs (fun _ => false) box10459_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box10459_9_gram1_run (by decide +kernel)

private def box10459_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_9_gram0_right.bind (run row10459Orientation.signs 29 0x749540314380431054a7749540314380431054a7749540314380431040314380431054a7749540314380431040314380431054a7749540314380))).map Grid.toRows)
private def box10459_9_gram2_run0 : Option (Grid 12) := box10459_9_gram2_run0Rows.map Grid.ofRows
private theorem box10459_9_gram2_run0_eq : (box10459_9_gram0_right.bind (run row10459Orientation.signs 29 0x749540314380431054a7749540314380431054a7749540314380431040314380431054a7749540314380431040314380431054a7749540314380)) = box10459_9_gram2_run0 := by decide +kernel

private theorem box10459_9_gram2_run : box10459_9_gram0_right.bind (run row10459Orientation.signs 29 0x749540314380431054a7749540314380431054a7749540314380431040314380431054a7749540314380431040314380431054a7749540314380) = box10459_9_gram2_run0 :=
  box10459_9_gram2_run0_eq

private def box10459_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_9_gram2_run0 0 0 3 4 (95465932855418) false).map Grid.toRows)
private def box10459_9_gram2_left : Option (Grid 12) := box10459_9_gram2_leftRows.map Grid.ofRows
private theorem box10459_9_gram2_left_eq : splitChild? row10459Orientation.signs box10459_9_gram2_run0 0 0 3 4 (95465932855418) false = box10459_9_gram2_left := by decide +kernel

private def box10459_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_9_gram2_run0 0 0 3 4 (95465932855418) true).map Grid.toRows)
private def box10459_9_gram2_right : Option (Grid 12) := box10459_9_gram2_rightRows.map Grid.ofRows
private theorem box10459_9_gram2_right_eq : splitChild? row10459Orientation.signs box10459_9_gram2_run0 0 0 3 4 (95465932855418) true = box10459_9_gram2_right := by decide +kernel

private def box10459_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_9_gram2_left.bind (run row10459Orientation.signs 2 0x43804031))).map Grid.toRows)
private def box10459_9_gram3_run0 : Option (Grid 12) := box10459_9_gram3_run0Rows.map Grid.ofRows
private theorem box10459_9_gram3_run0_eq : (box10459_9_gram2_left.bind (run row10459Orientation.signs 2 0x43804031)) = box10459_9_gram3_run0 := by decide +kernel

private theorem box10459_9_gram3_run : box10459_9_gram2_left.bind (run row10459Orientation.signs 2 0x43804031) = box10459_9_gram3_run0 :=
  box10459_9_gram3_run0_eq

private def box10459_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_9_gram3_run0 0 0 4 7 (-80816087769659) false).map Grid.toRows)
private def box10459_9_gram3_left : Option (Grid 12) := box10459_9_gram3_leftRows.map Grid.ofRows
private theorem box10459_9_gram3_left_eq : splitChild? row10459Orientation.signs box10459_9_gram3_run0 0 0 4 7 (-80816087769659) false = box10459_9_gram3_left := by decide +kernel

private def box10459_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_9_gram3_run0 0 0 4 7 (-80816087769659) true).map Grid.toRows)
private def box10459_9_gram3_right : Option (Grid 12) := box10459_9_gram3_rightRows.map Grid.ofRows
private theorem box10459_9_gram3_right_eq : splitChild? row10459Orientation.signs box10459_9_gram3_run0 0 0 4 7 (-80816087769659) true = box10459_9_gram3_right := by decide +kernel

private def box10459_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_9_gram3_left.bind (run row10459Orientation.signs 7 0x5074a054705454a7708387434271))).map Grid.toRows)
private def box10459_9_gram4_run0 : Option (Grid 12) := box10459_9_gram4_run0Rows.map Grid.ofRows
private theorem box10459_9_gram4_run0_eq : (box10459_9_gram3_left.bind (run row10459Orientation.signs 7 0x5074a054705454a7708387434271)) = box10459_9_gram4_run0 := by decide +kernel

private theorem box10459_9_gram4_run : box10459_9_gram3_left.bind (run row10459Orientation.signs 7 0x5074a054705454a7708387434271) = box10459_9_gram4_run0 :=
  box10459_9_gram4_run0_eq

private def box10459_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_9_gram4_run0 0 0 3 4 (72164010372273) false).map Grid.toRows)
private def box10459_9_gram4_left : Option (Grid 12) := box10459_9_gram4_leftRows.map Grid.ofRows
private theorem box10459_9_gram4_left_eq : splitChild? row10459Orientation.signs box10459_9_gram4_run0 0 0 3 4 (72164010372273) false = box10459_9_gram4_left := by decide +kernel

private def box10459_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_9_gram4_run0 0 0 3 4 (72164010372273) true).map Grid.toRows)
private def box10459_9_gram4_right : Option (Grid 12) := box10459_9_gram4_rightRows.map Grid.ofRows
private theorem box10459_9_gram4_right_eq : splitChild? row10459Orientation.signs box10459_9_gram4_run0 0 0 3 4 (72164010372273) true = box10459_9_gram4_right := by decide +kernel

private def box10459_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_9_gram4_left.bind (run row10459Orientation.signs 20 0xb4a8537443804210b3a88031a840823021308143a0437043438032404210b084b4a3408380435340))).map Grid.toRows)
private def box10459_9_gram5_run0 : Option (Grid 12) := box10459_9_gram5_run0Rows.map Grid.ofRows
private theorem box10459_9_gram5_run0_eq : (box10459_9_gram4_left.bind (run row10459Orientation.signs 20 0xb4a8537443804210b3a88031a840823021308143a0437043438032404210b084b4a3408380435340)) = box10459_9_gram5_run0 := by decide +kernel

private theorem box10459_9_gram5_run : box10459_9_gram4_left.bind (run row10459Orientation.signs 20 0xb4a8537443804210b3a88031a840823021308143a0437043438032404210b084b4a3408380435340) = box10459_9_gram5_run0 :=
  box10459_9_gram5_run0_eq

private def box10459_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_9_gram5_run0 0 0 4 7 (-99655580605890) false).map Grid.toRows)
private def box10459_9_gram5_left : Option (Grid 12) := box10459_9_gram5_leftRows.map Grid.ofRows
private theorem box10459_9_gram5_left_eq : splitChild? row10459Orientation.signs box10459_9_gram5_run0 0 0 4 7 (-99655580605890) false = box10459_9_gram5_left := by decide +kernel

private def box10459_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_9_gram5_run0 0 0 4 7 (-99655580605890) true).map Grid.toRows)
private def box10459_9_gram5_right : Option (Grid 12) := box10459_9_gram5_rightRows.map Grid.ofRows
private theorem box10459_9_gram5_right_eq : splitChild? row10459Orientation.signs box10459_9_gram5_run0 0 0 4 7 (-99655580605890) true = box10459_9_gram5_right := by decide +kernel

private def box10459_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_9_gram5_left.bind (run row10459Orientation.signs 29 0x8431432142802180213082103210218782b5b2a371438271803185403240b3a854a7a397a974937450749354a254718370834273874381438740))).map Grid.toRows)
private def box10459_9_gram6_run0 : Option (Grid 12) := box10459_9_gram6_run0Rows.map Grid.ofRows
private theorem box10459_9_gram6_run0_eq : (box10459_9_gram5_left.bind (run row10459Orientation.signs 29 0x8431432142802180213082103210218782b5b2a371438271803185403240b3a854a7a397a974937450749354a254718370834273874381438740)) = box10459_9_gram6_run0 := by decide +kernel

private theorem box10459_9_gram6_run : box10459_9_gram5_left.bind (run row10459Orientation.signs 29 0x8431432142802180213082103210218782b5b2a371438271803185403240b3a854a7a397a974937450749354a254718370834273874381438740) = box10459_9_gram6_run0 :=
  box10459_9_gram6_run0_eq

def box10459_9_gram6 : Tree 12 := .close 29 0x8431432142802180213082103210218782b5b2a371438271803185403240b3a854a7a397a974937450749354a254718370834273874381438740
private theorem box10459_9_gram6_checked : box10459_9_gram6.checkToFrom row10459Orientation.signs (fun _ => false) box10459_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box10459_9_gram6_run (by decide +kernel)

private def box10459_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_9_gram5_right.bind (run row10459Orientation.signs 15 0xb052b2712170b740b0a8b184a0745074b4a37183708387437043a8408740))).map Grid.toRows)
private def box10459_9_gram7_run0 : Option (Grid 12) := box10459_9_gram7_run0Rows.map Grid.ofRows
private theorem box10459_9_gram7_run0_eq : (box10459_9_gram5_right.bind (run row10459Orientation.signs 15 0xb052b2712170b740b0a8b184a0745074b4a37183708387437043a8408740)) = box10459_9_gram7_run0 := by decide +kernel

private theorem box10459_9_gram7_run : box10459_9_gram5_right.bind (run row10459Orientation.signs 15 0xb052b2712170b740b0a8b184a0745074b4a37183708387437043a8408740) = box10459_9_gram7_run0 :=
  box10459_9_gram7_run0_eq

def box10459_9_gram7 : Tree 12 := .close 15 0xb052b2712170b740b0a8b184a0745074b4a37183708387437043a8408740
private theorem box10459_9_gram7_checked : box10459_9_gram7.checkToFrom row10459Orientation.signs (fun _ => false) box10459_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box10459_9_gram7_run (by decide +kernel)

def box10459_9_gram5 : Tree 12 := .split 20 0xb4a8537443804210b3a88031a840823021308143a0437043438032404210b084b4a3408380435340 4 7 (-99655580605890) box10459_9_gram6 box10459_9_gram7
private theorem box10459_9_gram5_checked : box10459_9_gram5.checkToFrom row10459Orientation.signs (fun _ => false) box10459_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box10459_9_gram5_run box10459_9_gram5_left_eq box10459_9_gram5_right_eq box10459_9_gram6_checked box10459_9_gram7_checked

private def box10459_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_9_gram4_right.bind (run row10459Orientation.signs 22 0x823142313240825442313240421021303240421085405340213032404210507442738143a043804370434031))).map Grid.toRows)
private def box10459_9_gram8_run0 : Option (Grid 12) := box10459_9_gram8_run0Rows.map Grid.ofRows
private theorem box10459_9_gram8_run0_eq : (box10459_9_gram4_right.bind (run row10459Orientation.signs 22 0x823142313240825442313240421021303240421085405340213032404210507442738143a043804370434031)) = box10459_9_gram8_run0 := by decide +kernel

private theorem box10459_9_gram8_run : box10459_9_gram4_right.bind (run row10459Orientation.signs 22 0x823142313240825442313240421021303240421085405340213032404210507442738143a043804370434031) = box10459_9_gram8_run0 :=
  box10459_9_gram8_run0_eq

private def box10459_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_9_gram8_run0 0 0 4 7 (-99655580605890) false).map Grid.toRows)
private def box10459_9_gram8_left : Option (Grid 12) := box10459_9_gram8_leftRows.map Grid.ofRows
private theorem box10459_9_gram8_left_eq : splitChild? row10459Orientation.signs box10459_9_gram8_run0 0 0 4 7 (-99655580605890) false = box10459_9_gram8_left := by decide +kernel

private def box10459_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_9_gram8_run0 0 0 4 7 (-99655580605890) true).map Grid.toRows)
private def box10459_9_gram8_right : Option (Grid 12) := box10459_9_gram8_rightRows.map Grid.ofRows
private theorem box10459_9_gram8_right_eq : splitChild? row10459Orientation.signs box10459_9_gram8_run0 0 0 4 7 (-99655580605890) true = box10459_9_gram8_right := by decide +kernel

private def box10459_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_9_gram8_left.bind (run row10459Orientation.signs 18 0x4280824082b5823142318540213054a774a55074b2a3324054a7a2544273704342312130))).map Grid.toRows)
private def box10459_9_gram9_run0 : Option (Grid 12) := box10459_9_gram9_run0Rows.map Grid.ofRows
private theorem box10459_9_gram9_run0_eq : (box10459_9_gram8_left.bind (run row10459Orientation.signs 18 0x4280824082b5823142318540213054a774a55074b2a3324054a7a2544273704342312130)) = box10459_9_gram9_run0 := by decide +kernel

private theorem box10459_9_gram9_run : box10459_9_gram8_left.bind (run row10459Orientation.signs 18 0x4280824082b5823142318540213054a774a55074b2a3324054a7a2544273704342312130) = box10459_9_gram9_run0 :=
  box10459_9_gram9_run0_eq

def box10459_9_gram9 : Tree 12 := .close 18 0x4280824082b5823142318540213054a774a55074b2a3324054a7a2544273704342312130
private theorem box10459_9_gram9_checked : box10459_9_gram9.checkToFrom row10459Orientation.signs (fun _ => false) box10459_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box10459_9_gram9_run (by decide +kernel)

private def box10459_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_9_gram8_right.bind (run row10459Orientation.signs 32 0x42832183324042838240324042312130324042a34231a280213082b5b2a33240a25442a382714231a280213082b5b2a33240a25442a34231a2802130a39782b59354b2a385403240b3a8a397537450749354a2544231a84087403240213095a754a7a97493745374a0747043423132402130))).map Grid.toRows)
private def box10459_9_gram10_run0 : Option (Grid 12) := box10459_9_gram10_run0Rows.map Grid.ofRows
private theorem box10459_9_gram10_run0_eq : (box10459_9_gram8_right.bind (run row10459Orientation.signs 32 0x42832183324042838240324042312130324042a34231a280213082b5b2a33240a25442a382714231a280213082b5b2a33240a25442a34231a2802130a39782b59354b2a385403240b3a8a397537450749354a2544231a84087403240213095a754a7a97493745374a0747043423132402130)) = box10459_9_gram10_run0 := by decide +kernel

private def box10459_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_9_gram10_run0.bind (run row10459Orientation.signs 25 0x42832183324042838240324042312130324042a34231a280213082b5b2a33240a25442a382714231a280213082b5b2a33240))).map Grid.toRows)
private def box10459_9_gram10_run32 : Option (Grid 12) := box10459_9_gram10_run32Rows.map Grid.ofRows
private theorem box10459_9_gram10_run32_eq : (box10459_9_gram10_run0.bind (run row10459Orientation.signs 25 0x42832183324042838240324042312130324042a34231a280213082b5b2a33240a25442a382714231a280213082b5b2a33240)) = box10459_9_gram10_run32 := by decide +kernel

private theorem box10459_9_gram10_run : box10459_9_gram8_right.bind (run row10459Orientation.signs 57 0x42832183324042838240324042312130324042a34231a280213082b5b2a33240a25442a382714231a280213082b5b2a33240a25442a34231a2802130a39782b59354b2a385403240b3a8a397537450749354a2544231a84087403240213095a754a7a97493745374a0747043423132402130) = box10459_9_gram10_run32 :=
  run_from_eq row10459Orientation.signs 32 25 0x42832183324042838240324042312130324042a34231a280213082b5b2a33240a25442a382714231a280213082b5b2a33240a25442a34231a2802130a39782b59354b2a385403240b3a8a397537450749354a2544231a84087403240213095a754a7a97493745374a0747043423132402130 box10459_9_gram10_run0_eq (box10459_9_gram10_run32_eq)

private def box10459_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_9_gram10_run32 0 0 3 4 (83814971613845) false).map Grid.toRows)
private def box10459_9_gram10_left : Option (Grid 12) := box10459_9_gram10_leftRows.map Grid.ofRows
private theorem box10459_9_gram10_left_eq : splitChild? row10459Orientation.signs box10459_9_gram10_run32 0 0 3 4 (83814971613845) false = box10459_9_gram10_left := by decide +kernel

private def box10459_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_9_gram10_run32 0 0 3 4 (83814971613845) true).map Grid.toRows)
private def box10459_9_gram10_right : Option (Grid 12) := box10459_9_gram10_rightRows.map Grid.ofRows
private theorem box10459_9_gram10_right_eq : splitChild? row10459Orientation.signs box10459_9_gram10_run32 0 0 3 4 (83814971613845) true = box10459_9_gram10_right := by decide +kernel

private def box10459_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_9_gram10_left.bind (run row10459Orientation.signs 5 0x70547043504240314280))).map Grid.toRows)
private def box10459_9_gram11_run0 : Option (Grid 12) := box10459_9_gram11_run0Rows.map Grid.ofRows
private theorem box10459_9_gram11_run0_eq : (box10459_9_gram10_left.bind (run row10459Orientation.signs 5 0x70547043504240314280)) = box10459_9_gram11_run0 := by decide +kernel

private theorem box10459_9_gram11_run : box10459_9_gram10_left.bind (run row10459Orientation.signs 5 0x70547043504240314280) = box10459_9_gram11_run0 :=
  box10459_9_gram11_run0_eq

def box10459_9_gram11 : Tree 12 := .close 5 0x70547043504240314280
private theorem box10459_9_gram11_checked : box10459_9_gram11.checkToFrom row10459Orientation.signs (fun _ => false) box10459_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box10459_9_gram11_run (by decide +kernel)

private def box10459_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_9_gram10_right.bind (run row10459Orientation.signs 6 0x843232414231428021303210))).map Grid.toRows)
private def box10459_9_gram12_run0 : Option (Grid 12) := box10459_9_gram12_run0Rows.map Grid.ofRows
private theorem box10459_9_gram12_run0_eq : (box10459_9_gram10_right.bind (run row10459Orientation.signs 6 0x843232414231428021303210)) = box10459_9_gram12_run0 := by decide +kernel

private theorem box10459_9_gram12_run : box10459_9_gram10_right.bind (run row10459Orientation.signs 6 0x843232414231428021303210) = box10459_9_gram12_run0 :=
  box10459_9_gram12_run0_eq

def box10459_9_gram12 : Tree 12 := .close 6 0x843232414231428021303210
private theorem box10459_9_gram12_checked : box10459_9_gram12.checkToFrom row10459Orientation.signs (fun _ => false) box10459_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box10459_9_gram12_run (by decide +kernel)

def box10459_9_gram10 : Tree 12 := .split 57 0x42832183324042838240324042312130324042a34231a280213082b5b2a33240a25442a382714231a280213082b5b2a33240a25442a34231a2802130a39782b59354b2a385403240b3a8a397537450749354a2544231a84087403240213095a754a7a97493745374a0747043423132402130 3 4 (83814971613845) box10459_9_gram11 box10459_9_gram12
private theorem box10459_9_gram10_checked : box10459_9_gram10.checkToFrom row10459Orientation.signs (fun _ => false) box10459_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box10459_9_gram10_run box10459_9_gram10_left_eq box10459_9_gram10_right_eq box10459_9_gram11_checked box10459_9_gram12_checked

def box10459_9_gram8 : Tree 12 := .split 22 0x823142313240825442313240421021303240421085405340213032404210507442738143a043804370434031 4 7 (-99655580605890) box10459_9_gram9 box10459_9_gram10
private theorem box10459_9_gram8_checked : box10459_9_gram8.checkToFrom row10459Orientation.signs (fun _ => false) box10459_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box10459_9_gram8_run box10459_9_gram8_left_eq box10459_9_gram8_right_eq box10459_9_gram9_checked box10459_9_gram10_checked

def box10459_9_gram4 : Tree 12 := .split 7 0x5074a054705454a7708387434271 3 4 (72164010372273) box10459_9_gram5 box10459_9_gram8
private theorem box10459_9_gram4_checked : box10459_9_gram4.checkToFrom row10459Orientation.signs (fun _ => false) box10459_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box10459_9_gram4_run box10459_9_gram4_left_eq box10459_9_gram4_right_eq box10459_9_gram5_checked box10459_9_gram8_checked

private def box10459_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_9_gram3_right.bind (run row10459Orientation.signs 16 0xb7957495b29595a74251a97453745174749551a4a041534095a75497a197a974))).map Grid.toRows)
private def box10459_9_gram13_run0 : Option (Grid 12) := box10459_9_gram13_run0Rows.map Grid.ofRows
private theorem box10459_9_gram13_run0_eq : (box10459_9_gram3_right.bind (run row10459Orientation.signs 16 0xb7957495b29595a74251a97453745174749551a4a041534095a75497a197a974)) = box10459_9_gram13_run0 := by decide +kernel

private theorem box10459_9_gram13_run : box10459_9_gram3_right.bind (run row10459Orientation.signs 16 0xb7957495b29595a74251a97453745174749551a4a041534095a75497a197a974) = box10459_9_gram13_run0 :=
  box10459_9_gram13_run0_eq

private def box10459_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_9_gram13_run0 0 0 3 4 (72164010372273) false).map Grid.toRows)
private def box10459_9_gram13_left : Option (Grid 12) := box10459_9_gram13_leftRows.map Grid.ofRows
private theorem box10459_9_gram13_left_eq : splitChild? row10459Orientation.signs box10459_9_gram13_run0 0 0 3 4 (72164010372273) false = box10459_9_gram13_left := by decide +kernel

private def box10459_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_9_gram13_run0 0 0 3 4 (72164010372273) true).map Grid.toRows)
private def box10459_9_gram13_right : Option (Grid 12) := box10459_9_gram13_rightRows.map Grid.ofRows
private theorem box10459_9_gram13_right_eq : splitChild? row10459Orientation.signs box10459_9_gram13_run0 0 0 3 4 (72164010372273) true = box10459_9_gram13_right := by decide +kernel

private def box10459_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_9_gram13_left.bind (run row10459Orientation.signs 18 0x40b8b453b052b2712170b3a8a397b184537450749354b4a3708340838743814380437043))).map Grid.toRows)
private def box10459_9_gram14_run0 : Option (Grid 12) := box10459_9_gram14_run0Rows.map Grid.ofRows
private theorem box10459_9_gram14_run0_eq : (box10459_9_gram13_left.bind (run row10459Orientation.signs 18 0x40b8b453b052b2712170b3a8a397b184537450749354b4a3708340838743814380437043)) = box10459_9_gram14_run0 := by decide +kernel

private theorem box10459_9_gram14_run : box10459_9_gram13_left.bind (run row10459Orientation.signs 18 0x40b8b453b052b2712170b3a8a397b184537450749354b4a3708340838743814380437043) = box10459_9_gram14_run0 :=
  box10459_9_gram14_run0_eq

def box10459_9_gram14 : Tree 12 := .close 18 0x40b8b453b052b2712170b3a8a397b184537450749354b4a3708340838743814380437043
private theorem box10459_9_gram14_checked : box10459_9_gram14.checkToFrom row10459Orientation.signs (fun _ => false) box10459_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box10459_9_gram14_run (by decide +kernel)

private def box10459_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_9_gram13_right.bind (run row10459Orientation.signs 32 0xb0a8b052a052a2b0ba80a84080baa0b8b0a8b2a35043b052a8403240a0b8b3a8b0a8a39753979354a25442a35043b0524270a840a3975397b09590a4a07450749354a043804370434031))).map Grid.toRows)
private def box10459_9_gram15_run0 : Option (Grid 12) := box10459_9_gram15_run0Rows.map Grid.ofRows
private theorem box10459_9_gram15_run0_eq : (box10459_9_gram13_right.bind (run row10459Orientation.signs 32 0xb0a8b052a052a2b0ba80a84080baa0b8b0a8b2a35043b052a8403240a0b8b3a8b0a8a39753979354a25442a35043b0524270a840a3975397b09590a4a07450749354a043804370434031)) = box10459_9_gram15_run0 := by decide +kernel

private def box10459_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_9_gram15_run0.bind (run row10459Orientation.signs 5 0xb0a8b052a052a2b0ba80))).map Grid.toRows)
private def box10459_9_gram15_run32 : Option (Grid 12) := box10459_9_gram15_run32Rows.map Grid.ofRows
private theorem box10459_9_gram15_run32_eq : (box10459_9_gram15_run0.bind (run row10459Orientation.signs 5 0xb0a8b052a052a2b0ba80)) = box10459_9_gram15_run32 := by decide +kernel

private theorem box10459_9_gram15_run : box10459_9_gram13_right.bind (run row10459Orientation.signs 37 0xb0a8b052a052a2b0ba80a84080baa0b8b0a8b2a35043b052a8403240a0b8b3a8b0a8a39753979354a25442a35043b0524270a840a3975397b09590a4a07450749354a043804370434031) = box10459_9_gram15_run32 :=
  run_from_eq row10459Orientation.signs 32 5 0xb0a8b052a052a2b0ba80a84080baa0b8b0a8b2a35043b052a8403240a0b8b3a8b0a8a39753979354a25442a35043b0524270a840a3975397b09590a4a07450749354a043804370434031 box10459_9_gram15_run0_eq (box10459_9_gram15_run32_eq)

def box10459_9_gram15 : Tree 12 := .close 37 0xb0a8b052a052a2b0ba80a84080baa0b8b0a8b2a35043b052a8403240a0b8b3a8b0a8a39753979354a25442a35043b0524270a840a3975397b09590a4a07450749354a043804370434031
private theorem box10459_9_gram15_checked : box10459_9_gram15.checkToFrom row10459Orientation.signs (fun _ => false) box10459_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box10459_9_gram15_run (by decide +kernel)

def box10459_9_gram13 : Tree 12 := .split 16 0xb7957495b29595a74251a97453745174749551a4a041534095a75497a197a974 3 4 (72164010372273) box10459_9_gram14 box10459_9_gram15
private theorem box10459_9_gram13_checked : box10459_9_gram13.checkToFrom row10459Orientation.signs (fun _ => false) box10459_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box10459_9_gram13_run box10459_9_gram13_left_eq box10459_9_gram13_right_eq box10459_9_gram14_checked box10459_9_gram15_checked

def box10459_9_gram3 : Tree 12 := .split 2 0x43804031 4 7 (-80816087769659) box10459_9_gram4 box10459_9_gram13
private theorem box10459_9_gram3_checked : box10459_9_gram3.checkToFrom row10459Orientation.signs (fun _ => false) box10459_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box10459_9_gram3_run box10459_9_gram3_left_eq box10459_9_gram3_right_eq box10459_9_gram4_checked box10459_9_gram13_checked

private def box10459_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_9_gram2_right.bind (run row10459Orientation.signs 32 0x821082ba21baa2b8b2a882b521b5b184a2b3a243a1438143804342314031a840854082403240a14051402130b4204310b4a8b3a8b0a854a7429692767495b2a3a243a043804350437692b062743242314031b4a0a84032409230213064204310b3a895a754a75397927693a490a4a974b2a3a243a04380436072b0527432823142314031a8403240823021304310a043804370435043a041423140313240213043104210a1838143403132404310421042a340314310))).map Grid.toRows)
private def box10459_9_gram16_run0 : Option (Grid 12) := box10459_9_gram16_run0Rows.map Grid.ofRows
private theorem box10459_9_gram16_run0_eq : (box10459_9_gram2_right.bind (run row10459Orientation.signs 32 0x821082ba21baa2b8b2a882b521b5b184a2b3a243a1438143804342314031a840854082403240a14051402130b4204310b4a8b3a8b0a854a7429692767495b2a3a243a043804350437692b062743242314031b4a0a84032409230213064204310b3a895a754a75397927693a490a4a974b2a3a243a04380436072b0527432823142314031a8403240823021304310a043804370435043a041423140313240213043104210a1838143403132404310421042a340314310)) = box10459_9_gram16_run0 := by decide +kernel

private def box10459_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_9_gram16_run0.bind (run row10459Orientation.signs 32 0x821082ba21baa2b8b2a882b521b5b184a2b3a243a1438143804342314031a840854082403240a14051402130b4204310b4a8b3a8b0a854a7429692767495b2a3a243a043804350437692b062743242314031b4a0a84032409230213064204310b3a895a754a75397927693a490a4a974b2a3a243a043))).map Grid.toRows)
private def box10459_9_gram16_run32 : Option (Grid 12) := box10459_9_gram16_run32Rows.map Grid.ofRows
private theorem box10459_9_gram16_run32_eq : (box10459_9_gram16_run0.bind (run row10459Orientation.signs 32 0x821082ba21baa2b8b2a882b521b5b184a2b3a243a1438143804342314031a840854082403240a14051402130b4204310b4a8b3a8b0a854a7429692767495b2a3a243a043804350437692b062743242314031b4a0a84032409230213064204310b3a895a754a75397927693a490a4a974b2a3a243a043)) = box10459_9_gram16_run32 := by decide +kernel

private def box10459_9_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_9_gram16_run32.bind (run row10459Orientation.signs 27 0x821082ba21baa2b8b2a882b521b5b184a2b3a243a1438143804342314031a840854082403240a14051402130b4204310b4a8b3a8b0a8))).map Grid.toRows)
private def box10459_9_gram16_run64 : Option (Grid 12) := box10459_9_gram16_run64Rows.map Grid.ofRows
private theorem box10459_9_gram16_run64_eq : (box10459_9_gram16_run32.bind (run row10459Orientation.signs 27 0x821082ba21baa2b8b2a882b521b5b184a2b3a243a1438143804342314031a840854082403240a14051402130b4204310b4a8b3a8b0a8)) = box10459_9_gram16_run64 := by decide +kernel

private theorem box10459_9_gram16_run : box10459_9_gram2_right.bind (run row10459Orientation.signs 91 0x821082ba21baa2b8b2a882b521b5b184a2b3a243a1438143804342314031a840854082403240a14051402130b4204310b4a8b3a8b0a854a7429692767495b2a3a243a043804350437692b062743242314031b4a0a84032409230213064204310b3a895a754a75397927693a490a4a974b2a3a243a04380436072b0527432823142314031a8403240823021304310a043804370435043a041423140313240213043104210a1838143403132404310421042a340314310) = box10459_9_gram16_run64 :=
  run_from_eq row10459Orientation.signs 32 59 0x821082ba21baa2b8b2a882b521b5b184a2b3a243a1438143804342314031a840854082403240a14051402130b4204310b4a8b3a8b0a854a7429692767495b2a3a243a043804350437692b062743242314031b4a0a84032409230213064204310b3a895a754a75397927693a490a4a974b2a3a243a04380436072b0527432823142314031a8403240823021304310a043804370435043a041423140313240213043104210a1838143403132404310421042a340314310 box10459_9_gram16_run0_eq (run_from_eq row10459Orientation.signs 32 27 0x821082ba21baa2b8b2a882b521b5b184a2b3a243a1438143804342314031a840854082403240a14051402130b4204310b4a8b3a8b0a854a7429692767495b2a3a243a043804350437692b062743242314031b4a0a84032409230213064204310b3a895a754a75397927693a490a4a974b2a3a243a043 box10459_9_gram16_run32_eq (box10459_9_gram16_run64_eq))

def box10459_9_gram16 : Tree 12 := .close 91 0x821082ba21baa2b8b2a882b521b5b184a2b3a243a1438143804342314031a840854082403240a14051402130b4204310b4a8b3a8b0a854a7429692767495b2a3a243a043804350437692b062743242314031b4a0a84032409230213064204310b3a895a754a75397927693a490a4a974b2a3a243a04380436072b0527432823142314031a8403240823021304310a043804370435043a041423140313240213043104210a1838143403132404310421042a340314310
private theorem box10459_9_gram16_checked : box10459_9_gram16.checkToFrom row10459Orientation.signs (fun _ => false) box10459_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box10459_9_gram16_run (by decide +kernel)

def box10459_9_gram2 : Tree 12 := .split 29 0x749540314380431054a7749540314380431054a7749540314380431040314380431054a7749540314380431040314380431054a7749540314380 3 4 (95465932855418) box10459_9_gram3 box10459_9_gram16
private theorem box10459_9_gram2_checked : box10459_9_gram2.checkToFrom row10459Orientation.signs (fun _ => false) box10459_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box10459_9_gram2_run box10459_9_gram2_left_eq box10459_9_gram2_right_eq box10459_9_gram3_checked box10459_9_gram16_checked

def box10459_9_gram0 : Tree 12 := .split 5 0x2130b0833270b3a85197 4 7 (-118495073442121) box10459_9_gram1 box10459_9_gram2
private theorem box10459_9_gram0_checked : box10459_9_gram0.checkToFrom row10459Orientation.signs (fun _ => false) box10459_9_start = true :=
  Tree.checkToFrom_split_eq box10459_9_gram0_run box10459_9_gram0_left_eq box10459_9_gram0_right_eq box10459_9_gram1_checked box10459_9_gram2_checked

def box10459_9 : CoherenceTree 12 := .box box10459_9_gram0

theorem box10459_9_checked : box10459_9.withAngles row10459Pattern row10459Orientation.signs row10459Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10459Pattern) (s := row10459Orientation.signs) (cuts := row10459Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box10459_9_gram0)
    box10459_9_start_eq box10459_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
