module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

/-! # Gram checks for row 30328 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_17_gram229_run : box30328_17_gram209_right.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram209_right :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram209_right

private def box30328_17_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram209_right 0 0 0 5 (184070452786755) false).map Grid.toRows)
private def box30328_17_gram229_left : Option (Grid 12) := box30328_17_gram229_leftRows.map Grid.ofRows
private theorem box30328_17_gram229_left_eq : splitChild? row30328Orientation.signs box30328_17_gram209_right 0 0 0 5 (184070452786755) false = box30328_17_gram229_left := by decide +kernel

private def box30328_17_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram209_right 0 0 0 5 (184070452786755) true).map Grid.toRows)
private def box30328_17_gram229_right : Option (Grid 12) := box30328_17_gram229_rightRows.map Grid.ofRows
private theorem box30328_17_gram229_right_eq : splitChild? row30328Orientation.signs box30328_17_gram209_right 0 0 0 5 (184070452786755) true = box30328_17_gram229_right := by decide +kernel

private def box30328_17_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram229_left.bind (run row30328Orientation.signs 6 0xa05172b571a5a152b2512150))).map Grid.toRows)
private def box30328_17_gram230_run0 : Option (Grid 12) := box30328_17_gram230_run0Rows.map Grid.ofRows
private theorem box30328_17_gram230_run0_eq : (box30328_17_gram229_left.bind (run row30328Orientation.signs 6 0xa05172b571a5a152b2512150)) = box30328_17_gram230_run0 := by decide +kernel

private theorem box30328_17_gram230_run : box30328_17_gram229_left.bind (run row30328Orientation.signs 6 0xa05172b571a5a152b2512150) = box30328_17_gram230_run0 :=
  box30328_17_gram230_run0_eq

private def box30328_17_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram230_run0 0 0 0 7 (45816331701842) false).map Grid.toRows)
private def box30328_17_gram230_left : Option (Grid 12) := box30328_17_gram230_leftRows.map Grid.ofRows
private theorem box30328_17_gram230_left_eq : splitChild? row30328Orientation.signs box30328_17_gram230_run0 0 0 0 7 (45816331701842) false = box30328_17_gram230_left := by decide +kernel

private def box30328_17_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram230_run0 0 0 0 7 (45816331701842) true).map Grid.toRows)
private def box30328_17_gram230_right : Option (Grid 12) := box30328_17_gram230_rightRows.map Grid.ofRows
private theorem box30328_17_gram230_right_eq : splitChild? row30328Orientation.signs box30328_17_gram230_run0 0 0 0 7 (45816331701842) true = box30328_17_gram230_right := by decide +kernel

private def box30328_17_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram230_left.bind (run row30328Orientation.signs 16 0x21707250715072b571a5a172b2717120721072b571a5a172b271721072a07120))).map Grid.toRows)
private def box30328_17_gram231_run0 : Option (Grid 12) := box30328_17_gram231_run0Rows.map Grid.ofRows
private theorem box30328_17_gram231_run0_eq : (box30328_17_gram230_left.bind (run row30328Orientation.signs 16 0x21707250715072b571a5a172b2717120721072b571a5a172b271721072a07120)) = box30328_17_gram231_run0 := by decide +kernel

private theorem box30328_17_gram231_run : box30328_17_gram230_left.bind (run row30328Orientation.signs 16 0x21707250715072b571a5a172b2717120721072b571a5a172b271721072a07120) = box30328_17_gram231_run0 :=
  box30328_17_gram231_run0_eq

def box30328_17_gram231 : Tree 12 := .close 16 0x21707250715072b571a5a172b2717120721072b571a5a172b271721072a07120
private theorem box30328_17_gram231_checked : box30328_17_gram231.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram230_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram231_run (by decide +kernel)

private theorem box30328_17_gram232_run : box30328_17_gram230_right.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram230_right :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram230_right

private def box30328_17_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram230_right 0 0 5 7 (-142641634079700) false).map Grid.toRows)
private def box30328_17_gram232_left : Option (Grid 12) := box30328_17_gram232_leftRows.map Grid.ofRows
private theorem box30328_17_gram232_left_eq : splitChild? row30328Orientation.signs box30328_17_gram230_right 0 0 5 7 (-142641634079700) false = box30328_17_gram232_left := by decide +kernel

private def box30328_17_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram230_right 0 0 5 7 (-142641634079700) true).map Grid.toRows)
private def box30328_17_gram232_right : Option (Grid 12) := box30328_17_gram232_rightRows.map Grid.ofRows
private theorem box30328_17_gram232_right_eq : splitChild? row30328Orientation.signs box30328_17_gram230_right 0 0 5 7 (-142641634079700) true = box30328_17_gram232_right := by decide +kernel

private def box30328_17_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram232_left.bind (run row30328Orientation.signs 32 0x42a8a8b782b6a496a29642969276876587b38273865397a2a6726572637264a142a19271a451a6b076b0a1b071b097a072a032a0ba70b370a370a2702170b3105310421061a98675876590a270a2a6726572a172917261723172a0726072b052b271b071a051a1b071b072a0ba70a670a2703270b170217097a672b571a5a672a0726072b052b271b071a051a1b071b02170721092a672b571a5a672a172a072b052b271b0716120721071a5b0a5a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_17_gram233_run0 : Option (Grid 12) := box30328_17_gram233_run0Rows.map Grid.ofRows
private theorem box30328_17_gram233_run0_eq : (box30328_17_gram232_left.bind (run row30328Orientation.signs 32 0x42a8a8b782b6a496a29642969276876587b38273865397a2a6726572637264a142a19271a451a6b076b0a1b071b097a072a032a0ba70b370a370a2702170b3105310421061a98675876590a270a2a6726572a172917261723172a0726072b052b271b071a051a1b071b072a0ba70a670a2703270b170217097a672b571a5a672a0726072b052b271b071a051a1b071b02170721092a672b571a5a672a172a072b052b271b0716120721071a5b0a5a051712072b5a1b5b2a5ba75)) = box30328_17_gram233_run0 := by decide +kernel

private def box30328_17_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram233_run0.bind (run row30328Orientation.signs 32 0x42a8a8b782b6a496a29642969276876587b38273865397a2a6726572637264a142a19271a451a6b076b0a1b071b097a072a032a0ba70b370a370a2702170b3105310421061a98675876590a270a2a6726572a172917261723172a0726072b052b271b071a051a1b071b072a0ba70a670a2703270b170217097a6))).map Grid.toRows)
private def box30328_17_gram233_run32 : Option (Grid 12) := box30328_17_gram233_run32Rows.map Grid.ofRows
private theorem box30328_17_gram233_run32_eq : (box30328_17_gram233_run0.bind (run row30328Orientation.signs 32 0x42a8a8b782b6a496a29642969276876587b38273865397a2a6726572637264a142a19271a451a6b076b0a1b071b097a072a032a0ba70b370a370a2702170b3105310421061a98675876590a270a2a6726572a172917261723172a0726072b052b271b071a051a1b071b072a0ba70a670a2703270b170217097a6)) = box30328_17_gram233_run32 := by decide +kernel

private def box30328_17_gram233_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram233_run32.bind (run row30328Orientation.signs 29 0x42a8a8b782b6a496a29642969276876587b38273865397a2a6726572637264a142a19271a451a6b076b0a1b071b097a072a032a0ba70b370a370))).map Grid.toRows)
private def box30328_17_gram233_run64 : Option (Grid 12) := box30328_17_gram233_run64Rows.map Grid.ofRows
private theorem box30328_17_gram233_run64_eq : (box30328_17_gram233_run32.bind (run row30328Orientation.signs 29 0x42a8a8b782b6a496a29642969276876587b38273865397a2a6726572637264a142a19271a451a6b076b0a1b071b097a072a032a0ba70b370a370)) = box30328_17_gram233_run64 := by decide +kernel

private theorem box30328_17_gram233_run : box30328_17_gram232_left.bind (run row30328Orientation.signs 93 0x42a8a8b782b6a496a29642969276876587b38273865397a2a6726572637264a142a19271a451a6b076b0a1b071b097a072a032a0ba70b370a370a2702170b3105310421061a98675876590a270a2a6726572a172917261723172a0726072b052b271b071a051a1b071b072a0ba70a670a2703270b170217097a672b571a5a672a0726072b052b271b071a051a1b071b02170721092a672b571a5a672a172a072b052b271b0716120721071a5b0a5a051712072b5a1b5b2a5ba75) = box30328_17_gram233_run64 :=
  run_from_eq row30328Orientation.signs 32 61 0x42a8a8b782b6a496a29642969276876587b38273865397a2a6726572637264a142a19271a451a6b076b0a1b071b097a072a032a0ba70b370a370a2702170b3105310421061a98675876590a270a2a6726572a172917261723172a0726072b052b271b071a051a1b071b072a0ba70a670a2703270b170217097a672b571a5a672a0726072b052b271b071a051a1b071b02170721092a672b571a5a672a172a072b052b271b0716120721071a5b0a5a051712072b5a1b5b2a5ba75 box30328_17_gram233_run0_eq (run_from_eq row30328Orientation.signs 32 29 0x42a8a8b782b6a496a29642969276876587b38273865397a2a6726572637264a142a19271a451a6b076b0a1b071b097a072a032a0ba70b370a370a2702170b3105310421061a98675876590a270a2a6726572a172917261723172a0726072b052b271b071a051a1b071b072a0ba70a670a2703270b170217097a6 box30328_17_gram233_run32_eq (box30328_17_gram233_run64_eq))

def box30328_17_gram233 : Tree 12 := .close 93 0x42a8a8b782b6a496a29642969276876587b38273865397a2a6726572637264a142a19271a451a6b076b0a1b071b097a072a032a0ba70b370a370a2702170b3105310421061a98675876590a270a2a6726572a172917261723172a0726072b052b271b071a051a1b071b072a0ba70a670a2703270b170217097a672b571a5a672a0726072b052b271b071a051a1b071b02170721092a672b571a5a672a172a072b052b271b0716120721071a5b0a5a051712072b5a1b5b2a5ba75
private theorem box30328_17_gram233_checked : box30328_17_gram233.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram232_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram233_run (by decide +kernel)

private def box30328_17_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram232_right.bind (run row30328Orientation.signs 14 0xb075b052b271b0717150721071a5a1b772a0712072b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_17_gram234_run0 : Option (Grid 12) := box30328_17_gram234_run0Rows.map Grid.ofRows
private theorem box30328_17_gram234_run0_eq : (box30328_17_gram232_right.bind (run row30328Orientation.signs 14 0xb075b052b271b0717150721071a5a1b772a0712072b5b2a5b0a5ba75)) = box30328_17_gram234_run0 := by decide +kernel

private theorem box30328_17_gram234_run : box30328_17_gram232_right.bind (run row30328Orientation.signs 14 0xb075b052b271b0717150721071a5a1b772a0712072b5b2a5b0a5ba75) = box30328_17_gram234_run0 :=
  box30328_17_gram234_run0_eq

def box30328_17_gram234 : Tree 12 := .close 14 0xb075b052b271b0717150721071a5a1b772a0712072b5b2a5b0a5ba75
private theorem box30328_17_gram234_checked : box30328_17_gram234.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram232_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram234_run (by decide +kernel)

def box30328_17_gram232 : Tree 12 := .split 0 0x0 5 7 (-142641634079700) box30328_17_gram233 box30328_17_gram234
private theorem box30328_17_gram232_checked : box30328_17_gram232.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram230_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram232_run box30328_17_gram232_left_eq box30328_17_gram232_right_eq box30328_17_gram233_checked box30328_17_gram234_checked

def box30328_17_gram230 : Tree 12 := .split 6 0xa05172b571a5a152b2512150 0 7 (45816331701842) box30328_17_gram231 box30328_17_gram232
private theorem box30328_17_gram230_checked : box30328_17_gram230.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram229_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram230_run box30328_17_gram230_left_eq box30328_17_gram230_right_eq box30328_17_gram231_checked box30328_17_gram232_checked

private def box30328_17_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram229_right.bind (run row30328Orientation.signs 3 0xa152b2512150))).map Grid.toRows)
private def box30328_17_gram235_run0 : Option (Grid 12) := box30328_17_gram235_run0Rows.map Grid.ofRows
private theorem box30328_17_gram235_run0_eq : (box30328_17_gram229_right.bind (run row30328Orientation.signs 3 0xa152b2512150)) = box30328_17_gram235_run0 := by decide +kernel

private theorem box30328_17_gram235_run : box30328_17_gram229_right.bind (run row30328Orientation.signs 3 0xa152b2512150) = box30328_17_gram235_run0 :=
  box30328_17_gram235_run0_eq

private def box30328_17_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram235_run0 0 0 0 7 (45816331701842) false).map Grid.toRows)
private def box30328_17_gram235_left : Option (Grid 12) := box30328_17_gram235_leftRows.map Grid.ofRows
private theorem box30328_17_gram235_left_eq : splitChild? row30328Orientation.signs box30328_17_gram235_run0 0 0 0 7 (45816331701842) false = box30328_17_gram235_left := by decide +kernel

private def box30328_17_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram235_run0 0 0 0 7 (45816331701842) true).map Grid.toRows)
private def box30328_17_gram235_right : Option (Grid 12) := box30328_17_gram235_rightRows.map Grid.ofRows
private theorem box30328_17_gram235_right_eq : splitChild? row30328Orientation.signs box30328_17_gram235_run0 0 0 0 7 (45816331701842) true = box30328_17_gram235_right := by decide +kernel

private theorem box30328_17_gram236_run : box30328_17_gram235_left.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram235_left :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram235_left

private def box30328_17_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram235_left 0 0 5 7 (-142641634079700) false).map Grid.toRows)
private def box30328_17_gram236_left : Option (Grid 12) := box30328_17_gram236_leftRows.map Grid.ofRows
private theorem box30328_17_gram236_left_eq : splitChild? row30328Orientation.signs box30328_17_gram235_left 0 0 5 7 (-142641634079700) false = box30328_17_gram236_left := by decide +kernel

private def box30328_17_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram235_left 0 0 5 7 (-142641634079700) true).map Grid.toRows)
private def box30328_17_gram236_right : Option (Grid 12) := box30328_17_gram236_rightRows.map Grid.ofRows
private theorem box30328_17_gram236_right_eq : splitChild? row30328Orientation.signs box30328_17_gram235_left 0 0 5 7 (-142641634079700) true = box30328_17_gram236_right := by decide +kernel

private def box30328_17_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram236_left.bind (run row30328Orientation.signs 32 0x61a9a672a1729172617272b1b27171b061b072a0a670b170217097a692a6a2b572b571a5a672a0726072b052b271b071a051a1b071b072a02170712072b571a5a072b052a051a1b0b2a072a072b5a072b062b071a051a1b0b2a072a072b571a5a1b2a0726072b052b2a1b071a05172a02170712072b571a5b0a5a1b2a072b2a1a051217072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_17_gram237_run0 : Option (Grid 12) := box30328_17_gram237_run0Rows.map Grid.ofRows
private theorem box30328_17_gram237_run0_eq : (box30328_17_gram236_left.bind (run row30328Orientation.signs 32 0x61a9a672a1729172617272b1b27171b061b072a0a670b170217097a692a6a2b572b571a5a672a0726072b052b271b071a051a1b071b072a02170712072b571a5a072b052a051a1b0b2a072a072b5a072b062b071a051a1b0b2a072a072b571a5a1b2a0726072b052b2a1b071a05172a02170712072b571a5b0a5a1b2a072b2a1a051217072b5a1b5b2a571a5ba75)) = box30328_17_gram237_run0 := by decide +kernel

private def box30328_17_gram237_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram237_run0.bind (run row30328Orientation.signs 32 0x61a9a672a1729172617272b1b27171b061b072a0a670b170217097a692a6a2b572b571a5a672a0726072b052b271b071a051a1b071b072a02170712072b571a5a072b052a051a1b0b2a072a072b5))).map Grid.toRows)
private def box30328_17_gram237_run32 : Option (Grid 12) := box30328_17_gram237_run32Rows.map Grid.ofRows
private theorem box30328_17_gram237_run32_eq : (box30328_17_gram237_run0.bind (run row30328Orientation.signs 32 0x61a9a672a1729172617272b1b27171b061b072a0a670b170217097a692a6a2b572b571a5a672a0726072b052b271b071a051a1b071b072a02170712072b571a5a072b052a051a1b0b2a072a072b5)) = box30328_17_gram237_run32 := by decide +kernel

private def box30328_17_gram237_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram237_run32.bind (run row30328Orientation.signs 7 0x61a9a672a1729172617272b1b271))).map Grid.toRows)
private def box30328_17_gram237_run64 : Option (Grid 12) := box30328_17_gram237_run64Rows.map Grid.ofRows
private theorem box30328_17_gram237_run64_eq : (box30328_17_gram237_run32.bind (run row30328Orientation.signs 7 0x61a9a672a1729172617272b1b271)) = box30328_17_gram237_run64 := by decide +kernel

private theorem box30328_17_gram237_run : box30328_17_gram236_left.bind (run row30328Orientation.signs 71 0x61a9a672a1729172617272b1b27171b061b072a0a670b170217097a692a6a2b572b571a5a672a0726072b052b271b071a051a1b071b072a02170712072b571a5a072b052a051a1b0b2a072a072b5a072b062b071a051a1b0b2a072a072b571a5a1b2a0726072b052b2a1b071a05172a02170712072b571a5b0a5a1b2a072b2a1a051217072b5a1b5b2a571a5ba75) = box30328_17_gram237_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0x61a9a672a1729172617272b1b27171b061b072a0a670b170217097a692a6a2b572b571a5a672a0726072b052b271b071a051a1b071b072a02170712072b571a5a072b052a051a1b0b2a072a072b5a072b062b071a051a1b0b2a072a072b571a5a1b2a0726072b052b2a1b071a05172a02170712072b571a5b0a5a1b2a072b2a1a051217072b5a1b5b2a571a5ba75 box30328_17_gram237_run0_eq (run_from_eq row30328Orientation.signs 32 7 0x61a9a672a1729172617272b1b27171b061b072a0a670b170217097a692a6a2b572b571a5a672a0726072b052b271b071a051a1b071b072a02170712072b571a5a072b052a051a1b0b2a072a072b5 box30328_17_gram237_run32_eq (box30328_17_gram237_run64_eq))

def box30328_17_gram237 : Tree 12 := .close 71 0x61a9a672a1729172617272b1b27171b061b072a0a670b170217097a692a6a2b572b571a5a672a0726072b052b271b071a051a1b071b072a02170712072b571a5a072b052a051a1b0b2a072a072b5a072b062b071a051a1b0b2a072a072b571a5a1b2a0726072b052b2a1b071a05172a02170712072b571a5b0a5a1b2a072b2a1a051217072b5a1b5b2a571a5ba75
private theorem box30328_17_gram237_checked : box30328_17_gram237.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram236_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram237_run (by decide +kernel)

private def box30328_17_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram236_right.bind (run row30328Orientation.signs 17 0x502121707250715072b571a5a152b251217072b571a5a152b2512170712072b571a5))).map Grid.toRows)
private def box30328_17_gram238_run0 : Option (Grid 12) := box30328_17_gram238_run0Rows.map Grid.ofRows
private theorem box30328_17_gram238_run0_eq : (box30328_17_gram236_right.bind (run row30328Orientation.signs 17 0x502121707250715072b571a5a152b251217072b571a5a152b2512170712072b571a5)) = box30328_17_gram238_run0 := by decide +kernel

private theorem box30328_17_gram238_run : box30328_17_gram236_right.bind (run row30328Orientation.signs 17 0x502121707250715072b571a5a152b251217072b571a5a152b2512170712072b571a5) = box30328_17_gram238_run0 :=
  box30328_17_gram238_run0_eq

def box30328_17_gram238 : Tree 12 := .close 17 0x502121707250715072b571a5a152b251217072b571a5a152b2512170712072b571a5
private theorem box30328_17_gram238_checked : box30328_17_gram238.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram236_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram238_run (by decide +kernel)

def box30328_17_gram236 : Tree 12 := .split 0 0x0 5 7 (-142641634079700) box30328_17_gram237 box30328_17_gram238
private theorem box30328_17_gram236_checked : box30328_17_gram236.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram235_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram236_run box30328_17_gram236_left_eq box30328_17_gram236_right_eq box30328_17_gram237_checked box30328_17_gram238_checked

private theorem box30328_17_gram239_run : box30328_17_gram235_right.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram235_right :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram235_right

private def box30328_17_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram235_right 0 0 5 7 (-142641634079700) false).map Grid.toRows)
private def box30328_17_gram239_left : Option (Grid 12) := box30328_17_gram239_leftRows.map Grid.ofRows
private theorem box30328_17_gram239_left_eq : splitChild? row30328Orientation.signs box30328_17_gram235_right 0 0 5 7 (-142641634079700) false = box30328_17_gram239_left := by decide +kernel

private def box30328_17_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram235_right 0 0 5 7 (-142641634079700) true).map Grid.toRows)
private def box30328_17_gram239_right : Option (Grid 12) := box30328_17_gram239_rightRows.map Grid.ofRows
private theorem box30328_17_gram239_right_eq : splitChild? row30328Orientation.signs box30328_17_gram235_right 0 0 5 7 (-142641634079700) true = box30328_17_gram239_right := by decide +kernel

private def box30328_17_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram239_left.bind (run row30328Orientation.signs 3 0x6120a1b5ba75))).map Grid.toRows)
private def box30328_17_gram240_run0 : Option (Grid 12) := box30328_17_gram240_run0Rows.map Grid.ofRows
private theorem box30328_17_gram240_run0_eq : (box30328_17_gram239_left.bind (run row30328Orientation.signs 3 0x6120a1b5ba75)) = box30328_17_gram240_run0 := by decide +kernel

private theorem box30328_17_gram240_run : box30328_17_gram239_left.bind (run row30328Orientation.signs 3 0x6120a1b5ba75) = box30328_17_gram240_run0 :=
  box30328_17_gram240_run0_eq

private def box30328_17_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram240_run0 0 0 0 5 (195591629543831) false).map Grid.toRows)
private def box30328_17_gram240_left : Option (Grid 12) := box30328_17_gram240_leftRows.map Grid.ofRows
private theorem box30328_17_gram240_left_eq : splitChild? row30328Orientation.signs box30328_17_gram240_run0 0 0 0 5 (195591629543831) false = box30328_17_gram240_left := by decide +kernel

private def box30328_17_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram240_run0 0 0 0 5 (195591629543831) true).map Grid.toRows)
private def box30328_17_gram240_right : Option (Grid 12) := box30328_17_gram240_rightRows.map Grid.ofRows
private theorem box30328_17_gram240_right_eq : splitChild? row30328Orientation.signs box30328_17_gram240_run0 0 0 0 5 (195591629543831) true = box30328_17_gram240_right := by decide +kernel

private def box30328_17_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram240_left.bind (run row30328Orientation.signs 32 0x7631316076306130631061a963b831b7b1a58653a6726572a1729172607271b072a0a670b3706370b310531063b831b7a2b5867397a2a0726072b052b271b071a051a1b071b072a06370b310a2b5b1a5876565726372a17261723172a0726072b052b271b071a051a1b071b0327021706520721072b571a5a172a0726072b052b271b071a051a1b07120721072b5a0b571a5b0a5a152b052b251a0512150))).map Grid.toRows)
private def box30328_17_gram241_run0 : Option (Grid 12) := box30328_17_gram241_run0Rows.map Grid.ofRows
private theorem box30328_17_gram241_run0_eq : (box30328_17_gram240_left.bind (run row30328Orientation.signs 32 0x7631316076306130631061a963b831b7b1a58653a6726572a1729172607271b072a0a670b3706370b310531063b831b7a2b5867397a2a0726072b052b271b071a051a1b071b072a06370b310a2b5b1a5876565726372a17261723172a0726072b052b271b071a051a1b071b0327021706520721072b571a5a172a0726072b052b271b071a051a1b07120721072b5a0b571a5b0a5a152b052b251a0512150)) = box30328_17_gram241_run0 := by decide +kernel

private def box30328_17_gram241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram241_run0.bind (run row30328Orientation.signs 32 0x7631316076306130631061a963b831b7b1a58653a6726572a1729172607271b072a0a670b3706370b310531063b831b7a2b5867397a2a0726072b052b271b071a051a1b071b072a06370b310a2b5b1a5876565726372a17261723172a072))).map Grid.toRows)
private def box30328_17_gram241_run32 : Option (Grid 12) := box30328_17_gram241_run32Rows.map Grid.ofRows
private theorem box30328_17_gram241_run32_eq : (box30328_17_gram241_run0.bind (run row30328Orientation.signs 32 0x7631316076306130631061a963b831b7b1a58653a6726572a1729172607271b072a0a670b3706370b310531063b831b7a2b5867397a2a0726072b052b271b071a051a1b071b072a06370b310a2b5b1a5876565726372a17261723172a072)) = box30328_17_gram241_run32 := by decide +kernel

private def box30328_17_gram241_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram241_run32.bind (run row30328Orientation.signs 15 0x7631316076306130631061a963b831b7b1a58653a6726572a17291726072))).map Grid.toRows)
private def box30328_17_gram241_run64 : Option (Grid 12) := box30328_17_gram241_run64Rows.map Grid.ofRows
private theorem box30328_17_gram241_run64_eq : (box30328_17_gram241_run32.bind (run row30328Orientation.signs 15 0x7631316076306130631061a963b831b7b1a58653a6726572a17291726072)) = box30328_17_gram241_run64 := by decide +kernel

private theorem box30328_17_gram241_run : box30328_17_gram240_left.bind (run row30328Orientation.signs 79 0x7631316076306130631061a963b831b7b1a58653a6726572a1729172607271b072a0a670b3706370b310531063b831b7a2b5867397a2a0726072b052b271b071a051a1b071b072a06370b310a2b5b1a5876565726372a17261723172a0726072b052b271b071a051a1b071b0327021706520721072b571a5a172a0726072b052b271b071a051a1b07120721072b5a0b571a5b0a5a152b052b251a0512150) = box30328_17_gram241_run64 :=
  run_from_eq row30328Orientation.signs 32 47 0x7631316076306130631061a963b831b7b1a58653a6726572a1729172607271b072a0a670b3706370b310531063b831b7a2b5867397a2a0726072b052b271b071a051a1b071b072a06370b310a2b5b1a5876565726372a17261723172a0726072b052b271b071a051a1b071b0327021706520721072b571a5a172a0726072b052b271b071a051a1b07120721072b5a0b571a5b0a5a152b052b251a0512150 box30328_17_gram241_run0_eq (run_from_eq row30328Orientation.signs 32 15 0x7631316076306130631061a963b831b7b1a58653a6726572a1729172607271b072a0a670b3706370b310531063b831b7a2b5867397a2a0726072b052b271b071a051a1b071b072a06370b310a2b5b1a5876565726372a17261723172a072 box30328_17_gram241_run32_eq (box30328_17_gram241_run64_eq))

def box30328_17_gram241 : Tree 12 := .close 79 0x7631316076306130631061a963b831b7b1a58653a6726572a1729172607271b072a0a670b3706370b310531063b831b7a2b5867397a2a0726072b052b271b071a051a1b071b072a06370b310a2b5b1a5876565726372a17261723172a0726072b052b271b071a051a1b071b0327021706520721072b571a5a172a0726072b052b271b071a051a1b07120721072b5a0b571a5b0a5a152b052b251a0512150
private theorem box30328_17_gram241_checked : box30328_17_gram241.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram240_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram241_run (by decide +kernel)

private def box30328_17_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram240_right.bind (run row30328Orientation.signs 32 0x63b8a8b782b692a6a2b5b1a5876586738073a85397a2a6726572a1723172a0726072b052b271b071a051ba2171b072a0637032706520b310531063b892a6a2b5b1a587658673a6726572a1723172a0726072b052b271b071a051ba21a1b071b072a0637032706520b31063b8a2b5b1a587653172a0726072b052b271b071a051ba21a1b071b072a0a2b5b1a5a172a072b052b271b071a051ba21a1b071b072a032706520a2b5b1a58673a0726072b052b271b071a051ba21a1b071b072a06370b31063b8b3a7a2b5b1a586733172a0726072b052b271b071a051ba21a1b071b072a063703270b310a2b5b1a587656372a1723172a072b052b071a051ba21a1b071b0b2a072a0a37032706520a2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5b052b071a051ba21a1b071b0b2a0a072b052b271b071a051a1b07120721072b5a0b571a5a172b052b271b071a0517120721072b571a5b0a5a152b2512150))).map Grid.toRows)
private def box30328_17_gram242_run0 : Option (Grid 12) := box30328_17_gram242_run0Rows.map Grid.ofRows
private theorem box30328_17_gram242_run0_eq : (box30328_17_gram240_right.bind (run row30328Orientation.signs 32 0x63b8a8b782b692a6a2b5b1a5876586738073a85397a2a6726572a1723172a0726072b052b271b071a051ba2171b072a0637032706520b310531063b892a6a2b5b1a587658673a6726572a1723172a0726072b052b271b071a051ba21a1b071b072a0637032706520b31063b8a2b5b1a587653172a0726072b052b271b071a051ba21a1b071b072a0a2b5b1a5a172a072b052b271b071a051ba21a1b071b072a032706520a2b5b1a58673a0726072b052b271b071a051ba21a1b071b072a06370b31063b8b3a7a2b5b1a586733172a0726072b052b271b071a051ba21a1b071b072a063703270b310a2b5b1a587656372a1723172a072b052b071a051ba21a1b071b0b2a072a0a37032706520a2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5b052b071a051ba21a1b071b0b2a0a072b052b271b071a051a1b07120721072b5a0b571a5a172b052b271b071a0517120721072b571a5b0a5a152b2512150)) = box30328_17_gram242_run0 := by decide +kernel

private def box30328_17_gram242_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram242_run0.bind (run row30328Orientation.signs 32 0x63b8a8b782b692a6a2b5b1a5876586738073a85397a2a6726572a1723172a0726072b052b271b071a051ba2171b072a0637032706520b310531063b892a6a2b5b1a587658673a6726572a1723172a0726072b052b271b071a051ba21a1b071b072a0637032706520b31063b8a2b5b1a587653172a0726072b052b271b071a051ba21a1b071b072a0a2b5b1a5a172a072b052b271b071a051ba21a1b071b072a032706520a2b5b1a58673a0726072b052b271b071a051ba21a1b071b072a06370b31063b8b3a7a2b5b1a586733172a0726072b052b271b071a051ba21a1b071b072a063703270b310a2b5b1a587656372a1723172a072b052b071a051ba21a1b071b0b2a072a0a37032706520a2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5))).map Grid.toRows)
private def box30328_17_gram242_run32 : Option (Grid 12) := box30328_17_gram242_run32Rows.map Grid.ofRows
private theorem box30328_17_gram242_run32_eq : (box30328_17_gram242_run0.bind (run row30328Orientation.signs 32 0x63b8a8b782b692a6a2b5b1a5876586738073a85397a2a6726572a1723172a0726072b052b271b071a051ba2171b072a0637032706520b310531063b892a6a2b5b1a587658673a6726572a1723172a0726072b052b271b071a051ba21a1b071b072a0637032706520b31063b8a2b5b1a587653172a0726072b052b271b071a051ba21a1b071b072a0a2b5b1a5a172a072b052b271b071a051ba21a1b071b072a032706520a2b5b1a58673a0726072b052b271b071a051ba21a1b071b072a06370b31063b8b3a7a2b5b1a586733172a0726072b052b271b071a051ba21a1b071b072a063703270b310a2b5b1a587656372a1723172a072b052b071a051ba21a1b071b0b2a072a0a37032706520a2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5)) = box30328_17_gram242_run32 := by decide +kernel

private def box30328_17_gram242_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram242_run32.bind (run row30328Orientation.signs 32 0x63b8a8b782b692a6a2b5b1a5876586738073a85397a2a6726572a1723172a0726072b052b271b071a051ba2171b072a0637032706520b310531063b892a6a2b5b1a587658673a6726572a1723172a0726072b052b271b071a051ba21a1b071b072a0637032706520b31063b8a2b5b1a587653172a0726072b052b271b071a051ba21a1b071b072a0a2b5b1a5a172a072b052b271b071a051ba21a1b071b072a032706520a2b5b1a58673a0726072b052b271b071a051ba21a1b071b072a06370b31063b8b3a7a2b5b1a586733172a0726072b052b271b071a051ba21a1b071b072a063703270))).map Grid.toRows)
private def box30328_17_gram242_run64 : Option (Grid 12) := box30328_17_gram242_run64Rows.map Grid.ofRows
private theorem box30328_17_gram242_run64_eq : (box30328_17_gram242_run32.bind (run row30328Orientation.signs 32 0x63b8a8b782b692a6a2b5b1a5876586738073a85397a2a6726572a1723172a0726072b052b271b071a051ba2171b072a0637032706520b310531063b892a6a2b5b1a587658673a6726572a1723172a0726072b052b271b071a051ba21a1b071b072a0637032706520b31063b8a2b5b1a587653172a0726072b052b271b071a051ba21a1b071b072a0a2b5b1a5a172a072b052b271b071a051ba21a1b071b072a032706520a2b5b1a58673a0726072b052b271b071a051ba21a1b071b072a06370b31063b8b3a7a2b5b1a586733172a0726072b052b271b071a051ba21a1b071b072a063703270)) = box30328_17_gram242_run64 := by decide +kernel

private def box30328_17_gram242_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram242_run64.bind (run row30328Orientation.signs 32 0x63b8a8b782b692a6a2b5b1a5876586738073a85397a2a6726572a1723172a0726072b052b271b071a051ba2171b072a0637032706520b310531063b892a6a2b5b1a587658673a6726572a1723172a0726072b052b271b071a051ba21a1b071b072a0637032706520b31063b8a2b5b1a587653172a0726072b052b271b071a051ba21a1b071b072a0a2b5b1a5a172a072b052b271b071a051ba21a1b071b072a032706520a2b5))).map Grid.toRows)
private def box30328_17_gram242_run96 : Option (Grid 12) := box30328_17_gram242_run96Rows.map Grid.ofRows
private theorem box30328_17_gram242_run96_eq : (box30328_17_gram242_run64.bind (run row30328Orientation.signs 32 0x63b8a8b782b692a6a2b5b1a5876586738073a85397a2a6726572a1723172a0726072b052b271b071a051ba2171b072a0637032706520b310531063b892a6a2b5b1a587658673a6726572a1723172a0726072b052b271b071a051ba21a1b071b072a0637032706520b31063b8a2b5b1a587653172a0726072b052b271b071a051ba21a1b071b072a0a2b5b1a5a172a072b052b271b071a051ba21a1b071b072a032706520a2b5)) = box30328_17_gram242_run96 := by decide +kernel

private def box30328_17_gram242_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram242_run96.bind (run row30328Orientation.signs 32 0x63b8a8b782b692a6a2b5b1a5876586738073a85397a2a6726572a1723172a0726072b052b271b071a051ba2171b072a0637032706520b310531063b892a6a2b5b1a587658673a6726572a1723172a0726072b052b271b071a051ba21a1b071b072a063703270))).map Grid.toRows)
private def box30328_17_gram242_run128 : Option (Grid 12) := box30328_17_gram242_run128Rows.map Grid.ofRows
private theorem box30328_17_gram242_run128_eq : (box30328_17_gram242_run96.bind (run row30328Orientation.signs 32 0x63b8a8b782b692a6a2b5b1a5876586738073a85397a2a6726572a1723172a0726072b052b271b071a051ba2171b072a0637032706520b310531063b892a6a2b5b1a587658673a6726572a1723172a0726072b052b271b071a051ba21a1b071b072a063703270)) = box30328_17_gram242_run128 := by decide +kernel

private def box30328_17_gram242_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram242_run128.bind (run row30328Orientation.signs 19 0x63b8a8b782b692a6a2b5b1a5876586738073a85397a2a6726572a1723172a0726072b052b271))).map Grid.toRows)
private def box30328_17_gram242_run160 : Option (Grid 12) := box30328_17_gram242_run160Rows.map Grid.ofRows
private theorem box30328_17_gram242_run160_eq : (box30328_17_gram242_run128.bind (run row30328Orientation.signs 19 0x63b8a8b782b692a6a2b5b1a5876586738073a85397a2a6726572a1723172a0726072b052b271)) = box30328_17_gram242_run160 := by decide +kernel

private theorem box30328_17_gram242_run : box30328_17_gram240_right.bind (run row30328Orientation.signs 179 0x63b8a8b782b692a6a2b5b1a5876586738073a85397a2a6726572a1723172a0726072b052b271b071a051ba2171b072a0637032706520b310531063b892a6a2b5b1a587658673a6726572a1723172a0726072b052b271b071a051ba21a1b071b072a0637032706520b31063b8a2b5b1a587653172a0726072b052b271b071a051ba21a1b071b072a0a2b5b1a5a172a072b052b271b071a051ba21a1b071b072a032706520a2b5b1a58673a0726072b052b271b071a051ba21a1b071b072a06370b31063b8b3a7a2b5b1a586733172a0726072b052b271b071a051ba21a1b071b072a063703270b310a2b5b1a587656372a1723172a072b052b071a051ba21a1b071b0b2a072a0a37032706520a2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5b052b071a051ba21a1b071b0b2a0a072b052b271b071a051a1b07120721072b5a0b571a5a172b052b271b071a0517120721072b571a5b0a5a152b2512150) = box30328_17_gram242_run160 :=
  run_from_eq row30328Orientation.signs 32 147 0x63b8a8b782b692a6a2b5b1a5876586738073a85397a2a6726572a1723172a0726072b052b271b071a051ba2171b072a0637032706520b310531063b892a6a2b5b1a587658673a6726572a1723172a0726072b052b271b071a051ba21a1b071b072a0637032706520b31063b8a2b5b1a587653172a0726072b052b271b071a051ba21a1b071b072a0a2b5b1a5a172a072b052b271b071a051ba21a1b071b072a032706520a2b5b1a58673a0726072b052b271b071a051ba21a1b071b072a06370b31063b8b3a7a2b5b1a586733172a0726072b052b271b071a051ba21a1b071b072a063703270b310a2b5b1a587656372a1723172a072b052b071a051ba21a1b071b0b2a072a0a37032706520a2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5b052b071a051ba21a1b071b0b2a0a072b052b271b071a051a1b07120721072b5a0b571a5a172b052b271b071a0517120721072b571a5b0a5a152b2512150 box30328_17_gram242_run0_eq (run_from_eq row30328Orientation.signs 32 115 0x63b8a8b782b692a6a2b5b1a5876586738073a85397a2a6726572a1723172a0726072b052b271b071a051ba2171b072a0637032706520b310531063b892a6a2b5b1a587658673a6726572a1723172a0726072b052b271b071a051ba21a1b071b072a0637032706520b31063b8a2b5b1a587653172a0726072b052b271b071a051ba21a1b071b072a0a2b5b1a5a172a072b052b271b071a051ba21a1b071b072a032706520a2b5b1a58673a0726072b052b271b071a051ba21a1b071b072a06370b31063b8b3a7a2b5b1a586733172a0726072b052b271b071a051ba21a1b071b072a063703270b310a2b5b1a587656372a1723172a072b052b071a051ba21a1b071b0b2a072a0a37032706520a2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5 box30328_17_gram242_run32_eq (run_from_eq row30328Orientation.signs 32 83 0x63b8a8b782b692a6a2b5b1a5876586738073a85397a2a6726572a1723172a0726072b052b271b071a051ba2171b072a0637032706520b310531063b892a6a2b5b1a587658673a6726572a1723172a0726072b052b271b071a051ba21a1b071b072a0637032706520b31063b8a2b5b1a587653172a0726072b052b271b071a051ba21a1b071b072a0a2b5b1a5a172a072b052b271b071a051ba21a1b071b072a032706520a2b5b1a58673a0726072b052b271b071a051ba21a1b071b072a06370b31063b8b3a7a2b5b1a586733172a0726072b052b271b071a051ba21a1b071b072a063703270 box30328_17_gram242_run64_eq (run_from_eq row30328Orientation.signs 32 51 0x63b8a8b782b692a6a2b5b1a5876586738073a85397a2a6726572a1723172a0726072b052b271b071a051ba2171b072a0637032706520b310531063b892a6a2b5b1a587658673a6726572a1723172a0726072b052b271b071a051ba21a1b071b072a0637032706520b31063b8a2b5b1a587653172a0726072b052b271b071a051ba21a1b071b072a0a2b5b1a5a172a072b052b271b071a051ba21a1b071b072a032706520a2b5 box30328_17_gram242_run96_eq (run_from_eq row30328Orientation.signs 32 19 0x63b8a8b782b692a6a2b5b1a5876586738073a85397a2a6726572a1723172a0726072b052b271b071a051ba2171b072a0637032706520b310531063b892a6a2b5b1a587658673a6726572a1723172a0726072b052b271b071a051ba21a1b071b072a063703270 box30328_17_gram242_run128_eq (box30328_17_gram242_run160_eq)))))

private def box30328_17_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram242_run160 0 0 0 7 (57337508458918) false).map Grid.toRows)
private def box30328_17_gram242_left : Option (Grid 12) := box30328_17_gram242_leftRows.map Grid.ofRows
private theorem box30328_17_gram242_left_eq : splitChild? row30328Orientation.signs box30328_17_gram242_run160 0 0 0 7 (57337508458918) false = box30328_17_gram242_left := by decide +kernel

private def box30328_17_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram242_run160 0 0 0 7 (57337508458918) true).map Grid.toRows)
private def box30328_17_gram242_right : Option (Grid 12) := box30328_17_gram242_rightRows.map Grid.ofRows
private theorem box30328_17_gram242_right_eq : splitChild? row30328Orientation.signs box30328_17_gram242_run160 0 0 0 7 (57337508458918) true = box30328_17_gram242_right := by decide +kernel

private def box30328_17_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram242_left.bind (run row30328Orientation.signs 17 0xb062b0716071b261716061a9b1a5a672a17291726072ba2171b072a0a67061702170))).map Grid.toRows)
private def box30328_17_gram243_run0 : Option (Grid 12) := box30328_17_gram243_run0Rows.map Grid.ofRows
private theorem box30328_17_gram243_run0_eq : (box30328_17_gram242_left.bind (run row30328Orientation.signs 17 0xb062b0716071b261716061a9b1a5a672a17291726072ba2171b072a0a67061702170)) = box30328_17_gram243_run0 := by decide +kernel

private theorem box30328_17_gram243_run : box30328_17_gram242_left.bind (run row30328Orientation.signs 17 0xb062b0716071b261716061a9b1a5a672a17291726072ba2171b072a0a67061702170) = box30328_17_gram243_run0 :=
  box30328_17_gram243_run0_eq

def box30328_17_gram243 : Tree 12 := .close 17 0xb062b0716071b261716061a9b1a5a672a17291726072ba2171b072a0a67061702170
private theorem box30328_17_gram243_checked : box30328_17_gram243.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram242_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram243_run (by decide +kernel)

private def box30328_17_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram242_right.bind (run row30328Orientation.signs 32 0x863131608130631061a963b881949184867380a29872a672a1729172817261726072a8328732a05187b071b082a072a06370327031708730b31063b882b692a6a2b5819486738073a85397a2b3a280a2a672a372a17291723172a0726072b052a832b271b071a051ba2171b082a072a0a3706370537032703170b3105310))).map Grid.toRows)
private def box30328_17_gram244_run0 : Option (Grid 12) := box30328_17_gram244_run0Rows.map Grid.ofRows
private theorem box30328_17_gram244_run0_eq : (box30328_17_gram242_right.bind (run row30328Orientation.signs 32 0x863131608130631061a963b881949184867380a29872a672a1729172817261726072a8328732a05187b071b082a072a06370327031708730b31063b882b692a6a2b5819486738073a85397a2b3a280a2a672a372a17291723172a0726072b052a832b271b071a051ba2171b082a072a0a3706370537032703170b3105310)) = box30328_17_gram244_run0 := by decide +kernel

private def box30328_17_gram244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram244_run0.bind (run row30328Orientation.signs 31 0x863131608130631061a963b881949184867380a29872a672a1729172817261726072a8328732a05187b071b082a072a06370327031708730b31063b882b6))).map Grid.toRows)
private def box30328_17_gram244_run32 : Option (Grid 12) := box30328_17_gram244_run32Rows.map Grid.ofRows
private theorem box30328_17_gram244_run32_eq : (box30328_17_gram244_run0.bind (run row30328Orientation.signs 31 0x863131608130631061a963b881949184867380a29872a672a1729172817261726072a8328732a05187b071b082a072a06370327031708730b31063b882b6)) = box30328_17_gram244_run32 := by decide +kernel

private theorem box30328_17_gram244_run : box30328_17_gram242_right.bind (run row30328Orientation.signs 63 0x863131608130631061a963b881949184867380a29872a672a1729172817261726072a8328732a05187b071b082a072a06370327031708730b31063b882b692a6a2b5819486738073a85397a2b3a280a2a672a372a17291723172a0726072b052a832b271b071a051ba2171b082a072a0a3706370537032703170b3105310) = box30328_17_gram244_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x863131608130631061a963b881949184867380a29872a672a1729172817261726072a8328732a05187b071b082a072a06370327031708730b31063b882b692a6a2b5819486738073a85397a2b3a280a2a672a372a17291723172a0726072b052a832b271b071a051ba2171b082a072a0a3706370537032703170b3105310 box30328_17_gram244_run0_eq (box30328_17_gram244_run32_eq)

def box30328_17_gram244 : Tree 12 := .close 63 0x863131608130631061a963b881949184867380a29872a672a1729172817261726072a8328732a05187b071b082a072a06370327031708730b31063b882b692a6a2b5819486738073a85397a2b3a280a2a672a372a17291723172a0726072b052a832b271b071a051ba2171b082a072a0a3706370537032703170b3105310
private theorem box30328_17_gram244_checked : box30328_17_gram244.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram242_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram244_run (by decide +kernel)

def box30328_17_gram242 : Tree 12 := .split 179 0x63b8a8b782b692a6a2b5b1a5876586738073a85397a2a6726572a1723172a0726072b052b271b071a051ba2171b072a0637032706520b310531063b892a6a2b5b1a587658673a6726572a1723172a0726072b052b271b071a051ba21a1b071b072a0637032706520b31063b8a2b5b1a587653172a0726072b052b271b071a051ba21a1b071b072a0a2b5b1a5a172a072b052b271b071a051ba21a1b071b072a032706520a2b5b1a58673a0726072b052b271b071a051ba21a1b071b072a06370b31063b8b3a7a2b5b1a586733172a0726072b052b271b071a051ba21a1b071b072a063703270b310a2b5b1a587656372a1723172a072b052b071a051ba21a1b071b0b2a072a0a37032706520a2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5b052b071a051ba21a1b071b0b2a0a072b052b271b071a051a1b07120721072b5a0b571a5a172b052b271b071a0517120721072b571a5b0a5a152b2512150 0 7 (57337508458918) box30328_17_gram243 box30328_17_gram244
private theorem box30328_17_gram242_checked : box30328_17_gram242.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram240_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram242_run box30328_17_gram242_left_eq box30328_17_gram242_right_eq box30328_17_gram243_checked box30328_17_gram244_checked

def box30328_17_gram240 : Tree 12 := .split 3 0x6120a1b5ba75 0 5 (195591629543831) box30328_17_gram241 box30328_17_gram242
private theorem box30328_17_gram240_checked : box30328_17_gram240.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram239_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram240_run box30328_17_gram240_left_eq box30328_17_gram240_right_eq box30328_17_gram241_checked box30328_17_gram242_checked

private def box30328_17_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram239_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_17_gram245_run0 : Option (Grid 12) := box30328_17_gram245_run0Rows.map Grid.ofRows
private theorem box30328_17_gram245_run0_eq : (box30328_17_gram239_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_17_gram245_run0 := by decide +kernel

private theorem box30328_17_gram245_run : box30328_17_gram239_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_17_gram245_run0 :=
  box30328_17_gram245_run0_eq

private def box30328_17_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram245_run0 0 0 0 5 (195591629543831) false).map Grid.toRows)
private def box30328_17_gram245_left : Option (Grid 12) := box30328_17_gram245_leftRows.map Grid.ofRows
private theorem box30328_17_gram245_left_eq : splitChild? row30328Orientation.signs box30328_17_gram245_run0 0 0 0 5 (195591629543831) false = box30328_17_gram245_left := by decide +kernel

private def box30328_17_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram245_run0 0 0 0 5 (195591629543831) true).map Grid.toRows)
private def box30328_17_gram245_right : Option (Grid 12) := box30328_17_gram245_rightRows.map Grid.ofRows
private theorem box30328_17_gram245_right_eq : splitChild? row30328Orientation.signs box30328_17_gram245_run0 0 0 0 5 (195591629543831) true = box30328_17_gram245_right := by decide +kernel

private def box30328_17_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram245_left.bind (run row30328Orientation.signs 21 0x7250721072b570b5b052b271b07121707150b1a571a5a175a1727251712072b571a5b0a5a152b2512150))).map Grid.toRows)
private def box30328_17_gram246_run0 : Option (Grid 12) := box30328_17_gram246_run0Rows.map Grid.ofRows
private theorem box30328_17_gram246_run0_eq : (box30328_17_gram245_left.bind (run row30328Orientation.signs 21 0x7250721072b570b5b052b271b07121707150b1a571a5a175a1727251712072b571a5b0a5a152b2512150)) = box30328_17_gram246_run0 := by decide +kernel

private theorem box30328_17_gram246_run : box30328_17_gram245_left.bind (run row30328Orientation.signs 21 0x7250721072b570b5b052b271b07121707150b1a571a5a175a1727251712072b571a5b0a5a152b2512150) = box30328_17_gram246_run0 :=
  box30328_17_gram246_run0_eq

def box30328_17_gram246 : Tree 12 := .close 21 0x7250721072b570b5b052b271b07121707150b1a571a5a175a1727251712072b571a5b0a5a152b2512150
private theorem box30328_17_gram246_checked : box30328_17_gram246.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram245_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram246_run (by decide +kernel)

private def box30328_17_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram245_right.bind (run row30328Orientation.signs 32 0x918498a298728172a8329271a82182a072a08170873082b681948673807397a280a29172a072a05171b082a06370327063b8a8b782b680b692a6a2b587658673807397a2a6726572a372a172a0726072b052b271b07171b072a06370b31063b892a6a2b5b1a58765b052b271a05172a06520b3106372a1723172a0726072b052b271b071a0513270217071207210a2b572b5b1a571a58675b275a175a6726572b27165207210a1b76072712072b571a5b0a5a152b2512150))).map Grid.toRows)
private def box30328_17_gram247_run0 : Option (Grid 12) := box30328_17_gram247_run0Rows.map Grid.ofRows
private theorem box30328_17_gram247_run0_eq : (box30328_17_gram245_right.bind (run row30328Orientation.signs 32 0x918498a298728172a8329271a82182a072a08170873082b681948673807397a280a29172a072a05171b082a06370327063b8a8b782b680b692a6a2b587658673807397a2a6726572a372a172a0726072b052b271b07171b072a06370b31063b892a6a2b5b1a58765b052b271a05172a06520b3106372a1723172a0726072b052b271b071a0513270217071207210a2b572b5b1a571a58675b275a175a6726572b27165207210a1b76072712072b571a5b0a5a152b2512150)) = box30328_17_gram247_run0 := by decide +kernel

private def box30328_17_gram247_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram247_run0.bind (run row30328Orientation.signs 32 0x918498a298728172a8329271a82182a072a08170873082b681948673807397a280a29172a072a05171b082a06370327063b8a8b782b680b692a6a2b587658673807397a2a6726572a372a172a0726072b052b271b07171b072a06370b31063b892a6a2b5b1a58765b052b271a05172a06520b3106372a172))).map Grid.toRows)
private def box30328_17_gram247_run32 : Option (Grid 12) := box30328_17_gram247_run32Rows.map Grid.ofRows
private theorem box30328_17_gram247_run32_eq : (box30328_17_gram247_run0.bind (run row30328Orientation.signs 32 0x918498a298728172a8329271a82182a072a08170873082b681948673807397a280a29172a072a05171b082a06370327063b8a8b782b680b692a6a2b587658673807397a2a6726572a372a172a0726072b052b271b07171b072a06370b31063b892a6a2b5b1a58765b052b271a05172a06520b3106372a172)) = box30328_17_gram247_run32 := by decide +kernel

private def box30328_17_gram247_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram247_run32.bind (run row30328Orientation.signs 28 0x918498a298728172a8329271a82182a072a08170873082b681948673807397a280a29172a072a05171b082a06370327063b8a8b782b680b6))).map Grid.toRows)
private def box30328_17_gram247_run64 : Option (Grid 12) := box30328_17_gram247_run64Rows.map Grid.ofRows
private theorem box30328_17_gram247_run64_eq : (box30328_17_gram247_run32.bind (run row30328Orientation.signs 28 0x918498a298728172a8329271a82182a072a08170873082b681948673807397a280a29172a072a05171b082a06370327063b8a8b782b680b6)) = box30328_17_gram247_run64 := by decide +kernel

private theorem box30328_17_gram247_run : box30328_17_gram245_right.bind (run row30328Orientation.signs 92 0x918498a298728172a8329271a82182a072a08170873082b681948673807397a280a29172a072a05171b082a06370327063b8a8b782b680b692a6a2b587658673807397a2a6726572a372a172a0726072b052b271b07171b072a06370b31063b892a6a2b5b1a58765b052b271a05172a06520b3106372a1723172a0726072b052b271b071a0513270217071207210a2b572b5b1a571a58675b275a175a6726572b27165207210a1b76072712072b571a5b0a5a152b2512150) = box30328_17_gram247_run64 :=
  run_from_eq row30328Orientation.signs 32 60 0x918498a298728172a8329271a82182a072a08170873082b681948673807397a280a29172a072a05171b082a06370327063b8a8b782b680b692a6a2b587658673807397a2a6726572a372a172a0726072b052b271b07171b072a06370b31063b892a6a2b5b1a58765b052b271a05172a06520b3106372a1723172a0726072b052b271b071a0513270217071207210a2b572b5b1a571a58675b275a175a6726572b27165207210a1b76072712072b571a5b0a5a152b2512150 box30328_17_gram247_run0_eq (run_from_eq row30328Orientation.signs 32 28 0x918498a298728172a8329271a82182a072a08170873082b681948673807397a280a29172a072a05171b082a06370327063b8a8b782b680b692a6a2b587658673807397a2a6726572a372a172a0726072b052b271b07171b072a06370b31063b892a6a2b5b1a58765b052b271a05172a06520b3106372a172 box30328_17_gram247_run32_eq (box30328_17_gram247_run64_eq))

def box30328_17_gram247 : Tree 12 := .close 92 0x918498a298728172a8329271a82182a072a08170873082b681948673807397a280a29172a072a05171b082a06370327063b8a8b782b680b692a6a2b587658673807397a2a6726572a372a172a0726072b052b271b07171b072a06370b31063b892a6a2b5b1a58765b052b271a05172a06520b3106372a1723172a0726072b052b271b071a0513270217071207210a2b572b5b1a571a58675b275a175a6726572b27165207210a1b76072712072b571a5b0a5a152b2512150
private theorem box30328_17_gram247_checked : box30328_17_gram247.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram245_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram247_run (by decide +kernel)

def box30328_17_gram245 : Tree 12 := .split 1 0xba75 0 5 (195591629543831) box30328_17_gram246 box30328_17_gram247
private theorem box30328_17_gram245_checked : box30328_17_gram245.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram239_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram245_run box30328_17_gram245_left_eq box30328_17_gram245_right_eq box30328_17_gram246_checked box30328_17_gram247_checked

def box30328_17_gram239 : Tree 12 := .split 0 0x0 5 7 (-142641634079700) box30328_17_gram240 box30328_17_gram245
private theorem box30328_17_gram239_checked : box30328_17_gram239.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram235_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram239_run box30328_17_gram239_left_eq box30328_17_gram239_right_eq box30328_17_gram240_checked box30328_17_gram245_checked

def box30328_17_gram235 : Tree 12 := .split 3 0xa152b2512150 0 7 (45816331701842) box30328_17_gram236 box30328_17_gram239
private theorem box30328_17_gram235_checked : box30328_17_gram235.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram229_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram235_run box30328_17_gram235_left_eq box30328_17_gram235_right_eq box30328_17_gram236_checked box30328_17_gram239_checked

def box30328_17_gram229 : Tree 12 := .split 0 0x0 0 5 (184070452786755) box30328_17_gram230 box30328_17_gram235
theorem box30328_17_gram229_checked : box30328_17_gram229.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram209_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram229_run box30328_17_gram229_left_eq box30328_17_gram229_right_eq box30328_17_gram230_checked box30328_17_gram235_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
