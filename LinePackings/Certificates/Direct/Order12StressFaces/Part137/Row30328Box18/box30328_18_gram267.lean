module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

/-! # Gram checks for row 30328 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_18_gram267_run : box30328_18_gram266_left.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram266_left :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram266_left

private def box30328_18_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram266_left 0 0 0 5 (184300009580316) false).map Grid.toRows)
private def box30328_18_gram267_left : Option (Grid 12) := box30328_18_gram267_leftRows.map Grid.ofRows
private theorem box30328_18_gram267_left_eq : splitChild? row30328Orientation.signs box30328_18_gram266_left 0 0 0 5 (184300009580316) false = box30328_18_gram267_left := by decide +kernel

private def box30328_18_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram266_left 0 0 0 5 (184300009580316) true).map Grid.toRows)
private def box30328_18_gram267_right : Option (Grid 12) := box30328_18_gram267_rightRows.map Grid.ofRows
private theorem box30328_18_gram267_right_eq : splitChild? row30328Orientation.signs box30328_18_gram266_left 0 0 0 5 (184300009580316) true = box30328_18_gram267_right := by decide +kernel

private def box30328_18_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram267_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_18_gram268_run0 : Option (Grid 12) := box30328_18_gram268_run0Rows.map Grid.ofRows
private theorem box30328_18_gram268_run0_eq : (box30328_18_gram267_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_18_gram268_run0 := by decide +kernel

private theorem box30328_18_gram268_run : box30328_18_gram267_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_18_gram268_run0 :=
  box30328_18_gram268_run0_eq

private def box30328_18_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram268_run0 0 0 0 7 (92309950884086) false).map Grid.toRows)
private def box30328_18_gram268_left : Option (Grid 12) := box30328_18_gram268_leftRows.map Grid.ofRows
private theorem box30328_18_gram268_left_eq : splitChild? row30328Orientation.signs box30328_18_gram268_run0 0 0 0 7 (92309950884086) false = box30328_18_gram268_left := by decide +kernel

private def box30328_18_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram268_run0 0 0 0 7 (92309950884086) true).map Grid.toRows)
private def box30328_18_gram268_right : Option (Grid 12) := box30328_18_gram268_rightRows.map Grid.ofRows
private theorem box30328_18_gram268_right_eq : splitChild? row30328Orientation.signs box30328_18_gram268_run0 0 0 0 7 (92309950884086) true = box30328_18_gram268_right := by decide +kernel

private theorem box30328_18_gram269_run : box30328_18_gram268_left.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram268_left :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram268_left

private def box30328_18_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram268_left 0 0 5 7 (-185923450892641) false).map Grid.toRows)
private def box30328_18_gram269_left : Option (Grid 12) := box30328_18_gram269_leftRows.map Grid.ofRows
private theorem box30328_18_gram269_left_eq : splitChild? row30328Orientation.signs box30328_18_gram268_left 0 0 5 7 (-185923450892641) false = box30328_18_gram269_left := by decide +kernel

private def box30328_18_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram268_left 0 0 5 7 (-185923450892641) true).map Grid.toRows)
private def box30328_18_gram269_right : Option (Grid 12) := box30328_18_gram269_rightRows.map Grid.ofRows
private theorem box30328_18_gram269_right_eq : splitChild? row30328Orientation.signs box30328_18_gram268_left 0 0 5 7 (-185923450892641) true = box30328_18_gram269_right := by decide +kernel

private def box30328_18_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram269_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_18_gram270_run0 : Option (Grid 12) := box30328_18_gram270_run0Rows.map Grid.ofRows
private theorem box30328_18_gram270_run0_eq : (box30328_18_gram269_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_18_gram270_run0 := by decide +kernel

private theorem box30328_18_gram270_run : box30328_18_gram269_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_18_gram270_run0 :=
  box30328_18_gram270_run0_eq

def box30328_18_gram270 : Tree 12 := .close 1 0x7150
private theorem box30328_18_gram270_checked : box30328_18_gram270.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram269_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram270_run (by decide +kernel)

private def box30328_18_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram269_right.bind (run row30328Orientation.signs 25 0x6372327072b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052a051a1b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_18_gram271_run0 : Option (Grid 12) := box30328_18_gram271_run0Rows.map Grid.ofRows
private theorem box30328_18_gram271_run0_eq : (box30328_18_gram269_right.bind (run row30328Orientation.signs 25 0x6372327072b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052a051a1b5b2a5b0a5ba75)) = box30328_18_gram271_run0 := by decide +kernel

private theorem box30328_18_gram271_run : box30328_18_gram269_right.bind (run row30328Orientation.signs 25 0x6372327072b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052a051a1b5b2a5b0a5ba75) = box30328_18_gram271_run0 :=
  box30328_18_gram271_run0_eq

private def box30328_18_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram271_run0 0 0 0 5 (172801252243287) false).map Grid.toRows)
private def box30328_18_gram271_left : Option (Grid 12) := box30328_18_gram271_leftRows.map Grid.ofRows
private theorem box30328_18_gram271_left_eq : splitChild? row30328Orientation.signs box30328_18_gram271_run0 0 0 0 5 (172801252243287) false = box30328_18_gram271_left := by decide +kernel

private def box30328_18_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram271_run0 0 0 0 5 (172801252243287) true).map Grid.toRows)
private def box30328_18_gram271_right : Option (Grid 12) := box30328_18_gram271_rightRows.map Grid.ofRows
private theorem box30328_18_gram271_right_eq : splitChild? row30328Orientation.signs box30328_18_gram271_run0 0 0 0 5 (172801252243287) true = box30328_18_gram271_right := by decide +kernel

private def box30328_18_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram271_left.bind (run row30328Orientation.signs 32 0x6520b3a0b0a5a37231726072b052a051ba21a1b071b0b2a072a032a0a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a370a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_18_gram272_run0 : Option (Grid 12) := box30328_18_gram272_run0Rows.map Grid.ofRows
private theorem box30328_18_gram272_run0_eq : (box30328_18_gram271_left.bind (run row30328Orientation.signs 32 0x6520b3a0b0a5a37231726072b052a051ba21a1b071b0b2a072a032a0a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a370a0b5b0a5b052a0512150)) = box30328_18_gram272_run0 := by decide +kernel

private def box30328_18_gram272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram272_run0.bind (run row30328Orientation.signs 4 0x6520b3a0b0a5a372))).map Grid.toRows)
private def box30328_18_gram272_run32 : Option (Grid 12) := box30328_18_gram272_run32Rows.map Grid.ofRows
private theorem box30328_18_gram272_run32_eq : (box30328_18_gram272_run0.bind (run row30328Orientation.signs 4 0x6520b3a0b0a5a372)) = box30328_18_gram272_run32 := by decide +kernel

private theorem box30328_18_gram272_run : box30328_18_gram271_left.bind (run row30328Orientation.signs 36 0x6520b3a0b0a5a37231726072b052a051ba21a1b071b0b2a072a032a0a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a370a0b5b0a5b052a0512150) = box30328_18_gram272_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x6520b3a0b0a5a37231726072b052a051ba21a1b071b0b2a072a032a0a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a370a0b5b0a5b052a0512150 box30328_18_gram272_run0_eq (box30328_18_gram272_run32_eq)

private def box30328_18_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram272_run32 0 0 0 7 (80811193547057) false).map Grid.toRows)
private def box30328_18_gram272_left : Option (Grid 12) := box30328_18_gram272_leftRows.map Grid.ofRows
private theorem box30328_18_gram272_left_eq : splitChild? row30328Orientation.signs box30328_18_gram272_run32 0 0 0 7 (80811193547057) false = box30328_18_gram272_left := by decide +kernel

private def box30328_18_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram272_run32 0 0 0 7 (80811193547057) true).map Grid.toRows)
private def box30328_18_gram272_right : Option (Grid 12) := box30328_18_gram272_rightRows.map Grid.ofRows
private theorem box30328_18_gram272_right_eq : splitChild? row30328Orientation.signs box30328_18_gram272_run32 0 0 0 7 (80811193547057) true = box30328_18_gram272_right := by decide +kernel

private def box30328_18_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram272_left.bind (run row30328Orientation.signs 24 0x5386638565838653653265b0321063b853b731b78673875371b0b3706370b31053106072b052b271b07171b072a03170))).map Grid.toRows)
private def box30328_18_gram273_run0 : Option (Grid 12) := box30328_18_gram273_run0Rows.map Grid.ofRows
private theorem box30328_18_gram273_run0_eq : (box30328_18_gram272_left.bind (run row30328Orientation.signs 24 0x5386638565838653653265b0321063b853b731b78673875371b0b3706370b31053106072b052b271b07171b072a03170)) = box30328_18_gram273_run0 := by decide +kernel

private theorem box30328_18_gram273_run : box30328_18_gram272_left.bind (run row30328Orientation.signs 24 0x5386638565838653653265b0321063b853b731b78673875371b0b3706370b31053106072b052b271b07171b072a03170) = box30328_18_gram273_run0 :=
  box30328_18_gram273_run0_eq

def box30328_18_gram273 : Tree 12 := .close 24 0x5386638565838653653265b0321063b853b731b78673875371b0b3706370b31053106072b052b271b07171b072a03170
private theorem box30328_18_gram273_checked : box30328_18_gram273.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram272_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram273_run (by decide +kernel)

private def box30328_18_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram272_right.bind (run row30328Orientation.signs 17 0x80738762805282b686538253653263b88673827387535310321053b7b37063703170))).map Grid.toRows)
private def box30328_18_gram274_run0 : Option (Grid 12) := box30328_18_gram274_run0Rows.map Grid.ofRows
private theorem box30328_18_gram274_run0_eq : (box30328_18_gram272_right.bind (run row30328Orientation.signs 17 0x80738762805282b686538253653263b88673827387535310321053b7b37063703170)) = box30328_18_gram274_run0 := by decide +kernel

private theorem box30328_18_gram274_run : box30328_18_gram272_right.bind (run row30328Orientation.signs 17 0x80738762805282b686538253653263b88673827387535310321053b7b37063703170) = box30328_18_gram274_run0 :=
  box30328_18_gram274_run0_eq

def box30328_18_gram274 : Tree 12 := .close 17 0x80738762805282b686538253653263b88673827387535310321053b7b37063703170
private theorem box30328_18_gram274_checked : box30328_18_gram274.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram272_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram274_run (by decide +kernel)

def box30328_18_gram272 : Tree 12 := .split 36 0x6520b3a0b0a5a37231726072b052a051ba21a1b071b0b2a072a032a0a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a370a0b5b0a5b052a0512150 0 7 (80811193547057) box30328_18_gram273 box30328_18_gram274
private theorem box30328_18_gram272_checked : box30328_18_gram272.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram271_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram272_run box30328_18_gram272_left_eq box30328_18_gram272_right_eq box30328_18_gram273_checked box30328_18_gram274_checked

private def box30328_18_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram271_right.bind (run row30328Orientation.signs 32 0xa8b7a2b5b1a5b0a56072b052a051ba2187b0a1b0b2a072a0a2b5a0b5b1a5b0a5b052a051a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a0b5b0a5b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a52150))).map Grid.toRows)
private def box30328_18_gram275_run0 : Option (Grid 12) := box30328_18_gram275_run0Rows.map Grid.ofRows
private theorem box30328_18_gram275_run0_eq : (box30328_18_gram271_right.bind (run row30328Orientation.signs 32 0xa8b7a2b5b1a5b0a56072b052a051ba2187b0a1b0b2a072a0a2b5a0b5b1a5b0a5b052a051a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a0b5b0a5b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a52150)) = box30328_18_gram275_run0 := by decide +kernel

private def box30328_18_gram275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram275_run0.bind (run row30328Orientation.signs 13 0xa8b7a2b5b1a5b0a56072b052a051ba2187b0a1b0b2a072a0a2b5))).map Grid.toRows)
private def box30328_18_gram275_run32 : Option (Grid 12) := box30328_18_gram275_run32Rows.map Grid.ofRows
private theorem box30328_18_gram275_run32_eq : (box30328_18_gram275_run0.bind (run row30328Orientation.signs 13 0xa8b7a2b5b1a5b0a56072b052a051ba2187b0a1b0b2a072a0a2b5)) = box30328_18_gram275_run32 := by decide +kernel

private theorem box30328_18_gram275_run : box30328_18_gram271_right.bind (run row30328Orientation.signs 45 0xa8b7a2b5b1a5b0a56072b052a051ba2187b0a1b0b2a072a0a2b5a0b5b1a5b0a5b052a051a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a0b5b0a5b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a52150) = box30328_18_gram275_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0xa8b7a2b5b1a5b0a56072b052a051ba2187b0a1b0b2a072a0a2b5a0b5b1a5b0a5b052a051a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a0b5b0a5b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a52150 box30328_18_gram275_run0_eq (box30328_18_gram275_run32_eq)

private def box30328_18_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram275_run32 0 0 0 7 (80811193547057) false).map Grid.toRows)
private def box30328_18_gram275_left : Option (Grid 12) := box30328_18_gram275_leftRows.map Grid.ofRows
private theorem box30328_18_gram275_left_eq : splitChild? row30328Orientation.signs box30328_18_gram275_run32 0 0 0 7 (80811193547057) false = box30328_18_gram275_left := by decide +kernel

private def box30328_18_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram275_run32 0 0 0 7 (80811193547057) true).map Grid.toRows)
private def box30328_18_gram275_right : Option (Grid 12) := box30328_18_gram275_rightRows.map Grid.ofRows
private theorem box30328_18_gram275_right_eq : splitChild? row30328Orientation.signs box30328_18_gram275_run32 0 0 0 7 (80811193547057) true = box30328_18_gram275_right := by decide +kernel

private def box30328_18_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram275_left.bind (run row30328Orientation.signs 32 0x65838653538265728532653263707630321063b882b6b3a5867387538253607272a0b37063703170b3105310321063b8a2b58673b3a2a372a0726072b271a051ba21a1b071b082a072a0b37063703270317063b882b6a2b5b1a586738073a8538753b3a2a1723172a0726072b052b271b071a051ba21a1b071b072a032a0b370a37063705370))).map Grid.toRows)
private def box30328_18_gram276_run0 : Option (Grid 12) := box30328_18_gram276_run0Rows.map Grid.ofRows
private theorem box30328_18_gram276_run0_eq : (box30328_18_gram275_left.bind (run row30328Orientation.signs 32 0x65838653538265728532653263707630321063b882b6b3a5867387538253607272a0b37063703170b3105310321063b8a2b58673b3a2a372a0726072b271a051ba21a1b071b082a072a0b37063703270317063b882b6a2b5b1a586738073a8538753b3a2a1723172a0726072b052b271b071a051ba21a1b071b072a032a0b370a37063705370)) = box30328_18_gram276_run0 := by decide +kernel

private def box30328_18_gram276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram276_run0.bind (run row30328Orientation.signs 32 0x65838653538265728532653263707630321063b882b6b3a5867387538253607272a0b37063703170b3105310321063b8a2b58673b3a2a372a0726072b271a051ba21a1b071b0))).map Grid.toRows)
private def box30328_18_gram276_run32 : Option (Grid 12) := box30328_18_gram276_run32Rows.map Grid.ofRows
private theorem box30328_18_gram276_run32_eq : (box30328_18_gram276_run0.bind (run row30328Orientation.signs 32 0x65838653538265728532653263707630321063b882b6b3a5867387538253607272a0b37063703170b3105310321063b8a2b58673b3a2a372a0726072b271a051ba21a1b071b0)) = box30328_18_gram276_run32 := by decide +kernel

private def box30328_18_gram276_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram276_run32.bind (run row30328Orientation.signs 3 0x658386535382))).map Grid.toRows)
private def box30328_18_gram276_run64 : Option (Grid 12) := box30328_18_gram276_run64Rows.map Grid.ofRows
private theorem box30328_18_gram276_run64_eq : (box30328_18_gram276_run32.bind (run row30328Orientation.signs 3 0x658386535382)) = box30328_18_gram276_run64 := by decide +kernel

private theorem box30328_18_gram276_run : box30328_18_gram275_left.bind (run row30328Orientation.signs 67 0x65838653538265728532653263707630321063b882b6b3a5867387538253607272a0b37063703170b3105310321063b8a2b58673b3a2a372a0726072b271a051ba21a1b071b082a072a0b37063703270317063b882b6a2b5b1a586738073a8538753b3a2a1723172a0726072b052b271b071a051ba21a1b071b072a032a0b370a37063705370) = box30328_18_gram276_run64 :=
  run_from_eq row30328Orientation.signs 32 35 0x65838653538265728532653263707630321063b882b6b3a5867387538253607272a0b37063703170b3105310321063b8a2b58673b3a2a372a0726072b271a051ba21a1b071b082a072a0b37063703270317063b882b6a2b5b1a586738073a8538753b3a2a1723172a0726072b052b271b071a051ba21a1b071b072a032a0b370a37063705370 box30328_18_gram276_run0_eq (run_from_eq row30328Orientation.signs 32 3 0x65838653538265728532653263707630321063b882b6b3a5867387538253607272a0b37063703170b3105310321063b8a2b58673b3a2a372a0726072b271a051ba21a1b071b0 box30328_18_gram276_run32_eq (box30328_18_gram276_run64_eq))

def box30328_18_gram276 : Tree 12 := .close 67 0x65838653538265728532653263707630321063b882b6b3a5867387538253607272a0b37063703170b3105310321063b8a2b58673b3a2a372a0726072b271a051ba21a1b071b082a072a0b37063703270317063b882b6a2b5b1a586738073a8538753b3a2a1723172a0726072b052b271b071a051ba21a1b071b072a032a0b370a37063705370
private theorem box30328_18_gram276_checked : box30328_18_gram276.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram275_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram276_run (by decide +kernel)

private def box30328_18_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram275_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_18_gram277_run0 : Option (Grid 12) := box30328_18_gram277_run0Rows.map Grid.ofRows
private theorem box30328_18_gram277_run0_eq : (box30328_18_gram275_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_18_gram277_run0 := by decide +kernel

private theorem box30328_18_gram277_run : box30328_18_gram275_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_18_gram277_run0 :=
  box30328_18_gram277_run0_eq

def box30328_18_gram277 : Tree 12 := .close 1 0x7150
private theorem box30328_18_gram277_checked : box30328_18_gram277.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram275_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram277_run (by decide +kernel)

def box30328_18_gram275 : Tree 12 := .split 45 0xa8b7a2b5b1a5b0a56072b052a051ba2187b0a1b0b2a072a0a2b5a0b5b1a5b0a5b052a051a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a0b5b0a5b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a52150 0 7 (80811193547057) box30328_18_gram276 box30328_18_gram277
private theorem box30328_18_gram275_checked : box30328_18_gram275.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram271_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram275_run box30328_18_gram275_left_eq box30328_18_gram275_right_eq box30328_18_gram276_checked box30328_18_gram277_checked

def box30328_18_gram271 : Tree 12 := .split 25 0x6372327072b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052a051a1b5b2a5b0a5ba75 0 5 (172801252243287) box30328_18_gram272 box30328_18_gram275
private theorem box30328_18_gram271_checked : box30328_18_gram271.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram269_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram271_run box30328_18_gram271_left_eq box30328_18_gram271_right_eq box30328_18_gram272_checked box30328_18_gram275_checked

def box30328_18_gram269 : Tree 12 := .split 0 0x0 5 7 (-185923450892641) box30328_18_gram270 box30328_18_gram271
private theorem box30328_18_gram269_checked : box30328_18_gram269.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram268_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram269_run box30328_18_gram269_left_eq box30328_18_gram269_right_eq box30328_18_gram270_checked box30328_18_gram271_checked

private def box30328_18_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram268_right.bind (run row30328Orientation.signs 7 0xb27171a5a1723270725071507230))).map Grid.toRows)
private def box30328_18_gram278_run0 : Option (Grid 12) := box30328_18_gram278_run0Rows.map Grid.ofRows
private theorem box30328_18_gram278_run0_eq : (box30328_18_gram268_right.bind (run row30328Orientation.signs 7 0xb27171a5a1723270725071507230)) = box30328_18_gram278_run0 := by decide +kernel

private theorem box30328_18_gram278_run : box30328_18_gram268_right.bind (run row30328Orientation.signs 7 0xb27171a5a1723270725071507230) = box30328_18_gram278_run0 :=
  box30328_18_gram278_run0_eq

private def box30328_18_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram278_run0 0 0 5 7 (-185923450892641) false).map Grid.toRows)
private def box30328_18_gram278_left : Option (Grid 12) := box30328_18_gram278_leftRows.map Grid.ofRows
private theorem box30328_18_gram278_left_eq : splitChild? row30328Orientation.signs box30328_18_gram278_run0 0 0 5 7 (-185923450892641) false = box30328_18_gram278_left := by decide +kernel

private def box30328_18_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram278_run0 0 0 5 7 (-185923450892641) true).map Grid.toRows)
private def box30328_18_gram278_right : Option (Grid 12) := box30328_18_gram278_rightRows.map Grid.ofRows
private theorem box30328_18_gram278_right_eq : splitChild? row30328Orientation.signs box30328_18_gram278_run0 0 0 5 7 (-185923450892641) true = box30328_18_gram278_right := by decide +kernel

private def box30328_18_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram278_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_18_gram279_run0 : Option (Grid 12) := box30328_18_gram279_run0Rows.map Grid.ofRows
private theorem box30328_18_gram279_run0_eq : (box30328_18_gram278_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_18_gram279_run0 := by decide +kernel

private theorem box30328_18_gram279_run : box30328_18_gram278_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_18_gram279_run0 :=
  box30328_18_gram279_run0_eq

def box30328_18_gram279 : Tree 12 := .close 1 0x7150
private theorem box30328_18_gram279_checked : box30328_18_gram279.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram278_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram279_run (by decide +kernel)

private def box30328_18_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram278_right.bind (run row30328Orientation.signs 13 0x637282a08230a8b772b5a0b571a5ba75b0758073a85387535370))).map Grid.toRows)
private def box30328_18_gram280_run0 : Option (Grid 12) := box30328_18_gram280_run0Rows.map Grid.ofRows
private theorem box30328_18_gram280_run0_eq : (box30328_18_gram278_right.bind (run row30328Orientation.signs 13 0x637282a08230a8b772b5a0b571a5ba75b0758073a85387535370)) = box30328_18_gram280_run0 := by decide +kernel

private theorem box30328_18_gram280_run : box30328_18_gram278_right.bind (run row30328Orientation.signs 13 0x637282a08230a8b772b5a0b571a5ba75b0758073a85387535370) = box30328_18_gram280_run0 :=
  box30328_18_gram280_run0_eq

private def box30328_18_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram280_run0 0 0 0 7 (103808708221115) false).map Grid.toRows)
private def box30328_18_gram280_left : Option (Grid 12) := box30328_18_gram280_leftRows.map Grid.ofRows
private theorem box30328_18_gram280_left_eq : splitChild? row30328Orientation.signs box30328_18_gram280_run0 0 0 0 7 (103808708221115) false = box30328_18_gram280_left := by decide +kernel

private def box30328_18_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram280_run0 0 0 0 7 (103808708221115) true).map Grid.toRows)
private def box30328_18_gram280_right : Option (Grid 12) := box30328_18_gram280_rightRows.map Grid.ofRows
private theorem box30328_18_gram280_right_eq : splitChild? row30328Orientation.signs box30328_18_gram280_run0 0 0 0 7 (103808708221115) true = box30328_18_gram280_right := by decide +kernel

private def box30328_18_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram280_left.bind (run row30328Orientation.signs 22 0x80738052875082b686538052653263b882b68670657063708073875382536072b352b2715370327072507150))).map Grid.toRows)
private def box30328_18_gram281_run0 : Option (Grid 12) := box30328_18_gram281_run0Rows.map Grid.ofRows
private theorem box30328_18_gram281_run0_eq : (box30328_18_gram280_left.bind (run row30328Orientation.signs 22 0x80738052875082b686538052653263b882b68670657063708073875382536072b352b2715370327072507150)) = box30328_18_gram281_run0 := by decide +kernel

private theorem box30328_18_gram281_run : box30328_18_gram280_left.bind (run row30328Orientation.signs 22 0x80738052875082b686538052653263b882b68670657063708073875382536072b352b2715370327072507150) = box30328_18_gram281_run0 :=
  box30328_18_gram281_run0_eq

def box30328_18_gram281 : Tree 12 := .close 22 0x80738052875082b686538052653263b882b68670657063708073875382536072b352b2715370327072507150
private theorem box30328_18_gram281_checked : box30328_18_gram281.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram280_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram281_run (by decide +kernel)

private def box30328_18_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram280_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_18_gram282_run0 : Option (Grid 12) := box30328_18_gram282_run0Rows.map Grid.ofRows
private theorem box30328_18_gram282_run0_eq : (box30328_18_gram280_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_18_gram282_run0 := by decide +kernel

private theorem box30328_18_gram282_run : box30328_18_gram280_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_18_gram282_run0 :=
  box30328_18_gram282_run0_eq

def box30328_18_gram282 : Tree 12 := .close 1 0x7150
private theorem box30328_18_gram282_checked : box30328_18_gram282.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram280_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram282_run (by decide +kernel)

def box30328_18_gram280 : Tree 12 := .split 13 0x637282a08230a8b772b5a0b571a5ba75b0758073a85387535370 0 7 (103808708221115) box30328_18_gram281 box30328_18_gram282
private theorem box30328_18_gram280_checked : box30328_18_gram280.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram278_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram280_run box30328_18_gram280_left_eq box30328_18_gram280_right_eq box30328_18_gram281_checked box30328_18_gram282_checked

def box30328_18_gram278 : Tree 12 := .split 7 0xb27171a5a1723270725071507230 5 7 (-185923450892641) box30328_18_gram279 box30328_18_gram280
private theorem box30328_18_gram278_checked : box30328_18_gram278.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram268_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram278_run box30328_18_gram278_left_eq box30328_18_gram278_right_eq box30328_18_gram279_checked box30328_18_gram280_checked

def box30328_18_gram268 : Tree 12 := .split 1 0x2150 0 7 (92309950884086) box30328_18_gram269 box30328_18_gram278
private theorem box30328_18_gram268_checked : box30328_18_gram268.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram267_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram268_run box30328_18_gram268_left_eq box30328_18_gram268_right_eq box30328_18_gram269_checked box30328_18_gram278_checked

private def box30328_18_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram267_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_18_gram283_run0 : Option (Grid 12) := box30328_18_gram283_run0Rows.map Grid.ofRows
private theorem box30328_18_gram283_run0_eq : (box30328_18_gram267_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_18_gram283_run0 := by decide +kernel

private theorem box30328_18_gram283_run : box30328_18_gram267_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_18_gram283_run0 :=
  box30328_18_gram283_run0_eq

def box30328_18_gram283 : Tree 12 := .close 1 0x7150
private theorem box30328_18_gram283_checked : box30328_18_gram283.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram267_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram283_run (by decide +kernel)

def box30328_18_gram267 : Tree 12 := .split 0 0x0 0 5 (184300009580316) box30328_18_gram268 box30328_18_gram283
theorem box30328_18_gram267_checked : box30328_18_gram267.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram266_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram267_run box30328_18_gram267_left_eq box30328_18_gram267_right_eq box30328_18_gram268_checked box30328_18_gram283_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
