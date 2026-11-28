module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

/-! # Gram checks for row 30328 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_27_gram428_run : box30328_27_gram416_right.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram416_right :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram416_right

private def box30328_27_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram416_right 0 0 5 7 (-188716769876642) false).map Grid.toRows)
private def box30328_27_gram428_left : Option (Grid 12) := box30328_27_gram428_leftRows.map Grid.ofRows
private theorem box30328_27_gram428_left_eq : splitChild? row30328Orientation.signs box30328_27_gram416_right 0 0 5 7 (-188716769876642) false = box30328_27_gram428_left := by decide +kernel

private def box30328_27_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram416_right 0 0 5 7 (-188716769876642) true).map Grid.toRows)
private def box30328_27_gram428_right : Option (Grid 12) := box30328_27_gram428_rightRows.map Grid.ofRows
private theorem box30328_27_gram428_right_eq : splitChild? row30328Orientation.signs box30328_27_gram416_right 0 0 5 7 (-188716769876642) true = box30328_27_gram428_right := by decide +kernel

private def box30328_27_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram428_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_27_gram429_run0 : Option (Grid 12) := box30328_27_gram429_run0Rows.map Grid.ofRows
private theorem box30328_27_gram429_run0_eq : (box30328_27_gram428_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_27_gram429_run0 := by decide +kernel

private theorem box30328_27_gram429_run : box30328_27_gram428_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_27_gram429_run0 :=
  box30328_27_gram429_run0_eq

def box30328_27_gram429 : Tree 12 := .close 1 0x7150
private theorem box30328_27_gram429_checked : box30328_27_gram429.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram428_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram429_run (by decide +kernel)

private def box30328_27_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram428_right.bind (run row30328Orientation.signs 4 0x72b5b2a571a5ba75))).map Grid.toRows)
private def box30328_27_gram430_run0 : Option (Grid 12) := box30328_27_gram430_run0Rows.map Grid.ofRows
private theorem box30328_27_gram430_run0_eq : (box30328_27_gram428_right.bind (run row30328Orientation.signs 4 0x72b5b2a571a5ba75)) = box30328_27_gram430_run0 := by decide +kernel

private theorem box30328_27_gram430_run : box30328_27_gram428_right.bind (run row30328Orientation.signs 4 0x72b5b2a571a5ba75) = box30328_27_gram430_run0 :=
  box30328_27_gram430_run0_eq

private def box30328_27_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram430_run0 0 0 0 5 (197664367016987) false).map Grid.toRows)
private def box30328_27_gram430_left : Option (Grid 12) := box30328_27_gram430_leftRows.map Grid.ofRows
private theorem box30328_27_gram430_left_eq : splitChild? row30328Orientation.signs box30328_27_gram430_run0 0 0 0 5 (197664367016987) false = box30328_27_gram430_left := by decide +kernel

private def box30328_27_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram430_run0 0 0 0 5 (197664367016987) true).map Grid.toRows)
private def box30328_27_gram430_right : Option (Grid 12) := box30328_27_gram430_rightRows.map Grid.ofRows
private theorem box30328_27_gram430_right_eq : splitChild? row30328Orientation.signs box30328_27_gram430_run0 0 0 0 5 (197664367016987) true = box30328_27_gram430_right := by decide +kernel

private def box30328_27_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram430_left.bind (run row30328Orientation.signs 14 0xa051a1b0a05172b5a0b571a5b0a5a172b052b271a051725071502150))).map Grid.toRows)
private def box30328_27_gram431_run0 : Option (Grid 12) := box30328_27_gram431_run0Rows.map Grid.ofRows
private theorem box30328_27_gram431_run0_eq : (box30328_27_gram430_left.bind (run row30328Orientation.signs 14 0xa051a1b0a05172b5a0b571a5b0a5a172b052b271a051725071502150)) = box30328_27_gram431_run0 := by decide +kernel

private theorem box30328_27_gram431_run : box30328_27_gram430_left.bind (run row30328Orientation.signs 14 0xa051a1b0a05172b5a0b571a5b0a5a172b052b271a051725071502150) = box30328_27_gram431_run0 :=
  box30328_27_gram431_run0_eq

private def box30328_27_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram431_run0 0 0 0 7 (62116941193960) false).map Grid.toRows)
private def box30328_27_gram431_left : Option (Grid 12) := box30328_27_gram431_leftRows.map Grid.ofRows
private theorem box30328_27_gram431_left_eq : splitChild? row30328Orientation.signs box30328_27_gram431_run0 0 0 0 7 (62116941193960) false = box30328_27_gram431_left := by decide +kernel

private def box30328_27_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram431_run0 0 0 0 7 (62116941193960) true).map Grid.toRows)
private def box30328_27_gram431_right : Option (Grid 12) := box30328_27_gram431_rightRows.map Grid.ofRows
private theorem box30328_27_gram431_right_eq : splitChild? row30328Orientation.signs box30328_27_gram431_run0 0 0 0 7 (62116941193960) true = box30328_27_gram431_right := by decide +kernel

private def box30328_27_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram431_left.bind (run row30328Orientation.signs 32 0xa2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a092a6a2b5b1a5a072b052b071a051ba21a6b0a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5b2a0a2b5a6726372a072b052b071a051ba21a1b071b0b2a072a08670327080738753a0726072b052b271b071a051ba21a1b072a053707150))).map Grid.toRows)
private def box30328_27_gram432_run0 : Option (Grid 12) := box30328_27_gram432_run0Rows.map Grid.ofRows
private theorem box30328_27_gram432_run0_eq : (box30328_27_gram431_left.bind (run row30328Orientation.signs 32 0xa2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a092a6a2b5b1a5a072b052b071a051ba21a6b0a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5b2a0a2b5a6726372a072b052b071a051ba21a1b071b0b2a072a08670327080738753a0726072b052b271b071a051ba21a1b072a053707150)) = box30328_27_gram432_run0 := by decide +kernel

private def box30328_27_gram432_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram432_run0.bind (run row30328Orientation.signs 32 0xa2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a092a6a2b5b1a5a072b052b071a051ba21a6b0a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0))).map Grid.toRows)
private def box30328_27_gram432_run32 : Option (Grid 12) := box30328_27_gram432_run32Rows.map Grid.ofRows
private theorem box30328_27_gram432_run32_eq : (box30328_27_gram432_run0.bind (run row30328Orientation.signs 32 0xa2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a092a6a2b5b1a5a072b052b071a051ba21a6b0a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0)) = box30328_27_gram432_run32 := by decide +kernel

private def box30328_27_gram432_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram432_run32.bind (run row30328Orientation.signs 32 0xa2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a092a6))).map Grid.toRows)
private def box30328_27_gram432_run64 : Option (Grid 12) := box30328_27_gram432_run64Rows.map Grid.ofRows
private theorem box30328_27_gram432_run64_eq : (box30328_27_gram432_run32.bind (run row30328Orientation.signs 32 0xa2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a092a6)) = box30328_27_gram432_run64 := by decide +kernel

private def box30328_27_gram432_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram432_run64.bind (run row30328Orientation.signs 14 0xa2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5))).map Grid.toRows)
private def box30328_27_gram432_run96 : Option (Grid 12) := box30328_27_gram432_run96Rows.map Grid.ofRows
private theorem box30328_27_gram432_run96_eq : (box30328_27_gram432_run64.bind (run row30328Orientation.signs 14 0xa2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5)) = box30328_27_gram432_run96 := by decide +kernel

private theorem box30328_27_gram432_run : box30328_27_gram431_left.bind (run row30328Orientation.signs 110 0xa2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a092a6a2b5b1a5a072b052b071a051ba21a6b0a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5b2a0a2b5a6726372a072b052b071a051ba21a1b071b0b2a072a08670327080738753a0726072b052b271b071a051ba21a1b072a053707150) = box30328_27_gram432_run96 :=
  run_from_eq row30328Orientation.signs 32 78 0xa2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a092a6a2b5b1a5a072b052b071a051ba21a6b0a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5b2a0a2b5a6726372a072b052b071a051ba21a1b071b0b2a072a08670327080738753a0726072b052b271b071a051ba21a1b072a053707150 box30328_27_gram432_run0_eq (run_from_eq row30328Orientation.signs 32 46 0xa2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a092a6a2b5b1a5a072b052b071a051ba21a6b0a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0 box30328_27_gram432_run32_eq (run_from_eq row30328Orientation.signs 32 14 0xa2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a092a6 box30328_27_gram432_run64_eq (box30328_27_gram432_run96_eq)))

private def box30328_27_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram432_run96 0 0 5 7 (-178595161897176) false).map Grid.toRows)
private def box30328_27_gram432_left : Option (Grid 12) := box30328_27_gram432_leftRows.map Grid.ofRows
private theorem box30328_27_gram432_left_eq : splitChild? row30328Orientation.signs box30328_27_gram432_run96 0 0 5 7 (-178595161897176) false = box30328_27_gram432_left := by decide +kernel

private def box30328_27_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram432_run96 0 0 5 7 (-178595161897176) true).map Grid.toRows)
private def box30328_27_gram432_right : Option (Grid 12) := box30328_27_gram432_rightRows.map Grid.ofRows
private theorem box30328_27_gram432_right_eq : splitChild? row30328Orientation.signs box30328_27_gram432_run96 0 0 5 7 (-178595161897176) true = box30328_27_gram432_right := by decide +kernel

private def box30328_27_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram432_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_27_gram433_run0 : Option (Grid 12) := box30328_27_gram433_run0Rows.map Grid.ofRows
private theorem box30328_27_gram433_run0_eq : (box30328_27_gram432_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_27_gram433_run0 := by decide +kernel

private theorem box30328_27_gram433_run : box30328_27_gram432_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_27_gram433_run0 :=
  box30328_27_gram433_run0_eq

def box30328_27_gram433 : Tree 12 := .close 1 0x7150
private theorem box30328_27_gram433_checked : box30328_27_gram433.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram432_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram433_run (by decide +kernel)

private def box30328_27_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram432_right.bind (run row30328Orientation.signs 32 0x61848164867387538153538261728732853272613261643172a031607630613063105310321021ba64a961a963b843b882b68653825365b2a67265726172a0726072a451a051a6b0a1b0b2a072a0b370637032703170b31061a963b831b7b3a782b6a2b5b1a521758653b0a2a6726572a3729172a0726072b071a051a6b0a1b071b0b2a072a0b370327063b8b3a792a6a2b572b5a0b5b1a571a5b0a5ba75865397a26572b052a051a6b0a1b0b2a072a0b370a370637053706520))).map Grid.toRows)
private def box30328_27_gram434_run0 : Option (Grid 12) := box30328_27_gram434_run0Rows.map Grid.ofRows
private theorem box30328_27_gram434_run0_eq : (box30328_27_gram432_right.bind (run row30328Orientation.signs 32 0x61848164867387538153538261728732853272613261643172a031607630613063105310321021ba64a961a963b843b882b68653825365b2a67265726172a0726072a451a051a6b0a1b0b2a072a0b370637032703170b31061a963b831b7b3a782b6a2b5b1a521758653b0a2a6726572a3729172a0726072b071a051a6b0a1b071b0b2a072a0b370327063b8b3a792a6a2b572b5a0b5b1a571a5b0a5ba75865397a26572b052a051a6b0a1b0b2a072a0b370a370637053706520)) = box30328_27_gram434_run0 := by decide +kernel

private def box30328_27_gram434_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram434_run0.bind (run row30328Orientation.signs 32 0x61848164867387538153538261728732853272613261643172a031607630613063105310321021ba64a961a963b843b882b68653825365b2a67265726172a0726072a451a051a6b0a1b0b2a072a0b370637032703170b31061a963b831b7b3a782b6a2b5b1a521758653b0a2a6726572a3729172a0726072b071))).map Grid.toRows)
private def box30328_27_gram434_run32 : Option (Grid 12) := box30328_27_gram434_run32Rows.map Grid.ofRows
private theorem box30328_27_gram434_run32_eq : (box30328_27_gram434_run0.bind (run row30328Orientation.signs 32 0x61848164867387538153538261728732853272613261643172a031607630613063105310321021ba64a961a963b843b882b68653825365b2a67265726172a0726072a451a051a6b0a1b0b2a072a0b370637032703170b31061a963b831b7b3a782b6a2b5b1a521758653b0a2a6726572a3729172a0726072b071)) = box30328_27_gram434_run32 := by decide +kernel

private def box30328_27_gram434_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram434_run32.bind (run row30328Orientation.signs 29 0x61848164867387538153538261728732853272613261643172a031607630613063105310321021ba64a961a963b843b882b68653825365b2a672))).map Grid.toRows)
private def box30328_27_gram434_run64 : Option (Grid 12) := box30328_27_gram434_run64Rows.map Grid.ofRows
private theorem box30328_27_gram434_run64_eq : (box30328_27_gram434_run32.bind (run row30328Orientation.signs 29 0x61848164867387538153538261728732853272613261643172a031607630613063105310321021ba64a961a963b843b882b68653825365b2a672)) = box30328_27_gram434_run64 := by decide +kernel

private theorem box30328_27_gram434_run : box30328_27_gram432_right.bind (run row30328Orientation.signs 93 0x61848164867387538153538261728732853272613261643172a031607630613063105310321021ba64a961a963b843b882b68653825365b2a67265726172a0726072a451a051a6b0a1b0b2a072a0b370637032703170b31061a963b831b7b3a782b6a2b5b1a521758653b0a2a6726572a3729172a0726072b071a051a6b0a1b071b0b2a072a0b370327063b8b3a792a6a2b572b5a0b5b1a571a5b0a5ba75865397a26572b052a051a6b0a1b0b2a072a0b370a370637053706520) = box30328_27_gram434_run64 :=
  run_from_eq row30328Orientation.signs 32 61 0x61848164867387538153538261728732853272613261643172a031607630613063105310321021ba64a961a963b843b882b68653825365b2a67265726172a0726072a451a051a6b0a1b0b2a072a0b370637032703170b31061a963b831b7b3a782b6a2b5b1a521758653b0a2a6726572a3729172a0726072b071a051a6b0a1b071b0b2a072a0b370327063b8b3a792a6a2b572b5a0b5b1a571a5b0a5ba75865397a26572b052a051a6b0a1b0b2a072a0b370a370637053706520 box30328_27_gram434_run0_eq (run_from_eq row30328Orientation.signs 32 29 0x61848164867387538153538261728732853272613261643172a031607630613063105310321021ba64a961a963b843b882b68653825365b2a67265726172a0726072a451a051a6b0a1b0b2a072a0b370637032703170b31061a963b831b7b3a782b6a2b5b1a521758653b0a2a6726572a3729172a0726072b071 box30328_27_gram434_run32_eq (box30328_27_gram434_run64_eq))

def box30328_27_gram434 : Tree 12 := .close 93 0x61848164867387538153538261728732853272613261643172a031607630613063105310321021ba64a961a963b843b882b68653825365b2a67265726172a0726072a451a051a6b0a1b0b2a072a0b370637032703170b31061a963b831b7b3a782b6a2b5b1a521758653b0a2a6726572a3729172a0726072b071a051a6b0a1b071b0b2a072a0b370327063b8b3a792a6a2b572b5a0b5b1a571a5b0a5ba75865397a26572b052a051a6b0a1b0b2a072a0b370a370637053706520
private theorem box30328_27_gram434_checked : box30328_27_gram434.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram432_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram434_run (by decide +kernel)

def box30328_27_gram432 : Tree 12 := .split 110 0xa2b5b1a5a0726072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a092a6a2b5b1a5a072b052b071a051ba21a6b0a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5b2a0a2b5a6726372a072b052b071a051ba21a1b071b0b2a072a08670327080738753a0726072b052b271b071a051ba21a1b072a053707150 5 7 (-178595161897176) box30328_27_gram433 box30328_27_gram434
private theorem box30328_27_gram432_checked : box30328_27_gram432.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram431_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram432_run box30328_27_gram432_left_eq box30328_27_gram432_right_eq box30328_27_gram433_checked box30328_27_gram434_checked

private def box30328_27_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram431_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_27_gram435_run0 : Option (Grid 12) := box30328_27_gram435_run0Rows.map Grid.ofRows
private theorem box30328_27_gram435_run0_eq : (box30328_27_gram431_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_27_gram435_run0 := by decide +kernel

private theorem box30328_27_gram435_run : box30328_27_gram431_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_27_gram435_run0 :=
  box30328_27_gram435_run0_eq

def box30328_27_gram435 : Tree 12 := .close 1 0x7150
private theorem box30328_27_gram435_checked : box30328_27_gram435.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram431_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram435_run (by decide +kernel)

def box30328_27_gram431 : Tree 12 := .split 14 0xa051a1b0a05172b5a0b571a5b0a5a172b052b271a051725071502150 0 7 (62116941193960) box30328_27_gram432 box30328_27_gram435
private theorem box30328_27_gram431_checked : box30328_27_gram431.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram430_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram431_run box30328_27_gram431_left_eq box30328_27_gram431_right_eq box30328_27_gram432_checked box30328_27_gram435_checked

private def box30328_27_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram430_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_27_gram436_run0 : Option (Grid 12) := box30328_27_gram436_run0Rows.map Grid.ofRows
private theorem box30328_27_gram436_run0_eq : (box30328_27_gram430_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_27_gram436_run0 := by decide +kernel

private theorem box30328_27_gram436_run : box30328_27_gram430_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_27_gram436_run0 :=
  box30328_27_gram436_run0_eq

def box30328_27_gram436 : Tree 12 := .close 1 0x7150
private theorem box30328_27_gram436_checked : box30328_27_gram436.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram430_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram436_run (by decide +kernel)

def box30328_27_gram430 : Tree 12 := .split 4 0x72b5b2a571a5ba75 0 5 (197664367016987) box30328_27_gram431 box30328_27_gram436
private theorem box30328_27_gram430_checked : box30328_27_gram430.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram428_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram430_run box30328_27_gram430_left_eq box30328_27_gram430_right_eq box30328_27_gram431_checked box30328_27_gram436_checked

def box30328_27_gram428 : Tree 12 := .split 0 0x0 5 7 (-188716769876642) box30328_27_gram429 box30328_27_gram430
theorem box30328_27_gram428_checked : box30328_27_gram428.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram416_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram428_run box30328_27_gram428_left_eq box30328_27_gram428_right_eq box30328_27_gram429_checked box30328_27_gram430_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
