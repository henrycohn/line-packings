module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1037_left.bind (run row17503Orientation.signs 5 0x9031938191a8a28587a1))).map Grid.toRows)
private def box17503_13_gram1038_run0 : Option (Grid 11) := box17503_13_gram1038_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1038_run0_eq : (box17503_13_gram1037_left.bind (run row17503Orientation.signs 5 0x9031938191a8a28587a1)) = box17503_13_gram1038_run0 := by decide +kernel

private theorem box17503_13_gram1038_run : box17503_13_gram1037_left.bind (run row17503Orientation.signs 5 0x9031938191a8a28587a1) = box17503_13_gram1038_run0 :=
  box17503_13_gram1038_run0_eq

private def box17503_13_gram1038_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1038_run0 0 0 1 8 (176191523173517) false).map Grid.toRows)
private def box17503_13_gram1038_left : Option (Grid 11) := box17503_13_gram1038_leftRows.map Grid.ofRows
private theorem box17503_13_gram1038_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1038_run0 0 0 1 8 (176191523173517) false = box17503_13_gram1038_left := by decide +kernel

private def box17503_13_gram1038_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1038_run0 0 0 1 8 (176191523173517) true).map Grid.toRows)
private def box17503_13_gram1038_right : Option (Grid 11) := box17503_13_gram1038_rightRows.map Grid.ofRows
private theorem box17503_13_gram1038_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1038_run0 0 0 1 8 (176191523173517) true = box17503_13_gram1038_right := by decide +kernel

private def box17503_13_gram1039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1038_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_13_gram1039_run0 : Option (Grid 11) := box17503_13_gram1039_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1039_run0_eq : (box17503_13_gram1038_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_13_gram1039_run0 := by decide +kernel

private theorem box17503_13_gram1039_run : box17503_13_gram1038_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_13_gram1039_run0 :=
  box17503_13_gram1039_run0_eq

private def box17503_13_gram1039_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1039_run0 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram1039_left : Option (Grid 11) := box17503_13_gram1039_leftRows.map Grid.ofRows
private theorem box17503_13_gram1039_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1039_run0 0 0 1 10 (113591201807175) false = box17503_13_gram1039_left := by decide +kernel

private def box17503_13_gram1039_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1039_run0 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram1039_right : Option (Grid 11) := box17503_13_gram1039_rightRows.map Grid.ofRows
private theorem box17503_13_gram1039_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1039_run0 0 0 1 10 (113591201807175) true = box17503_13_gram1039_right := by decide +kernel

private def box17503_13_gram1040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1039_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_13_gram1040_run0 : Option (Grid 11) := box17503_13_gram1040_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1040_run0_eq : (box17503_13_gram1039_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_13_gram1040_run0 := by decide +kernel

private theorem box17503_13_gram1040_run : box17503_13_gram1039_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_13_gram1040_run0 :=
  box17503_13_gram1040_run0_eq

private def box17503_13_gram1040_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1040_run0 0 0 8 10 (-138346814106351) false).map Grid.toRows)
private def box17503_13_gram1040_left : Option (Grid 11) := box17503_13_gram1040_leftRows.map Grid.ofRows
private theorem box17503_13_gram1040_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1040_run0 0 0 8 10 (-138346814106351) false = box17503_13_gram1040_left := by decide +kernel

private def box17503_13_gram1040_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1040_run0 0 0 8 10 (-138346814106351) true).map Grid.toRows)
private def box17503_13_gram1040_right : Option (Grid 11) := box17503_13_gram1040_rightRows.map Grid.ofRows
private theorem box17503_13_gram1040_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1040_run0 0 0 8 10 (-138346814106351) true = box17503_13_gram1040_right := by decide +kernel

private def box17503_13_gram1041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1040_left.bind (run row17503Orientation.signs 8 0x619464a961a953a8a371a94195a891a8718387a1))).map Grid.toRows)
private def box17503_13_gram1041_run0 : Option (Grid 11) := box17503_13_gram1041_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1041_run0_eq : (box17503_13_gram1040_left.bind (run row17503Orientation.signs 8 0x619464a961a953a8a371a94195a891a8718387a1)) = box17503_13_gram1041_run0 := by decide +kernel

private def box17503_13_gram1041_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1041_run0.bind (run row17503Orientation.signs 2 0x619464a9))).map Grid.toRows)
private def box17503_13_gram1041_run8 : Option (Grid 11) := box17503_13_gram1041_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1041_run8_eq : (box17503_13_gram1041_run0.bind (run row17503Orientation.signs 2 0x619464a9)) = box17503_13_gram1041_run8 := by decide +kernel

private theorem box17503_13_gram1041_run : box17503_13_gram1040_left.bind (run row17503Orientation.signs 10 0x619464a961a953a8a371a94195a891a8718387a1) = box17503_13_gram1041_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x619464a961a953a8a371a94195a891a8718387a1 box17503_13_gram1041_run0_eq (box17503_13_gram1041_run8_eq)

private def box17503_13_gram1041_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1041_run8 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram1041_left : Option (Grid 11) := box17503_13_gram1041_leftRows.map Grid.ofRows
private theorem box17503_13_gram1041_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1041_run8 0 0 1 8 (164169362333132) false = box17503_13_gram1041_left := by decide +kernel

private def box17503_13_gram1041_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1041_run8 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram1041_right : Option (Grid 11) := box17503_13_gram1041_rightRows.map Grid.ofRows
private theorem box17503_13_gram1041_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1041_run8 0 0 1 8 (164169362333132) true = box17503_13_gram1041_right := by decide +kernel

private def box17503_13_gram1042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1041_left.bind (run row17503Orientation.signs 8 0x7152726121a06120a21061a9a09690766052a671657161206194605275a1657164805198605275a1657121a095a851989543504375a154a1a04140315198a697954397a154a170a197814381867153a851a8519895a3718384a140a1a3819381a08190818031))).map Grid.toRows)
private def box17503_13_gram1042_run0 : Option (Grid 11) := box17503_13_gram1042_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1042_run0_eq : (box17503_13_gram1041_left.bind (run row17503Orientation.signs 8 0x7152726121a06120a21061a9a09690766052a671657161206194605275a1657164805198605275a1657121a095a851989543504375a154a1a04140315198a697954397a154a170a197814381867153a851a8519895a3718384a140a1a3819381a08190818031)) = box17503_13_gram1042_run0 := by decide +kernel

private def box17503_13_gram1042_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1042_run0.bind (run row17503Orientation.signs 8 0x7152726121a06120a21061a9a09690766052a671657161206194605275a1657164805198605275a1657121a095a851989543504375a154a1a04140315198a697954397a154a170a197814381867153a851a8519895a3))).map Grid.toRows)
private def box17503_13_gram1042_run8 : Option (Grid 11) := box17503_13_gram1042_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1042_run8_eq : (box17503_13_gram1042_run0.bind (run row17503Orientation.signs 8 0x7152726121a06120a21061a9a09690766052a671657161206194605275a1657164805198605275a1657121a095a851989543504375a154a1a04140315198a697954397a154a170a197814381867153a851a8519895a3)) = box17503_13_gram1042_run8 := by decide +kernel

private def box17503_13_gram1042_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1042_run8.bind (run row17503Orientation.signs 8 0x7152726121a06120a21061a9a09690766052a671657161206194605275a1657164805198605275a1657121a095a851989543504375a154a1a04140315198a697954397a154a1))).map Grid.toRows)
private def box17503_13_gram1042_run16 : Option (Grid 11) := box17503_13_gram1042_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1042_run16_eq : (box17503_13_gram1042_run8.bind (run row17503Orientation.signs 8 0x7152726121a06120a21061a9a09690766052a671657161206194605275a1657164805198605275a1657121a095a851989543504375a154a1a04140315198a697954397a154a1)) = box17503_13_gram1042_run16 := by decide +kernel

private def box17503_13_gram1042_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1042_run16.bind (run row17503Orientation.signs 8 0x7152726121a06120a21061a9a09690766052a671657161206194605275a1657164805198605275a1657121a095a851989543504375a1))).map Grid.toRows)
private def box17503_13_gram1042_run24 : Option (Grid 11) := box17503_13_gram1042_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1042_run24_eq : (box17503_13_gram1042_run16.bind (run row17503Orientation.signs 8 0x7152726121a06120a21061a9a09690766052a671657161206194605275a1657164805198605275a1657121a095a851989543504375a1)) = box17503_13_gram1042_run24 := by decide +kernel

private def box17503_13_gram1042_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1042_run24.bind (run row17503Orientation.signs 8 0x7152726121a06120a21061a9a09690766052a671657161206194605275a16571648051986052))).map Grid.toRows)
private def box17503_13_gram1042_run32 : Option (Grid 11) := box17503_13_gram1042_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1042_run32_eq : (box17503_13_gram1042_run24.bind (run row17503Orientation.signs 8 0x7152726121a06120a21061a9a09690766052a671657161206194605275a16571648051986052)) = box17503_13_gram1042_run32 := by decide +kernel

private def box17503_13_gram1042_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1042_run32.bind (run row17503Orientation.signs 8 0x7152726121a06120a21061a9a09690766052a6716571))).map Grid.toRows)
private def box17503_13_gram1042_run40 : Option (Grid 11) := box17503_13_gram1042_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1042_run40_eq : (box17503_13_gram1042_run32.bind (run row17503Orientation.signs 8 0x7152726121a06120a21061a9a09690766052a6716571)) = box17503_13_gram1042_run40 := by decide +kernel

private def box17503_13_gram1042_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1042_run40.bind (run row17503Orientation.signs 3 0x7152726121a0))).map Grid.toRows)
private def box17503_13_gram1042_run48 : Option (Grid 11) := box17503_13_gram1042_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1042_run48_eq : (box17503_13_gram1042_run40.bind (run row17503Orientation.signs 3 0x7152726121a0)) = box17503_13_gram1042_run48 := by decide +kernel

private theorem box17503_13_gram1042_run : box17503_13_gram1041_left.bind (run row17503Orientation.signs 51 0x7152726121a06120a21061a9a09690766052a671657161206194605275a1657164805198605275a1657121a095a851989543504375a154a1a04140315198a697954397a154a170a197814381867153a851a8519895a3718384a140a1a3819381a08190818031) = box17503_13_gram1042_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x7152726121a06120a21061a9a09690766052a671657161206194605275a1657164805198605275a1657121a095a851989543504375a154a1a04140315198a697954397a154a170a197814381867153a851a8519895a3718384a140a1a3819381a08190818031 box17503_13_gram1042_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x7152726121a06120a21061a9a09690766052a671657161206194605275a1657164805198605275a1657121a095a851989543504375a154a1a04140315198a697954397a154a170a197814381867153a851a8519895a3 box17503_13_gram1042_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x7152726121a06120a21061a9a09690766052a671657161206194605275a1657164805198605275a1657121a095a851989543504375a154a1a04140315198a697954397a154a1 box17503_13_gram1042_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x7152726121a06120a21061a9a09690766052a671657161206194605275a1657164805198605275a1657121a095a851989543504375a1 box17503_13_gram1042_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x7152726121a06120a21061a9a09690766052a671657161206194605275a16571648051986052 box17503_13_gram1042_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x7152726121a06120a21061a9a09690766052a6716571 box17503_13_gram1042_run40_eq (box17503_13_gram1042_run48_eq))))))

def box17503_13_gram1042 : Tree 11 := .close 51 0x7152726121a06120a21061a9a09690766052a671657161206194605275a1657164805198605275a1657121a095a851989543504375a154a1a04140315198a697954397a154a170a197814381867153a851a8519895a3718384a140a1a3819381a08190818031
private theorem box17503_13_gram1042_checked : box17503_13_gram1042.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1041_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1042_run (by decide +kernel)

private def box17503_13_gram1043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1041_right.bind (run row17503Orientation.signs 8 0x2176619464827251823142802130321064a932a8a398519882a5954354a1938143818671a941403142a021a0a210421075a891a851a8a09887a184a140a1a3814381a0819081408184318031))).map Grid.toRows)
private def box17503_13_gram1043_run0 : Option (Grid 11) := box17503_13_gram1043_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1043_run0_eq : (box17503_13_gram1041_right.bind (run row17503Orientation.signs 8 0x2176619464827251823142802130321064a932a8a398519882a5954354a1938143818671a941403142a021a0a210421075a891a851a8a09887a184a140a1a3814381a0819081408184318031)) = box17503_13_gram1043_run0 := by decide +kernel

private def box17503_13_gram1043_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1043_run0.bind (run row17503Orientation.signs 8 0x2176619464827251823142802130321064a932a8a398519882a5954354a1938143818671a941403142a021a0a210421075a891a851a8a09887a184a1))).map Grid.toRows)
private def box17503_13_gram1043_run8 : Option (Grid 11) := box17503_13_gram1043_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1043_run8_eq : (box17503_13_gram1043_run0.bind (run row17503Orientation.signs 8 0x2176619464827251823142802130321064a932a8a398519882a5954354a1938143818671a941403142a021a0a210421075a891a851a8a09887a184a1)) = box17503_13_gram1043_run8 := by decide +kernel

private def box17503_13_gram1043_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1043_run8.bind (run row17503Orientation.signs 8 0x2176619464827251823142802130321064a932a8a398519882a5954354a1938143818671a941403142a021a0))).map Grid.toRows)
private def box17503_13_gram1043_run16 : Option (Grid 11) := box17503_13_gram1043_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1043_run16_eq : (box17503_13_gram1043_run8.bind (run row17503Orientation.signs 8 0x2176619464827251823142802130321064a932a8a398519882a5954354a1938143818671a941403142a021a0)) = box17503_13_gram1043_run16 := by decide +kernel

private def box17503_13_gram1043_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1043_run16.bind (run row17503Orientation.signs 8 0x2176619464827251823142802130321064a932a8a398519882a59543))).map Grid.toRows)
private def box17503_13_gram1043_run24 : Option (Grid 11) := box17503_13_gram1043_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1043_run24_eq : (box17503_13_gram1043_run16.bind (run row17503Orientation.signs 8 0x2176619464827251823142802130321064a932a8a398519882a59543)) = box17503_13_gram1043_run24 := by decide +kernel

private def box17503_13_gram1043_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1043_run24.bind (run row17503Orientation.signs 6 0x217661946482725182314280))).map Grid.toRows)
private def box17503_13_gram1043_run32 : Option (Grid 11) := box17503_13_gram1043_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1043_run32_eq : (box17503_13_gram1043_run24.bind (run row17503Orientation.signs 6 0x217661946482725182314280)) = box17503_13_gram1043_run32 := by decide +kernel

private theorem box17503_13_gram1043_run : box17503_13_gram1041_right.bind (run row17503Orientation.signs 38 0x2176619464827251823142802130321064a932a8a398519882a5954354a1938143818671a941403142a021a0a210421075a891a851a8a09887a184a140a1a3814381a0819081408184318031) = box17503_13_gram1043_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x2176619464827251823142802130321064a932a8a398519882a5954354a1938143818671a941403142a021a0a210421075a891a851a8a09887a184a140a1a3814381a0819081408184318031 box17503_13_gram1043_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x2176619464827251823142802130321064a932a8a398519882a5954354a1938143818671a941403142a021a0a210421075a891a851a8a09887a184a1 box17503_13_gram1043_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x2176619464827251823142802130321064a932a8a398519882a5954354a1938143818671a941403142a021a0 box17503_13_gram1043_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x2176619464827251823142802130321064a932a8a398519882a59543 box17503_13_gram1043_run24_eq (box17503_13_gram1043_run32_eq))))

def box17503_13_gram1043 : Tree 11 := .close 38 0x2176619464827251823142802130321064a932a8a398519882a5954354a1938143818671a941403142a021a0a210421075a891a851a8a09887a184a140a1a3814381a0819081408184318031
private theorem box17503_13_gram1043_checked : box17503_13_gram1043.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1041_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1043_run (by decide +kernel)

def box17503_13_gram1041 : Tree 11 := .split 10 0x619464a961a953a8a371a94195a891a8718387a1 1 8 (164169362333132) box17503_13_gram1042 box17503_13_gram1043
private theorem box17503_13_gram1041_checked : box17503_13_gram1041.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1040_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1041_run box17503_13_gram1041_left_eq box17503_13_gram1041_right_eq box17503_13_gram1042_checked box17503_13_gram1043_checked

private def box17503_13_gram1044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1040_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_13_gram1044_run0 : Option (Grid 11) := box17503_13_gram1044_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1044_run0_eq : (box17503_13_gram1040_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_13_gram1044_run0 := by decide +kernel

private theorem box17503_13_gram1044_run : box17503_13_gram1040_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_13_gram1044_run0 :=
  box17503_13_gram1044_run0_eq

private def box17503_13_gram1044_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1044_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram1044_left : Option (Grid 11) := box17503_13_gram1044_leftRows.map Grid.ofRows
private theorem box17503_13_gram1044_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1044_run0 0 0 1 8 (164169362333132) false = box17503_13_gram1044_left := by decide +kernel

private def box17503_13_gram1044_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1044_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram1044_right : Option (Grid 11) := box17503_13_gram1044_rightRows.map Grid.ofRows
private theorem box17503_13_gram1044_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1044_run0 0 0 1 8 (164169362333132) true = box17503_13_gram1044_right := by decide +kernel

private def box17503_13_gram1045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1044_left.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a14381403153a851a87483718384a1a381938143818031))).map Grid.toRows)
private def box17503_13_gram1045_run0 : Option (Grid 11) := box17503_13_gram1045_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1045_run0_eq : (box17503_13_gram1044_left.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a14381403153a851a87483718384a1a381938143818031)) = box17503_13_gram1045_run0 := by decide +kernel

private def box17503_13_gram1045_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1045_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a14381403153a8))).map Grid.toRows)
private def box17503_13_gram1045_run8 : Option (Grid 11) := box17503_13_gram1045_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1045_run8_eq : (box17503_13_gram1045_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a14381403153a8)) = box17503_13_gram1045_run8 := by decide +kernel

private def box17503_13_gram1045_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1045_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198))).map Grid.toRows)
private def box17503_13_gram1045_run16 : Option (Grid 11) := box17503_13_gram1045_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1045_run16_eq : (box17503_13_gram1045_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198)) = box17503_13_gram1045_run16 := by decide +kernel

private def box17503_13_gram1045_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1045_run16.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a151989543))).map Grid.toRows)
private def box17503_13_gram1045_run24 : Option (Grid 11) := box17503_13_gram1045_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1045_run24_eq : (box17503_13_gram1045_run16.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a151989543)) = box17503_13_gram1045_run24 := by decide +kernel

private def box17503_13_gram1045_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1045_run24.bind (run row17503Orientation.signs 3 0x5198954354a1))).map Grid.toRows)
private def box17503_13_gram1045_run32 : Option (Grid 11) := box17503_13_gram1045_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1045_run32_eq : (box17503_13_gram1045_run24.bind (run row17503Orientation.signs 3 0x5198954354a1)) = box17503_13_gram1045_run32 := by decide +kernel

private theorem box17503_13_gram1045_run : box17503_13_gram1044_left.bind (run row17503Orientation.signs 35 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a14381403153a851a87483718384a1a381938143818031) = box17503_13_gram1045_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a14381403153a851a87483718384a1a381938143818031 box17503_13_gram1045_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a14381403153a8 box17503_13_gram1045_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198 box17503_13_gram1045_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x5198954354a15198954354a15198954354a151989543 box17503_13_gram1045_run24_eq (box17503_13_gram1045_run32_eq))))

private def box17503_13_gram1045_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1045_run32 0 0 1 10 (107402298732381) false).map Grid.toRows)
private def box17503_13_gram1045_left : Option (Grid 11) := box17503_13_gram1045_leftRows.map Grid.ofRows
private theorem box17503_13_gram1045_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1045_run32 0 0 1 10 (107402298732381) false = box17503_13_gram1045_left := by decide +kernel

private def box17503_13_gram1045_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1045_run32 0 0 1 10 (107402298732381) true).map Grid.toRows)
private def box17503_13_gram1045_right : Option (Grid 11) := box17503_13_gram1045_rightRows.map Grid.ofRows
private theorem box17503_13_gram1045_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1045_run32 0 0 1 10 (107402298732381) true = box17503_13_gram1045_right := by decide +kernel

private def box17503_13_gram1046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1045_left.bind (run row17503Orientation.signs 8 0xa21021a9a29772969276976297a192a1a251725121a072969276718375a192a1a251725121a051a887a397a175a1a381a081a941a041))).map Grid.toRows)
private def box17503_13_gram1046_run0 : Option (Grid 11) := box17503_13_gram1046_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1046_run0_eq : (box17503_13_gram1045_left.bind (run row17503Orientation.signs 8 0xa21021a9a29772969276976297a192a1a251725121a072969276718375a192a1a251725121a051a887a397a175a1a381a081a941a041)) = box17503_13_gram1046_run0 := by decide +kernel

private def box17503_13_gram1046_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1046_run0.bind (run row17503Orientation.signs 8 0xa21021a9a29772969276976297a192a1a251725121a072969276718375a192a1a251725121a0))).map Grid.toRows)
private def box17503_13_gram1046_run8 : Option (Grid 11) := box17503_13_gram1046_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1046_run8_eq : (box17503_13_gram1046_run0.bind (run row17503Orientation.signs 8 0xa21021a9a29772969276976297a192a1a251725121a072969276718375a192a1a251725121a0)) = box17503_13_gram1046_run8 := by decide +kernel

private def box17503_13_gram1046_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1046_run8.bind (run row17503Orientation.signs 8 0xa21021a9a29772969276976297a192a1a251725121a0))).map Grid.toRows)
private def box17503_13_gram1046_run16 : Option (Grid 11) := box17503_13_gram1046_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1046_run16_eq : (box17503_13_gram1046_run8.bind (run row17503Orientation.signs 8 0xa21021a9a29772969276976297a192a1a251725121a0)) = box17503_13_gram1046_run16 := by decide +kernel

private def box17503_13_gram1046_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1046_run16.bind (run row17503Orientation.signs 3 0xa21021a9a297))).map Grid.toRows)
private def box17503_13_gram1046_run24 : Option (Grid 11) := box17503_13_gram1046_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1046_run24_eq : (box17503_13_gram1046_run16.bind (run row17503Orientation.signs 3 0xa21021a9a297)) = box17503_13_gram1046_run24 := by decide +kernel

private theorem box17503_13_gram1046_run : box17503_13_gram1045_left.bind (run row17503Orientation.signs 27 0xa21021a9a29772969276976297a192a1a251725121a072969276718375a192a1a251725121a051a887a397a175a1a381a081a941a041) = box17503_13_gram1046_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa21021a9a29772969276976297a192a1a251725121a072969276718375a192a1a251725121a051a887a397a175a1a381a081a941a041 box17503_13_gram1046_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa21021a9a29772969276976297a192a1a251725121a072969276718375a192a1a251725121a0 box17503_13_gram1046_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa21021a9a29772969276976297a192a1a251725121a0 box17503_13_gram1046_run16_eq (box17503_13_gram1046_run24_eq)))

def box17503_13_gram1046 : Tree 11 := .close 27 0xa21021a9a29772969276976297a192a1a251725121a072969276718375a192a1a251725121a051a887a397a175a1a381a081a941a041
private theorem box17503_13_gram1046_checked : box17503_13_gram1046.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1045_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1046_run (by decide +kernel)

private def box17503_13_gram1047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1045_right.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120a210321032a921a99276a285824397a142a1725121a032104276a2857183824321a032107296427687a5425397a175a174a192a142a1a251725121a0321072967183504392a1a251425121a064a987a597a175a154a193814381a251a941a03121a053a891a851a8519891a4718387a184a140a1a381a081a031))).map Grid.toRows)
private def box17503_13_gram1047_run0 : Option (Grid 11) := box17503_13_gram1047_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1047_run0_eq : (box17503_13_gram1045_right.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120a210321032a921a99276a285824397a142a1725121a032104276a2857183824321a032107296427687a5425397a175a174a192a142a1a251725121a0321072967183504392a1a251425121a064a987a597a175a154a193814381a251a941a03121a053a891a851a8519891a4718387a184a140a1a381a081a031)) = box17503_13_gram1047_run0 := by decide +kernel

private def box17503_13_gram1047_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1047_run0.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120a210321032a921a99276a285824397a142a1725121a032104276a2857183824321a032107296427687a5425397a175a174a192a142a1a251725121a0321072967183504392a1a251425121a064a987a597a175a154a193814381a251a941a03121a053a891a851a85198))).map Grid.toRows)
private def box17503_13_gram1047_run8 : Option (Grid 11) := box17503_13_gram1047_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1047_run8_eq : (box17503_13_gram1047_run0.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120a210321032a921a99276a285824397a142a1725121a032104276a2857183824321a032107296427687a5425397a175a174a192a142a1a251725121a0321072967183504392a1a251425121a064a987a597a175a154a193814381a251a941a03121a053a891a851a85198)) = box17503_13_gram1047_run8 := by decide +kernel

private def box17503_13_gram1047_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1047_run8.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120a210321032a921a99276a285824397a142a1725121a032104276a2857183824321a032107296427687a5425397a175a174a192a142a1a251725121a0321072967183504392a1a251425121a064a987a597a175a154a193814381))).map Grid.toRows)
private def box17503_13_gram1047_run16 : Option (Grid 11) := box17503_13_gram1047_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1047_run16_eq : (box17503_13_gram1047_run8.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120a210321032a921a99276a285824397a142a1725121a032104276a2857183824321a032107296427687a5425397a175a174a192a142a1a251725121a0321072967183504392a1a251425121a064a987a597a175a154a193814381)) = box17503_13_gram1047_run16 := by decide +kernel

private def box17503_13_gram1047_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1047_run16.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120a210321032a921a99276a285824397a142a1725121a032104276a2857183824321a032107296427687a5425397a175a174a192a142a1a251725121a0321072967183504392a1a2514251))).map Grid.toRows)
private def box17503_13_gram1047_run24 : Option (Grid 11) := box17503_13_gram1047_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1047_run24_eq : (box17503_13_gram1047_run16.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120a210321032a921a99276a285824397a142a1725121a032104276a2857183824321a032107296427687a5425397a175a174a192a142a1a251725121a0321072967183504392a1a2514251)) = box17503_13_gram1047_run24 := by decide +kernel

private def box17503_13_gram1047_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1047_run24.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120a210321032a921a99276a285824397a142a1725121a032104276a2857183824321a032107296427687a5425397a175a174a192a142a1a2517251))).map Grid.toRows)
private def box17503_13_gram1047_run32 : Option (Grid 11) := box17503_13_gram1047_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1047_run32_eq : (box17503_13_gram1047_run24.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120a210321032a921a99276a285824397a142a1725121a032104276a2857183824321a032107296427687a5425397a175a174a192a142a1a2517251)) = box17503_13_gram1047_run32 := by decide +kernel

private def box17503_13_gram1047_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1047_run32.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120a210321032a921a99276a285824397a142a1725121a032104276a2857183824321a032107296427687a5))).map Grid.toRows)
private def box17503_13_gram1047_run40 : Option (Grid 11) := box17503_13_gram1047_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1047_run40_eq : (box17503_13_gram1047_run32.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120a210321032a921a99276a285824397a142a1725121a032104276a2857183824321a032107296427687a5)) = box17503_13_gram1047_run40 := by decide +kernel

private def box17503_13_gram1047_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1047_run40.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120a210321032a921a99276a285824397a142a1725121a032104276))).map Grid.toRows)
private def box17503_13_gram1047_run48 : Option (Grid 11) := box17503_13_gram1047_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1047_run48_eq : (box17503_13_gram1047_run40.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120a210321032a921a99276a285824397a142a1725121a032104276)) = box17503_13_gram1047_run48 := by decide +kernel

private def box17503_13_gram1047_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1047_run48.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120a210321032a921a99276))).map Grid.toRows)
private def box17503_13_gram1047_run56 : Option (Grid 11) := box17503_13_gram1047_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1047_run56_eq : (box17503_13_gram1047_run48.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120a210321032a921a99276)) = box17503_13_gram1047_run56 := by decide +kernel

private def box17503_13_gram1047_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1047_run56.bind (run row17503Orientation.signs 3 0x92a1a291a251))).map Grid.toRows)
private def box17503_13_gram1047_run64 : Option (Grid 11) := box17503_13_gram1047_run64Rows.map Grid.ofRows
private theorem box17503_13_gram1047_run64_eq : (box17503_13_gram1047_run56.bind (run row17503Orientation.signs 3 0x92a1a291a251)) = box17503_13_gram1047_run64 := by decide +kernel

private theorem box17503_13_gram1047_run : box17503_13_gram1045_right.bind (run row17503Orientation.signs 67 0x92a1a291a251a92121305120a210321032a921a99276a285824397a142a1725121a032104276a2857183824321a032107296427687a5425397a175a174a192a142a1a251725121a0321072967183504392a1a251425121a064a987a597a175a154a193814381a251a941a03121a053a891a851a8519891a4718387a184a140a1a381a081a031) = box17503_13_gram1047_run64 :=
  run_from_eq row17503Orientation.signs 8 59 0x92a1a291a251a92121305120a210321032a921a99276a285824397a142a1725121a032104276a2857183824321a032107296427687a5425397a175a174a192a142a1a251725121a0321072967183504392a1a251425121a064a987a597a175a154a193814381a251a941a03121a053a891a851a8519891a4718387a184a140a1a381a081a031 box17503_13_gram1047_run0_eq (run_from_eq row17503Orientation.signs 8 51 0x92a1a291a251a92121305120a210321032a921a99276a285824397a142a1725121a032104276a2857183824321a032107296427687a5425397a175a174a192a142a1a251725121a0321072967183504392a1a251425121a064a987a597a175a154a193814381a251a941a03121a053a891a851a85198 box17503_13_gram1047_run8_eq (run_from_eq row17503Orientation.signs 8 43 0x92a1a291a251a92121305120a210321032a921a99276a285824397a142a1725121a032104276a2857183824321a032107296427687a5425397a175a174a192a142a1a251725121a0321072967183504392a1a251425121a064a987a597a175a154a193814381 box17503_13_gram1047_run16_eq (run_from_eq row17503Orientation.signs 8 35 0x92a1a291a251a92121305120a210321032a921a99276a285824397a142a1725121a032104276a2857183824321a032107296427687a5425397a175a174a192a142a1a251725121a0321072967183504392a1a2514251 box17503_13_gram1047_run24_eq (run_from_eq row17503Orientation.signs 8 27 0x92a1a291a251a92121305120a210321032a921a99276a285824397a142a1725121a032104276a2857183824321a032107296427687a5425397a175a174a192a142a1a2517251 box17503_13_gram1047_run32_eq (run_from_eq row17503Orientation.signs 8 19 0x92a1a291a251a92121305120a210321032a921a99276a285824397a142a1725121a032104276a2857183824321a032107296427687a5 box17503_13_gram1047_run40_eq (run_from_eq row17503Orientation.signs 8 11 0x92a1a291a251a92121305120a210321032a921a99276a285824397a142a1725121a032104276 box17503_13_gram1047_run48_eq (run_from_eq row17503Orientation.signs 8 3 0x92a1a291a251a92121305120a210321032a921a99276 box17503_13_gram1047_run56_eq (box17503_13_gram1047_run64_eq))))))))

def box17503_13_gram1047 : Tree 11 := .close 67 0x92a1a291a251a92121305120a210321032a921a99276a285824397a142a1725121a032104276a2857183824321a032107296427687a5425397a175a174a192a142a1a251725121a0321072967183504392a1a251425121a064a987a597a175a154a193814381a251a941a03121a053a891a851a8519891a4718387a184a140a1a381a081a031
private theorem box17503_13_gram1047_checked : box17503_13_gram1047.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1045_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1047_run (by decide +kernel)

def box17503_13_gram1045 : Tree 11 := .split 35 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a14381403153a851a87483718384a1a381938143818031 1 10 (107402298732381) box17503_13_gram1046 box17503_13_gram1047
private theorem box17503_13_gram1045_checked : box17503_13_gram1045.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1044_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1045_run box17503_13_gram1045_left_eq box17503_13_gram1045_right_eq box17503_13_gram1046_checked box17503_13_gram1047_checked

private def box17503_13_gram1048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1044_right.bind (run row17503Orientation.signs 8 0x5198a041403195a8954354a193814381a94153a891a851a87483718387a184a1a3814381a08184318031))).map Grid.toRows)
private def box17503_13_gram1048_run0 : Option (Grid 11) := box17503_13_gram1048_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1048_run0_eq : (box17503_13_gram1044_right.bind (run row17503Orientation.signs 8 0x5198a041403195a8954354a193814381a94153a891a851a87483718387a184a1a3814381a08184318031)) = box17503_13_gram1048_run0 := by decide +kernel

private def box17503_13_gram1048_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1048_run0.bind (run row17503Orientation.signs 8 0x5198a041403195a8954354a193814381a94153a891a851a87483))).map Grid.toRows)
private def box17503_13_gram1048_run8 : Option (Grid 11) := box17503_13_gram1048_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1048_run8_eq : (box17503_13_gram1048_run0.bind (run row17503Orientation.signs 8 0x5198a041403195a8954354a193814381a94153a891a851a87483)) = box17503_13_gram1048_run8 := by decide +kernel

private def box17503_13_gram1048_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1048_run8.bind (run row17503Orientation.signs 5 0x5198a041403195a89543))).map Grid.toRows)
private def box17503_13_gram1048_run16 : Option (Grid 11) := box17503_13_gram1048_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1048_run16_eq : (box17503_13_gram1048_run8.bind (run row17503Orientation.signs 5 0x5198a041403195a89543)) = box17503_13_gram1048_run16 := by decide +kernel

private theorem box17503_13_gram1048_run : box17503_13_gram1044_right.bind (run row17503Orientation.signs 21 0x5198a041403195a8954354a193814381a94153a891a851a87483718387a184a1a3814381a08184318031) = box17503_13_gram1048_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x5198a041403195a8954354a193814381a94153a891a851a87483718387a184a1a3814381a08184318031 box17503_13_gram1048_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x5198a041403195a8954354a193814381a94153a891a851a87483 box17503_13_gram1048_run8_eq (box17503_13_gram1048_run16_eq))

private def box17503_13_gram1048_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1048_run16 0 0 1 10 (107402298732381) false).map Grid.toRows)
private def box17503_13_gram1048_left : Option (Grid 11) := box17503_13_gram1048_leftRows.map Grid.ofRows
private theorem box17503_13_gram1048_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1048_run16 0 0 1 10 (107402298732381) false = box17503_13_gram1048_left := by decide +kernel

private def box17503_13_gram1048_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1048_run16 0 0 1 10 (107402298732381) true).map Grid.toRows)
private def box17503_13_gram1048_right : Option (Grid 11) := box17503_13_gram1048_rightRows.map Grid.ofRows
private theorem box17503_13_gram1048_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1048_run16 0 0 1 10 (107402298732381) true = box17503_13_gram1048_right := by decide +kernel

private def box17503_13_gram1049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1048_left.bind (run row17503Orientation.signs 8 0xa852a251a24182312130321032a921a99276427682a5a285824342a1725121a0321072964296927692a14381a2517251425121a064a951a897a175a184a174a154a1a251a941a04121a0))).map Grid.toRows)
private def box17503_13_gram1049_run0 : Option (Grid 11) := box17503_13_gram1049_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1049_run0_eq : (box17503_13_gram1048_left.bind (run row17503Orientation.signs 8 0xa852a251a24182312130321032a921a99276427682a5a285824342a1725121a0321072964296927692a14381a2517251425121a064a951a897a175a184a174a154a1a251a941a04121a0)) = box17503_13_gram1049_run0 := by decide +kernel

private def box17503_13_gram1049_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1049_run0.bind (run row17503Orientation.signs 8 0xa852a251a24182312130321032a921a99276427682a5a285824342a1725121a0321072964296927692a14381a2517251425121a064a951a897a1))).map Grid.toRows)
private def box17503_13_gram1049_run8 : Option (Grid 11) := box17503_13_gram1049_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1049_run8_eq : (box17503_13_gram1049_run0.bind (run row17503Orientation.signs 8 0xa852a251a24182312130321032a921a99276427682a5a285824342a1725121a0321072964296927692a14381a2517251425121a064a951a897a1)) = box17503_13_gram1049_run8 := by decide +kernel

private def box17503_13_gram1049_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1049_run8.bind (run row17503Orientation.signs 8 0xa852a251a24182312130321032a921a99276427682a5a285824342a1725121a0321072964296927692a1))).map Grid.toRows)
private def box17503_13_gram1049_run16 : Option (Grid 11) := box17503_13_gram1049_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1049_run16_eq : (box17503_13_gram1049_run8.bind (run row17503Orientation.signs 8 0xa852a251a24182312130321032a921a99276427682a5a285824342a1725121a0321072964296927692a1)) = box17503_13_gram1049_run16 := by decide +kernel

private def box17503_13_gram1049_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1049_run16.bind (run row17503Orientation.signs 8 0xa852a251a24182312130321032a921a99276427682a5a2858243))).map Grid.toRows)
private def box17503_13_gram1049_run24 : Option (Grid 11) := box17503_13_gram1049_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1049_run24_eq : (box17503_13_gram1049_run16.bind (run row17503Orientation.signs 8 0xa852a251a24182312130321032a921a99276427682a5a2858243)) = box17503_13_gram1049_run24 := by decide +kernel

private def box17503_13_gram1049_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1049_run24.bind (run row17503Orientation.signs 5 0xa852a251a24182312130))).map Grid.toRows)
private def box17503_13_gram1049_run32 : Option (Grid 11) := box17503_13_gram1049_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1049_run32_eq : (box17503_13_gram1049_run24.bind (run row17503Orientation.signs 5 0xa852a251a24182312130)) = box17503_13_gram1049_run32 := by decide +kernel

private theorem box17503_13_gram1049_run : box17503_13_gram1048_left.bind (run row17503Orientation.signs 37 0xa852a251a24182312130321032a921a99276427682a5a285824342a1725121a0321072964296927692a14381a2517251425121a064a951a897a175a184a174a154a1a251a941a04121a0) = box17503_13_gram1049_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa852a251a24182312130321032a921a99276427682a5a285824342a1725121a0321072964296927692a14381a2517251425121a064a951a897a175a184a174a154a1a251a941a04121a0 box17503_13_gram1049_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa852a251a24182312130321032a921a99276427682a5a285824342a1725121a0321072964296927692a14381a2517251425121a064a951a897a1 box17503_13_gram1049_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa852a251a24182312130321032a921a99276427682a5a285824342a1725121a0321072964296927692a1 box17503_13_gram1049_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa852a251a24182312130321032a921a99276427682a5a2858243 box17503_13_gram1049_run24_eq (box17503_13_gram1049_run32_eq))))

def box17503_13_gram1049 : Tree 11 := .close 37 0xa852a251a24182312130321032a921a99276427682a5a285824342a1725121a0321072964296927692a14381a2517251425121a064a951a897a175a184a174a154a1a251a941a04121a0
private theorem box17503_13_gram1049_checked : box17503_13_gram1049.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1048_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1049_run (by decide +kernel)

private def box17503_13_gram1050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1048_right.bind (run row17503Orientation.signs 8 0x321032a921a99276a28582437251428021703210729682a5708397a175a192a142a170a193814381a25172514251a94121a0a210421091a851a8519891a4718387a175a184a154a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1050_run0 : Option (Grid 11) := box17503_13_gram1050_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1050_run0_eq : (box17503_13_gram1048_right.bind (run row17503Orientation.signs 8 0x321032a921a99276a28582437251428021703210729682a5708397a175a192a142a170a193814381a25172514251a94121a0a210421091a851a8519891a4718387a175a184a154a140a1a381a081)) = box17503_13_gram1050_run0 := by decide +kernel

private def box17503_13_gram1050_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1050_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a28582437251428021703210729682a5708397a175a192a142a170a193814381a25172514251a94121a0a210421091a851a8519891a4))).map Grid.toRows)
private def box17503_13_gram1050_run8 : Option (Grid 11) := box17503_13_gram1050_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1050_run8_eq : (box17503_13_gram1050_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a28582437251428021703210729682a5708397a175a192a142a170a193814381a25172514251a94121a0a210421091a851a8519891a4)) = box17503_13_gram1050_run8 := by decide +kernel

private def box17503_13_gram1050_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1050_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a28582437251428021703210729682a5708397a175a192a142a170a193814381a25172514251))).map Grid.toRows)
private def box17503_13_gram1050_run16 : Option (Grid 11) := box17503_13_gram1050_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1050_run16_eq : (box17503_13_gram1050_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a28582437251428021703210729682a5708397a175a192a142a170a193814381a25172514251)) = box17503_13_gram1050_run16 := by decide +kernel

private def box17503_13_gram1050_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1050_run16.bind (run row17503Orientation.signs 8 0x321032a921a99276a28582437251428021703210729682a5708397a175a1))).map Grid.toRows)
private def box17503_13_gram1050_run24 : Option (Grid 11) := box17503_13_gram1050_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1050_run24_eq : (box17503_13_gram1050_run16.bind (run row17503Orientation.signs 8 0x321032a921a99276a28582437251428021703210729682a5708397a175a1)) = box17503_13_gram1050_run24 := by decide +kernel

private def box17503_13_gram1050_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1050_run24.bind (run row17503Orientation.signs 7 0x321032a921a99276a28582437251))).map Grid.toRows)
private def box17503_13_gram1050_run32 : Option (Grid 11) := box17503_13_gram1050_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1050_run32_eq : (box17503_13_gram1050_run24.bind (run row17503Orientation.signs 7 0x321032a921a99276a28582437251)) = box17503_13_gram1050_run32 := by decide +kernel

private theorem box17503_13_gram1050_run : box17503_13_gram1048_right.bind (run row17503Orientation.signs 39 0x321032a921a99276a28582437251428021703210729682a5708397a175a192a142a170a193814381a25172514251a94121a0a210421091a851a8519891a4718387a175a184a154a140a1a381a081) = box17503_13_gram1050_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x321032a921a99276a28582437251428021703210729682a5708397a175a192a142a170a193814381a25172514251a94121a0a210421091a851a8519891a4718387a175a184a154a140a1a381a081 box17503_13_gram1050_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x321032a921a99276a28582437251428021703210729682a5708397a175a192a142a170a193814381a25172514251a94121a0a210421091a851a8519891a4 box17503_13_gram1050_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x321032a921a99276a28582437251428021703210729682a5708397a175a192a142a170a193814381a25172514251 box17503_13_gram1050_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a921a99276a28582437251428021703210729682a5708397a175a1 box17503_13_gram1050_run24_eq (box17503_13_gram1050_run32_eq))))

def box17503_13_gram1050 : Tree 11 := .close 39 0x321032a921a99276a28582437251428021703210729682a5708397a175a192a142a170a193814381a25172514251a94121a0a210421091a851a8519891a4718387a175a184a154a140a1a381a081
private theorem box17503_13_gram1050_checked : box17503_13_gram1050.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1048_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1050_run (by decide +kernel)

def box17503_13_gram1048 : Tree 11 := .split 21 0x5198a041403195a8954354a193814381a94153a891a851a87483718387a184a1a3814381a08184318031 1 10 (107402298732381) box17503_13_gram1049 box17503_13_gram1050
private theorem box17503_13_gram1048_checked : box17503_13_gram1048.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1044_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1048_run box17503_13_gram1048_left_eq box17503_13_gram1048_right_eq box17503_13_gram1049_checked box17503_13_gram1050_checked

def box17503_13_gram1044 : Tree 11 := .split 1 0x91a8 1 8 (164169362333132) box17503_13_gram1045 box17503_13_gram1048
private theorem box17503_13_gram1044_checked : box17503_13_gram1044.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1040_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1044_run box17503_13_gram1044_left_eq box17503_13_gram1044_right_eq box17503_13_gram1045_checked box17503_13_gram1048_checked

def box17503_13_gram1040 : Tree 11 := .split 1 0x84a1 8 10 (-138346814106351) box17503_13_gram1041 box17503_13_gram1044
private theorem box17503_13_gram1040_checked : box17503_13_gram1040.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1039_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1040_run box17503_13_gram1040_left_eq box17503_13_gram1040_right_eq box17503_13_gram1041_checked box17503_13_gram1044_checked

private def box17503_13_gram1051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1039_right.bind (run row17503Orientation.signs 8 0x619464a961a99081a371a941903191a891a4718387a1))).map Grid.toRows)
private def box17503_13_gram1051_run0 : Option (Grid 11) := box17503_13_gram1051_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1051_run0_eq : (box17503_13_gram1039_right.bind (run row17503Orientation.signs 8 0x619464a961a99081a371a941903191a891a4718387a1)) = box17503_13_gram1051_run0 := by decide +kernel

private def box17503_13_gram1051_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1051_run0.bind (run row17503Orientation.signs 3 0x619464a961a9))).map Grid.toRows)
private def box17503_13_gram1051_run8 : Option (Grid 11) := box17503_13_gram1051_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1051_run8_eq : (box17503_13_gram1051_run0.bind (run row17503Orientation.signs 3 0x619464a961a9)) = box17503_13_gram1051_run8 := by decide +kernel

private theorem box17503_13_gram1051_run : box17503_13_gram1039_right.bind (run row17503Orientation.signs 11 0x619464a961a99081a371a941903191a891a4718387a1) = box17503_13_gram1051_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x619464a961a99081a371a941903191a891a4718387a1 box17503_13_gram1051_run0_eq (box17503_13_gram1051_run8_eq)

private def box17503_13_gram1051_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1051_run8 0 0 8 10 (-138346814106351) false).map Grid.toRows)
private def box17503_13_gram1051_left : Option (Grid 11) := box17503_13_gram1051_leftRows.map Grid.ofRows
private theorem box17503_13_gram1051_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1051_run8 0 0 8 10 (-138346814106351) false = box17503_13_gram1051_left := by decide +kernel

private def box17503_13_gram1051_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1051_run8 0 0 8 10 (-138346814106351) true).map Grid.toRows)
private def box17503_13_gram1051_right : Option (Grid 11) := box17503_13_gram1051_rightRows.map Grid.ofRows
private theorem box17503_13_gram1051_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1051_run8 0 0 8 10 (-138346814106351) true = box17503_13_gram1051_right := by decide +kernel

private def box17503_13_gram1052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1051_left.bind (run row17503Orientation.signs 8 0x6052504265a16081a67150614031428061808620652043104286408682a561946084506260526571425186906480a21090a84296a0966084605275a154a192a1a671867165715198509861949031403164a961a995a893a8a69495a393814381a94175a853a891a887a184a1a381))).map Grid.toRows)
private def box17503_13_gram1052_run0 : Option (Grid 11) := box17503_13_gram1052_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1052_run0_eq : (box17503_13_gram1051_left.bind (run row17503Orientation.signs 8 0x6052504265a16081a67150614031428061808620652043104286408682a561946084506260526571425186906480a21090a84296a0966084605275a154a192a1a671867165715198509861949031403164a961a995a893a8a69495a393814381a94175a853a891a887a184a1a381)) = box17503_13_gram1052_run0 := by decide +kernel

private def box17503_13_gram1052_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1052_run0.bind (run row17503Orientation.signs 8 0x6052504265a16081a67150614031428061808620652043104286408682a561946084506260526571425186906480a21090a84296a0966084605275a154a192a1a671867165715198509861949031403164a961a995a893a8a69495a39381))).map Grid.toRows)
private def box17503_13_gram1052_run8 : Option (Grid 11) := box17503_13_gram1052_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1052_run8_eq : (box17503_13_gram1052_run0.bind (run row17503Orientation.signs 8 0x6052504265a16081a67150614031428061808620652043104286408682a561946084506260526571425186906480a21090a84296a0966084605275a154a192a1a671867165715198509861949031403164a961a995a893a8a69495a39381)) = box17503_13_gram1052_run8 := by decide +kernel

private def box17503_13_gram1052_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1052_run8.bind (run row17503Orientation.signs 8 0x6052504265a16081a67150614031428061808620652043104286408682a561946084506260526571425186906480a21090a84296a0966084605275a154a192a1a671867165715198509861949031))).map Grid.toRows)
private def box17503_13_gram1052_run16 : Option (Grid 11) := box17503_13_gram1052_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1052_run16_eq : (box17503_13_gram1052_run8.bind (run row17503Orientation.signs 8 0x6052504265a16081a67150614031428061808620652043104286408682a561946084506260526571425186906480a21090a84296a0966084605275a154a192a1a671867165715198509861949031)) = box17503_13_gram1052_run16 := by decide +kernel

private def box17503_13_gram1052_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1052_run16.bind (run row17503Orientation.signs 8 0x6052504265a16081a67150614031428061808620652043104286408682a561946084506260526571425186906480a21090a84296a0966084605275a154a1))).map Grid.toRows)
private def box17503_13_gram1052_run24 : Option (Grid 11) := box17503_13_gram1052_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1052_run24_eq : (box17503_13_gram1052_run16.bind (run row17503Orientation.signs 8 0x6052504265a16081a67150614031428061808620652043104286408682a561946084506260526571425186906480a21090a84296a0966084605275a154a1)) = box17503_13_gram1052_run24 := by decide +kernel

private def box17503_13_gram1052_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1052_run24.bind (run row17503Orientation.signs 8 0x6052504265a16081a67150614031428061808620652043104286408682a561946084506260526571425186906480))).map Grid.toRows)
private def box17503_13_gram1052_run32 : Option (Grid 11) := box17503_13_gram1052_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1052_run32_eq : (box17503_13_gram1052_run24.bind (run row17503Orientation.signs 8 0x6052504265a16081a67150614031428061808620652043104286408682a561946084506260526571425186906480)) = box17503_13_gram1052_run32 := by decide +kernel

private def box17503_13_gram1052_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1052_run32.bind (run row17503Orientation.signs 8 0x6052504265a16081a67150614031428061808620652043104286408682a5))).map Grid.toRows)
private def box17503_13_gram1052_run40 : Option (Grid 11) := box17503_13_gram1052_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1052_run40_eq : (box17503_13_gram1052_run32.bind (run row17503Orientation.signs 8 0x6052504265a16081a67150614031428061808620652043104286408682a5)) = box17503_13_gram1052_run40 := by decide +kernel

private def box17503_13_gram1052_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1052_run40.bind (run row17503Orientation.signs 7 0x6052504265a16081a67150614031))).map Grid.toRows)
private def box17503_13_gram1052_run48 : Option (Grid 11) := box17503_13_gram1052_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1052_run48_eq : (box17503_13_gram1052_run40.bind (run row17503Orientation.signs 7 0x6052504265a16081a67150614031)) = box17503_13_gram1052_run48 := by decide +kernel

private theorem box17503_13_gram1052_run : box17503_13_gram1051_left.bind (run row17503Orientation.signs 55 0x6052504265a16081a67150614031428061808620652043104286408682a561946084506260526571425186906480a21090a84296a0966084605275a154a192a1a671867165715198509861949031403164a961a995a893a8a69495a393814381a94175a853a891a887a184a1a381) = box17503_13_gram1052_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x6052504265a16081a67150614031428061808620652043104286408682a561946084506260526571425186906480a21090a84296a0966084605275a154a192a1a671867165715198509861949031403164a961a995a893a8a69495a393814381a94175a853a891a887a184a1a381 box17503_13_gram1052_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x6052504265a16081a67150614031428061808620652043104286408682a561946084506260526571425186906480a21090a84296a0966084605275a154a192a1a671867165715198509861949031403164a961a995a893a8a69495a39381 box17503_13_gram1052_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x6052504265a16081a67150614031428061808620652043104286408682a561946084506260526571425186906480a21090a84296a0966084605275a154a192a1a671867165715198509861949031 box17503_13_gram1052_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x6052504265a16081a67150614031428061808620652043104286408682a561946084506260526571425186906480a21090a84296a0966084605275a154a1 box17503_13_gram1052_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x6052504265a16081a67150614031428061808620652043104286408682a561946084506260526571425186906480 box17503_13_gram1052_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x6052504265a16081a67150614031428061808620652043104286408682a5 box17503_13_gram1052_run40_eq (box17503_13_gram1052_run48_eq))))))

def box17503_13_gram1052 : Tree 11 := .close 55 0x6052504265a16081a67150614031428061808620652043104286408682a561946084506260526571425186906480a21090a84296a0966084605275a154a192a1a671867165715198509861949031403164a961a995a893a8a69495a393814381a94175a853a891a887a184a1a381
private theorem box17503_13_gram1052_checked : box17503_13_gram1052.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1051_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1052_run (by decide +kernel)

private def box17503_13_gram1053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1051_right.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_13_gram1053_run0 : Option (Grid 11) := box17503_13_gram1053_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1053_run0_eq : (box17503_13_gram1051_right.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_13_gram1053_run0 := by decide +kernel

private theorem box17503_13_gram1053_run : box17503_13_gram1051_right.bind (run row17503Orientation.signs 1 0x53a8) = box17503_13_gram1053_run0 :=
  box17503_13_gram1053_run0_eq

private def box17503_13_gram1053_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1053_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram1053_left : Option (Grid 11) := box17503_13_gram1053_leftRows.map Grid.ofRows
private theorem box17503_13_gram1053_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1053_run0 0 0 1 8 (164169362333132) false = box17503_13_gram1053_left := by decide +kernel

private def box17503_13_gram1053_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1053_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram1053_right : Option (Grid 11) := box17503_13_gram1053_rightRows.map Grid.ofRows
private theorem box17503_13_gram1053_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1053_run0 0 0 1 8 (164169362333132) true = box17503_13_gram1053_right := by decide +kernel

private def box17503_13_gram1054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1053_left.bind (run row17503Orientation.signs 8 0x6052608165718690613050989076619460526571648063805043605275a1657140315198504397a175a154a170a14381403195a853a851a8519895a3718384a140a1a38193814381a081908186718031))).map Grid.toRows)
private def box17503_13_gram1054_run0 : Option (Grid 11) := box17503_13_gram1054_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1054_run0_eq : (box17503_13_gram1053_left.bind (run row17503Orientation.signs 8 0x6052608165718690613050989076619460526571648063805043605275a1657140315198504397a175a154a170a14381403195a853a851a8519895a3718384a140a1a38193814381a081908186718031)) = box17503_13_gram1054_run0 := by decide +kernel

private def box17503_13_gram1054_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1054_run0.bind (run row17503Orientation.signs 8 0x6052608165718690613050989076619460526571648063805043605275a1657140315198504397a175a154a170a14381403195a853a851a8519895a3718384a1))).map Grid.toRows)
private def box17503_13_gram1054_run8 : Option (Grid 11) := box17503_13_gram1054_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1054_run8_eq : (box17503_13_gram1054_run0.bind (run row17503Orientation.signs 8 0x6052608165718690613050989076619460526571648063805043605275a1657140315198504397a175a154a170a14381403195a853a851a8519895a3718384a1)) = box17503_13_gram1054_run8 := by decide +kernel

private def box17503_13_gram1054_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1054_run8.bind (run row17503Orientation.signs 8 0x6052608165718690613050989076619460526571648063805043605275a1657140315198504397a175a154a170a14381))).map Grid.toRows)
private def box17503_13_gram1054_run16 : Option (Grid 11) := box17503_13_gram1054_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1054_run16_eq : (box17503_13_gram1054_run8.bind (run row17503Orientation.signs 8 0x6052608165718690613050989076619460526571648063805043605275a1657140315198504397a175a154a170a14381)) = box17503_13_gram1054_run16 := by decide +kernel

private def box17503_13_gram1054_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1054_run16.bind (run row17503Orientation.signs 8 0x6052608165718690613050989076619460526571648063805043605275a16571))).map Grid.toRows)
private def box17503_13_gram1054_run24 : Option (Grid 11) := box17503_13_gram1054_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1054_run24_eq : (box17503_13_gram1054_run16.bind (run row17503Orientation.signs 8 0x6052608165718690613050989076619460526571648063805043605275a16571)) = box17503_13_gram1054_run24 := by decide +kernel

private def box17503_13_gram1054_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1054_run24.bind (run row17503Orientation.signs 8 0x60526081657186906130509890766194))).map Grid.toRows)
private def box17503_13_gram1054_run32 : Option (Grid 11) := box17503_13_gram1054_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1054_run32_eq : (box17503_13_gram1054_run24.bind (run row17503Orientation.signs 8 0x60526081657186906130509890766194)) = box17503_13_gram1054_run32 := by decide +kernel

private theorem box17503_13_gram1054_run : box17503_13_gram1053_left.bind (run row17503Orientation.signs 40 0x6052608165718690613050989076619460526571648063805043605275a1657140315198504397a175a154a170a14381403195a853a851a8519895a3718384a140a1a38193814381a081908186718031) = box17503_13_gram1054_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x6052608165718690613050989076619460526571648063805043605275a1657140315198504397a175a154a170a14381403195a853a851a8519895a3718384a140a1a38193814381a081908186718031 box17503_13_gram1054_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x6052608165718690613050989076619460526571648063805043605275a1657140315198504397a175a154a170a14381403195a853a851a8519895a3718384a1 box17503_13_gram1054_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x6052608165718690613050989076619460526571648063805043605275a1657140315198504397a175a154a170a14381 box17503_13_gram1054_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x6052608165718690613050989076619460526571648063805043605275a16571 box17503_13_gram1054_run24_eq (box17503_13_gram1054_run32_eq))))

def box17503_13_gram1054 : Tree 11 := .close 40 0x6052608165718690613050989076619460526571648063805043605275a1657140315198504397a175a154a170a14381403195a853a851a8519895a3718384a140a1a38193814381a081908186718031
private theorem box17503_13_gram1054_checked : box17503_13_gram1054.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1053_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1054_run (by decide +kernel)

private def box17503_13_gram1055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1053_right.bind (run row17503Orientation.signs 8 0x321021766194725132512130321064a932a882a575a1a251a94121a0a21053a891a851a85198a09895a3a3819381a08190818031))).map Grid.toRows)
private def box17503_13_gram1055_run0 : Option (Grid 11) := box17503_13_gram1055_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1055_run0_eq : (box17503_13_gram1053_right.bind (run row17503Orientation.signs 8 0x321021766194725132512130321064a932a882a575a1a251a94121a0a21053a891a851a85198a09895a3a3819381a08190818031)) = box17503_13_gram1055_run0 := by decide +kernel

private def box17503_13_gram1055_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1055_run0.bind (run row17503Orientation.signs 8 0x321021766194725132512130321064a932a882a575a1a251a94121a0a21053a891a851a8))).map Grid.toRows)
private def box17503_13_gram1055_run8 : Option (Grid 11) := box17503_13_gram1055_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1055_run8_eq : (box17503_13_gram1055_run0.bind (run row17503Orientation.signs 8 0x321021766194725132512130321064a932a882a575a1a251a94121a0a21053a891a851a8)) = box17503_13_gram1055_run8 := by decide +kernel

private def box17503_13_gram1055_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1055_run8.bind (run row17503Orientation.signs 8 0x321021766194725132512130321064a932a882a5))).map Grid.toRows)
private def box17503_13_gram1055_run16 : Option (Grid 11) := box17503_13_gram1055_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1055_run16_eq : (box17503_13_gram1055_run8.bind (run row17503Orientation.signs 8 0x321021766194725132512130321064a932a882a5)) = box17503_13_gram1055_run16 := by decide +kernel

private def box17503_13_gram1055_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1055_run16.bind (run row17503Orientation.signs 2 0x32102176))).map Grid.toRows)
private def box17503_13_gram1055_run24 : Option (Grid 11) := box17503_13_gram1055_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1055_run24_eq : (box17503_13_gram1055_run16.bind (run row17503Orientation.signs 2 0x32102176)) = box17503_13_gram1055_run24 := by decide +kernel

private theorem box17503_13_gram1055_run : box17503_13_gram1053_right.bind (run row17503Orientation.signs 26 0x321021766194725132512130321064a932a882a575a1a251a94121a0a21053a891a851a85198a09895a3a3819381a08190818031) = box17503_13_gram1055_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x321021766194725132512130321064a932a882a575a1a251a94121a0a21053a891a851a85198a09895a3a3819381a08190818031 box17503_13_gram1055_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x321021766194725132512130321064a932a882a575a1a251a94121a0a21053a891a851a8 box17503_13_gram1055_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x321021766194725132512130321064a932a882a5 box17503_13_gram1055_run16_eq (box17503_13_gram1055_run24_eq)))

def box17503_13_gram1055 : Tree 11 := .close 26 0x321021766194725132512130321064a932a882a575a1a251a94121a0a21053a891a851a85198a09895a3a3819381a08190818031
private theorem box17503_13_gram1055_checked : box17503_13_gram1055.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1053_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1055_run (by decide +kernel)

def box17503_13_gram1053 : Tree 11 := .split 1 0x53a8 1 8 (164169362333132) box17503_13_gram1054 box17503_13_gram1055
private theorem box17503_13_gram1053_checked : box17503_13_gram1053.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1051_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1053_run box17503_13_gram1053_left_eq box17503_13_gram1053_right_eq box17503_13_gram1054_checked box17503_13_gram1055_checked

def box17503_13_gram1051 : Tree 11 := .split 11 0x619464a961a99081a371a941903191a891a4718387a1 8 10 (-138346814106351) box17503_13_gram1052 box17503_13_gram1053
private theorem box17503_13_gram1051_checked : box17503_13_gram1051.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1039_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1051_run box17503_13_gram1051_left_eq box17503_13_gram1051_right_eq box17503_13_gram1052_checked box17503_13_gram1053_checked

def box17503_13_gram1039 : Tree 11 := .split 1 0x8031 1 10 (113591201807175) box17503_13_gram1040 box17503_13_gram1051
private theorem box17503_13_gram1039_checked : box17503_13_gram1039.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1038_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1039_run box17503_13_gram1039_left_eq box17503_13_gram1039_right_eq box17503_13_gram1040_checked box17503_13_gram1051_checked

private def box17503_13_gram1056_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1038_right.bind (run row17503Orientation.signs 7 0x53a891a887a1a3819381a0818431))).map Grid.toRows)
private def box17503_13_gram1056_run0 : Option (Grid 11) := box17503_13_gram1056_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1056_run0_eq : (box17503_13_gram1038_right.bind (run row17503Orientation.signs 7 0x53a891a887a1a3819381a0818431)) = box17503_13_gram1056_run0 := by decide +kernel

private theorem box17503_13_gram1056_run : box17503_13_gram1038_right.bind (run row17503Orientation.signs 7 0x53a891a887a1a3819381a0818431) = box17503_13_gram1056_run0 :=
  box17503_13_gram1056_run0_eq

private def box17503_13_gram1056_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1056_run0 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram1056_left : Option (Grid 11) := box17503_13_gram1056_leftRows.map Grid.ofRows
private theorem box17503_13_gram1056_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1056_run0 0 0 1 10 (113591201807175) false = box17503_13_gram1056_left := by decide +kernel

private def box17503_13_gram1056_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1056_run0 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram1056_right : Option (Grid 11) := box17503_13_gram1056_rightRows.map Grid.ofRows
private theorem box17503_13_gram1056_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1056_run0 0 0 1 10 (113591201807175) true = box17503_13_gram1056_right := by decide +kernel

private def box17503_13_gram1057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1056_left.bind (run row17503Orientation.signs 8 0x429692a1321021303210213032a8a31054a1a041403151986194438164a961a995a882a595a384a1a941a310a210))).map Grid.toRows)
private def box17503_13_gram1057_run0 : Option (Grid 11) := box17503_13_gram1057_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1057_run0_eq : (box17503_13_gram1056_left.bind (run row17503Orientation.signs 8 0x429692a1321021303210213032a8a31054a1a041403151986194438164a961a995a882a595a384a1a941a310a210)) = box17503_13_gram1057_run0 := by decide +kernel

private def box17503_13_gram1057_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1057_run0.bind (run row17503Orientation.signs 8 0x429692a1321021303210213032a8a31054a1a041403151986194438164a9))).map Grid.toRows)
private def box17503_13_gram1057_run8 : Option (Grid 11) := box17503_13_gram1057_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1057_run8_eq : (box17503_13_gram1057_run0.bind (run row17503Orientation.signs 8 0x429692a1321021303210213032a8a31054a1a041403151986194438164a9)) = box17503_13_gram1057_run8 := by decide +kernel

private def box17503_13_gram1057_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1057_run8.bind (run row17503Orientation.signs 7 0x429692a1321021303210213032a8))).map Grid.toRows)
private def box17503_13_gram1057_run16 : Option (Grid 11) := box17503_13_gram1057_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1057_run16_eq : (box17503_13_gram1057_run8.bind (run row17503Orientation.signs 7 0x429692a1321021303210213032a8)) = box17503_13_gram1057_run16 := by decide +kernel

private theorem box17503_13_gram1057_run : box17503_13_gram1056_left.bind (run row17503Orientation.signs 23 0x429692a1321021303210213032a8a31054a1a041403151986194438164a961a995a882a595a384a1a941a310a210) = box17503_13_gram1057_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x429692a1321021303210213032a8a31054a1a041403151986194438164a961a995a882a595a384a1a941a310a210 box17503_13_gram1057_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x429692a1321021303210213032a8a31054a1a041403151986194438164a9 box17503_13_gram1057_run8_eq (box17503_13_gram1057_run16_eq))

private def box17503_13_gram1057_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1057_run16 0 0 8 10 (-138346814106351) false).map Grid.toRows)
private def box17503_13_gram1057_left : Option (Grid 11) := box17503_13_gram1057_leftRows.map Grid.ofRows
private theorem box17503_13_gram1057_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1057_run16 0 0 8 10 (-138346814106351) false = box17503_13_gram1057_left := by decide +kernel

private def box17503_13_gram1057_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1057_run16 0 0 8 10 (-138346814106351) true).map Grid.toRows)
private def box17503_13_gram1057_right : Option (Grid 11) := box17503_13_gram1057_rightRows.map Grid.ofRows
private theorem box17503_13_gram1057_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1057_run16 0 0 8 10 (-138346814106351) true = box17503_13_gram1057_right := by decide +kernel

private def box17503_13_gram1058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1057_left.bind (run row17503Orientation.signs 1 0x41a8))).map Grid.toRows)
private def box17503_13_gram1058_run0 : Option (Grid 11) := box17503_13_gram1058_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1058_run0_eq : (box17503_13_gram1057_left.bind (run row17503Orientation.signs 1 0x41a8)) = box17503_13_gram1058_run0 := by decide +kernel

private theorem box17503_13_gram1058_run : box17503_13_gram1057_left.bind (run row17503Orientation.signs 1 0x41a8) = box17503_13_gram1058_run0 :=
  box17503_13_gram1058_run0_eq

def box17503_13_gram1058 : Tree 11 := .close 1 0x41a8
private theorem box17503_13_gram1058_checked : box17503_13_gram1058.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1057_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1058_run (by decide +kernel)

private def box17503_13_gram1059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1057_right.bind (run row17503Orientation.signs 8 0x21a7217672a5a28561946482865242a1a27175617261823165212130321032a851984296a285824392a142a1a2514251213095a875a832a8))).map Grid.toRows)
private def box17503_13_gram1059_run0 : Option (Grid 11) := box17503_13_gram1059_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1059_run0_eq : (box17503_13_gram1057_right.bind (run row17503Orientation.signs 8 0x21a7217672a5a28561946482865242a1a27175617261823165212130321032a851984296a285824392a142a1a2514251213095a875a832a8)) = box17503_13_gram1059_run0 := by decide +kernel

private def box17503_13_gram1059_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1059_run0.bind (run row17503Orientation.signs 8 0x21a7217672a5a28561946482865242a1a27175617261823165212130321032a851984296a2858243))).map Grid.toRows)
private def box17503_13_gram1059_run8 : Option (Grid 11) := box17503_13_gram1059_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1059_run8_eq : (box17503_13_gram1059_run0.bind (run row17503Orientation.signs 8 0x21a7217672a5a28561946482865242a1a27175617261823165212130321032a851984296a2858243)) = box17503_13_gram1059_run8 := by decide +kernel

private def box17503_13_gram1059_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1059_run8.bind (run row17503Orientation.signs 8 0x21a7217672a5a28561946482865242a1a271756172618231))).map Grid.toRows)
private def box17503_13_gram1059_run16 : Option (Grid 11) := box17503_13_gram1059_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1059_run16_eq : (box17503_13_gram1059_run8.bind (run row17503Orientation.signs 8 0x21a7217672a5a28561946482865242a1a271756172618231)) = box17503_13_gram1059_run16 := by decide +kernel

private def box17503_13_gram1059_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1059_run16.bind (run row17503Orientation.signs 4 0x21a7217672a5a285))).map Grid.toRows)
private def box17503_13_gram1059_run24 : Option (Grid 11) := box17503_13_gram1059_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1059_run24_eq : (box17503_13_gram1059_run16.bind (run row17503Orientation.signs 4 0x21a7217672a5a285)) = box17503_13_gram1059_run24 := by decide +kernel

private theorem box17503_13_gram1059_run : box17503_13_gram1057_right.bind (run row17503Orientation.signs 28 0x21a7217672a5a28561946482865242a1a27175617261823165212130321032a851984296a285824392a142a1a2514251213095a875a832a8) = box17503_13_gram1059_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x21a7217672a5a28561946482865242a1a27175617261823165212130321032a851984296a285824392a142a1a2514251213095a875a832a8 box17503_13_gram1059_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x21a7217672a5a28561946482865242a1a27175617261823165212130321032a851984296a2858243 box17503_13_gram1059_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x21a7217672a5a28561946482865242a1a271756172618231 box17503_13_gram1059_run16_eq (box17503_13_gram1059_run24_eq)))

def box17503_13_gram1059 : Tree 11 := .close 28 0x21a7217672a5a28561946482865242a1a27175617261823165212130321032a851984296a285824392a142a1a2514251213095a875a832a8
private theorem box17503_13_gram1059_checked : box17503_13_gram1059.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1057_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1059_run (by decide +kernel)

def box17503_13_gram1057 : Tree 11 := .split 23 0x429692a1321021303210213032a8a31054a1a041403151986194438164a961a995a882a595a384a1a941a310a210 8 10 (-138346814106351) box17503_13_gram1058 box17503_13_gram1059
private theorem box17503_13_gram1057_checked : box17503_13_gram1057.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1056_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1057_run box17503_13_gram1057_left_eq box17503_13_gram1057_right_eq box17503_13_gram1058_checked box17503_13_gram1059_checked

private def box17503_13_gram1060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1056_right.bind (run row17503Orientation.signs 1 0x41a8))).map Grid.toRows)
private def box17503_13_gram1060_run0 : Option (Grid 11) := box17503_13_gram1060_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1060_run0_eq : (box17503_13_gram1056_right.bind (run row17503Orientation.signs 1 0x41a8)) = box17503_13_gram1060_run0 := by decide +kernel

private theorem box17503_13_gram1060_run : box17503_13_gram1056_right.bind (run row17503Orientation.signs 1 0x41a8) = box17503_13_gram1060_run0 :=
  box17503_13_gram1060_run0_eq

def box17503_13_gram1060 : Tree 11 := .close 1 0x41a8
private theorem box17503_13_gram1060_checked : box17503_13_gram1060.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1056_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1060_run (by decide +kernel)

def box17503_13_gram1056 : Tree 11 := .split 7 0x53a891a887a1a3819381a0818431 1 10 (113591201807175) box17503_13_gram1057 box17503_13_gram1060
private theorem box17503_13_gram1056_checked : box17503_13_gram1056.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1038_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1056_run box17503_13_gram1056_left_eq box17503_13_gram1056_right_eq box17503_13_gram1057_checked box17503_13_gram1060_checked

def box17503_13_gram1038 : Tree 11 := .split 5 0x9031938191a8a28587a1 1 8 (176191523173517) box17503_13_gram1039 box17503_13_gram1056
theorem box17503_13_gram1038_checked : box17503_13_gram1038.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1037_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1038_run box17503_13_gram1038_left_eq box17503_13_gram1038_right_eq box17503_13_gram1039_checked box17503_13_gram1056_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
