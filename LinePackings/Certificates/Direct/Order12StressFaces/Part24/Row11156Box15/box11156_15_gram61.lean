module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box15.Bounds

/-! # Gram checks for row 11156 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11156_15_gram61_run : box11156_15_gram37_right.bind (run row11156Orientation.signs 0 0x0) = box11156_15_gram37_right :=
  run_from_zero row11156Orientation.signs 0 box11156_15_gram37_right

private def box11156_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram37_right 0 0 3 4 (48915763228027) false).map Grid.toRows)
private def box11156_15_gram61_left : Option (Grid 12) := box11156_15_gram61_leftRows.map Grid.ofRows
private theorem box11156_15_gram61_left_eq : splitChild? row11156Orientation.signs box11156_15_gram37_right 0 0 3 4 (48915763228027) false = box11156_15_gram61_left := by decide +kernel

private def box11156_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram37_right 0 0 3 4 (48915763228027) true).map Grid.toRows)
private def box11156_15_gram61_right : Option (Grid 12) := box11156_15_gram61_rightRows.map Grid.ofRows
private theorem box11156_15_gram61_right_eq : splitChild? row11156Orientation.signs box11156_15_gram37_right 0 0 3 4 (48915763228027) true = box11156_15_gram61_right := by decide +kernel

private def box11156_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram61_left.bind (run row11156Orientation.signs 2 0x90414031))).map Grid.toRows)
private def box11156_15_gram62_run0 : Option (Grid 12) := box11156_15_gram62_run0Rows.map Grid.ofRows
private theorem box11156_15_gram62_run0_eq : (box11156_15_gram61_left.bind (run row11156Orientation.signs 2 0x90414031)) = box11156_15_gram62_run0 := by decide +kernel

private theorem box11156_15_gram62_run : box11156_15_gram61_left.bind (run row11156Orientation.signs 2 0x90414031) = box11156_15_gram62_run0 :=
  box11156_15_gram62_run0_eq

private def box11156_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram62_run0 0 0 3 6 (101596033640097) false).map Grid.toRows)
private def box11156_15_gram62_left : Option (Grid 12) := box11156_15_gram62_leftRows.map Grid.ofRows
private theorem box11156_15_gram62_left_eq : splitChild? row11156Orientation.signs box11156_15_gram62_run0 0 0 3 6 (101596033640097) false = box11156_15_gram62_left := by decide +kernel

private def box11156_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram62_run0 0 0 3 6 (101596033640097) true).map Grid.toRows)
private def box11156_15_gram62_right : Option (Grid 12) := box11156_15_gram62_rightRows.map Grid.ofRows
private theorem box11156_15_gram62_right_eq : splitChild? row11156Orientation.signs box11156_15_gram62_run0 0 0 3 6 (101596033640097) true = box11156_15_gram62_right := by decide +kernel

private def box11156_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram62_left.bind (run row11156Orientation.signs 2 0x93647163))).map Grid.toRows)
private def box11156_15_gram63_run0 : Option (Grid 12) := box11156_15_gram63_run0Rows.map Grid.ofRows
private theorem box11156_15_gram63_run0_eq : (box11156_15_gram62_left.bind (run row11156Orientation.signs 2 0x93647163)) = box11156_15_gram63_run0 := by decide +kernel

private theorem box11156_15_gram63_run : box11156_15_gram62_left.bind (run row11156Orientation.signs 2 0x93647163) = box11156_15_gram63_run0 :=
  box11156_15_gram63_run0_eq

private def box11156_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram63_run0 0 0 3 4 (39396067590814) false).map Grid.toRows)
private def box11156_15_gram63_left : Option (Grid 12) := box11156_15_gram63_leftRows.map Grid.ofRows
private theorem box11156_15_gram63_left_eq : splitChild? row11156Orientation.signs box11156_15_gram63_run0 0 0 3 4 (39396067590814) false = box11156_15_gram63_left := by decide +kernel

private def box11156_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram63_run0 0 0 3 4 (39396067590814) true).map Grid.toRows)
private def box11156_15_gram63_right : Option (Grid 12) := box11156_15_gram63_rightRows.map Grid.ofRows
private theorem box11156_15_gram63_right_eq : splitChild? row11156Orientation.signs box11156_15_gram63_run0 0 0 3 4 (39396067590814) true = box11156_15_gram63_right := by decide +kernel

private def box11156_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram63_left.bind (run row11156Orientation.signs 12 0xa398a3643240a097a6749364746370639043604374314031))).map Grid.toRows)
private def box11156_15_gram64_run0 : Option (Grid 12) := box11156_15_gram64_run0Rows.map Grid.ofRows
private theorem box11156_15_gram64_run0_eq : (box11156_15_gram63_left.bind (run row11156Orientation.signs 12 0xa398a3643240a097a6749364746370639043604374314031)) = box11156_15_gram64_run0 := by decide +kernel

private theorem box11156_15_gram64_run : box11156_15_gram63_left.bind (run row11156Orientation.signs 12 0xa398a3643240a097a6749364746370639043604374314031) = box11156_15_gram64_run0 :=
  box11156_15_gram64_run0_eq

private def box11156_15_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram64_run0 0 0 3 6 (96473200662490) false).map Grid.toRows)
private def box11156_15_gram64_left : Option (Grid 12) := box11156_15_gram64_leftRows.map Grid.ofRows
private theorem box11156_15_gram64_left_eq : splitChild? row11156Orientation.signs box11156_15_gram64_run0 0 0 3 6 (96473200662490) false = box11156_15_gram64_left := by decide +kernel

private def box11156_15_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram64_run0 0 0 3 6 (96473200662490) true).map Grid.toRows)
private def box11156_15_gram64_right : Option (Grid 12) := box11156_15_gram64_rightRows.map Grid.ofRows
private theorem box11156_15_gram64_right_eq : splitChild? row11156Orientation.signs box11156_15_gram64_run0 0 0 3 6 (96473200662490) true = box11156_15_gram64_right := by decide +kernel

private def box11156_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram64_left.bind (run row11156Orientation.signs 12 0x879090437261b4a597649364a164746354637063a6436143))).map Grid.toRows)
private def box11156_15_gram65_run0 : Option (Grid 12) := box11156_15_gram65_run0Rows.map Grid.ofRows
private theorem box11156_15_gram65_run0_eq : (box11156_15_gram64_left.bind (run row11156Orientation.signs 12 0x879090437261b4a597649364a164746354637063a6436143)) = box11156_15_gram65_run0 := by decide +kernel

private theorem box11156_15_gram65_run : box11156_15_gram64_left.bind (run row11156Orientation.signs 12 0x879090437261b4a597649364a164746354637063a6436143) = box11156_15_gram65_run0 :=
  box11156_15_gram65_run0_eq

private def box11156_15_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram65_run0 0 0 3 4 (34636219772208) false).map Grid.toRows)
private def box11156_15_gram65_left : Option (Grid 12) := box11156_15_gram65_leftRows.map Grid.ofRows
private theorem box11156_15_gram65_left_eq : splitChild? row11156Orientation.signs box11156_15_gram65_run0 0 0 3 4 (34636219772208) false = box11156_15_gram65_left := by decide +kernel

private def box11156_15_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram65_run0 0 0 3 4 (34636219772208) true).map Grid.toRows)
private def box11156_15_gram65_right : Option (Grid 12) := box11156_15_gram65_rightRows.map Grid.ofRows
private theorem box11156_15_gram65_right_eq : splitChild? row11156Orientation.signs box11156_15_gram65_run0 0 0 3 4 (34636219772208) true = box11156_15_gram65_right := by decide +kernel

private def box11156_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram65_left.bind (run row11156Orientation.signs 32 0x42b7b476b2a5b68565a4b854a2547263a643a243a341321054bab4a5b485a1545143217054bab476b4a5b6857263321054bab8a6b476b685b873b342b67121703210b1a65386718387637263a64386438143b1422170a34032104276a3845384a0848493726353617261326121703260b674b17493647463726370636543614360434031))).map Grid.toRows)
private def box11156_15_gram66_run0 : Option (Grid 12) := box11156_15_gram66_run0Rows.map Grid.ofRows
private theorem box11156_15_gram66_run0_eq : (box11156_15_gram65_left.bind (run row11156Orientation.signs 32 0x42b7b476b2a5b68565a4b854a2547263a643a243a341321054bab4a5b485a1545143217054bab476b4a5b6857263321054bab8a6b476b685b873b342b67121703210b1a65386718387637263a64386438143b1422170a34032104276a3845384a0848493726353617261326121703260b674b17493647463726370636543614360434031)) = box11156_15_gram66_run0 := by decide +kernel

private def box11156_15_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram66_run0.bind (run row11156Orientation.signs 32 0x42b7b476b2a5b68565a4b854a2547263a643a243a341321054bab4a5b485a1545143217054bab476b4a5b6857263321054bab8a6b476b685b873b342b67121703210b1a6))).map Grid.toRows)
private def box11156_15_gram66_run32 : Option (Grid 12) := box11156_15_gram66_run32Rows.map Grid.ofRows
private theorem box11156_15_gram66_run32_eq : (box11156_15_gram66_run0.bind (run row11156Orientation.signs 32 0x42b7b476b2a5b68565a4b854a2547263a643a243a341321054bab4a5b485a1545143217054bab476b4a5b6857263321054bab8a6b476b685b873b342b67121703210b1a6)) = box11156_15_gram66_run32 := by decide +kernel

private def box11156_15_gram66_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram66_run32.bind (run row11156Orientation.signs 2 0x42b7b476))).map Grid.toRows)
private def box11156_15_gram66_run64 : Option (Grid 12) := box11156_15_gram66_run64Rows.map Grid.ofRows
private theorem box11156_15_gram66_run64_eq : (box11156_15_gram66_run32.bind (run row11156Orientation.signs 2 0x42b7b476)) = box11156_15_gram66_run64 := by decide +kernel

private theorem box11156_15_gram66_run : box11156_15_gram65_left.bind (run row11156Orientation.signs 66 0x42b7b476b2a5b68565a4b854a2547263a643a243a341321054bab4a5b485a1545143217054bab476b4a5b6857263321054bab8a6b476b685b873b342b67121703210b1a65386718387637263a64386438143b1422170a34032104276a3845384a0848493726353617261326121703260b674b17493647463726370636543614360434031) = box11156_15_gram66_run64 :=
  run_from_eq row11156Orientation.signs 32 34 0x42b7b476b2a5b68565a4b854a2547263a643a243a341321054bab4a5b485a1545143217054bab476b4a5b6857263321054bab8a6b476b685b873b342b67121703210b1a65386718387637263a64386438143b1422170a34032104276a3845384a0848493726353617261326121703260b674b17493647463726370636543614360434031 box11156_15_gram66_run0_eq (run_from_eq row11156Orientation.signs 32 2 0x42b7b476b2a5b68565a4b854a2547263a643a243a341321054bab4a5b485a1545143217054bab476b4a5b6857263321054bab8a6b476b685b873b342b67121703210b1a6 box11156_15_gram66_run32_eq (box11156_15_gram66_run64_eq))

def box11156_15_gram66 : Tree 12 := .close 66 0x42b7b476b2a5b68565a4b854a2547263a643a243a341321054bab4a5b485a1545143217054bab476b4a5b6857263321054bab8a6b476b685b873b342b67121703210b1a65386718387637263a64386438143b1422170a34032104276a3845384a0848493726353617261326121703260b674b17493647463726370636543614360434031
private theorem box11156_15_gram66_checked : box11156_15_gram66.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram65_left = true :=
  Tree.checkToFrom_close_eq box11156_15_gram66_run (by decide +kernel)

private def box11156_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram65_right.bind (run row11156Orientation.signs 25 0x4362324042b7b476b2a5b685a254b8738763726342638643a243b34272613240b4a5a38484937463546365436143a3414031))).map Grid.toRows)
private def box11156_15_gram67_run0 : Option (Grid 12) := box11156_15_gram67_run0Rows.map Grid.ofRows
private theorem box11156_15_gram67_run0_eq : (box11156_15_gram65_right.bind (run row11156Orientation.signs 25 0x4362324042b7b476b2a5b685a254b8738763726342638643a243b34272613240b4a5a38484937463546365436143a3414031)) = box11156_15_gram67_run0 := by decide +kernel

private theorem box11156_15_gram67_run : box11156_15_gram65_right.bind (run row11156Orientation.signs 25 0x4362324042b7b476b2a5b685a254b8738763726342638643a243b34272613240b4a5a38484937463546365436143a3414031) = box11156_15_gram67_run0 :=
  box11156_15_gram67_run0_eq

def box11156_15_gram67 : Tree 12 := .close 25 0x4362324042b7b476b2a5b685a254b8738763726342638643a243b34272613240b4a5a38484937463546365436143a3414031
private theorem box11156_15_gram67_checked : box11156_15_gram67.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram65_right = true :=
  Tree.checkToFrom_close_eq box11156_15_gram67_run (by decide +kernel)

def box11156_15_gram65 : Tree 12 := .split 12 0x879090437261b4a597649364a164746354637063a6436143 3 4 (34636219772208) box11156_15_gram66 box11156_15_gram67
private theorem box11156_15_gram65_checked : box11156_15_gram65.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram64_left = true :=
  Tree.checkToFrom_split_eq box11156_15_gram65_run box11156_15_gram65_left_eq box11156_15_gram65_right_eq box11156_15_gram66_checked box11156_15_gram67_checked

private def box11156_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram64_right.bind (run row11156Orientation.signs 18 0x2170726372613261879032106194914390432170b4a59764936474635463726370636043))).map Grid.toRows)
private def box11156_15_gram68_run0 : Option (Grid 12) := box11156_15_gram68_run0Rows.map Grid.ofRows
private theorem box11156_15_gram68_run0_eq : (box11156_15_gram64_right.bind (run row11156Orientation.signs 18 0x2170726372613261879032106194914390432170b4a59764936474635463726370636043)) = box11156_15_gram68_run0 := by decide +kernel

private theorem box11156_15_gram68_run : box11156_15_gram64_right.bind (run row11156Orientation.signs 18 0x2170726372613261879032106194914390432170b4a59764936474635463726370636043) = box11156_15_gram68_run0 :=
  box11156_15_gram68_run0_eq

private def box11156_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram68_run0 0 0 3 4 (34636219772208) false).map Grid.toRows)
private def box11156_15_gram68_left : Option (Grid 12) := box11156_15_gram68_leftRows.map Grid.ofRows
private theorem box11156_15_gram68_left_eq : splitChild? row11156Orientation.signs box11156_15_gram68_run0 0 0 3 4 (34636219772208) false = box11156_15_gram68_left := by decide +kernel

private def box11156_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram68_run0 0 0 3 4 (34636219772208) true).map Grid.toRows)
private def box11156_15_gram68_right : Option (Grid 12) := box11156_15_gram68_rightRows.map Grid.ofRows
private theorem box11156_15_gram68_right_eq : splitChild? row11156Orientation.signs box11156_15_gram68_run0 0 0 3 4 (34636219772208) true = box11156_15_gram68_right := by decide +kernel

private def box11156_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram68_left.bind (run row11156Orientation.signs 32 0xb763b653b6436543b472b3425342324054ba42b7b476b376b4a5b2a5b68565a45384b674b864a2547263a243b671321054bab1a6b476b685a1647183b873a64386438143b342b1422170a3403210a384a0848793849387637263726132612170b674b17497649364746372637063654361436043a34140313210))).map Grid.toRows)
private def box11156_15_gram69_run0 : Option (Grid 12) := box11156_15_gram69_run0Rows.map Grid.ofRows
private theorem box11156_15_gram69_run0_eq : (box11156_15_gram68_left.bind (run row11156Orientation.signs 32 0xb763b653b6436543b472b3425342324054ba42b7b476b376b4a5b2a5b68565a45384b674b864a2547263a243b671321054bab1a6b476b685a1647183b873a64386438143b342b1422170a3403210a384a0848793849387637263726132612170b674b17497649364746372637063654361436043a34140313210)) = box11156_15_gram69_run0 := by decide +kernel

private def box11156_15_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram69_run0.bind (run row11156Orientation.signs 29 0xb763b653b6436543b472b3425342324054ba42b7b476b376b4a5b2a5b68565a45384b674b864a2547263a243b671321054bab1a6b476b685a164))).map Grid.toRows)
private def box11156_15_gram69_run32 : Option (Grid 12) := box11156_15_gram69_run32Rows.map Grid.ofRows
private theorem box11156_15_gram69_run32_eq : (box11156_15_gram69_run0.bind (run row11156Orientation.signs 29 0xb763b653b6436543b472b3425342324054ba42b7b476b376b4a5b2a5b68565a45384b674b864a2547263a243b671321054bab1a6b476b685a164)) = box11156_15_gram69_run32 := by decide +kernel

private theorem box11156_15_gram69_run : box11156_15_gram68_left.bind (run row11156Orientation.signs 61 0xb763b653b6436543b472b3425342324054ba42b7b476b376b4a5b2a5b68565a45384b674b864a2547263a243b671321054bab1a6b476b685a1647183b873a64386438143b342b1422170a3403210a384a0848793849387637263726132612170b674b17497649364746372637063654361436043a34140313210) = box11156_15_gram69_run32 :=
  run_from_eq row11156Orientation.signs 32 29 0xb763b653b6436543b472b3425342324054ba42b7b476b376b4a5b2a5b68565a45384b674b864a2547263a243b671321054bab1a6b476b685a1647183b873a64386438143b342b1422170a3403210a384a0848793849387637263726132612170b674b17497649364746372637063654361436043a34140313210 box11156_15_gram69_run0_eq (box11156_15_gram69_run32_eq)

def box11156_15_gram69 : Tree 12 := .close 61 0xb763b653b6436543b472b3425342324054ba42b7b476b376b4a5b2a5b68565a45384b674b864a2547263a243b671321054bab1a6b476b685a1647183b873a64386438143b342b1422170a3403210a384a0848793849387637263726132612170b674b17497649364746372637063654361436043a34140313210
private theorem box11156_15_gram69_checked : box11156_15_gram69.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram68_left = true :=
  Tree.checkToFrom_close_eq box11156_15_gram69_run (by decide +kernel)

private def box11156_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram68_right.bind (run row11156Orientation.signs 20 0x42b7b476b2a5b685a254b8738763726342638643a243b3423240b4a5a384849354636543a3414031))).map Grid.toRows)
private def box11156_15_gram70_run0 : Option (Grid 12) := box11156_15_gram70_run0Rows.map Grid.ofRows
private theorem box11156_15_gram70_run0_eq : (box11156_15_gram68_right.bind (run row11156Orientation.signs 20 0x42b7b476b2a5b685a254b8738763726342638643a243b3423240b4a5a384849354636543a3414031)) = box11156_15_gram70_run0 := by decide +kernel

private theorem box11156_15_gram70_run : box11156_15_gram68_right.bind (run row11156Orientation.signs 20 0x42b7b476b2a5b685a254b8738763726342638643a243b3423240b4a5a384849354636543a3414031) = box11156_15_gram70_run0 :=
  box11156_15_gram70_run0_eq

def box11156_15_gram70 : Tree 12 := .close 20 0x42b7b476b2a5b685a254b8738763726342638643a243b3423240b4a5a384849354636543a3414031
private theorem box11156_15_gram70_checked : box11156_15_gram70.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram68_right = true :=
  Tree.checkToFrom_close_eq box11156_15_gram70_run (by decide +kernel)

def box11156_15_gram68 : Tree 12 := .split 18 0x2170726372613261879032106194914390432170b4a59764936474635463726370636043 3 4 (34636219772208) box11156_15_gram69 box11156_15_gram70
private theorem box11156_15_gram68_checked : box11156_15_gram68.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram64_right = true :=
  Tree.checkToFrom_split_eq box11156_15_gram68_run box11156_15_gram68_left_eq box11156_15_gram68_right_eq box11156_15_gram69_checked box11156_15_gram70_checked

def box11156_15_gram64 : Tree 12 := .split 12 0xa398a3643240a097a6749364746370639043604374314031 3 6 (96473200662490) box11156_15_gram65 box11156_15_gram68
private theorem box11156_15_gram64_checked : box11156_15_gram64.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram63_left = true :=
  Tree.checkToFrom_split_eq box11156_15_gram64_run box11156_15_gram64_left_eq box11156_15_gram64_right_eq box11156_15_gram65_checked box11156_15_gram68_checked

private def box11156_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram63_right.bind (run row11156Orientation.signs 32 0x54bab4a5b042b48054bab4a5b2a5a254b042b48054bab4a5b2a5a254b042b48054bab4a5b042b48054bab4a5b2a5a254b073b342b04254bab4a554bab480b073b342b042b2a5a243a3988043b0327261a3406194a084a254849342639143b34232407430a097b4a593645463706390436043a3414031))).map Grid.toRows)
private def box11156_15_gram71_run0 : Option (Grid 12) := box11156_15_gram71_run0Rows.map Grid.ofRows
private theorem box11156_15_gram71_run0_eq : (box11156_15_gram63_right.bind (run row11156Orientation.signs 32 0x54bab4a5b042b48054bab4a5b2a5a254b042b48054bab4a5b2a5a254b042b48054bab4a5b042b48054bab4a5b2a5a254b073b342b04254bab4a554bab480b073b342b042b2a5a243a3988043b0327261a3406194a084a254849342639143b34232407430a097b4a593645463706390436043a3414031)) = box11156_15_gram71_run0 := by decide +kernel

private def box11156_15_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram71_run0.bind (run row11156Orientation.signs 27 0x54bab4a5b042b48054bab4a5b2a5a254b042b48054bab4a5b2a5a254b042b48054bab4a5b042b48054bab4a5b2a5a254b073b342b042))).map Grid.toRows)
private def box11156_15_gram71_run32 : Option (Grid 12) := box11156_15_gram71_run32Rows.map Grid.ofRows
private theorem box11156_15_gram71_run32_eq : (box11156_15_gram71_run0.bind (run row11156Orientation.signs 27 0x54bab4a5b042b48054bab4a5b2a5a254b042b48054bab4a5b2a5a254b042b48054bab4a5b042b48054bab4a5b2a5a254b073b342b042)) = box11156_15_gram71_run32 := by decide +kernel

private theorem box11156_15_gram71_run : box11156_15_gram63_right.bind (run row11156Orientation.signs 59 0x54bab4a5b042b48054bab4a5b2a5a254b042b48054bab4a5b2a5a254b042b48054bab4a5b042b48054bab4a5b2a5a254b073b342b04254bab4a554bab480b073b342b042b2a5a243a3988043b0327261a3406194a084a254849342639143b34232407430a097b4a593645463706390436043a3414031) = box11156_15_gram71_run32 :=
  run_from_eq row11156Orientation.signs 32 27 0x54bab4a5b042b48054bab4a5b2a5a254b042b48054bab4a5b2a5a254b042b48054bab4a5b042b48054bab4a5b2a5a254b073b342b04254bab4a554bab480b073b342b042b2a5a243a3988043b0327261a3406194a084a254849342639143b34232407430a097b4a593645463706390436043a3414031 box11156_15_gram71_run0_eq (box11156_15_gram71_run32_eq)

private def box11156_15_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram71_run32 0 0 3 6 (96473200662490) false).map Grid.toRows)
private def box11156_15_gram71_left : Option (Grid 12) := box11156_15_gram71_leftRows.map Grid.ofRows
private theorem box11156_15_gram71_left_eq : splitChild? row11156Orientation.signs box11156_15_gram71_run32 0 0 3 6 (96473200662490) false = box11156_15_gram71_left := by decide +kernel

private def box11156_15_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram71_run32 0 0 3 6 (96473200662490) true).map Grid.toRows)
private def box11156_15_gram71_right : Option (Grid 12) := box11156_15_gram71_rightRows.map Grid.ofRows
private theorem box11156_15_gram71_right_eq : splitChild? row11156Orientation.signs box11156_15_gram71_run32 0 0 3 6 (96473200662490) true = box11156_15_gram71_right := by decide +kernel

private def box11156_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram71_left.bind (run row11156Orientation.signs 8 0x42b7b4a5b2a5a254746372634263b480))).map Grid.toRows)
private def box11156_15_gram72_run0 : Option (Grid 12) := box11156_15_gram72_run0Rows.map Grid.ofRows
private theorem box11156_15_gram72_run0_eq : (box11156_15_gram71_left.bind (run row11156Orientation.signs 8 0x42b7b4a5b2a5a254746372634263b480)) = box11156_15_gram72_run0 := by decide +kernel

private theorem box11156_15_gram72_run : box11156_15_gram71_left.bind (run row11156Orientation.signs 8 0x42b7b4a5b2a5a254746372634263b480) = box11156_15_gram72_run0 :=
  box11156_15_gram72_run0_eq

def box11156_15_gram72 : Tree 12 := .close 8 0x42b7b4a5b2a5a254746372634263b480
private theorem box11156_15_gram72_checked : box11156_15_gram72.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram71_left = true :=
  Tree.checkToFrom_close_eq box11156_15_gram72_run (by decide +kernel)

private def box11156_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram71_right.bind (run row11156Orientation.signs 9 0x32b7b376b685b673726386436543b342b840))).map Grid.toRows)
private def box11156_15_gram73_run0 : Option (Grid 12) := box11156_15_gram73_run0Rows.map Grid.ofRows
private theorem box11156_15_gram73_run0_eq : (box11156_15_gram71_right.bind (run row11156Orientation.signs 9 0x32b7b376b685b673726386436543b342b840)) = box11156_15_gram73_run0 := by decide +kernel

private theorem box11156_15_gram73_run : box11156_15_gram71_right.bind (run row11156Orientation.signs 9 0x32b7b376b685b673726386436543b342b840) = box11156_15_gram73_run0 :=
  box11156_15_gram73_run0_eq

def box11156_15_gram73 : Tree 12 := .close 9 0x32b7b376b685b673726386436543b342b840
private theorem box11156_15_gram73_checked : box11156_15_gram73.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram71_right = true :=
  Tree.checkToFrom_close_eq box11156_15_gram73_run (by decide +kernel)

def box11156_15_gram71 : Tree 12 := .split 59 0x54bab4a5b042b48054bab4a5b2a5a254b042b48054bab4a5b2a5a254b042b48054bab4a5b042b48054bab4a5b2a5a254b073b342b04254bab4a554bab480b073b342b042b2a5a243a3988043b0327261a3406194a084a254849342639143b34232407430a097b4a593645463706390436043a3414031 3 6 (96473200662490) box11156_15_gram72 box11156_15_gram73
private theorem box11156_15_gram71_checked : box11156_15_gram71.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram63_right = true :=
  Tree.checkToFrom_split_eq box11156_15_gram71_run box11156_15_gram71_left_eq box11156_15_gram71_right_eq box11156_15_gram72_checked box11156_15_gram73_checked

def box11156_15_gram63 : Tree 12 := .split 2 0x93647163 3 4 (39396067590814) box11156_15_gram64 box11156_15_gram71
private theorem box11156_15_gram63_checked : box11156_15_gram63.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram62_left = true :=
  Tree.checkToFrom_split_eq box11156_15_gram63_run box11156_15_gram63_left_eq box11156_15_gram63_right_eq box11156_15_gram64_checked box11156_15_gram71_checked

private def box11156_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram62_right.bind (run row11156Orientation.signs 1 0x7163))).map Grid.toRows)
private def box11156_15_gram74_run0 : Option (Grid 12) := box11156_15_gram74_run0Rows.map Grid.ofRows
private theorem box11156_15_gram74_run0_eq : (box11156_15_gram62_right.bind (run row11156Orientation.signs 1 0x7163)) = box11156_15_gram74_run0 := by decide +kernel

private theorem box11156_15_gram74_run : box11156_15_gram62_right.bind (run row11156Orientation.signs 1 0x7163) = box11156_15_gram74_run0 :=
  box11156_15_gram74_run0_eq

private def box11156_15_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram74_run0 0 0 3 4 (39396067590814) false).map Grid.toRows)
private def box11156_15_gram74_left : Option (Grid 12) := box11156_15_gram74_leftRows.map Grid.ofRows
private theorem box11156_15_gram74_left_eq : splitChild? row11156Orientation.signs box11156_15_gram74_run0 0 0 3 4 (39396067590814) false = box11156_15_gram74_left := by decide +kernel

private def box11156_15_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram74_run0 0 0 3 4 (39396067590814) true).map Grid.toRows)
private def box11156_15_gram74_right : Option (Grid 12) := box11156_15_gram74_rightRows.map Grid.ofRows
private theorem box11156_15_gram74_right_eq : splitChild? row11156Orientation.signs box11156_15_gram74_run0 0 0 3 4 (39396067590814) true = box11156_15_gram74_right := by decide +kernel

private def box11156_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram74_left.bind (run row11156Orientation.signs 5 0x2140a674746374314031))).map Grid.toRows)
private def box11156_15_gram75_run0 : Option (Grid 12) := box11156_15_gram75_run0Rows.map Grid.ofRows
private theorem box11156_15_gram75_run0_eq : (box11156_15_gram74_left.bind (run row11156Orientation.signs 5 0x2140a674746374314031)) = box11156_15_gram75_run0 := by decide +kernel

private theorem box11156_15_gram75_run : box11156_15_gram74_left.bind (run row11156Orientation.signs 5 0x2140a674746374314031) = box11156_15_gram75_run0 :=
  box11156_15_gram75_run0_eq

private def box11156_15_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram75_run0 0 0 3 6 (106718866617704) false).map Grid.toRows)
private def box11156_15_gram75_left : Option (Grid 12) := box11156_15_gram75_leftRows.map Grid.ofRows
private theorem box11156_15_gram75_left_eq : splitChild? row11156Orientation.signs box11156_15_gram75_run0 0 0 3 6 (106718866617704) false = box11156_15_gram75_left := by decide +kernel

private def box11156_15_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram75_run0 0 0 3 6 (106718866617704) true).map Grid.toRows)
private def box11156_15_gram75_right : Option (Grid 12) := box11156_15_gram75_rightRows.map Grid.ofRows
private theorem box11156_15_gram75_right_eq : splitChild? row11156Orientation.signs box11156_15_gram75_run0 0 0 3 6 (106718866617704) true = box11156_15_gram75_right := by decide +kernel

private def box11156_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram75_left.bind (run row11156Orientation.signs 11 0x87909043a398b4a59764a36493647463546370636043))).map Grid.toRows)
private def box11156_15_gram76_run0 : Option (Grid 12) := box11156_15_gram76_run0Rows.map Grid.ofRows
private theorem box11156_15_gram76_run0_eq : (box11156_15_gram75_left.bind (run row11156Orientation.signs 11 0x87909043a398b4a59764a36493647463546370636043)) = box11156_15_gram76_run0 := by decide +kernel

private theorem box11156_15_gram76_run : box11156_15_gram75_left.bind (run row11156Orientation.signs 11 0x87909043a398b4a59764a36493647463546370636043) = box11156_15_gram76_run0 :=
  box11156_15_gram76_run0_eq

private def box11156_15_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram76_run0 0 0 3 4 (34636219772208) false).map Grid.toRows)
private def box11156_15_gram76_left : Option (Grid 12) := box11156_15_gram76_leftRows.map Grid.ofRows
private theorem box11156_15_gram76_left_eq : splitChild? row11156Orientation.signs box11156_15_gram76_run0 0 0 3 4 (34636219772208) false = box11156_15_gram76_left := by decide +kernel

private def box11156_15_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram76_run0 0 0 3 4 (34636219772208) true).map Grid.toRows)
private def box11156_15_gram76_right : Option (Grid 12) := box11156_15_gram76_rightRows.map Grid.ofRows
private theorem box11156_15_gram76_right_eq : splitChild? row11156Orientation.signs box11156_15_gram76_run0 0 0 3 4 (34636219772208) true = box11156_15_gram76_right := by decide +kernel

private def box11156_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram76_left.bind (run row11156Orientation.signs 32 0x21b7b176b2a5b68565a4b1a4b674a164a254a15472634263a643a2435143321054ba5386b476b6857183b87386438143b34221703210a38487938493726353427261326121709764936474637263706365436143604340313210))).map Grid.toRows)
private def box11156_15_gram77_run0 : Option (Grid 12) := box11156_15_gram77_run0Rows.map Grid.ofRows
private theorem box11156_15_gram77_run0_eq : (box11156_15_gram76_left.bind (run row11156Orientation.signs 32 0x21b7b176b2a5b68565a4b1a4b674a164a254a15472634263a643a2435143321054ba5386b476b6857183b87386438143b34221703210a38487938493726353427261326121709764936474637263706365436143604340313210)) = box11156_15_gram77_run0 := by decide +kernel

private def box11156_15_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram77_run0.bind (run row11156Orientation.signs 13 0x21b7b176b2a5b68565a4b1a4b674a164a254a15472634263a643))).map Grid.toRows)
private def box11156_15_gram77_run32 : Option (Grid 12) := box11156_15_gram77_run32Rows.map Grid.ofRows
private theorem box11156_15_gram77_run32_eq : (box11156_15_gram77_run0.bind (run row11156Orientation.signs 13 0x21b7b176b2a5b68565a4b1a4b674a164a254a15472634263a643)) = box11156_15_gram77_run32 := by decide +kernel

private theorem box11156_15_gram77_run : box11156_15_gram76_left.bind (run row11156Orientation.signs 45 0x21b7b176b2a5b68565a4b1a4b674a164a254a15472634263a643a2435143321054ba5386b476b6857183b87386438143b34221703210a38487938493726353427261326121709764936474637263706365436143604340313210) = box11156_15_gram77_run32 :=
  run_from_eq row11156Orientation.signs 32 13 0x21b7b176b2a5b68565a4b1a4b674a164a254a15472634263a643a2435143321054ba5386b476b6857183b87386438143b34221703210a38487938493726353427261326121709764936474637263706365436143604340313210 box11156_15_gram77_run0_eq (box11156_15_gram77_run32_eq)

def box11156_15_gram77 : Tree 12 := .close 45 0x21b7b176b2a5b68565a4b1a4b674a164a254a15472634263a643a2435143321054ba5386b476b6857183b87386438143b34221703210a38487938493726353427261326121709764936474637263706365436143604340313210
private theorem box11156_15_gram77_checked : box11156_15_gram77.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram76_left = true :=
  Tree.checkToFrom_close_eq box11156_15_gram77_run (by decide +kernel)

private def box11156_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram76_right.bind (run row11156Orientation.signs 22 0x32b7b376b2a5b685a254b8738763726342638643a243b342a3413240b4a5a384a16484935463a64365434031))).map Grid.toRows)
private def box11156_15_gram78_run0 : Option (Grid 12) := box11156_15_gram78_run0Rows.map Grid.ofRows
private theorem box11156_15_gram78_run0_eq : (box11156_15_gram76_right.bind (run row11156Orientation.signs 22 0x32b7b376b2a5b685a254b8738763726342638643a243b342a3413240b4a5a384a16484935463a64365434031)) = box11156_15_gram78_run0 := by decide +kernel

private theorem box11156_15_gram78_run : box11156_15_gram76_right.bind (run row11156Orientation.signs 22 0x32b7b376b2a5b685a254b8738763726342638643a243b342a3413240b4a5a384a16484935463a64365434031) = box11156_15_gram78_run0 :=
  box11156_15_gram78_run0_eq

def box11156_15_gram78 : Tree 12 := .close 22 0x32b7b376b2a5b685a254b8738763726342638643a243b342a3413240b4a5a384a16484935463a64365434031
private theorem box11156_15_gram78_checked : box11156_15_gram78.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram76_right = true :=
  Tree.checkToFrom_close_eq box11156_15_gram78_run (by decide +kernel)

def box11156_15_gram76 : Tree 12 := .split 11 0x87909043a398b4a59764a36493647463546370636043 3 4 (34636219772208) box11156_15_gram77 box11156_15_gram78
private theorem box11156_15_gram76_checked : box11156_15_gram76.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram75_left = true :=
  Tree.checkToFrom_split_eq box11156_15_gram76_run box11156_15_gram76_left_eq box11156_15_gram76_right_eq box11156_15_gram77_checked box11156_15_gram78_checked

private def box11156_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram75_right.bind (run row11156Orientation.signs 19 0x8790b35484939043b3422170a398b4a59764a364936453648463746354637263706360433210))).map Grid.toRows)
private def box11156_15_gram79_run0 : Option (Grid 12) := box11156_15_gram79_run0Rows.map Grid.ofRows
private theorem box11156_15_gram79_run0_eq : (box11156_15_gram75_right.bind (run row11156Orientation.signs 19 0x8790b35484939043b3422170a398b4a59764a364936453648463746354637263706360433210)) = box11156_15_gram79_run0 := by decide +kernel

private theorem box11156_15_gram79_run : box11156_15_gram75_right.bind (run row11156Orientation.signs 19 0x8790b35484939043b3422170a398b4a59764a364936453648463746354637263706360433210) = box11156_15_gram79_run0 :=
  box11156_15_gram79_run0_eq

private def box11156_15_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram79_run0 0 0 3 4 (34636219772208) false).map Grid.toRows)
private def box11156_15_gram79_left : Option (Grid 12) := box11156_15_gram79_leftRows.map Grid.ofRows
private theorem box11156_15_gram79_left_eq : splitChild? row11156Orientation.signs box11156_15_gram79_run0 0 0 3 4 (34636219772208) false = box11156_15_gram79_left := by decide +kernel

private def box11156_15_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram79_run0 0 0 3 4 (34636219772208) true).map Grid.toRows)
private def box11156_15_gram79_right : Option (Grid 12) := box11156_15_gram79_rightRows.map Grid.ofRows
private theorem box11156_15_gram79_right_eq : splitChild? row11156Orientation.signs box11156_15_gram79_run0 0 0 3 4 (34636219772208) true = box11156_15_gram79_right := by decide +kernel

private def box11156_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram79_left.bind (run row11156Orientation.signs 32 0x21b7b176b2a5b685b1a4b674a164a254a1547183b87372634263a6438643a24381435143a341321054bab476b685a384a15487938493b8738643326121705186936487938493876374637263706386436543814361436043b34240313210))).map Grid.toRows)
private def box11156_15_gram80_run0 : Option (Grid 12) := box11156_15_gram80_run0Rows.map Grid.ofRows
private theorem box11156_15_gram80_run0_eq : (box11156_15_gram79_left.bind (run row11156Orientation.signs 32 0x21b7b176b2a5b685b1a4b674a164a254a1547183b87372634263a6438643a24381435143a341321054bab476b685a384a15487938493b8738643326121705186936487938493876374637263706386436543814361436043b34240313210)) = box11156_15_gram80_run0 := by decide +kernel

private def box11156_15_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram80_run0.bind (run row11156Orientation.signs 15 0x21b7b176b2a5b685b1a4b674a164a254a1547183b87372634263a6438643))).map Grid.toRows)
private def box11156_15_gram80_run32 : Option (Grid 12) := box11156_15_gram80_run32Rows.map Grid.ofRows
private theorem box11156_15_gram80_run32_eq : (box11156_15_gram80_run0.bind (run row11156Orientation.signs 15 0x21b7b176b2a5b685b1a4b674a164a254a1547183b87372634263a6438643)) = box11156_15_gram80_run32 := by decide +kernel

private theorem box11156_15_gram80_run : box11156_15_gram79_left.bind (run row11156Orientation.signs 47 0x21b7b176b2a5b685b1a4b674a164a254a1547183b87372634263a6438643a24381435143a341321054bab476b685a384a15487938493b8738643326121705186936487938493876374637263706386436543814361436043b34240313210) = box11156_15_gram80_run32 :=
  run_from_eq row11156Orientation.signs 32 15 0x21b7b176b2a5b685b1a4b674a164a254a1547183b87372634263a6438643a24381435143a341321054bab476b685a384a15487938493b8738643326121705186936487938493876374637263706386436543814361436043b34240313210 box11156_15_gram80_run0_eq (box11156_15_gram80_run32_eq)

def box11156_15_gram80 : Tree 12 := .close 47 0x21b7b176b2a5b685b1a4b674a164a254a1547183b87372634263a6438643a24381435143a341321054bab476b685a384a15487938493b8738643326121705186936487938493876374637263706386436543814361436043b34240313210
private theorem box11156_15_gram80_checked : box11156_15_gram80.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram79_left = true :=
  Tree.checkToFrom_close_eq box11156_15_gram80_run (by decide +kernel)

private def box11156_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram79_right.bind (run row11156Orientation.signs 27 0xa2b5b2a5b274a25472634263a2437261324054bab476b4a5b6856194a38432648493b8738763846374635463864365439143a3414031))).map Grid.toRows)
private def box11156_15_gram81_run0 : Option (Grid 12) := box11156_15_gram81_run0Rows.map Grid.ofRows
private theorem box11156_15_gram81_run0_eq : (box11156_15_gram79_right.bind (run row11156Orientation.signs 27 0xa2b5b2a5b274a25472634263a2437261324054bab476b4a5b6856194a38432648493b8738763846374635463864365439143a3414031)) = box11156_15_gram81_run0 := by decide +kernel

private theorem box11156_15_gram81_run : box11156_15_gram79_right.bind (run row11156Orientation.signs 27 0xa2b5b2a5b274a25472634263a2437261324054bab476b4a5b6856194a38432648493b8738763846374635463864365439143a3414031) = box11156_15_gram81_run0 :=
  box11156_15_gram81_run0_eq

def box11156_15_gram81 : Tree 12 := .close 27 0xa2b5b2a5b274a25472634263a2437261324054bab476b4a5b6856194a38432648493b8738763846374635463864365439143a3414031
private theorem box11156_15_gram81_checked : box11156_15_gram81.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram79_right = true :=
  Tree.checkToFrom_close_eq box11156_15_gram81_run (by decide +kernel)

def box11156_15_gram79 : Tree 12 := .split 19 0x8790b35484939043b3422170a398b4a59764a364936453648463746354637263706360433210 3 4 (34636219772208) box11156_15_gram80 box11156_15_gram81
private theorem box11156_15_gram79_checked : box11156_15_gram79.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram75_right = true :=
  Tree.checkToFrom_split_eq box11156_15_gram79_run box11156_15_gram79_left_eq box11156_15_gram79_right_eq box11156_15_gram80_checked box11156_15_gram81_checked

def box11156_15_gram75 : Tree 12 := .split 5 0x2140a674746374314031 3 6 (106718866617704) box11156_15_gram76 box11156_15_gram79
private theorem box11156_15_gram75_checked : box11156_15_gram75.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram74_left = true :=
  Tree.checkToFrom_split_eq box11156_15_gram75_run box11156_15_gram75_left_eq box11156_15_gram75_right_eq box11156_15_gram76_checked box11156_15_gram79_checked

private def box11156_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram74_right.bind (run row11156Orientation.signs 17 0xb172b142b1327132b140213032b7b0737263b3423240b4a532645463706360434031))).map Grid.toRows)
private def box11156_15_gram82_run0 : Option (Grid 12) := box11156_15_gram82_run0Rows.map Grid.ofRows
private theorem box11156_15_gram82_run0_eq : (box11156_15_gram74_right.bind (run row11156Orientation.signs 17 0xb172b142b1327132b140213032b7b0737263b3423240b4a532645463706360434031)) = box11156_15_gram82_run0 := by decide +kernel

private theorem box11156_15_gram82_run : box11156_15_gram74_right.bind (run row11156Orientation.signs 17 0xb172b142b1327132b140213032b7b0737263b3423240b4a532645463706360434031) = box11156_15_gram82_run0 :=
  box11156_15_gram82_run0_eq

def box11156_15_gram82 : Tree 12 := .close 17 0xb172b142b1327132b140213032b7b0737263b3423240b4a532645463706360434031
private theorem box11156_15_gram82_checked : box11156_15_gram82.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram74_right = true :=
  Tree.checkToFrom_close_eq box11156_15_gram82_run (by decide +kernel)

def box11156_15_gram74 : Tree 12 := .split 1 0x7163 3 4 (39396067590814) box11156_15_gram75 box11156_15_gram82
private theorem box11156_15_gram74_checked : box11156_15_gram74.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram62_right = true :=
  Tree.checkToFrom_split_eq box11156_15_gram74_run box11156_15_gram74_left_eq box11156_15_gram74_right_eq box11156_15_gram75_checked box11156_15_gram82_checked

def box11156_15_gram62 : Tree 12 := .split 2 0x90414031 3 6 (101596033640097) box11156_15_gram63 box11156_15_gram74
private theorem box11156_15_gram62_checked : box11156_15_gram62.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram61_left = true :=
  Tree.checkToFrom_split_eq box11156_15_gram62_run box11156_15_gram62_left_eq box11156_15_gram62_right_eq box11156_15_gram63_checked box11156_15_gram74_checked

private def box11156_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram61_right.bind (run row11156Orientation.signs 9 0xb342426392433240b4a59364326454634031))).map Grid.toRows)
private def box11156_15_gram83_run0 : Option (Grid 12) := box11156_15_gram83_run0Rows.map Grid.ofRows
private theorem box11156_15_gram83_run0_eq : (box11156_15_gram61_right.bind (run row11156Orientation.signs 9 0xb342426392433240b4a59364326454634031)) = box11156_15_gram83_run0 := by decide +kernel

private theorem box11156_15_gram83_run : box11156_15_gram61_right.bind (run row11156Orientation.signs 9 0xb342426392433240b4a59364326454634031) = box11156_15_gram83_run0 :=
  box11156_15_gram83_run0_eq

private def box11156_15_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram83_run0 0 0 3 6 (101596033640097) false).map Grid.toRows)
private def box11156_15_gram83_left : Option (Grid 12) := box11156_15_gram83_leftRows.map Grid.ofRows
private theorem box11156_15_gram83_left_eq : splitChild? row11156Orientation.signs box11156_15_gram83_run0 0 0 3 6 (101596033640097) false = box11156_15_gram83_left := by decide +kernel

private def box11156_15_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram83_run0 0 0 3 6 (101596033640097) true).map Grid.toRows)
private def box11156_15_gram83_right : Option (Grid 12) := box11156_15_gram83_rightRows.map Grid.ofRows
private theorem box11156_15_gram83_right_eq : splitChild? row11156Orientation.signs box11156_15_gram83_run0 0 0 3 6 (101596033640097) true = box11156_15_gram83_right := by decide +kernel

private def box11156_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram83_left.bind (run row11156Orientation.signs 32 0x804384908043849080438490b073706380439062b342b042603184909264b073426370636143804390626031849032406194914390439062b4a5936492645463426360436031))).map Grid.toRows)
private def box11156_15_gram84_run0 : Option (Grid 12) := box11156_15_gram84_run0Rows.map Grid.ofRows
private theorem box11156_15_gram84_run0_eq : (box11156_15_gram83_left.bind (run row11156Orientation.signs 32 0x804384908043849080438490b073706380439062b342b042603184909264b073426370636143804390626031849032406194914390439062b4a5936492645463426360436031)) = box11156_15_gram84_run0 := by decide +kernel

private def box11156_15_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram84_run0.bind (run row11156Orientation.signs 3 0x804384908043))).map Grid.toRows)
private def box11156_15_gram84_run32 : Option (Grid 12) := box11156_15_gram84_run32Rows.map Grid.ofRows
private theorem box11156_15_gram84_run32_eq : (box11156_15_gram84_run0.bind (run row11156Orientation.signs 3 0x804384908043)) = box11156_15_gram84_run32 := by decide +kernel

private theorem box11156_15_gram84_run : box11156_15_gram83_left.bind (run row11156Orientation.signs 35 0x804384908043849080438490b073706380439062b342b042603184909264b073426370636143804390626031849032406194914390439062b4a5936492645463426360436031) = box11156_15_gram84_run32 :=
  run_from_eq row11156Orientation.signs 32 3 0x804384908043849080438490b073706380439062b342b042603184909264b073426370636143804390626031849032406194914390439062b4a5936492645463426360436031 box11156_15_gram84_run0_eq (box11156_15_gram84_run32_eq)

private def box11156_15_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram84_run32 0 0 3 4 (58435458865239) false).map Grid.toRows)
private def box11156_15_gram84_left : Option (Grid 12) := box11156_15_gram84_leftRows.map Grid.ofRows
private theorem box11156_15_gram84_left_eq : splitChild? row11156Orientation.signs box11156_15_gram84_run32 0 0 3 4 (58435458865239) false = box11156_15_gram84_left := by decide +kernel

private def box11156_15_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram84_run32 0 0 3 4 (58435458865239) true).map Grid.toRows)
private def box11156_15_gram84_right : Option (Grid 12) := box11156_15_gram84_rightRows.map Grid.ofRows
private theorem box11156_15_gram84_right_eq : splitChild? row11156Orientation.signs box11156_15_gram84_run32 0 0 3 4 (58435458865239) true = box11156_15_gram84_right := by decide +kernel

private def box11156_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram84_left.bind (run row11156Orientation.signs 13 0x6321213032b7b376b685b673726386436543b3428490b8403240))).map Grid.toRows)
private def box11156_15_gram85_run0 : Option (Grid 12) := box11156_15_gram85_run0Rows.map Grid.ofRows
private theorem box11156_15_gram85_run0_eq : (box11156_15_gram84_left.bind (run row11156Orientation.signs 13 0x6321213032b7b376b685b673726386436543b3428490b8403240)) = box11156_15_gram85_run0 := by decide +kernel

private theorem box11156_15_gram85_run : box11156_15_gram84_left.bind (run row11156Orientation.signs 13 0x6321213032b7b376b685b673726386436543b3428490b8403240) = box11156_15_gram85_run0 :=
  box11156_15_gram85_run0_eq

def box11156_15_gram85 : Tree 12 := .close 13 0x6321213032b7b376b685b673726386436543b3428490b8403240
private theorem box11156_15_gram85_checked : box11156_15_gram85.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram84_left = true :=
  Tree.checkToFrom_close_eq box11156_15_gram85_run (by decide +kernel)

private def box11156_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram84_right.bind (run row11156Orientation.signs 9 0x32b7b376b6853264726386436543b8403240))).map Grid.toRows)
private def box11156_15_gram86_run0 : Option (Grid 12) := box11156_15_gram86_run0Rows.map Grid.ofRows
private theorem box11156_15_gram86_run0_eq : (box11156_15_gram84_right.bind (run row11156Orientation.signs 9 0x32b7b376b6853264726386436543b8403240)) = box11156_15_gram86_run0 := by decide +kernel

private theorem box11156_15_gram86_run : box11156_15_gram84_right.bind (run row11156Orientation.signs 9 0x32b7b376b6853264726386436543b8403240) = box11156_15_gram86_run0 :=
  box11156_15_gram86_run0_eq

def box11156_15_gram86 : Tree 12 := .close 9 0x32b7b376b6853264726386436543b8403240
private theorem box11156_15_gram86_checked : box11156_15_gram86.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram84_right = true :=
  Tree.checkToFrom_close_eq box11156_15_gram86_run (by decide +kernel)

def box11156_15_gram84 : Tree 12 := .split 35 0x804384908043849080438490b073706380439062b342b042603184909264b073426370636143804390626031849032406194914390439062b4a5936492645463426360436031 3 4 (58435458865239) box11156_15_gram85 box11156_15_gram86
private theorem box11156_15_gram84_checked : box11156_15_gram84.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram83_left = true :=
  Tree.checkToFrom_split_eq box11156_15_gram84_run box11156_15_gram84_left_eq box11156_15_gram84_right_eq box11156_15_gram85_checked box11156_15_gram86_checked

private def box11156_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram83_right.bind (run row11156Orientation.signs 3 0x32b732647263))).map Grid.toRows)
private def box11156_15_gram87_run0 : Option (Grid 12) := box11156_15_gram87_run0Rows.map Grid.ofRows
private theorem box11156_15_gram87_run0_eq : (box11156_15_gram83_right.bind (run row11156Orientation.signs 3 0x32b732647263)) = box11156_15_gram87_run0 := by decide +kernel

private theorem box11156_15_gram87_run : box11156_15_gram83_right.bind (run row11156Orientation.signs 3 0x32b732647263) = box11156_15_gram87_run0 :=
  box11156_15_gram87_run0_eq

def box11156_15_gram87 : Tree 12 := .close 3 0x32b732647263
private theorem box11156_15_gram87_checked : box11156_15_gram87.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram83_right = true :=
  Tree.checkToFrom_close_eq box11156_15_gram87_run (by decide +kernel)

def box11156_15_gram83 : Tree 12 := .split 9 0xb342426392433240b4a59364326454634031 3 6 (101596033640097) box11156_15_gram84 box11156_15_gram87
private theorem box11156_15_gram83_checked : box11156_15_gram83.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram61_right = true :=
  Tree.checkToFrom_split_eq box11156_15_gram83_run box11156_15_gram83_left_eq box11156_15_gram83_right_eq box11156_15_gram84_checked box11156_15_gram87_checked

def box11156_15_gram61 : Tree 12 := .split 0 0x0 3 4 (48915763228027) box11156_15_gram62 box11156_15_gram83
theorem box11156_15_gram61_checked : box11156_15_gram61.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram37_right = true :=
  Tree.checkToFrom_split_eq box11156_15_gram61_run box11156_15_gram61_left_eq box11156_15_gram61_right_eq box11156_15_gram62_checked box11156_15_gram83_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
