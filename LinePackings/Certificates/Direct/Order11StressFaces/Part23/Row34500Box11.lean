module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34500Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34500Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 34500 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box34500_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row34500Pattern row34500Cuts (198946249656300, 199376114722296)))).map Grid.toRows)
private def box34500_11_start : Option (Grid 11) := box34500_11_startRows.map Grid.ofRows
private theorem box34500_11_start_eq : (some (angleStart row34500Pattern row34500Cuts (198946249656300, 199376114722296))) = box34500_11_start := by decide +kernel

private def box34500_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_start.bind (run row34500Orientation.signs 6 0x3210a1655493915390432160))).map Grid.toRows)
private def box34500_11_gram0_run0 : Option (Grid 11) := box34500_11_gram0_run0Rows.map Grid.ofRows
private theorem box34500_11_gram0_run0_eq : (box34500_11_start.bind (run row34500Orientation.signs 6 0x3210a1655493915390432160)) = box34500_11_gram0_run0 := by decide +kernel

private theorem box34500_11_gram0_run : box34500_11_start.bind (run row34500Orientation.signs 6 0x3210a1655493915390432160) = box34500_11_gram0_run0 :=
  box34500_11_gram0_run0_eq

private def box34500_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram0_run0 0 0 0 7 (99565591750783) false).map Grid.toRows)
private def box34500_11_gram0_left : Option (Grid 11) := box34500_11_gram0_leftRows.map Grid.ofRows
private theorem box34500_11_gram0_left_eq : splitChild? row34500Orientation.signs box34500_11_gram0_run0 0 0 0 7 (99565591750783) false = box34500_11_gram0_left := by decide +kernel

private def box34500_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram0_run0 0 0 0 7 (99565591750783) true).map Grid.toRows)
private def box34500_11_gram0_right : Option (Grid 11) := box34500_11_gram0_rightRows.map Grid.ofRows
private theorem box34500_11_gram0_right_eq : splitChild? row34500Orientation.signs box34500_11_gram0_run0 0 0 0 7 (99565591750783) true = box34500_11_gram0_right := by decide +kernel

private theorem box34500_11_gram1_run : box34500_11_gram0_left.bind (run row34500Orientation.signs 0 0x0) = box34500_11_gram0_left :=
  run_from_zero row34500Orientation.signs 0 box34500_11_gram0_left

private def box34500_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram0_left 0 0 4 7 (-99565591750783) false).map Grid.toRows)
private def box34500_11_gram1_left : Option (Grid 11) := box34500_11_gram1_leftRows.map Grid.ofRows
private theorem box34500_11_gram1_left_eq : splitChild? row34500Orientation.signs box34500_11_gram0_left 0 0 4 7 (-99565591750783) false = box34500_11_gram1_left := by decide +kernel

private def box34500_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram0_left 0 0 4 7 (-99565591750783) true).map Grid.toRows)
private def box34500_11_gram1_right : Option (Grid 11) := box34500_11_gram1_rightRows.map Grid.ofRows
private theorem box34500_11_gram1_right_eq : splitChild? row34500Orientation.signs box34500_11_gram0_left 0 0 4 7 (-99565591750783) true = box34500_11_gram1_right := by decide +kernel

private def box34500_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram1_left.bind (run row34500Orientation.signs 5 0x70949053507375937340))).map Grid.toRows)
private def box34500_11_gram2_run0 : Option (Grid 11) := box34500_11_gram2_run0Rows.map Grid.ofRows
private theorem box34500_11_gram2_run0_eq : (box34500_11_gram1_left.bind (run row34500Orientation.signs 5 0x70949053507375937340)) = box34500_11_gram2_run0 := by decide +kernel

private theorem box34500_11_gram2_run : box34500_11_gram1_left.bind (run row34500Orientation.signs 5 0x70949053507375937340) = box34500_11_gram2_run0 :=
  box34500_11_gram2_run0_eq

def box34500_11_gram2 : Tree 11 := .close 5 0x70949053507375937340
private theorem box34500_11_gram2_checked : box34500_11_gram2.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box34500_11_gram2_run (by decide +kernel)

private theorem box34500_11_gram3_run : box34500_11_gram1_right.bind (run row34500Orientation.signs 0 0x0) = box34500_11_gram1_right :=
  run_from_zero row34500Orientation.signs 0 box34500_11_gram1_right

private def box34500_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram1_right 0 0 0 7 (49660330265026) false).map Grid.toRows)
private def box34500_11_gram3_left : Option (Grid 11) := box34500_11_gram3_leftRows.map Grid.ofRows
private theorem box34500_11_gram3_left_eq : splitChild? row34500Orientation.signs box34500_11_gram1_right 0 0 0 7 (49660330265026) false = box34500_11_gram3_left := by decide +kernel

private def box34500_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram1_right 0 0 0 7 (49660330265026) true).map Grid.toRows)
private def box34500_11_gram3_right : Option (Grid 11) := box34500_11_gram3_rightRows.map Grid.ofRows
private theorem box34500_11_gram3_right_eq : splitChild? row34500Orientation.signs box34500_11_gram1_right 0 0 0 7 (49660330265026) true = box34500_11_gram3_right := by decide +kernel

private def box34500_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram3_left.bind (run row34500Orientation.signs 8 0x1075719450747593509390737430732071203210749091302130907232707340))).map Grid.toRows)
private def box34500_11_gram4_run0 : Option (Grid 11) := box34500_11_gram4_run0Rows.map Grid.ofRows
private theorem box34500_11_gram4_run0_eq : (box34500_11_gram3_left.bind (run row34500Orientation.signs 8 0x1075719450747593509390737430732071203210749091302130907232707340)) = box34500_11_gram4_run0 := by decide +kernel

private def box34500_11_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram4_run0.bind (run row34500Orientation.signs 8 0x10757194507475935093907374307320))).map Grid.toRows)
private def box34500_11_gram4_run8 : Option (Grid 11) := box34500_11_gram4_run8Rows.map Grid.ofRows
private theorem box34500_11_gram4_run8_eq : (box34500_11_gram4_run0.bind (run row34500Orientation.signs 8 0x10757194507475935093907374307320)) = box34500_11_gram4_run8 := by decide +kernel

private theorem box34500_11_gram4_run : box34500_11_gram3_left.bind (run row34500Orientation.signs 16 0x1075719450747593509390737430732071203210749091302130907232707340) = box34500_11_gram4_run8 :=
  run_from_eq row34500Orientation.signs 8 8 0x1075719450747593509390737430732071203210749091302130907232707340 box34500_11_gram4_run0_eq (box34500_11_gram4_run8_eq)

def box34500_11_gram4 : Tree 11 := .close 16 0x1075719450747593509390737430732071203210749091302130907232707340
private theorem box34500_11_gram4_checked : box34500_11_gram4.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box34500_11_gram4_run (by decide +kernel)

private def box34500_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram3_right.bind (run row34500Orientation.signs 8 0x21303210213032102130327073407130))).map Grid.toRows)
private def box34500_11_gram5_run0 : Option (Grid 11) := box34500_11_gram5_run0Rows.map Grid.ofRows
private theorem box34500_11_gram5_run0_eq : (box34500_11_gram3_right.bind (run row34500Orientation.signs 8 0x21303210213032102130327073407130)) = box34500_11_gram5_run0 := by decide +kernel

private theorem box34500_11_gram5_run : box34500_11_gram3_right.bind (run row34500Orientation.signs 8 0x21303210213032102130327073407130) = box34500_11_gram5_run0 :=
  box34500_11_gram5_run0_eq

private def box34500_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram5_run0 0 0 4 7 (-49660330265027) false).map Grid.toRows)
private def box34500_11_gram5_left : Option (Grid 11) := box34500_11_gram5_leftRows.map Grid.ofRows
private theorem box34500_11_gram5_left_eq : splitChild? row34500Orientation.signs box34500_11_gram5_run0 0 0 4 7 (-49660330265027) false = box34500_11_gram5_left := by decide +kernel

private def box34500_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram5_run0 0 0 4 7 (-49660330265027) true).map Grid.toRows)
private def box34500_11_gram5_right : Option (Grid 11) := box34500_11_gram5_rightRows.map Grid.ofRows
private theorem box34500_11_gram5_right_eq : splitChild? row34500Orientation.signs box34500_11_gram5_run0 0 0 4 7 (-49660330265027) true = box34500_11_gram5_right := by decide +kernel

private def box34500_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram5_left.bind (run row34500Orientation.signs 8 0x9062967192716071923176216021327021709140714074107310719490747140))).map Grid.toRows)
private def box34500_11_gram6_run0 : Option (Grid 11) := box34500_11_gram6_run0Rows.map Grid.ofRows
private theorem box34500_11_gram6_run0_eq : (box34500_11_gram5_left.bind (run row34500Orientation.signs 8 0x9062967192716071923176216021327021709140714074107310719490747140)) = box34500_11_gram6_run0 := by decide +kernel

private def box34500_11_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram6_run0.bind (run row34500Orientation.signs 8 0x90629671927160719231762160213270))).map Grid.toRows)
private def box34500_11_gram6_run8 : Option (Grid 11) := box34500_11_gram6_run8Rows.map Grid.ofRows
private theorem box34500_11_gram6_run8_eq : (box34500_11_gram6_run0.bind (run row34500Orientation.signs 8 0x90629671927160719231762160213270)) = box34500_11_gram6_run8 := by decide +kernel

private theorem box34500_11_gram6_run : box34500_11_gram5_left.bind (run row34500Orientation.signs 16 0x9062967192716071923176216021327021709140714074107310719490747140) = box34500_11_gram6_run8 :=
  run_from_eq row34500Orientation.signs 8 8 0x9062967192716071923176216021327021709140714074107310719490747140 box34500_11_gram6_run0_eq (box34500_11_gram6_run8_eq)

def box34500_11_gram6 : Tree 11 := .close 16 0x9062967192716071923176216021327021709140714074107310719490747140
private theorem box34500_11_gram6_checked : box34500_11_gram6.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box34500_11_gram6_run (by decide +kernel)

private def box34500_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram5_right.bind (run row34500Orientation.signs 8 0xa261a2512180a1606140a098a1956074829352938093a95398328271762160217490a39092802180987093409140714082303210a098a985859380939072a0619041749092809870913021305210321060745093804390728271762184702130927480734270327073407140))).map Grid.toRows)
private def box34500_11_gram7_run0 : Option (Grid 11) := box34500_11_gram7_run0Rows.map Grid.ofRows
private theorem box34500_11_gram7_run0_eq : (box34500_11_gram5_right.bind (run row34500Orientation.signs 8 0xa261a2512180a1606140a098a1956074829352938093a95398328271762160217490a39092802180987093409140714082303210a098a985859380939072a0619041749092809870913021305210321060745093804390728271762184702130927480734270327073407140)) = box34500_11_gram7_run0 := by decide +kernel

private def box34500_11_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram7_run0.bind (run row34500Orientation.signs 8 0xa261a2512180a1606140a098a1956074829352938093a95398328271762160217490a39092802180987093409140714082303210a098a985859380939072a06190417490928098709130213052103210607450938043907282717621))).map Grid.toRows)
private def box34500_11_gram7_run8 : Option (Grid 11) := box34500_11_gram7_run8Rows.map Grid.ofRows
private theorem box34500_11_gram7_run8_eq : (box34500_11_gram7_run0.bind (run row34500Orientation.signs 8 0xa261a2512180a1606140a098a1956074829352938093a95398328271762160217490a39092802180987093409140714082303210a098a985859380939072a06190417490928098709130213052103210607450938043907282717621)) = box34500_11_gram7_run8 := by decide +kernel

private def box34500_11_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram7_run8.bind (run row34500Orientation.signs 8 0xa261a2512180a1606140a098a1956074829352938093a95398328271762160217490a39092802180987093409140714082303210a098a985859380939072a061904174909280987091302130))).map Grid.toRows)
private def box34500_11_gram7_run16 : Option (Grid 11) := box34500_11_gram7_run16Rows.map Grid.ofRows
private theorem box34500_11_gram7_run16_eq : (box34500_11_gram7_run8.bind (run row34500Orientation.signs 8 0xa261a2512180a1606140a098a1956074829352938093a95398328271762160217490a39092802180987093409140714082303210a098a985859380939072a061904174909280987091302130)) = box34500_11_gram7_run16 := by decide +kernel

private def box34500_11_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram7_run16.bind (run row34500Orientation.signs 8 0xa261a2512180a1606140a098a1956074829352938093a95398328271762160217490a39092802180987093409140714082303210a098a98585938093))).map Grid.toRows)
private def box34500_11_gram7_run24 : Option (Grid 11) := box34500_11_gram7_run24Rows.map Grid.ofRows
private theorem box34500_11_gram7_run24_eq : (box34500_11_gram7_run16.bind (run row34500Orientation.signs 8 0xa261a2512180a1606140a098a1956074829352938093a95398328271762160217490a39092802180987093409140714082303210a098a98585938093)) = box34500_11_gram7_run24 := by decide +kernel

private def box34500_11_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram7_run24.bind (run row34500Orientation.signs 8 0xa261a2512180a1606140a098a1956074829352938093a95398328271762160217490a3909280218098709340))).map Grid.toRows)
private def box34500_11_gram7_run32 : Option (Grid 11) := box34500_11_gram7_run32Rows.map Grid.ofRows
private theorem box34500_11_gram7_run32_eq : (box34500_11_gram7_run24.bind (run row34500Orientation.signs 8 0xa261a2512180a1606140a098a1956074829352938093a95398328271762160217490a3909280218098709340)) = box34500_11_gram7_run32 := by decide +kernel

private def box34500_11_gram7_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram7_run32.bind (run row34500Orientation.signs 8 0xa261a2512180a1606140a098a1956074829352938093a95398328271))).map Grid.toRows)
private def box34500_11_gram7_run40 : Option (Grid 11) := box34500_11_gram7_run40Rows.map Grid.ofRows
private theorem box34500_11_gram7_run40_eq : (box34500_11_gram7_run32.bind (run row34500Orientation.signs 8 0xa261a2512180a1606140a098a1956074829352938093a95398328271)) = box34500_11_gram7_run40 := by decide +kernel

private def box34500_11_gram7_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram7_run40.bind (run row34500Orientation.signs 6 0xa261a2512180a1606140a098))).map Grid.toRows)
private def box34500_11_gram7_run48 : Option (Grid 11) := box34500_11_gram7_run48Rows.map Grid.ofRows
private theorem box34500_11_gram7_run48_eq : (box34500_11_gram7_run40.bind (run row34500Orientation.signs 6 0xa261a2512180a1606140a098)) = box34500_11_gram7_run48 := by decide +kernel

private theorem box34500_11_gram7_run : box34500_11_gram5_right.bind (run row34500Orientation.signs 54 0xa261a2512180a1606140a098a1956074829352938093a95398328271762160217490a39092802180987093409140714082303210a098a985859380939072a0619041749092809870913021305210321060745093804390728271762184702130927480734270327073407140) = box34500_11_gram7_run48 :=
  run_from_eq row34500Orientation.signs 8 46 0xa261a2512180a1606140a098a1956074829352938093a95398328271762160217490a39092802180987093409140714082303210a098a985859380939072a0619041749092809870913021305210321060745093804390728271762184702130927480734270327073407140 box34500_11_gram7_run0_eq (run_from_eq row34500Orientation.signs 8 38 0xa261a2512180a1606140a098a1956074829352938093a95398328271762160217490a39092802180987093409140714082303210a098a985859380939072a06190417490928098709130213052103210607450938043907282717621 box34500_11_gram7_run8_eq (run_from_eq row34500Orientation.signs 8 30 0xa261a2512180a1606140a098a1956074829352938093a95398328271762160217490a39092802180987093409140714082303210a098a985859380939072a061904174909280987091302130 box34500_11_gram7_run16_eq (run_from_eq row34500Orientation.signs 8 22 0xa261a2512180a1606140a098a1956074829352938093a95398328271762160217490a39092802180987093409140714082303210a098a98585938093 box34500_11_gram7_run24_eq (run_from_eq row34500Orientation.signs 8 14 0xa261a2512180a1606140a098a1956074829352938093a95398328271762160217490a3909280218098709340 box34500_11_gram7_run32_eq (run_from_eq row34500Orientation.signs 8 6 0xa261a2512180a1606140a098a1956074829352938093a95398328271 box34500_11_gram7_run40_eq (box34500_11_gram7_run48_eq))))))

def box34500_11_gram7 : Tree 11 := .close 54 0xa261a2512180a1606140a098a1956074829352938093a95398328271762160217490a39092802180987093409140714082303210a098a985859380939072a0619041749092809870913021305210321060745093804390728271762184702130927480734270327073407140
private theorem box34500_11_gram7_checked : box34500_11_gram7.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box34500_11_gram7_run (by decide +kernel)

def box34500_11_gram5 : Tree 11 := .split 8 0x21303210213032102130327073407130 4 7 (-49660330265027) box34500_11_gram6 box34500_11_gram7
private theorem box34500_11_gram5_checked : box34500_11_gram5.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box34500_11_gram5_run box34500_11_gram5_left_eq box34500_11_gram5_right_eq box34500_11_gram6_checked box34500_11_gram7_checked

def box34500_11_gram3 : Tree 11 := .split 0 0x0 0 7 (49660330265026) box34500_11_gram4 box34500_11_gram5
private theorem box34500_11_gram3_checked : box34500_11_gram3.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box34500_11_gram3_run box34500_11_gram3_left_eq box34500_11_gram3_right_eq box34500_11_gram4_checked box34500_11_gram5_checked

def box34500_11_gram1 : Tree 11 := .split 0 0x0 4 7 (-99565591750783) box34500_11_gram2 box34500_11_gram3
private theorem box34500_11_gram1_checked : box34500_11_gram1.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box34500_11_gram1_run box34500_11_gram1_left_eq box34500_11_gram1_right_eq box34500_11_gram2_checked box34500_11_gram3_checked

private theorem box34500_11_gram8_run : box34500_11_gram0_right.bind (run row34500Orientation.signs 0 0x0) = box34500_11_gram0_right :=
  run_from_zero row34500Orientation.signs 0 box34500_11_gram0_right

private def box34500_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram0_right 0 0 4 7 (-99565591750783) false).map Grid.toRows)
private def box34500_11_gram8_left : Option (Grid 11) := box34500_11_gram8_leftRows.map Grid.ofRows
private theorem box34500_11_gram8_left_eq : splitChild? row34500Orientation.signs box34500_11_gram0_right 0 0 4 7 (-99565591750783) false = box34500_11_gram8_left := by decide +kernel

private def box34500_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram0_right 0 0 4 7 (-99565591750783) true).map Grid.toRows)
private def box34500_11_gram8_right : Option (Grid 11) := box34500_11_gram8_rightRows.map Grid.ofRows
private theorem box34500_11_gram8_right_eq : splitChild? row34500Orientation.signs box34500_11_gram0_right 0 0 4 7 (-99565591750783) true = box34500_11_gram8_right := by decide +kernel

private theorem box34500_11_gram9_run : box34500_11_gram8_left.bind (run row34500Orientation.signs 0 0x0) = box34500_11_gram8_left :=
  run_from_zero row34500Orientation.signs 0 box34500_11_gram8_left

private def box34500_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram8_left 0 0 0 7 (149470853236539) false).map Grid.toRows)
private def box34500_11_gram9_left : Option (Grid 11) := box34500_11_gram9_leftRows.map Grid.ofRows
private theorem box34500_11_gram9_left_eq : splitChild? row34500Orientation.signs box34500_11_gram8_left 0 0 0 7 (149470853236539) false = box34500_11_gram9_left := by decide +kernel

private def box34500_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram8_left 0 0 0 7 (149470853236539) true).map Grid.toRows)
private def box34500_11_gram9_right : Option (Grid 11) := box34500_11_gram9_rightRows.map Grid.ofRows
private theorem box34500_11_gram9_right_eq : splitChild? row34500Orientation.signs box34500_11_gram8_left 0 0 0 7 (149470853236539) true = box34500_11_gram9_right := by decide +kernel

private def box34500_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram9_left.bind (run row34500Orientation.signs 2 0x71307340))).map Grid.toRows)
private def box34500_11_gram10_run0 : Option (Grid 11) := box34500_11_gram10_run0Rows.map Grid.ofRows
private theorem box34500_11_gram10_run0_eq : (box34500_11_gram9_left.bind (run row34500Orientation.signs 2 0x71307340)) = box34500_11_gram10_run0 := by decide +kernel

private theorem box34500_11_gram10_run : box34500_11_gram9_left.bind (run row34500Orientation.signs 2 0x71307340) = box34500_11_gram10_run0 :=
  box34500_11_gram10_run0_eq

private def box34500_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram10_run0 0 0 4 7 (-149470853236540) false).map Grid.toRows)
private def box34500_11_gram10_left : Option (Grid 11) := box34500_11_gram10_leftRows.map Grid.ofRows
private theorem box34500_11_gram10_left_eq : splitChild? row34500Orientation.signs box34500_11_gram10_run0 0 0 4 7 (-149470853236540) false = box34500_11_gram10_left := by decide +kernel

private def box34500_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram10_run0 0 0 4 7 (-149470853236540) true).map Grid.toRows)
private def box34500_11_gram10_right : Option (Grid 11) := box34500_11_gram10_rightRows.map Grid.ofRows
private theorem box34500_11_gram10_right_eq : splitChild? row34500Orientation.signs box34500_11_gram10_run0 0 0 4 7 (-149470853236540) true = box34500_11_gram10_right := by decide +kernel

private def box34500_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram10_left.bind (run row34500Orientation.signs 8 0x8064607286a17690a19570946072768190417690964086409140918790879875607285718471854180417130549771a5a9758475769475937340))).map Grid.toRows)
private def box34500_11_gram11_run0 : Option (Grid 11) := box34500_11_gram11_run0Rows.map Grid.ofRows
private theorem box34500_11_gram11_run0_eq : (box34500_11_gram10_left.bind (run row34500Orientation.signs 8 0x8064607286a17690a19570946072768190417690964086409140918790879875607285718471854180417130549771a5a9758475769475937340)) = box34500_11_gram11_run0 := by decide +kernel

private def box34500_11_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram11_run0.bind (run row34500Orientation.signs 8 0x8064607286a17690a1957094607276819041769096408640914091879087987560728571847185418041))).map Grid.toRows)
private def box34500_11_gram11_run8 : Option (Grid 11) := box34500_11_gram11_run8Rows.map Grid.ofRows
private theorem box34500_11_gram11_run8_eq : (box34500_11_gram11_run0.bind (run row34500Orientation.signs 8 0x8064607286a17690a1957094607276819041769096408640914091879087987560728571847185418041)) = box34500_11_gram11_run8 := by decide +kernel

private def box34500_11_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram11_run8.bind (run row34500Orientation.signs 8 0x8064607286a17690a19570946072768190417690964086409140))).map Grid.toRows)
private def box34500_11_gram11_run16 : Option (Grid 11) := box34500_11_gram11_run16Rows.map Grid.ofRows
private theorem box34500_11_gram11_run16_eq : (box34500_11_gram11_run8.bind (run row34500Orientation.signs 8 0x8064607286a17690a19570946072768190417690964086409140)) = box34500_11_gram11_run16 := by decide +kernel

private def box34500_11_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram11_run16.bind (run row34500Orientation.signs 5 0x8064607286a17690a195))).map Grid.toRows)
private def box34500_11_gram11_run24 : Option (Grid 11) := box34500_11_gram11_run24Rows.map Grid.ofRows
private theorem box34500_11_gram11_run24_eq : (box34500_11_gram11_run16.bind (run row34500Orientation.signs 5 0x8064607286a17690a195)) = box34500_11_gram11_run24 := by decide +kernel

private theorem box34500_11_gram11_run : box34500_11_gram10_left.bind (run row34500Orientation.signs 29 0x8064607286a17690a19570946072768190417690964086409140918790879875607285718471854180417130549771a5a9758475769475937340) = box34500_11_gram11_run24 :=
  run_from_eq row34500Orientation.signs 8 21 0x8064607286a17690a19570946072768190417690964086409140918790879875607285718471854180417130549771a5a9758475769475937340 box34500_11_gram11_run0_eq (run_from_eq row34500Orientation.signs 8 13 0x8064607286a17690a1957094607276819041769096408640914091879087987560728571847185418041 box34500_11_gram11_run8_eq (run_from_eq row34500Orientation.signs 8 5 0x8064607286a17690a19570946072768190417690964086409140 box34500_11_gram11_run16_eq (box34500_11_gram11_run24_eq)))

def box34500_11_gram11 : Tree 11 := .close 29 0x8064607286a17690a19570946072768190417690964086409140918790879875607285718471854180417130549771a5a9758475769475937340
private theorem box34500_11_gram11_checked : box34500_11_gram11.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box34500_11_gram11_run (by decide +kernel)

private def box34500_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram10_right.bind (run row34500Orientation.signs 4 0x9072719492744270))).map Grid.toRows)
private def box34500_11_gram12_run0 : Option (Grid 11) := box34500_11_gram12_run0Rows.map Grid.ofRows
private theorem box34500_11_gram12_run0_eq : (box34500_11_gram10_right.bind (run row34500Orientation.signs 4 0x9072719492744270)) = box34500_11_gram12_run0 := by decide +kernel

private theorem box34500_11_gram12_run : box34500_11_gram10_right.bind (run row34500Orientation.signs 4 0x9072719492744270) = box34500_11_gram12_run0 :=
  box34500_11_gram12_run0_eq

private def box34500_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram12_run0 0 0 4 7 (-124518222493662) false).map Grid.toRows)
private def box34500_11_gram12_left : Option (Grid 11) := box34500_11_gram12_leftRows.map Grid.ofRows
private theorem box34500_11_gram12_left_eq : splitChild? row34500Orientation.signs box34500_11_gram12_run0 0 0 4 7 (-124518222493662) false = box34500_11_gram12_left := by decide +kernel

private def box34500_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram12_run0 0 0 4 7 (-124518222493662) true).map Grid.toRows)
private def box34500_11_gram12_right : Option (Grid 11) := box34500_11_gram12_rightRows.map Grid.ofRows
private theorem box34500_11_gram12_right_eq : splitChild? row34500Orientation.signs box34500_11_gram12_run0 0 0 4 7 (-124518222493662) true = box34500_11_gram12_right := by decide +kernel

private def box34500_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram12_left.bind (run row34500Orientation.signs 7 0x7530509490747593734170417140))).map Grid.toRows)
private def box34500_11_gram13_run0 : Option (Grid 11) := box34500_11_gram13_run0Rows.map Grid.ofRows
private theorem box34500_11_gram13_run0_eq : (box34500_11_gram12_left.bind (run row34500Orientation.signs 7 0x7530509490747593734170417140)) = box34500_11_gram13_run0 := by decide +kernel

private theorem box34500_11_gram13_run : box34500_11_gram12_left.bind (run row34500Orientation.signs 7 0x7530509490747593734170417140) = box34500_11_gram13_run0 :=
  box34500_11_gram13_run0_eq

def box34500_11_gram13 : Tree 11 := .close 7 0x7530509490747593734170417140
private theorem box34500_11_gram13_checked : box34500_11_gram13.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box34500_11_gram13_run (by decide +kernel)

private def box34500_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram12_right.bind (run row34500Orientation.signs 2 0x70949074))).map Grid.toRows)
private def box34500_11_gram14_run0 : Option (Grid 11) := box34500_11_gram14_run0Rows.map Grid.ofRows
private theorem box34500_11_gram14_run0_eq : (box34500_11_gram12_right.bind (run row34500Orientation.signs 2 0x70949074)) = box34500_11_gram14_run0 := by decide +kernel

private theorem box34500_11_gram14_run : box34500_11_gram12_right.bind (run row34500Orientation.signs 2 0x70949074) = box34500_11_gram14_run0 :=
  box34500_11_gram14_run0_eq

def box34500_11_gram14 : Tree 11 := .close 2 0x70949074
private theorem box34500_11_gram14_checked : box34500_11_gram14.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box34500_11_gram14_run (by decide +kernel)

def box34500_11_gram12 : Tree 11 := .split 4 0x9072719492744270 4 7 (-124518222493662) box34500_11_gram13 box34500_11_gram14
private theorem box34500_11_gram12_checked : box34500_11_gram12.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box34500_11_gram12_run box34500_11_gram12_left_eq box34500_11_gram12_right_eq box34500_11_gram13_checked box34500_11_gram14_checked

def box34500_11_gram10 : Tree 11 := .split 2 0x71307340 4 7 (-149470853236540) box34500_11_gram11 box34500_11_gram12
private theorem box34500_11_gram10_checked : box34500_11_gram10.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box34500_11_gram10_run box34500_11_gram10_left_eq box34500_11_gram10_right_eq box34500_11_gram11_checked box34500_11_gram12_checked

private def box34500_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram9_right.bind (run row34500Orientation.signs 2 0x73407320))).map Grid.toRows)
private def box34500_11_gram15_run0 : Option (Grid 11) := box34500_11_gram15_run0Rows.map Grid.ofRows
private theorem box34500_11_gram15_run0_eq : (box34500_11_gram9_right.bind (run row34500Orientation.signs 2 0x73407320)) = box34500_11_gram15_run0 := by decide +kernel

private theorem box34500_11_gram15_run : box34500_11_gram9_right.bind (run row34500Orientation.signs 2 0x73407320) = box34500_11_gram15_run0 :=
  box34500_11_gram15_run0_eq

private def box34500_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram15_run0 0 0 4 7 (-149470853236540) false).map Grid.toRows)
private def box34500_11_gram15_left : Option (Grid 11) := box34500_11_gram15_leftRows.map Grid.ofRows
private theorem box34500_11_gram15_left_eq : splitChild? row34500Orientation.signs box34500_11_gram15_run0 0 0 4 7 (-149470853236540) false = box34500_11_gram15_left := by decide +kernel

private def box34500_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram15_run0 0 0 4 7 (-149470853236540) true).map Grid.toRows)
private def box34500_11_gram15_right : Option (Grid 11) := box34500_11_gram15_rightRows.map Grid.ofRows
private theorem box34500_11_gram15_right_eq : splitChild? row34500Orientation.signs box34500_11_gram15_run0 0 0 4 7 (-149470853236540) true = box34500_11_gram15_right := by decide +kernel

private def box34500_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram15_left.bind (run row34500Orientation.signs 8 0xa175a781a195914090877184983284718271213032102196719471849132964021303210219692736072329096402130762060729062927332907620906292739253527360725287a9758475759382703270769473948074))).map Grid.toRows)
private def box34500_11_gram16_run0 : Option (Grid 11) := box34500_11_gram16_run0Rows.map Grid.ofRows
private theorem box34500_11_gram16_run0_eq : (box34500_11_gram15_left.bind (run row34500Orientation.signs 8 0xa175a781a195914090877184983284718271213032102196719471849132964021303210219692736072329096402130762060729062927332907620906292739253527360725287a9758475759382703270769473948074)) = box34500_11_gram16_run0 := by decide +kernel

private def box34500_11_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram16_run0.bind (run row34500Orientation.signs 8 0xa175a781a195914090877184983284718271213032102196719471849132964021303210219692736072329096402130762060729062927332907620906292739253527360725287))).map Grid.toRows)
private def box34500_11_gram16_run8 : Option (Grid 11) := box34500_11_gram16_run8Rows.map Grid.ofRows
private theorem box34500_11_gram16_run8_eq : (box34500_11_gram16_run0.bind (run row34500Orientation.signs 8 0xa175a781a195914090877184983284718271213032102196719471849132964021303210219692736072329096402130762060729062927332907620906292739253527360725287)) = box34500_11_gram16_run8 := by decide +kernel

private def box34500_11_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram16_run8.bind (run row34500Orientation.signs 8 0xa175a781a1959140908771849832847182712130321021967194718491329640213032102196927360723290964021307620607290629273))).map Grid.toRows)
private def box34500_11_gram16_run16 : Option (Grid 11) := box34500_11_gram16_run16Rows.map Grid.ofRows
private theorem box34500_11_gram16_run16_eq : (box34500_11_gram16_run8.bind (run row34500Orientation.signs 8 0xa175a781a1959140908771849832847182712130321021967194718491329640213032102196927360723290964021307620607290629273)) = box34500_11_gram16_run16 := by decide +kernel

private def box34500_11_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram16_run16.bind (run row34500Orientation.signs 8 0xa175a781a19591409087718498328471827121303210219671947184913296402130321021969273))).map Grid.toRows)
private def box34500_11_gram16_run24 : Option (Grid 11) := box34500_11_gram16_run24Rows.map Grid.ofRows
private theorem box34500_11_gram16_run24_eq : (box34500_11_gram16_run16.bind (run row34500Orientation.signs 8 0xa175a781a19591409087718498328471827121303210219671947184913296402130321021969273)) = box34500_11_gram16_run24 := by decide +kernel

private def box34500_11_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram16_run24.bind (run row34500Orientation.signs 8 0xa175a781a195914090877184983284718271213032102196))).map Grid.toRows)
private def box34500_11_gram16_run32 : Option (Grid 11) := box34500_11_gram16_run32Rows.map Grid.ofRows
private theorem box34500_11_gram16_run32_eq : (box34500_11_gram16_run24.bind (run row34500Orientation.signs 8 0xa175a781a195914090877184983284718271213032102196)) = box34500_11_gram16_run32 := by decide +kernel

private def box34500_11_gram16_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram16_run32.bind (run row34500Orientation.signs 4 0xa175a781a1959140))).map Grid.toRows)
private def box34500_11_gram16_run40 : Option (Grid 11) := box34500_11_gram16_run40Rows.map Grid.ofRows
private theorem box34500_11_gram16_run40_eq : (box34500_11_gram16_run32.bind (run row34500Orientation.signs 4 0xa175a781a1959140)) = box34500_11_gram16_run40 := by decide +kernel

private theorem box34500_11_gram16_run : box34500_11_gram15_left.bind (run row34500Orientation.signs 44 0xa175a781a195914090877184983284718271213032102196719471849132964021303210219692736072329096402130762060729062927332907620906292739253527360725287a9758475759382703270769473948074) = box34500_11_gram16_run40 :=
  run_from_eq row34500Orientation.signs 8 36 0xa175a781a195914090877184983284718271213032102196719471849132964021303210219692736072329096402130762060729062927332907620906292739253527360725287a9758475759382703270769473948074 box34500_11_gram16_run0_eq (run_from_eq row34500Orientation.signs 8 28 0xa175a781a195914090877184983284718271213032102196719471849132964021303210219692736072329096402130762060729062927332907620906292739253527360725287 box34500_11_gram16_run8_eq (run_from_eq row34500Orientation.signs 8 20 0xa175a781a1959140908771849832847182712130321021967194718491329640213032102196927360723290964021307620607290629273 box34500_11_gram16_run16_eq (run_from_eq row34500Orientation.signs 8 12 0xa175a781a19591409087718498328471827121303210219671947184913296402130321021969273 box34500_11_gram16_run24_eq (run_from_eq row34500Orientation.signs 8 4 0xa175a781a195914090877184983284718271213032102196 box34500_11_gram16_run32_eq (box34500_11_gram16_run40_eq)))))

private def box34500_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram16_run40 0 0 0 7 (174423483979417) false).map Grid.toRows)
private def box34500_11_gram16_left : Option (Grid 11) := box34500_11_gram16_leftRows.map Grid.ofRows
private theorem box34500_11_gram16_left_eq : splitChild? row34500Orientation.signs box34500_11_gram16_run40 0 0 0 7 (174423483979417) false = box34500_11_gram16_left := by decide +kernel

private def box34500_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram16_run40 0 0 0 7 (174423483979417) true).map Grid.toRows)
private def box34500_11_gram16_right : Option (Grid 11) := box34500_11_gram16_rightRows.map Grid.ofRows
private theorem box34500_11_gram16_right_eq : splitChild? row34500Orientation.signs box34500_11_gram16_run40 0 0 0 7 (174423483979417) true = box34500_11_gram16_right := by decide +kernel

private def box34500_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram16_left.bind (run row34500Orientation.signs 5 0x8064607286a176a1a781))).map Grid.toRows)
private def box34500_11_gram17_run0 : Option (Grid 11) := box34500_11_gram17_run0Rows.map Grid.ofRows
private theorem box34500_11_gram17_run0_eq : (box34500_11_gram16_left.bind (run row34500Orientation.signs 5 0x8064607286a176a1a781)) = box34500_11_gram17_run0 := by decide +kernel

private theorem box34500_11_gram17_run : box34500_11_gram16_left.bind (run row34500Orientation.signs 5 0x8064607286a176a1a781) = box34500_11_gram17_run0 :=
  box34500_11_gram17_run0_eq

def box34500_11_gram17 : Tree 11 := .close 5 0x8064607286a176a1a781
private theorem box34500_11_gram17_checked : box34500_11_gram17.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box34500_11_gram17_run (by decide +kernel)

private def box34500_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram16_right.bind (run row34500Orientation.signs 8 0x8064607286a176a1a781713076207320))).map Grid.toRows)
private def box34500_11_gram18_run0 : Option (Grid 11) := box34500_11_gram18_run0Rows.map Grid.ofRows
private theorem box34500_11_gram18_run0_eq : (box34500_11_gram16_right.bind (run row34500Orientation.signs 8 0x8064607286a176a1a781713076207320)) = box34500_11_gram18_run0 := by decide +kernel

private theorem box34500_11_gram18_run : box34500_11_gram16_right.bind (run row34500Orientation.signs 8 0x8064607286a176a1a781713076207320) = box34500_11_gram18_run0 :=
  box34500_11_gram18_run0_eq

def box34500_11_gram18 : Tree 11 := .close 8 0x8064607286a176a1a781713076207320
private theorem box34500_11_gram18_checked : box34500_11_gram18.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box34500_11_gram18_run (by decide +kernel)

def box34500_11_gram16 : Tree 11 := .split 44 0xa175a781a195914090877184983284718271213032102196719471849132964021303210219692736072329096402130762060729062927332907620906292739253527360725287a9758475759382703270769473948074 0 7 (174423483979417) box34500_11_gram17 box34500_11_gram18
private theorem box34500_11_gram16_checked : box34500_11_gram16.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box34500_11_gram16_run box34500_11_gram16_left_eq box34500_11_gram16_right_eq box34500_11_gram17_checked box34500_11_gram18_checked

private def box34500_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram15_right.bind (run row34500Orientation.signs 1 0x7594))).map Grid.toRows)
private def box34500_11_gram19_run0 : Option (Grid 11) := box34500_11_gram19_run0Rows.map Grid.ofRows
private theorem box34500_11_gram19_run0_eq : (box34500_11_gram15_right.bind (run row34500Orientation.signs 1 0x7594)) = box34500_11_gram19_run0 := by decide +kernel

private theorem box34500_11_gram19_run : box34500_11_gram15_right.bind (run row34500Orientation.signs 1 0x7594) = box34500_11_gram19_run0 :=
  box34500_11_gram19_run0_eq

private def box34500_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram19_run0 0 0 0 7 (174423483979417) false).map Grid.toRows)
private def box34500_11_gram19_left : Option (Grid 11) := box34500_11_gram19_leftRows.map Grid.ofRows
private theorem box34500_11_gram19_left_eq : splitChild? row34500Orientation.signs box34500_11_gram19_run0 0 0 0 7 (174423483979417) false = box34500_11_gram19_left := by decide +kernel

private def box34500_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram19_run0 0 0 0 7 (174423483979417) true).map Grid.toRows)
private def box34500_11_gram19_right : Option (Grid 11) := box34500_11_gram19_rightRows.map Grid.ofRows
private theorem box34500_11_gram19_right_eq : splitChild? row34500Orientation.signs box34500_11_gram19_run0 0 0 0 7 (174423483979417) true = box34500_11_gram19_right := by decide +kernel

private def box34500_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram19_left.bind (run row34500Orientation.signs 3 0x759373407130))).map Grid.toRows)
private def box34500_11_gram20_run0 : Option (Grid 11) := box34500_11_gram20_run0Rows.map Grid.ofRows
private theorem box34500_11_gram20_run0_eq : (box34500_11_gram19_left.bind (run row34500Orientation.signs 3 0x759373407130)) = box34500_11_gram20_run0 := by decide +kernel

private theorem box34500_11_gram20_run : box34500_11_gram19_left.bind (run row34500Orientation.signs 3 0x759373407130) = box34500_11_gram20_run0 :=
  box34500_11_gram20_run0_eq

private def box34500_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram20_run0 0 0 4 7 (-124518222493662) false).map Grid.toRows)
private def box34500_11_gram20_left : Option (Grid 11) := box34500_11_gram20_leftRows.map Grid.ofRows
private theorem box34500_11_gram20_left_eq : splitChild? row34500Orientation.signs box34500_11_gram20_run0 0 0 4 7 (-124518222493662) false = box34500_11_gram20_left := by decide +kernel

private def box34500_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram20_run0 0 0 4 7 (-124518222493662) true).map Grid.toRows)
private def box34500_11_gram20_right : Option (Grid 11) := box34500_11_gram20_rightRows.map Grid.ofRows
private theorem box34500_11_gram20_right_eq : splitChild? row34500Orientation.signs box34500_11_gram20_run0 0 0 4 7 (-124518222493662) true = box34500_11_gram20_right := by decide +kernel

private def box34500_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram20_left.bind (run row34500Orientation.signs 7 0x7094907490545043547171947140))).map Grid.toRows)
private def box34500_11_gram21_run0 : Option (Grid 11) := box34500_11_gram21_run0Rows.map Grid.ofRows
private theorem box34500_11_gram21_run0_eq : (box34500_11_gram20_left.bind (run row34500Orientation.signs 7 0x7094907490545043547171947140)) = box34500_11_gram21_run0 := by decide +kernel

private theorem box34500_11_gram21_run : box34500_11_gram20_left.bind (run row34500Orientation.signs 7 0x7094907490545043547171947140) = box34500_11_gram21_run0 :=
  box34500_11_gram21_run0_eq

def box34500_11_gram21 : Tree 11 := .close 7 0x7094907490545043547171947140
private theorem box34500_11_gram21_checked : box34500_11_gram21.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box34500_11_gram21_run (by decide +kernel)

private def box34500_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram20_right.bind (run row34500Orientation.signs 5 0x70949074905454717140))).map Grid.toRows)
private def box34500_11_gram22_run0 : Option (Grid 11) := box34500_11_gram22_run0Rows.map Grid.ofRows
private theorem box34500_11_gram22_run0_eq : (box34500_11_gram20_right.bind (run row34500Orientation.signs 5 0x70949074905454717140)) = box34500_11_gram22_run0 := by decide +kernel

private theorem box34500_11_gram22_run : box34500_11_gram20_right.bind (run row34500Orientation.signs 5 0x70949074905454717140) = box34500_11_gram22_run0 :=
  box34500_11_gram22_run0_eq

def box34500_11_gram22 : Tree 11 := .close 5 0x70949074905454717140
private theorem box34500_11_gram22_checked : box34500_11_gram22.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box34500_11_gram22_run (by decide +kernel)

def box34500_11_gram20 : Tree 11 := .split 3 0x759373407130 4 7 (-124518222493662) box34500_11_gram21 box34500_11_gram22
private theorem box34500_11_gram20_checked : box34500_11_gram20.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram19_left = true :=
  Tree.checkToFrom_split_eq box34500_11_gram20_run box34500_11_gram20_left_eq box34500_11_gram20_right_eq box34500_11_gram21_checked box34500_11_gram22_checked

private def box34500_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram19_right.bind (run row34500Orientation.signs 5 0x42317130213032707320))).map Grid.toRows)
private def box34500_11_gram23_run0 : Option (Grid 11) := box34500_11_gram23_run0Rows.map Grid.ofRows
private theorem box34500_11_gram23_run0_eq : (box34500_11_gram19_right.bind (run row34500Orientation.signs 5 0x42317130213032707320)) = box34500_11_gram23_run0 := by decide +kernel

private theorem box34500_11_gram23_run : box34500_11_gram19_right.bind (run row34500Orientation.signs 5 0x42317130213032707320) = box34500_11_gram23_run0 :=
  box34500_11_gram23_run0_eq

private def box34500_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram23_run0 0 0 4 7 (-124518222493662) false).map Grid.toRows)
private def box34500_11_gram23_left : Option (Grid 11) := box34500_11_gram23_leftRows.map Grid.ofRows
private theorem box34500_11_gram23_left_eq : splitChild? row34500Orientation.signs box34500_11_gram23_run0 0 0 4 7 (-124518222493662) false = box34500_11_gram23_left := by decide +kernel

private def box34500_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram23_run0 0 0 4 7 (-124518222493662) true).map Grid.toRows)
private def box34500_11_gram23_right : Option (Grid 11) := box34500_11_gram23_rightRows.map Grid.ofRows
private theorem box34500_11_gram23_right_eq : splitChild? row34500Orientation.signs box34500_11_gram23_run0 0 0 4 7 (-124518222493662) true = box34500_11_gram23_right := by decide +kernel

private def box34500_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram23_left.bind (run row34500Orientation.signs 8 0x81a686a5a1958671857165717621a96096406140a061a05121305093609232909640934071949074609291409187908792736072983282717130213096749274759380734270327073407140))).map Grid.toRows)
private def box34500_11_gram24_run0 : Option (Grid 11) := box34500_11_gram24_run0Rows.map Grid.ofRows
private theorem box34500_11_gram24_run0_eq : (box34500_11_gram23_left.bind (run row34500Orientation.signs 8 0x81a686a5a1958671857165717621a96096406140a061a05121305093609232909640934071949074609291409187908792736072983282717130213096749274759380734270327073407140)) = box34500_11_gram24_run0 := by decide +kernel

private def box34500_11_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram24_run0.bind (run row34500Orientation.signs 8 0x81a686a5a1958671857165717621a96096406140a061a051213050936092329096409340719490746092914091879087927360729832827171302130))).map Grid.toRows)
private def box34500_11_gram24_run8 : Option (Grid 11) := box34500_11_gram24_run8Rows.map Grid.ofRows
private theorem box34500_11_gram24_run8_eq : (box34500_11_gram24_run0.bind (run row34500Orientation.signs 8 0x81a686a5a1958671857165717621a96096406140a061a051213050936092329096409340719490746092914091879087927360729832827171302130)) = box34500_11_gram24_run8 := by decide +kernel

private def box34500_11_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram24_run8.bind (run row34500Orientation.signs 8 0x81a686a5a1958671857165717621a96096406140a061a0512130509360923290964093407194907460929140))).map Grid.toRows)
private def box34500_11_gram24_run16 : Option (Grid 11) := box34500_11_gram24_run16Rows.map Grid.ofRows
private theorem box34500_11_gram24_run16_eq : (box34500_11_gram24_run8.bind (run row34500Orientation.signs 8 0x81a686a5a1958671857165717621a96096406140a061a0512130509360923290964093407194907460929140)) = box34500_11_gram24_run16 := by decide +kernel

private def box34500_11_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram24_run16.bind (run row34500Orientation.signs 8 0x81a686a5a1958671857165717621a96096406140a061a05121305093))).map Grid.toRows)
private def box34500_11_gram24_run24 : Option (Grid 11) := box34500_11_gram24_run24Rows.map Grid.ofRows
private theorem box34500_11_gram24_run24_eq : (box34500_11_gram24_run16.bind (run row34500Orientation.signs 8 0x81a686a5a1958671857165717621a96096406140a061a05121305093)) = box34500_11_gram24_run24 := by decide +kernel

private def box34500_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram24_run24.bind (run row34500Orientation.signs 6 0x81a686a5a195867185716571))).map Grid.toRows)
private def box34500_11_gram24_run32 : Option (Grid 11) := box34500_11_gram24_run32Rows.map Grid.ofRows
private theorem box34500_11_gram24_run32_eq : (box34500_11_gram24_run24.bind (run row34500Orientation.signs 6 0x81a686a5a195867185716571)) = box34500_11_gram24_run32 := by decide +kernel

private theorem box34500_11_gram24_run : box34500_11_gram23_left.bind (run row34500Orientation.signs 38 0x81a686a5a1958671857165717621a96096406140a061a05121305093609232909640934071949074609291409187908792736072983282717130213096749274759380734270327073407140) = box34500_11_gram24_run32 :=
  run_from_eq row34500Orientation.signs 8 30 0x81a686a5a1958671857165717621a96096406140a061a05121305093609232909640934071949074609291409187908792736072983282717130213096749274759380734270327073407140 box34500_11_gram24_run0_eq (run_from_eq row34500Orientation.signs 8 22 0x81a686a5a1958671857165717621a96096406140a061a051213050936092329096409340719490746092914091879087927360729832827171302130 box34500_11_gram24_run8_eq (run_from_eq row34500Orientation.signs 8 14 0x81a686a5a1958671857165717621a96096406140a061a0512130509360923290964093407194907460929140 box34500_11_gram24_run16_eq (run_from_eq row34500Orientation.signs 8 6 0x81a686a5a1958671857165717621a96096406140a061a05121305093 box34500_11_gram24_run24_eq (box34500_11_gram24_run32_eq))))

def box34500_11_gram24 : Tree 11 := .close 38 0x81a686a5a1958671857165717621a96096406140a061a05121305093609232909640934071949074609291409187908792736072983282717130213096749274759380734270327073407140
private theorem box34500_11_gram24_checked : box34500_11_gram24.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram23_left = true :=
  Tree.checkToFrom_close_eq box34500_11_gram24_run (by decide +kernel)

private def box34500_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram23_right.bind (run row34500Orientation.signs 8 0x605454935093538260727062768165815481827185615261506186517651605153412130541065a885a686a554935293509360925491857165713290934065a885a696749074759392736072867185716571847193419041762152977194917475932130918775949274983282714270327073407140))).map Grid.toRows)
private def box34500_11_gram25_run0 : Option (Grid 11) := box34500_11_gram25_run0Rows.map Grid.ofRows
private theorem box34500_11_gram25_run0_eq : (box34500_11_gram23_right.bind (run row34500Orientation.signs 8 0x605454935093538260727062768165815481827185615261506186517651605153412130541065a885a686a554935293509360925491857165713290934065a885a696749074759392736072867185716571847193419041762152977194917475932130918775949274983282714270327073407140)) = box34500_11_gram25_run0 := by decide +kernel

private def box34500_11_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram25_run0.bind (run row34500Orientation.signs 8 0x605454935093538260727062768165815481827185615261506186517651605153412130541065a885a686a554935293509360925491857165713290934065a885a6967490747593927360728671857165718471934190417621529771949174759321309187))).map Grid.toRows)
private def box34500_11_gram25_run8 : Option (Grid 11) := box34500_11_gram25_run8Rows.map Grid.ofRows
private theorem box34500_11_gram25_run8_eq : (box34500_11_gram25_run0.bind (run row34500Orientation.signs 8 0x605454935093538260727062768165815481827185615261506186517651605153412130541065a885a686a554935293509360925491857165713290934065a885a6967490747593927360728671857165718471934190417621529771949174759321309187)) = box34500_11_gram25_run8 := by decide +kernel

private def box34500_11_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram25_run8.bind (run row34500Orientation.signs 8 0x605454935093538260727062768165815481827185615261506186517651605153412130541065a885a686a554935293509360925491857165713290934065a885a69674907475939273607286718571657184719341))).map Grid.toRows)
private def box34500_11_gram25_run16 : Option (Grid 11) := box34500_11_gram25_run16Rows.map Grid.ofRows
private theorem box34500_11_gram25_run16_eq : (box34500_11_gram25_run8.bind (run row34500Orientation.signs 8 0x605454935093538260727062768165815481827185615261506186517651605153412130541065a885a686a554935293509360925491857165713290934065a885a69674907475939273607286718571657184719341)) = box34500_11_gram25_run16 := by decide +kernel

private def box34500_11_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram25_run16.bind (run row34500Orientation.signs 8 0x605454935093538260727062768165815481827185615261506186517651605153412130541065a885a686a554935293509360925491857165713290934065a885a696749074))).map Grid.toRows)
private def box34500_11_gram25_run24 : Option (Grid 11) := box34500_11_gram25_run24Rows.map Grid.ofRows
private theorem box34500_11_gram25_run24_eq : (box34500_11_gram25_run16.bind (run row34500Orientation.signs 8 0x605454935093538260727062768165815481827185615261506186517651605153412130541065a885a686a554935293509360925491857165713290934065a885a696749074)) = box34500_11_gram25_run24 := by decide +kernel

private def box34500_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram25_run24.bind (run row34500Orientation.signs 8 0x605454935093538260727062768165815481827185615261506186517651605153412130541065a885a686a554935293509360925491))).map Grid.toRows)
private def box34500_11_gram25_run32 : Option (Grid 11) := box34500_11_gram25_run32Rows.map Grid.ofRows
private theorem box34500_11_gram25_run32_eq : (box34500_11_gram25_run24.bind (run row34500Orientation.signs 8 0x605454935093538260727062768165815481827185615261506186517651605153412130541065a885a686a554935293509360925491)) = box34500_11_gram25_run32 := by decide +kernel

private def box34500_11_gram25_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram25_run32.bind (run row34500Orientation.signs 8 0x6054549350935382607270627681658154818271856152615061865176516051534121305410))).map Grid.toRows)
private def box34500_11_gram25_run40 : Option (Grid 11) := box34500_11_gram25_run40Rows.map Grid.ofRows
private theorem box34500_11_gram25_run40_eq : (box34500_11_gram25_run32.bind (run row34500Orientation.signs 8 0x6054549350935382607270627681658154818271856152615061865176516051534121305410)) = box34500_11_gram25_run40 := by decide +kernel

private def box34500_11_gram25_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram25_run40.bind (run row34500Orientation.signs 8 0x60545493509353826072706276816581548182718561))).map Grid.toRows)
private def box34500_11_gram25_run48 : Option (Grid 11) := box34500_11_gram25_run48Rows.map Grid.ofRows
private theorem box34500_11_gram25_run48_eq : (box34500_11_gram25_run40.bind (run row34500Orientation.signs 8 0x60545493509353826072706276816581548182718561)) = box34500_11_gram25_run48 := by decide +kernel

private def box34500_11_gram25_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram25_run48.bind (run row34500Orientation.signs 3 0x605454935093))).map Grid.toRows)
private def box34500_11_gram25_run56 : Option (Grid 11) := box34500_11_gram25_run56Rows.map Grid.ofRows
private theorem box34500_11_gram25_run56_eq : (box34500_11_gram25_run48.bind (run row34500Orientation.signs 3 0x605454935093)) = box34500_11_gram25_run56 := by decide +kernel

private theorem box34500_11_gram25_run : box34500_11_gram23_right.bind (run row34500Orientation.signs 59 0x605454935093538260727062768165815481827185615261506186517651605153412130541065a885a686a554935293509360925491857165713290934065a885a696749074759392736072867185716571847193419041762152977194917475932130918775949274983282714270327073407140) = box34500_11_gram25_run56 :=
  run_from_eq row34500Orientation.signs 8 51 0x605454935093538260727062768165815481827185615261506186517651605153412130541065a885a686a554935293509360925491857165713290934065a885a696749074759392736072867185716571847193419041762152977194917475932130918775949274983282714270327073407140 box34500_11_gram25_run0_eq (run_from_eq row34500Orientation.signs 8 43 0x605454935093538260727062768165815481827185615261506186517651605153412130541065a885a686a554935293509360925491857165713290934065a885a6967490747593927360728671857165718471934190417621529771949174759321309187 box34500_11_gram25_run8_eq (run_from_eq row34500Orientation.signs 8 35 0x605454935093538260727062768165815481827185615261506186517651605153412130541065a885a686a554935293509360925491857165713290934065a885a69674907475939273607286718571657184719341 box34500_11_gram25_run16_eq (run_from_eq row34500Orientation.signs 8 27 0x605454935093538260727062768165815481827185615261506186517651605153412130541065a885a686a554935293509360925491857165713290934065a885a696749074 box34500_11_gram25_run24_eq (run_from_eq row34500Orientation.signs 8 19 0x605454935093538260727062768165815481827185615261506186517651605153412130541065a885a686a554935293509360925491 box34500_11_gram25_run32_eq (run_from_eq row34500Orientation.signs 8 11 0x6054549350935382607270627681658154818271856152615061865176516051534121305410 box34500_11_gram25_run40_eq (run_from_eq row34500Orientation.signs 8 3 0x60545493509353826072706276816581548182718561 box34500_11_gram25_run48_eq (box34500_11_gram25_run56_eq)))))))

def box34500_11_gram25 : Tree 11 := .close 59 0x605454935093538260727062768165815481827185615261506186517651605153412130541065a885a686a554935293509360925491857165713290934065a885a696749074759392736072867185716571847193419041762152977194917475932130918775949274983282714270327073407140
private theorem box34500_11_gram25_checked : box34500_11_gram25.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box34500_11_gram25_run (by decide +kernel)

def box34500_11_gram23 : Tree 11 := .split 5 0x42317130213032707320 4 7 (-124518222493662) box34500_11_gram24 box34500_11_gram25
private theorem box34500_11_gram23_checked : box34500_11_gram23.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box34500_11_gram23_run box34500_11_gram23_left_eq box34500_11_gram23_right_eq box34500_11_gram24_checked box34500_11_gram25_checked

def box34500_11_gram19 : Tree 11 := .split 1 0x7594 0 7 (174423483979417) box34500_11_gram20 box34500_11_gram23
private theorem box34500_11_gram19_checked : box34500_11_gram19.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box34500_11_gram19_run box34500_11_gram19_left_eq box34500_11_gram19_right_eq box34500_11_gram20_checked box34500_11_gram23_checked

def box34500_11_gram15 : Tree 11 := .split 2 0x73407320 4 7 (-149470853236540) box34500_11_gram16 box34500_11_gram19
private theorem box34500_11_gram15_checked : box34500_11_gram15.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box34500_11_gram15_run box34500_11_gram15_left_eq box34500_11_gram15_right_eq box34500_11_gram16_checked box34500_11_gram19_checked

def box34500_11_gram9 : Tree 11 := .split 0 0x0 0 7 (149470853236539) box34500_11_gram10 box34500_11_gram15
private theorem box34500_11_gram9_checked : box34500_11_gram9.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box34500_11_gram9_run box34500_11_gram9_left_eq box34500_11_gram9_right_eq box34500_11_gram10_checked box34500_11_gram15_checked

private theorem box34500_11_gram26_run : box34500_11_gram8_right.bind (run row34500Orientation.signs 0 0x0) = box34500_11_gram8_right :=
  run_from_zero row34500Orientation.signs 0 box34500_11_gram8_right

private def box34500_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram8_right 0 0 0 7 (149470853236539) false).map Grid.toRows)
private def box34500_11_gram26_left : Option (Grid 11) := box34500_11_gram26_leftRows.map Grid.ofRows
private theorem box34500_11_gram26_left_eq : splitChild? row34500Orientation.signs box34500_11_gram8_right 0 0 0 7 (149470853236539) false = box34500_11_gram26_left := by decide +kernel

private def box34500_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram8_right 0 0 0 7 (149470853236539) true).map Grid.toRows)
private def box34500_11_gram26_right : Option (Grid 11) := box34500_11_gram26_rightRows.map Grid.ofRows
private theorem box34500_11_gram26_right_eq : splitChild? row34500Orientation.signs box34500_11_gram8_right 0 0 0 7 (149470853236539) true = box34500_11_gram26_right := by decide +kernel

private def box34500_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram26_left.bind (run row34500Orientation.signs 1 0x7130))).map Grid.toRows)
private def box34500_11_gram27_run0 : Option (Grid 11) := box34500_11_gram27_run0Rows.map Grid.ofRows
private theorem box34500_11_gram27_run0_eq : (box34500_11_gram26_left.bind (run row34500Orientation.signs 1 0x7130)) = box34500_11_gram27_run0 := by decide +kernel

private theorem box34500_11_gram27_run : box34500_11_gram26_left.bind (run row34500Orientation.signs 1 0x7130) = box34500_11_gram27_run0 :=
  box34500_11_gram27_run0_eq

private def box34500_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram27_run0 0 0 4 7 (-49660330265027) false).map Grid.toRows)
private def box34500_11_gram27_left : Option (Grid 11) := box34500_11_gram27_leftRows.map Grid.ofRows
private theorem box34500_11_gram27_left_eq : splitChild? row34500Orientation.signs box34500_11_gram27_run0 0 0 4 7 (-49660330265027) false = box34500_11_gram27_left := by decide +kernel

private def box34500_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram27_run0 0 0 4 7 (-49660330265027) true).map Grid.toRows)
private def box34500_11_gram27_right : Option (Grid 11) := box34500_11_gram27_rightRows.map Grid.ofRows
private theorem box34500_11_gram27_right_eq : splitChild? row34500Orientation.signs box34500_11_gram27_run0 0 0 4 7 (-49660330265027) true = box34500_11_gram27_right := by decide +kernel

private def box34500_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram27_left.bind (run row34500Orientation.signs 2 0x92744270))).map Grid.toRows)
private def box34500_11_gram28_run0 : Option (Grid 11) := box34500_11_gram28_run0Rows.map Grid.ofRows
private theorem box34500_11_gram28_run0_eq : (box34500_11_gram27_left.bind (run row34500Orientation.signs 2 0x92744270)) = box34500_11_gram28_run0 := by decide +kernel

private theorem box34500_11_gram28_run : box34500_11_gram27_left.bind (run row34500Orientation.signs 2 0x92744270) = box34500_11_gram28_run0 :=
  box34500_11_gram28_run0_eq

private def box34500_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram28_run0 0 0 0 7 (124518222493661) false).map Grid.toRows)
private def box34500_11_gram28_left : Option (Grid 11) := box34500_11_gram28_leftRows.map Grid.ofRows
private theorem box34500_11_gram28_left_eq : splitChild? row34500Orientation.signs box34500_11_gram28_run0 0 0 0 7 (124518222493661) false = box34500_11_gram28_left := by decide +kernel

private def box34500_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram28_run0 0 0 0 7 (124518222493661) true).map Grid.toRows)
private def box34500_11_gram28_right : Option (Grid 11) := box34500_11_gram28_rightRows.map Grid.ofRows
private theorem box34500_11_gram28_right_eq : splitChild? row34500Orientation.signs box34500_11_gram28_run0 0 0 0 7 (124518222493661) true = box34500_11_gram28_right := by decide +kernel

private def box34500_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram28_left.bind (run row34500Orientation.signs 3 0x709490749072))).map Grid.toRows)
private def box34500_11_gram29_run0 : Option (Grid 11) := box34500_11_gram29_run0Rows.map Grid.ofRows
private theorem box34500_11_gram29_run0_eq : (box34500_11_gram28_left.bind (run row34500Orientation.signs 3 0x709490749072)) = box34500_11_gram29_run0 := by decide +kernel

private theorem box34500_11_gram29_run : box34500_11_gram28_left.bind (run row34500Orientation.signs 3 0x709490749072) = box34500_11_gram29_run0 :=
  box34500_11_gram29_run0_eq

def box34500_11_gram29 : Tree 11 := .close 3 0x709490749072
private theorem box34500_11_gram29_checked : box34500_11_gram29.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box34500_11_gram29_run (by decide +kernel)

private def box34500_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram28_right.bind (run row34500Orientation.signs 4 0x4097907292744270))).map Grid.toRows)
private def box34500_11_gram30_run0 : Option (Grid 11) := box34500_11_gram30_run0Rows.map Grid.ofRows
private theorem box34500_11_gram30_run0_eq : (box34500_11_gram28_right.bind (run row34500Orientation.signs 4 0x4097907292744270)) = box34500_11_gram30_run0 := by decide +kernel

private theorem box34500_11_gram30_run : box34500_11_gram28_right.bind (run row34500Orientation.signs 4 0x4097907292744270) = box34500_11_gram30_run0 :=
  box34500_11_gram30_run0_eq

def box34500_11_gram30 : Tree 11 := .close 4 0x4097907292744270
private theorem box34500_11_gram30_checked : box34500_11_gram30.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box34500_11_gram30_run (by decide +kernel)

def box34500_11_gram28 : Tree 11 := .split 2 0x92744270 0 7 (124518222493661) box34500_11_gram29 box34500_11_gram30
private theorem box34500_11_gram28_checked : box34500_11_gram28.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram27_left = true :=
  Tree.checkToFrom_split_eq box34500_11_gram28_run box34500_11_gram28_left_eq box34500_11_gram28_right_eq box34500_11_gram29_checked box34500_11_gram30_checked

private def box34500_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram27_right.bind (run row34500Orientation.signs 8 0x5041549182719041762121809130521050938043907282712180847082709274804384718041847042707140))).map Grid.toRows)
private def box34500_11_gram31_run0 : Option (Grid 11) := box34500_11_gram31_run0Rows.map Grid.ofRows
private theorem box34500_11_gram31_run0_eq : (box34500_11_gram27_right.bind (run row34500Orientation.signs 8 0x5041549182719041762121809130521050938043907282712180847082709274804384718041847042707140)) = box34500_11_gram31_run0 := by decide +kernel

private def box34500_11_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram31_run0.bind (run row34500Orientation.signs 8 0x50415491827190417621218091305210509380439072827121808470))).map Grid.toRows)
private def box34500_11_gram31_run8 : Option (Grid 11) := box34500_11_gram31_run8Rows.map Grid.ofRows
private theorem box34500_11_gram31_run8_eq : (box34500_11_gram31_run0.bind (run row34500Orientation.signs 8 0x50415491827190417621218091305210509380439072827121808470)) = box34500_11_gram31_run8 := by decide +kernel

private def box34500_11_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram31_run8.bind (run row34500Orientation.signs 6 0x504154918271904176212180))).map Grid.toRows)
private def box34500_11_gram31_run16 : Option (Grid 11) := box34500_11_gram31_run16Rows.map Grid.ofRows
private theorem box34500_11_gram31_run16_eq : (box34500_11_gram31_run8.bind (run row34500Orientation.signs 6 0x504154918271904176212180)) = box34500_11_gram31_run16 := by decide +kernel

private theorem box34500_11_gram31_run : box34500_11_gram27_right.bind (run row34500Orientation.signs 22 0x5041549182719041762121809130521050938043907282712180847082709274804384718041847042707140) = box34500_11_gram31_run16 :=
  run_from_eq row34500Orientation.signs 8 14 0x5041549182719041762121809130521050938043907282712180847082709274804384718041847042707140 box34500_11_gram31_run0_eq (run_from_eq row34500Orientation.signs 8 6 0x50415491827190417621218091305210509380439072827121808470 box34500_11_gram31_run8_eq (box34500_11_gram31_run16_eq))

private def box34500_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram31_run16 0 0 4 7 (-24707699522149) false).map Grid.toRows)
private def box34500_11_gram31_left : Option (Grid 11) := box34500_11_gram31_leftRows.map Grid.ofRows
private theorem box34500_11_gram31_left_eq : splitChild? row34500Orientation.signs box34500_11_gram31_run16 0 0 4 7 (-24707699522149) false = box34500_11_gram31_left := by decide +kernel

private def box34500_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram31_run16 0 0 4 7 (-24707699522149) true).map Grid.toRows)
private def box34500_11_gram31_right : Option (Grid 11) := box34500_11_gram31_rightRows.map Grid.ofRows
private theorem box34500_11_gram31_right_eq : splitChild? row34500Orientation.signs box34500_11_gram31_run16 0 0 4 7 (-24707699522149) true = box34500_11_gram31_right := by decide +kernel

private def box34500_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram31_left.bind (run row34500Orientation.signs 8 0x61a56574a18254918271a26176212170754091407140541071947094617490747140))).map Grid.toRows)
private def box34500_11_gram32_run0 : Option (Grid 11) := box34500_11_gram32_run0Rows.map Grid.ofRows
private theorem box34500_11_gram32_run0_eq : (box34500_11_gram31_left.bind (run row34500Orientation.signs 8 0x61a56574a18254918271a26176212170754091407140541071947094617490747140)) = box34500_11_gram32_run0 := by decide +kernel

private def box34500_11_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram32_run0.bind (run row34500Orientation.signs 8 0x61a56574a18254918271a261762121707540))).map Grid.toRows)
private def box34500_11_gram32_run8 : Option (Grid 11) := box34500_11_gram32_run8Rows.map Grid.ofRows
private theorem box34500_11_gram32_run8_eq : (box34500_11_gram32_run0.bind (run row34500Orientation.signs 8 0x61a56574a18254918271a261762121707540)) = box34500_11_gram32_run8 := by decide +kernel

private def box34500_11_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram32_run8.bind (run row34500Orientation.signs 1 0x61a5))).map Grid.toRows)
private def box34500_11_gram32_run16 : Option (Grid 11) := box34500_11_gram32_run16Rows.map Grid.ofRows
private theorem box34500_11_gram32_run16_eq : (box34500_11_gram32_run8.bind (run row34500Orientation.signs 1 0x61a5)) = box34500_11_gram32_run16 := by decide +kernel

private theorem box34500_11_gram32_run : box34500_11_gram31_left.bind (run row34500Orientation.signs 17 0x61a56574a18254918271a26176212170754091407140541071947094617490747140) = box34500_11_gram32_run16 :=
  run_from_eq row34500Orientation.signs 8 9 0x61a56574a18254918271a26176212170754091407140541071947094617490747140 box34500_11_gram32_run0_eq (run_from_eq row34500Orientation.signs 8 1 0x61a56574a18254918271a261762121707540 box34500_11_gram32_run8_eq (box34500_11_gram32_run16_eq))

def box34500_11_gram32 : Tree 11 := .close 17 0x61a56574a18254918271a26176212170754091407140541071947094617490747140
private theorem box34500_11_gram32_checked : box34500_11_gram32.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box34500_11_gram32_run (by decide +kernel)

private def box34500_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram31_right.bind (run row34500Orientation.signs 8 0xa182a1528271a2612180526065a8a1656174607452935093907286718271762185216521602121809270321052979274617452938043847182717621218075409340714054103210))).map Grid.toRows)
private def box34500_11_gram33_run0 : Option (Grid 11) := box34500_11_gram33_run0Rows.map Grid.ofRows
private theorem box34500_11_gram33_run0_eq : (box34500_11_gram31_right.bind (run row34500Orientation.signs 8 0xa182a1528271a2612180526065a8a1656174607452935093907286718271762185216521602121809270321052979274617452938043847182717621218075409340714054103210)) = box34500_11_gram33_run0 := by decide +kernel

private def box34500_11_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram33_run0.bind (run row34500Orientation.signs 8 0xa182a1528271a2612180526065a8a16561746074529350939072867182717621852165216021218092703210529792746174529380438471))).map Grid.toRows)
private def box34500_11_gram33_run8 : Option (Grid 11) := box34500_11_gram33_run8Rows.map Grid.ofRows
private theorem box34500_11_gram33_run8_eq : (box34500_11_gram33_run0.bind (run row34500Orientation.signs 8 0xa182a1528271a2612180526065a8a16561746074529350939072867182717621852165216021218092703210529792746174529380438471)) = box34500_11_gram33_run8 := by decide +kernel

private def box34500_11_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram33_run8.bind (run row34500Orientation.signs 8 0xa182a1528271a2612180526065a8a165617460745293509390728671827176218521652160212180))).map Grid.toRows)
private def box34500_11_gram33_run16 : Option (Grid 11) := box34500_11_gram33_run16Rows.map Grid.ofRows
private theorem box34500_11_gram33_run16_eq : (box34500_11_gram33_run8.bind (run row34500Orientation.signs 8 0xa182a1528271a2612180526065a8a165617460745293509390728671827176218521652160212180)) = box34500_11_gram33_run16 := by decide +kernel

private def box34500_11_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram33_run16.bind (run row34500Orientation.signs 8 0xa182a1528271a2612180526065a8a1656174607452935093))).map Grid.toRows)
private def box34500_11_gram33_run24 : Option (Grid 11) := box34500_11_gram33_run24Rows.map Grid.ofRows
private theorem box34500_11_gram33_run24_eq : (box34500_11_gram33_run16.bind (run row34500Orientation.signs 8 0xa182a1528271a2612180526065a8a1656174607452935093)) = box34500_11_gram33_run24 := by decide +kernel

private def box34500_11_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram33_run24.bind (run row34500Orientation.signs 4 0xa182a1528271a261))).map Grid.toRows)
private def box34500_11_gram33_run32 : Option (Grid 11) := box34500_11_gram33_run32Rows.map Grid.ofRows
private theorem box34500_11_gram33_run32_eq : (box34500_11_gram33_run24.bind (run row34500Orientation.signs 4 0xa182a1528271a261)) = box34500_11_gram33_run32 := by decide +kernel

private theorem box34500_11_gram33_run : box34500_11_gram31_right.bind (run row34500Orientation.signs 36 0xa182a1528271a2612180526065a8a1656174607452935093907286718271762185216521602121809270321052979274617452938043847182717621218075409340714054103210) = box34500_11_gram33_run32 :=
  run_from_eq row34500Orientation.signs 8 28 0xa182a1528271a2612180526065a8a1656174607452935093907286718271762185216521602121809270321052979274617452938043847182717621218075409340714054103210 box34500_11_gram33_run0_eq (run_from_eq row34500Orientation.signs 8 20 0xa182a1528271a2612180526065a8a16561746074529350939072867182717621852165216021218092703210529792746174529380438471 box34500_11_gram33_run8_eq (run_from_eq row34500Orientation.signs 8 12 0xa182a1528271a2612180526065a8a165617460745293509390728671827176218521652160212180 box34500_11_gram33_run16_eq (run_from_eq row34500Orientation.signs 8 4 0xa182a1528271a2612180526065a8a1656174607452935093 box34500_11_gram33_run24_eq (box34500_11_gram33_run32_eq))))

def box34500_11_gram33 : Tree 11 := .close 36 0xa182a1528271a2612180526065a8a1656174607452935093907286718271762185216521602121809270321052979274617452938043847182717621218075409340714054103210
private theorem box34500_11_gram33_checked : box34500_11_gram33.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box34500_11_gram33_run (by decide +kernel)

def box34500_11_gram31 : Tree 11 := .split 22 0x5041549182719041762121809130521050938043907282712180847082709274804384718041847042707140 4 7 (-24707699522149) box34500_11_gram32 box34500_11_gram33
private theorem box34500_11_gram31_checked : box34500_11_gram31.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram27_right = true :=
  Tree.checkToFrom_split_eq box34500_11_gram31_run box34500_11_gram31_left_eq box34500_11_gram31_right_eq box34500_11_gram32_checked box34500_11_gram33_checked

def box34500_11_gram27 : Tree 11 := .split 1 0x7130 4 7 (-49660330265027) box34500_11_gram28 box34500_11_gram31
private theorem box34500_11_gram27_checked : box34500_11_gram27.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram26_left = true :=
  Tree.checkToFrom_split_eq box34500_11_gram27_run box34500_11_gram27_left_eq box34500_11_gram27_right_eq box34500_11_gram28_checked box34500_11_gram31_checked

private theorem box34500_11_gram34_run : box34500_11_gram26_right.bind (run row34500Orientation.signs 0 0x0) = box34500_11_gram26_right :=
  run_from_zero row34500Orientation.signs 0 box34500_11_gram26_right

private def box34500_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram26_right 0 0 4 7 (-49660330265027) false).map Grid.toRows)
private def box34500_11_gram34_left : Option (Grid 11) := box34500_11_gram34_leftRows.map Grid.ofRows
private theorem box34500_11_gram34_left_eq : splitChild? row34500Orientation.signs box34500_11_gram26_right 0 0 4 7 (-49660330265027) false = box34500_11_gram34_left := by decide +kernel

private def box34500_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram26_right 0 0 4 7 (-49660330265027) true).map Grid.toRows)
private def box34500_11_gram34_right : Option (Grid 11) := box34500_11_gram34_rightRows.map Grid.ofRows
private theorem box34500_11_gram34_right_eq : splitChild? row34500Orientation.signs box34500_11_gram26_right 0 0 4 7 (-49660330265027) true = box34500_11_gram34_right := by decide +kernel

private theorem box34500_11_gram35_run : box34500_11_gram34_left.bind (run row34500Orientation.signs 0 0x0) = box34500_11_gram34_left :=
  run_from_zero row34500Orientation.signs 0 box34500_11_gram34_left

private def box34500_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram34_left 0 0 0 7 (174423483979417) false).map Grid.toRows)
private def box34500_11_gram35_left : Option (Grid 11) := box34500_11_gram35_leftRows.map Grid.ofRows
private theorem box34500_11_gram35_left_eq : splitChild? row34500Orientation.signs box34500_11_gram34_left 0 0 0 7 (174423483979417) false = box34500_11_gram35_left := by decide +kernel

private def box34500_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram34_left 0 0 0 7 (174423483979417) true).map Grid.toRows)
private def box34500_11_gram35_right : Option (Grid 11) := box34500_11_gram35_rightRows.map Grid.ofRows
private theorem box34500_11_gram35_right_eq : splitChild? row34500Orientation.signs box34500_11_gram34_left 0 0 0 7 (174423483979417) true = box34500_11_gram35_right := by decide +kernel

private def box34500_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram35_left.bind (run row34500Orientation.signs 8 0x907291769674927476427341427071407130))).map Grid.toRows)
private def box34500_11_gram36_run0 : Option (Grid 11) := box34500_11_gram36_run0Rows.map Grid.ofRows
private theorem box34500_11_gram36_run0_eq : (box34500_11_gram35_left.bind (run row34500Orientation.signs 8 0x907291769674927476427341427071407130)) = box34500_11_gram36_run0 := by decide +kernel

private def box34500_11_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram36_run0.bind (run row34500Orientation.signs 1 0x9072))).map Grid.toRows)
private def box34500_11_gram36_run8 : Option (Grid 11) := box34500_11_gram36_run8Rows.map Grid.ofRows
private theorem box34500_11_gram36_run8_eq : (box34500_11_gram36_run0.bind (run row34500Orientation.signs 1 0x9072)) = box34500_11_gram36_run8 := by decide +kernel

private theorem box34500_11_gram36_run : box34500_11_gram35_left.bind (run row34500Orientation.signs 9 0x907291769674927476427341427071407130) = box34500_11_gram36_run8 :=
  run_from_eq row34500Orientation.signs 8 1 0x907291769674927476427341427071407130 box34500_11_gram36_run0_eq (box34500_11_gram36_run8_eq)

private def box34500_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram36_run8 0 0 4 7 (-74612961007905) false).map Grid.toRows)
private def box34500_11_gram36_left : Option (Grid 11) := box34500_11_gram36_leftRows.map Grid.ofRows
private theorem box34500_11_gram36_left_eq : splitChild? row34500Orientation.signs box34500_11_gram36_run8 0 0 4 7 (-74612961007905) false = box34500_11_gram36_left := by decide +kernel

private def box34500_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram36_run8 0 0 4 7 (-74612961007905) true).map Grid.toRows)
private def box34500_11_gram36_right : Option (Grid 11) := box34500_11_gram36_rightRows.map Grid.ofRows
private theorem box34500_11_gram36_right_eq : splitChild? row34500Orientation.signs box34500_11_gram36_run8 0 0 4 7 (-74612961007905) true = box34500_11_gram36_right := by decide +kernel

private def box34500_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram36_left.bind (run row34500Orientation.signs 2 0x40979074))).map Grid.toRows)
private def box34500_11_gram37_run0 : Option (Grid 11) := box34500_11_gram37_run0Rows.map Grid.ofRows
private theorem box34500_11_gram37_run0_eq : (box34500_11_gram36_left.bind (run row34500Orientation.signs 2 0x40979074)) = box34500_11_gram37_run0 := by decide +kernel

private theorem box34500_11_gram37_run : box34500_11_gram36_left.bind (run row34500Orientation.signs 2 0x40979074) = box34500_11_gram37_run0 :=
  box34500_11_gram37_run0_eq

def box34500_11_gram37 : Tree 11 := .close 2 0x40979074
private theorem box34500_11_gram37_checked : box34500_11_gram37.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box34500_11_gram37_run (by decide +kernel)

private def box34500_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram36_right.bind (run row34500Orientation.signs 8 0x61a5a182813265918271a26121808270327096407340914091767194709461749074804360727642847142707140))).map Grid.toRows)
private def box34500_11_gram38_run0 : Option (Grid 11) := box34500_11_gram38_run0Rows.map Grid.ofRows
private theorem box34500_11_gram38_run0_eq : (box34500_11_gram36_right.bind (run row34500Orientation.signs 8 0x61a5a182813265918271a26121808270327096407340914091767194709461749074804360727642847142707140)) = box34500_11_gram38_run0 := by decide +kernel

private def box34500_11_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram38_run0.bind (run row34500Orientation.signs 8 0x61a5a182813265918271a261218082703270964073409140917671947094))).map Grid.toRows)
private def box34500_11_gram38_run8 : Option (Grid 11) := box34500_11_gram38_run8Rows.map Grid.ofRows
private theorem box34500_11_gram38_run8_eq : (box34500_11_gram38_run0.bind (run row34500Orientation.signs 8 0x61a5a182813265918271a261218082703270964073409140917671947094)) = box34500_11_gram38_run8 := by decide +kernel

private def box34500_11_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram38_run8.bind (run row34500Orientation.signs 7 0x61a5a182813265918271a2612180))).map Grid.toRows)
private def box34500_11_gram38_run16 : Option (Grid 11) := box34500_11_gram38_run16Rows.map Grid.ofRows
private theorem box34500_11_gram38_run16_eq : (box34500_11_gram38_run8.bind (run row34500Orientation.signs 7 0x61a5a182813265918271a2612180)) = box34500_11_gram38_run16 := by decide +kernel

private theorem box34500_11_gram38_run : box34500_11_gram36_right.bind (run row34500Orientation.signs 23 0x61a5a182813265918271a26121808270327096407340914091767194709461749074804360727642847142707140) = box34500_11_gram38_run16 :=
  run_from_eq row34500Orientation.signs 8 15 0x61a5a182813265918271a26121808270327096407340914091767194709461749074804360727642847142707140 box34500_11_gram38_run0_eq (run_from_eq row34500Orientation.signs 8 7 0x61a5a182813265918271a261218082703270964073409140917671947094 box34500_11_gram38_run8_eq (box34500_11_gram38_run16_eq))

def box34500_11_gram38 : Tree 11 := .close 23 0x61a5a182813265918271a26121808270327096407340914091767194709461749074804360727642847142707140
private theorem box34500_11_gram38_checked : box34500_11_gram38.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box34500_11_gram38_run (by decide +kernel)

def box34500_11_gram36 : Tree 11 := .split 9 0x907291769674927476427341427071407130 4 7 (-74612961007905) box34500_11_gram37 box34500_11_gram38
private theorem box34500_11_gram36_checked : box34500_11_gram36.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram35_left = true :=
  Tree.checkToFrom_split_eq box34500_11_gram36_run box34500_11_gram36_left_eq box34500_11_gram36_right_eq box34500_11_gram37_checked box34500_11_gram38_checked

private def box34500_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram35_right.bind (run row34500Orientation.signs 7 0x2130764242703270734071307320))).map Grid.toRows)
private def box34500_11_gram39_run0 : Option (Grid 11) := box34500_11_gram39_run0Rows.map Grid.ofRows
private theorem box34500_11_gram39_run0_eq : (box34500_11_gram35_right.bind (run row34500Orientation.signs 7 0x2130764242703270734071307320)) = box34500_11_gram39_run0 := by decide +kernel

private theorem box34500_11_gram39_run : box34500_11_gram35_right.bind (run row34500Orientation.signs 7 0x2130764242703270734071307320) = box34500_11_gram39_run0 :=
  box34500_11_gram39_run0_eq

private def box34500_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram39_run0 0 0 4 7 (-74612961007905) false).map Grid.toRows)
private def box34500_11_gram39_left : Option (Grid 11) := box34500_11_gram39_leftRows.map Grid.ofRows
private theorem box34500_11_gram39_left_eq : splitChild? row34500Orientation.signs box34500_11_gram39_run0 0 0 4 7 (-74612961007905) false = box34500_11_gram39_left := by decide +kernel

private def box34500_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram39_run0 0 0 4 7 (-74612961007905) true).map Grid.toRows)
private def box34500_11_gram39_right : Option (Grid 11) := box34500_11_gram39_rightRows.map Grid.ofRows
private theorem box34500_11_gram39_right_eq : splitChild? row34500Orientation.signs box34500_11_gram39_run0 0 0 4 7 (-74612961007905) true = box34500_11_gram39_right := by decide +kernel

private def box34500_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram39_left.bind (run row34500Orientation.signs 8 0xa16565747593549353415041541075945493509354919340907490317621719491742130917696747621327073407140))).map Grid.toRows)
private def box34500_11_gram40_run0 : Option (Grid 11) := box34500_11_gram40_run0Rows.map Grid.ofRows
private theorem box34500_11_gram40_run0_eq : (box34500_11_gram39_left.bind (run row34500Orientation.signs 8 0xa16565747593549353415041541075945493509354919340907490317621719491742130917696747621327073407140)) = box34500_11_gram40_run0 := by decide +kernel

private def box34500_11_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram40_run0.bind (run row34500Orientation.signs 8 0xa165657475935493534150415410759454935093549193409074903176217194))).map Grid.toRows)
private def box34500_11_gram40_run8 : Option (Grid 11) := box34500_11_gram40_run8Rows.map Grid.ofRows
private theorem box34500_11_gram40_run8_eq : (box34500_11_gram40_run0.bind (run row34500Orientation.signs 8 0xa165657475935493534150415410759454935093549193409074903176217194)) = box34500_11_gram40_run8 := by decide +kernel

private def box34500_11_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram40_run8.bind (run row34500Orientation.signs 8 0xa1656574759354935341504154107594))).map Grid.toRows)
private def box34500_11_gram40_run16 : Option (Grid 11) := box34500_11_gram40_run16Rows.map Grid.ofRows
private theorem box34500_11_gram40_run16_eq : (box34500_11_gram40_run8.bind (run row34500Orientation.signs 8 0xa1656574759354935341504154107594)) = box34500_11_gram40_run16 := by decide +kernel

private theorem box34500_11_gram40_run : box34500_11_gram39_left.bind (run row34500Orientation.signs 24 0xa16565747593549353415041541075945493509354919340907490317621719491742130917696747621327073407140) = box34500_11_gram40_run16 :=
  run_from_eq row34500Orientation.signs 8 16 0xa16565747593549353415041541075945493509354919340907490317621719491742130917696747621327073407140 box34500_11_gram40_run0_eq (run_from_eq row34500Orientation.signs 8 8 0xa165657475935493534150415410759454935093549193409074903176217194 box34500_11_gram40_run8_eq (box34500_11_gram40_run16_eq))

private def box34500_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram40_run16 0 0 0 7 (186899799350856) false).map Grid.toRows)
private def box34500_11_gram40_left : Option (Grid 11) := box34500_11_gram40_leftRows.map Grid.ofRows
private theorem box34500_11_gram40_left_eq : splitChild? row34500Orientation.signs box34500_11_gram40_run16 0 0 0 7 (186899799350856) false = box34500_11_gram40_left := by decide +kernel

private def box34500_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram40_run16 0 0 0 7 (186899799350856) true).map Grid.toRows)
private def box34500_11_gram40_right : Option (Grid 11) := box34500_11_gram40_rightRows.map Grid.ofRows
private theorem box34500_11_gram40_right_eq : splitChild? row34500Orientation.signs box34500_11_gram40_run16 0 0 0 7 (186899799350856) true = box34500_11_gram40_right := by decide +kernel

private def box34500_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram40_left.bind (run row34500Orientation.signs 8 0x81a686a5a1756574617475938543a7818671847174907540734071405410))).map Grid.toRows)
private def box34500_11_gram41_run0 : Option (Grid 11) := box34500_11_gram41_run0Rows.map Grid.ofRows
private theorem box34500_11_gram41_run0_eq : (box34500_11_gram40_left.bind (run row34500Orientation.signs 8 0x81a686a5a1756574617475938543a7818671847174907540734071405410)) = box34500_11_gram41_run0 := by decide +kernel

private def box34500_11_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram41_run0.bind (run row34500Orientation.signs 7 0x81a686a5a1756574617475938543))).map Grid.toRows)
private def box34500_11_gram41_run8 : Option (Grid 11) := box34500_11_gram41_run8Rows.map Grid.ofRows
private theorem box34500_11_gram41_run8_eq : (box34500_11_gram41_run0.bind (run row34500Orientation.signs 7 0x81a686a5a1756574617475938543)) = box34500_11_gram41_run8 := by decide +kernel

private theorem box34500_11_gram41_run : box34500_11_gram40_left.bind (run row34500Orientation.signs 15 0x81a686a5a1756574617475938543a7818671847174907540734071405410) = box34500_11_gram41_run8 :=
  run_from_eq row34500Orientation.signs 8 7 0x81a686a5a1756574617475938543a7818671847174907540734071405410 box34500_11_gram41_run0_eq (box34500_11_gram41_run8_eq)

def box34500_11_gram41 : Tree 11 := .close 15 0x81a686a5a1756574617475938543a7818671847174907540734071405410
private theorem box34500_11_gram41_checked : box34500_11_gram41.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram40_left = true :=
  Tree.checkToFrom_close_eq box34500_11_gram41_run (by decide +kernel)

private def box34500_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram40_right.bind (run row34500Orientation.signs 8 0x865165a885a686a5853265a885a652a6657452938573a2818671827176217540213065a892747593854386718471534142703270734071405410))).map Grid.toRows)
private def box34500_11_gram42_run0 : Option (Grid 11) := box34500_11_gram42_run0Rows.map Grid.ofRows
private theorem box34500_11_gram42_run0_eq : (box34500_11_gram40_right.bind (run row34500Orientation.signs 8 0x865165a885a686a5853265a885a652a6657452938573a2818671827176217540213065a892747593854386718471534142703270734071405410)) = box34500_11_gram42_run0 := by decide +kernel

private def box34500_11_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram42_run0.bind (run row34500Orientation.signs 8 0x865165a885a686a5853265a885a652a6657452938573a2818671827176217540213065a8927475938543))).map Grid.toRows)
private def box34500_11_gram42_run8 : Option (Grid 11) := box34500_11_gram42_run8Rows.map Grid.ofRows
private theorem box34500_11_gram42_run8_eq : (box34500_11_gram42_run0.bind (run row34500Orientation.signs 8 0x865165a885a686a5853265a885a652a6657452938573a2818671827176217540213065a8927475938543)) = box34500_11_gram42_run8 := by decide +kernel

private def box34500_11_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram42_run8.bind (run row34500Orientation.signs 8 0x865165a885a686a5853265a885a652a6657452938573a2818671))).map Grid.toRows)
private def box34500_11_gram42_run16 : Option (Grid 11) := box34500_11_gram42_run16Rows.map Grid.ofRows
private theorem box34500_11_gram42_run16_eq : (box34500_11_gram42_run8.bind (run row34500Orientation.signs 8 0x865165a885a686a5853265a885a652a6657452938573a2818671)) = box34500_11_gram42_run16 := by decide +kernel

private def box34500_11_gram42_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram42_run16.bind (run row34500Orientation.signs 5 0x865165a885a686a58532))).map Grid.toRows)
private def box34500_11_gram42_run24 : Option (Grid 11) := box34500_11_gram42_run24Rows.map Grid.ofRows
private theorem box34500_11_gram42_run24_eq : (box34500_11_gram42_run16.bind (run row34500Orientation.signs 5 0x865165a885a686a58532)) = box34500_11_gram42_run24 := by decide +kernel

private theorem box34500_11_gram42_run : box34500_11_gram40_right.bind (run row34500Orientation.signs 29 0x865165a885a686a5853265a885a652a6657452938573a2818671827176217540213065a892747593854386718471534142703270734071405410) = box34500_11_gram42_run24 :=
  run_from_eq row34500Orientation.signs 8 21 0x865165a885a686a5853265a885a652a6657452938573a2818671827176217540213065a892747593854386718471534142703270734071405410 box34500_11_gram42_run0_eq (run_from_eq row34500Orientation.signs 8 13 0x865165a885a686a5853265a885a652a6657452938573a2818671827176217540213065a8927475938543 box34500_11_gram42_run8_eq (run_from_eq row34500Orientation.signs 8 5 0x865165a885a686a5853265a885a652a6657452938573a2818671 box34500_11_gram42_run16_eq (box34500_11_gram42_run24_eq)))

def box34500_11_gram42 : Tree 11 := .close 29 0x865165a885a686a5853265a885a652a6657452938573a2818671827176217540213065a892747593854386718471534142703270734071405410
private theorem box34500_11_gram42_checked : box34500_11_gram42.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram40_right = true :=
  Tree.checkToFrom_close_eq box34500_11_gram42_run (by decide +kernel)

def box34500_11_gram40 : Tree 11 := .split 24 0xa16565747593549353415041541075945493509354919340907490317621719491742130917696747621327073407140 0 7 (186899799350856) box34500_11_gram41 box34500_11_gram42
private theorem box34500_11_gram40_checked : box34500_11_gram40.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram39_left = true :=
  Tree.checkToFrom_split_eq box34500_11_gram40_run box34500_11_gram40_left_eq box34500_11_gram40_right_eq box34500_11_gram41_checked box34500_11_gram42_checked

private def box34500_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram39_right.bind (run row34500Orientation.signs 8 0x70627681605165a885a686a58532526165a885a686a58532526165a885a66593854386718271541065a885a6639496746593529352615041762121809340634065a863949674549350938543807260726591549186718271904176212180934091409674617490746074907280727621218091769674927480438471827176217140))).map Grid.toRows)
private def box34500_11_gram43_run0 : Option (Grid 11) := box34500_11_gram43_run0Rows.map Grid.ofRows
private theorem box34500_11_gram43_run0_eq : (box34500_11_gram39_right.bind (run row34500Orientation.signs 8 0x70627681605165a885a686a58532526165a885a686a58532526165a885a66593854386718271541065a885a6639496746593529352615041762121809340634065a863949674549350938543807260726591549186718271904176212180934091409674617490746074907280727621218091769674927480438471827176217140)) = box34500_11_gram43_run0 := by decide +kernel

private def box34500_11_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram43_run0.bind (run row34500Orientation.signs 8 0x70627681605165a885a686a58532526165a885a686a58532526165a885a66593854386718271541065a885a6639496746593529352615041762121809340634065a8639496745493509385438072607265915491867182719041762121809340914096746174907460749072807276212180))).map Grid.toRows)
private def box34500_11_gram43_run8 : Option (Grid 11) := box34500_11_gram43_run8Rows.map Grid.ofRows
private theorem box34500_11_gram43_run8_eq : (box34500_11_gram43_run0.bind (run row34500Orientation.signs 8 0x70627681605165a885a686a58532526165a885a686a58532526165a885a66593854386718271541065a885a6639496746593529352615041762121809340634065a8639496745493509385438072607265915491867182719041762121809340914096746174907460749072807276212180)) = box34500_11_gram43_run8 := by decide +kernel

private def box34500_11_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram43_run8.bind (run row34500Orientation.signs 8 0x70627681605165a885a686a58532526165a885a686a58532526165a885a66593854386718271541065a885a6639496746593529352615041762121809340634065a86394967454935093854380726072659154918671827190417621218093409140))).map Grid.toRows)
private def box34500_11_gram43_run16 : Option (Grid 11) := box34500_11_gram43_run16Rows.map Grid.ofRows
private theorem box34500_11_gram43_run16_eq : (box34500_11_gram43_run8.bind (run row34500Orientation.signs 8 0x70627681605165a885a686a58532526165a885a686a58532526165a885a66593854386718271541065a885a6639496746593529352615041762121809340634065a86394967454935093854380726072659154918671827190417621218093409140)) = box34500_11_gram43_run16 := by decide +kernel

private def box34500_11_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram43_run16.bind (run row34500Orientation.signs 8 0x70627681605165a885a686a58532526165a885a686a58532526165a885a66593854386718271541065a885a6639496746593529352615041762121809340634065a863949674549350938543807260726591))).map Grid.toRows)
private def box34500_11_gram43_run24 : Option (Grid 11) := box34500_11_gram43_run24Rows.map Grid.ofRows
private theorem box34500_11_gram43_run24_eq : (box34500_11_gram43_run16.bind (run row34500Orientation.signs 8 0x70627681605165a885a686a58532526165a885a686a58532526165a885a66593854386718271541065a885a6639496746593529352615041762121809340634065a863949674549350938543807260726591)) = box34500_11_gram43_run24 := by decide +kernel

private def box34500_11_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram43_run24.bind (run row34500Orientation.signs 8 0x70627681605165a885a686a58532526165a885a686a58532526165a885a66593854386718271541065a885a6639496746593529352615041762121809340634065a8))).map Grid.toRows)
private def box34500_11_gram43_run32 : Option (Grid 11) := box34500_11_gram43_run32Rows.map Grid.ofRows
private theorem box34500_11_gram43_run32_eq : (box34500_11_gram43_run24.bind (run row34500Orientation.signs 8 0x70627681605165a885a686a58532526165a885a686a58532526165a885a66593854386718271541065a885a6639496746593529352615041762121809340634065a8)) = box34500_11_gram43_run32 := by decide +kernel

private def box34500_11_gram43_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram43_run32.bind (run row34500Orientation.signs 8 0x70627681605165a885a686a58532526165a885a686a58532526165a885a66593854386718271541065a885a6639496746593))).map Grid.toRows)
private def box34500_11_gram43_run40 : Option (Grid 11) := box34500_11_gram43_run40Rows.map Grid.ofRows
private theorem box34500_11_gram43_run40_eq : (box34500_11_gram43_run32.bind (run row34500Orientation.signs 8 0x70627681605165a885a686a58532526165a885a686a58532526165a885a66593854386718271541065a885a6639496746593)) = box34500_11_gram43_run40 := by decide +kernel

private def box34500_11_gram43_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram43_run40.bind (run row34500Orientation.signs 8 0x70627681605165a885a686a58532526165a885a686a58532526165a885a665938543))).map Grid.toRows)
private def box34500_11_gram43_run48 : Option (Grid 11) := box34500_11_gram43_run48Rows.map Grid.ofRows
private theorem box34500_11_gram43_run48_eq : (box34500_11_gram43_run40.bind (run row34500Orientation.signs 8 0x70627681605165a885a686a58532526165a885a686a58532526165a885a665938543)) = box34500_11_gram43_run48 := by decide +kernel

private def box34500_11_gram43_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram43_run48.bind (run row34500Orientation.signs 8 0x70627681605165a885a686a58532526165a8))).map Grid.toRows)
private def box34500_11_gram43_run56 : Option (Grid 11) := box34500_11_gram43_run56Rows.map Grid.ofRows
private theorem box34500_11_gram43_run56_eq : (box34500_11_gram43_run48.bind (run row34500Orientation.signs 8 0x70627681605165a885a686a58532526165a8)) = box34500_11_gram43_run56 := by decide +kernel

private def box34500_11_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram43_run56.bind (run row34500Orientation.signs 1 0x7062))).map Grid.toRows)
private def box34500_11_gram43_run64 : Option (Grid 11) := box34500_11_gram43_run64Rows.map Grid.ofRows
private theorem box34500_11_gram43_run64_eq : (box34500_11_gram43_run56.bind (run row34500Orientation.signs 1 0x7062)) = box34500_11_gram43_run64 := by decide +kernel

private theorem box34500_11_gram43_run : box34500_11_gram39_right.bind (run row34500Orientation.signs 65 0x70627681605165a885a686a58532526165a885a686a58532526165a885a66593854386718271541065a885a6639496746593529352615041762121809340634065a863949674549350938543807260726591549186718271904176212180934091409674617490746074907280727621218091769674927480438471827176217140) = box34500_11_gram43_run64 :=
  run_from_eq row34500Orientation.signs 8 57 0x70627681605165a885a686a58532526165a885a686a58532526165a885a66593854386718271541065a885a6639496746593529352615041762121809340634065a863949674549350938543807260726591549186718271904176212180934091409674617490746074907280727621218091769674927480438471827176217140 box34500_11_gram43_run0_eq (run_from_eq row34500Orientation.signs 8 49 0x70627681605165a885a686a58532526165a885a686a58532526165a885a66593854386718271541065a885a6639496746593529352615041762121809340634065a8639496745493509385438072607265915491867182719041762121809340914096746174907460749072807276212180 box34500_11_gram43_run8_eq (run_from_eq row34500Orientation.signs 8 41 0x70627681605165a885a686a58532526165a885a686a58532526165a885a66593854386718271541065a885a6639496746593529352615041762121809340634065a86394967454935093854380726072659154918671827190417621218093409140 box34500_11_gram43_run16_eq (run_from_eq row34500Orientation.signs 8 33 0x70627681605165a885a686a58532526165a885a686a58532526165a885a66593854386718271541065a885a6639496746593529352615041762121809340634065a863949674549350938543807260726591 box34500_11_gram43_run24_eq (run_from_eq row34500Orientation.signs 8 25 0x70627681605165a885a686a58532526165a885a686a58532526165a885a66593854386718271541065a885a6639496746593529352615041762121809340634065a8 box34500_11_gram43_run32_eq (run_from_eq row34500Orientation.signs 8 17 0x70627681605165a885a686a58532526165a885a686a58532526165a885a66593854386718271541065a885a6639496746593 box34500_11_gram43_run40_eq (run_from_eq row34500Orientation.signs 8 9 0x70627681605165a885a686a58532526165a885a686a58532526165a885a665938543 box34500_11_gram43_run48_eq (run_from_eq row34500Orientation.signs 8 1 0x70627681605165a885a686a58532526165a8 box34500_11_gram43_run56_eq (box34500_11_gram43_run64_eq))))))))

def box34500_11_gram43 : Tree 11 := .close 65 0x70627681605165a885a686a58532526165a885a686a58532526165a885a66593854386718271541065a885a6639496746593529352615041762121809340634065a863949674549350938543807260726591549186718271904176212180934091409674617490746074907280727621218091769674927480438471827176217140
private theorem box34500_11_gram43_checked : box34500_11_gram43.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram39_right = true :=
  Tree.checkToFrom_close_eq box34500_11_gram43_run (by decide +kernel)

def box34500_11_gram39 : Tree 11 := .split 7 0x2130764242703270734071307320 4 7 (-74612961007905) box34500_11_gram40 box34500_11_gram43
private theorem box34500_11_gram39_checked : box34500_11_gram39.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram35_right = true :=
  Tree.checkToFrom_split_eq box34500_11_gram39_run box34500_11_gram39_left_eq box34500_11_gram39_right_eq box34500_11_gram40_checked box34500_11_gram43_checked

def box34500_11_gram35 : Tree 11 := .split 0 0x0 0 7 (174423483979417) box34500_11_gram36 box34500_11_gram39
private theorem box34500_11_gram35_checked : box34500_11_gram35.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram34_left = true :=
  Tree.checkToFrom_split_eq box34500_11_gram35_run box34500_11_gram35_left_eq box34500_11_gram35_right_eq box34500_11_gram36_checked box34500_11_gram39_checked

private theorem box34500_11_gram44_run : box34500_11_gram34_right.bind (run row34500Orientation.signs 0 0x0) = box34500_11_gram34_right :=
  run_from_zero row34500Orientation.signs 0 box34500_11_gram34_right

private def box34500_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram34_right 0 0 0 7 (174423483979417) false).map Grid.toRows)
private def box34500_11_gram44_left : Option (Grid 11) := box34500_11_gram44_leftRows.map Grid.ofRows
private theorem box34500_11_gram44_left_eq : splitChild? row34500Orientation.signs box34500_11_gram34_right 0 0 0 7 (174423483979417) false = box34500_11_gram44_left := by decide +kernel

private def box34500_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram34_right 0 0 0 7 (174423483979417) true).map Grid.toRows)
private def box34500_11_gram44_right : Option (Grid 11) := box34500_11_gram44_rightRows.map Grid.ofRows
private theorem box34500_11_gram44_right_eq : splitChild? row34500Orientation.signs box34500_11_gram34_right 0 0 0 7 (174423483979417) true = box34500_11_gram44_right := by decide +kernel

private def box34500_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram44_left.bind (run row34500Orientation.signs 8 0x61a56593a1828271a261218096409340634063106174607490728072607276212180927080439072827192742174807384717341427071407130))).map Grid.toRows)
private def box34500_11_gram45_run0 : Option (Grid 11) := box34500_11_gram45_run0Rows.map Grid.ofRows
private theorem box34500_11_gram45_run0_eq : (box34500_11_gram44_left.bind (run row34500Orientation.signs 8 0x61a56593a1828271a261218096409340634063106174607490728072607276212180927080439072827192742174807384717341427071407130)) = box34500_11_gram45_run0 := by decide +kernel

private def box34500_11_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram45_run0.bind (run row34500Orientation.signs 8 0x61a56593a1828271a2612180964093406340631061746074907280726072762121809270804390728271))).map Grid.toRows)
private def box34500_11_gram45_run8 : Option (Grid 11) := box34500_11_gram45_run8Rows.map Grid.ofRows
private theorem box34500_11_gram45_run8_eq : (box34500_11_gram45_run0.bind (run row34500Orientation.signs 8 0x61a56593a1828271a2612180964093406340631061746074907280726072762121809270804390728271)) = box34500_11_gram45_run8 := by decide +kernel

private def box34500_11_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram45_run8.bind (run row34500Orientation.signs 8 0x61a56593a1828271a26121809640934063406310617460749072))).map Grid.toRows)
private def box34500_11_gram45_run16 : Option (Grid 11) := box34500_11_gram45_run16Rows.map Grid.ofRows
private theorem box34500_11_gram45_run16_eq : (box34500_11_gram45_run8.bind (run row34500Orientation.signs 8 0x61a56593a1828271a26121809640934063406310617460749072)) = box34500_11_gram45_run16 := by decide +kernel

private def box34500_11_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram45_run16.bind (run row34500Orientation.signs 5 0x61a56593a1828271a261))).map Grid.toRows)
private def box34500_11_gram45_run24 : Option (Grid 11) := box34500_11_gram45_run24Rows.map Grid.ofRows
private theorem box34500_11_gram45_run24_eq : (box34500_11_gram45_run16.bind (run row34500Orientation.signs 5 0x61a56593a1828271a261)) = box34500_11_gram45_run24 := by decide +kernel

private theorem box34500_11_gram45_run : box34500_11_gram44_left.bind (run row34500Orientation.signs 29 0x61a56593a1828271a261218096409340634063106174607490728072607276212180927080439072827192742174807384717341427071407130) = box34500_11_gram45_run24 :=
  run_from_eq row34500Orientation.signs 8 21 0x61a56593a1828271a261218096409340634063106174607490728072607276212180927080439072827192742174807384717341427071407130 box34500_11_gram45_run0_eq (run_from_eq row34500Orientation.signs 8 13 0x61a56593a1828271a2612180964093406340631061746074907280726072762121809270804390728271 box34500_11_gram45_run8_eq (run_from_eq row34500Orientation.signs 8 5 0x61a56593a1828271a26121809640934063406310617460749072 box34500_11_gram45_run16_eq (box34500_11_gram45_run24_eq)))

def box34500_11_gram45 : Tree 11 := .close 29 0x61a56593a1828271a261218096409340634063106174607490728072607276212180927080439072827192742174807384717341427071407130
private theorem box34500_11_gram45_checked : box34500_11_gram45.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram44_left = true :=
  Tree.checkToFrom_close_eq box34500_11_gram45_run (by decide +kernel)

private def box34500_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram44_right.bind (run row34500Orientation.signs 8 0x84306310617460746072762121809130804390728072827180412140927484714270714071307320))).map Grid.toRows)
private def box34500_11_gram46_run0 : Option (Grid 11) := box34500_11_gram46_run0Rows.map Grid.ofRows
private theorem box34500_11_gram46_run0_eq : (box34500_11_gram44_right.bind (run row34500Orientation.signs 8 0x84306310617460746072762121809130804390728072827180412140927484714270714071307320)) = box34500_11_gram46_run0 := by decide +kernel

private def box34500_11_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram46_run0.bind (run row34500Orientation.signs 8 0x843063106174607460727621218091308043907280728271))).map Grid.toRows)
private def box34500_11_gram46_run8 : Option (Grid 11) := box34500_11_gram46_run8Rows.map Grid.ofRows
private theorem box34500_11_gram46_run8_eq : (box34500_11_gram46_run0.bind (run row34500Orientation.signs 8 0x843063106174607460727621218091308043907280728271)) = box34500_11_gram46_run8 := by decide +kernel

private def box34500_11_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram46_run8.bind (run row34500Orientation.signs 4 0x8430631061746074))).map Grid.toRows)
private def box34500_11_gram46_run16 : Option (Grid 11) := box34500_11_gram46_run16Rows.map Grid.ofRows
private theorem box34500_11_gram46_run16_eq : (box34500_11_gram46_run8.bind (run row34500Orientation.signs 4 0x8430631061746074)) = box34500_11_gram46_run16 := by decide +kernel

private theorem box34500_11_gram46_run : box34500_11_gram44_right.bind (run row34500Orientation.signs 20 0x84306310617460746072762121809130804390728072827180412140927484714270714071307320) = box34500_11_gram46_run16 :=
  run_from_eq row34500Orientation.signs 8 12 0x84306310617460746072762121809130804390728072827180412140927484714270714071307320 box34500_11_gram46_run0_eq (run_from_eq row34500Orientation.signs 8 4 0x843063106174607460727621218091308043907280728271 box34500_11_gram46_run8_eq (box34500_11_gram46_run16_eq))

private def box34500_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram46_run16 0 0 4 7 (-24707699522149) false).map Grid.toRows)
private def box34500_11_gram46_left : Option (Grid 11) := box34500_11_gram46_leftRows.map Grid.ofRows
private theorem box34500_11_gram46_left_eq : splitChild? row34500Orientation.signs box34500_11_gram46_run16 0 0 4 7 (-24707699522149) false = box34500_11_gram46_left := by decide +kernel

private def box34500_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_11_gram46_run16 0 0 4 7 (-24707699522149) true).map Grid.toRows)
private def box34500_11_gram46_right : Option (Grid 11) := box34500_11_gram46_rightRows.map Grid.ofRows
private theorem box34500_11_gram46_right_eq : splitChild? row34500Orientation.signs box34500_11_gram46_run16 0 0 4 7 (-24707699522149) true = box34500_11_gram46_right := by decide +kernel

private def box34500_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram46_left.bind (run row34500Orientation.signs 8 0x9165967465a3a38265a18271a2617621218063409140a386a1866174907460748143804380728671847182717621327073407140))).map Grid.toRows)
private def box34500_11_gram47_run0 : Option (Grid 11) := box34500_11_gram47_run0Rows.map Grid.ofRows
private theorem box34500_11_gram47_run0_eq : (box34500_11_gram46_left.bind (run row34500Orientation.signs 8 0x9165967465a3a38265a18271a2617621218063409140a386a1866174907460748143804380728671847182717621327073407140)) = box34500_11_gram47_run0 := by decide +kernel

private def box34500_11_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram47_run0.bind (run row34500Orientation.signs 8 0x9165967465a3a38265a18271a2617621218063409140a386a18661749074607481438043))).map Grid.toRows)
private def box34500_11_gram47_run8 : Option (Grid 11) := box34500_11_gram47_run8Rows.map Grid.ofRows
private theorem box34500_11_gram47_run8_eq : (box34500_11_gram47_run0.bind (run row34500Orientation.signs 8 0x9165967465a3a38265a18271a2617621218063409140a386a18661749074607481438043)) = box34500_11_gram47_run8 := by decide +kernel

private def box34500_11_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram47_run8.bind (run row34500Orientation.signs 8 0x9165967465a3a38265a18271a261762121806340))).map Grid.toRows)
private def box34500_11_gram47_run16 : Option (Grid 11) := box34500_11_gram47_run16Rows.map Grid.ofRows
private theorem box34500_11_gram47_run16_eq : (box34500_11_gram47_run8.bind (run row34500Orientation.signs 8 0x9165967465a3a38265a18271a261762121806340)) = box34500_11_gram47_run16 := by decide +kernel

private def box34500_11_gram47_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram47_run16.bind (run row34500Orientation.signs 2 0x91659674))).map Grid.toRows)
private def box34500_11_gram47_run24 : Option (Grid 11) := box34500_11_gram47_run24Rows.map Grid.ofRows
private theorem box34500_11_gram47_run24_eq : (box34500_11_gram47_run16.bind (run row34500Orientation.signs 2 0x91659674)) = box34500_11_gram47_run24 := by decide +kernel

private theorem box34500_11_gram47_run : box34500_11_gram46_left.bind (run row34500Orientation.signs 26 0x9165967465a3a38265a18271a2617621218063409140a386a1866174907460748143804380728671847182717621327073407140) = box34500_11_gram47_run24 :=
  run_from_eq row34500Orientation.signs 8 18 0x9165967465a3a38265a18271a2617621218063409140a386a1866174907460748143804380728671847182717621327073407140 box34500_11_gram47_run0_eq (run_from_eq row34500Orientation.signs 8 10 0x9165967465a3a38265a18271a2617621218063409140a386a18661749074607481438043 box34500_11_gram47_run8_eq (run_from_eq row34500Orientation.signs 8 2 0x9165967465a3a38265a18271a261762121806340 box34500_11_gram47_run16_eq (box34500_11_gram47_run24_eq)))

def box34500_11_gram47 : Tree 11 := .close 26 0x9165967465a3a38265a18271a2617621218063409140a386a1866174907460748143804380728671847182717621327073407140
private theorem box34500_11_gram47_checked : box34500_11_gram47.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram46_left = true :=
  Tree.checkToFrom_close_eq box34500_11_gram47_run (by decide +kernel)

private def box34500_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram46_right.bind (run row34500Orientation.signs 8 0xa2818271a2612180617481438043847176407140))).map Grid.toRows)
private def box34500_11_gram48_run0 : Option (Grid 11) := box34500_11_gram48_run0Rows.map Grid.ofRows
private theorem box34500_11_gram48_run0_eq : (box34500_11_gram46_right.bind (run row34500Orientation.signs 8 0xa2818271a2612180617481438043847176407140)) = box34500_11_gram48_run0 := by decide +kernel

private def box34500_11_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_11_gram48_run0.bind (run row34500Orientation.signs 2 0xa2818271))).map Grid.toRows)
private def box34500_11_gram48_run8 : Option (Grid 11) := box34500_11_gram48_run8Rows.map Grid.ofRows
private theorem box34500_11_gram48_run8_eq : (box34500_11_gram48_run0.bind (run row34500Orientation.signs 2 0xa2818271)) = box34500_11_gram48_run8 := by decide +kernel

private theorem box34500_11_gram48_run : box34500_11_gram46_right.bind (run row34500Orientation.signs 10 0xa2818271a2612180617481438043847176407140) = box34500_11_gram48_run8 :=
  run_from_eq row34500Orientation.signs 8 2 0xa2818271a2612180617481438043847176407140 box34500_11_gram48_run0_eq (box34500_11_gram48_run8_eq)

def box34500_11_gram48 : Tree 11 := .close 10 0xa2818271a2612180617481438043847176407140
private theorem box34500_11_gram48_checked : box34500_11_gram48.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram46_right = true :=
  Tree.checkToFrom_close_eq box34500_11_gram48_run (by decide +kernel)

def box34500_11_gram46 : Tree 11 := .split 20 0x84306310617460746072762121809130804390728072827180412140927484714270714071307320 4 7 (-24707699522149) box34500_11_gram47 box34500_11_gram48
private theorem box34500_11_gram46_checked : box34500_11_gram46.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram44_right = true :=
  Tree.checkToFrom_split_eq box34500_11_gram46_run box34500_11_gram46_left_eq box34500_11_gram46_right_eq box34500_11_gram47_checked box34500_11_gram48_checked

def box34500_11_gram44 : Tree 11 := .split 0 0x0 0 7 (174423483979417) box34500_11_gram45 box34500_11_gram46
private theorem box34500_11_gram44_checked : box34500_11_gram44.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram34_right = true :=
  Tree.checkToFrom_split_eq box34500_11_gram44_run box34500_11_gram44_left_eq box34500_11_gram44_right_eq box34500_11_gram45_checked box34500_11_gram46_checked

def box34500_11_gram34 : Tree 11 := .split 0 0x0 4 7 (-49660330265027) box34500_11_gram35 box34500_11_gram44
private theorem box34500_11_gram34_checked : box34500_11_gram34.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram26_right = true :=
  Tree.checkToFrom_split_eq box34500_11_gram34_run box34500_11_gram34_left_eq box34500_11_gram34_right_eq box34500_11_gram35_checked box34500_11_gram44_checked

def box34500_11_gram26 : Tree 11 := .split 0 0x0 0 7 (149470853236539) box34500_11_gram27 box34500_11_gram34
private theorem box34500_11_gram26_checked : box34500_11_gram26.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box34500_11_gram26_run box34500_11_gram26_left_eq box34500_11_gram26_right_eq box34500_11_gram27_checked box34500_11_gram34_checked

def box34500_11_gram8 : Tree 11 := .split 0 0x0 4 7 (-99565591750783) box34500_11_gram9 box34500_11_gram26
private theorem box34500_11_gram8_checked : box34500_11_gram8.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box34500_11_gram8_run box34500_11_gram8_left_eq box34500_11_gram8_right_eq box34500_11_gram9_checked box34500_11_gram26_checked

def box34500_11_gram0 : Tree 11 := .split 6 0x3210a1655493915390432160 0 7 (99565591750783) box34500_11_gram1 box34500_11_gram8
private theorem box34500_11_gram0_checked : box34500_11_gram0.checkToFrom row34500Orientation.signs (fun _ => false) box34500_11_start = true :=
  Tree.checkToFrom_split_eq box34500_11_gram0_run box34500_11_gram0_left_eq box34500_11_gram0_right_eq box34500_11_gram1_checked box34500_11_gram8_checked

def box34500_11 : CoherenceTree 11 := .box box34500_11_gram0

theorem box34500_11_checked : box34500_11.withAngles row34500Pattern row34500Orientation.signs row34500Cuts
    (fun _ _ => false) (198946249656300, 199376114722296) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row34500Pattern) (s := row34500Orientation.signs) (cuts := row34500Cuts)
    (finish := (fun _ _ => false)) (b := (198946249656300, 199376114722296)) (t := box34500_11_gram0)
    box34500_11_start_eq box34500_11_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
