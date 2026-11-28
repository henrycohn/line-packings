module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34500Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34500Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 34500 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box34500_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row34500Pattern row34500Cuts (195077464062342, 195507329128337)))).map Grid.toRows)
private def box34500_2_start : Option (Grid 11) := box34500_2_startRows.map Grid.ofRows
private theorem box34500_2_start_eq : (some (angleStart row34500Pattern row34500Cuts (195077464062342, 195507329128337))) = box34500_2_start := by decide +kernel

private def box34500_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_start.bind (run row34500Orientation.signs 8 0x3210213032102130a16554939153904360418531))).map Grid.toRows)
private def box34500_2_gram0_run0 : Option (Grid 11) := box34500_2_gram0_run0Rows.map Grid.ofRows
private theorem box34500_2_gram0_run0_eq : (box34500_2_start.bind (run row34500Orientation.signs 8 0x3210213032102130a16554939153904360418531)) = box34500_2_gram0_run0 := by decide +kernel

private def box34500_2_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram0_run0.bind (run row34500Orientation.signs 2 0x32102130))).map Grid.toRows)
private def box34500_2_gram0_run8 : Option (Grid 11) := box34500_2_gram0_run8Rows.map Grid.ofRows
private theorem box34500_2_gram0_run8_eq : (box34500_2_gram0_run0.bind (run row34500Orientation.signs 2 0x32102130)) = box34500_2_gram0_run8 := by decide +kernel

private theorem box34500_2_gram0_run : box34500_2_start.bind (run row34500Orientation.signs 10 0x3210213032102130a16554939153904360418531) = box34500_2_gram0_run8 :=
  run_from_eq row34500Orientation.signs 8 2 0x3210213032102130a16554939153904360418531 box34500_2_gram0_run0_eq (box34500_2_gram0_run8_eq)

private def box34500_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_2_gram0_run8 0 0 0 7 (92215466141150) false).map Grid.toRows)
private def box34500_2_gram0_left : Option (Grid 11) := box34500_2_gram0_leftRows.map Grid.ofRows
private theorem box34500_2_gram0_left_eq : splitChild? row34500Orientation.signs box34500_2_gram0_run8 0 0 0 7 (92215466141150) false = box34500_2_gram0_left := by decide +kernel

private def box34500_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_2_gram0_run8 0 0 0 7 (92215466141150) true).map Grid.toRows)
private def box34500_2_gram0_right : Option (Grid 11) := box34500_2_gram0_rightRows.map Grid.ofRows
private theorem box34500_2_gram0_right_eq : splitChild? row34500Orientation.signs box34500_2_gram0_run8 0 0 0 7 (92215466141150) true = box34500_2_gram0_right := by decide +kernel

private def box34500_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram0_left.bind (run row34500Orientation.signs 1 0x9072))).map Grid.toRows)
private def box34500_2_gram1_run0 : Option (Grid 11) := box34500_2_gram1_run0Rows.map Grid.ofRows
private theorem box34500_2_gram1_run0_eq : (box34500_2_gram0_left.bind (run row34500Orientation.signs 1 0x9072)) = box34500_2_gram1_run0 := by decide +kernel

private theorem box34500_2_gram1_run : box34500_2_gram0_left.bind (run row34500Orientation.signs 1 0x9072) = box34500_2_gram1_run0 :=
  box34500_2_gram1_run0_eq

private def box34500_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_2_gram1_run0 0 0 4 7 (-92215466141151) false).map Grid.toRows)
private def box34500_2_gram1_left : Option (Grid 11) := box34500_2_gram1_leftRows.map Grid.ofRows
private theorem box34500_2_gram1_left_eq : splitChild? row34500Orientation.signs box34500_2_gram1_run0 0 0 4 7 (-92215466141151) false = box34500_2_gram1_left := by decide +kernel

private def box34500_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_2_gram1_run0 0 0 4 7 (-92215466141151) true).map Grid.toRows)
private def box34500_2_gram1_right : Option (Grid 11) := box34500_2_gram1_rightRows.map Grid.ofRows
private theorem box34500_2_gram1_right_eq : splitChild? row34500Orientation.signs box34500_2_gram1_run0 0 0 4 7 (-92215466141151) true = box34500_2_gram1_right := by decide +kernel

private def box34500_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram1_left.bind (run row34500Orientation.signs 2 0x70947490))).map Grid.toRows)
private def box34500_2_gram2_run0 : Option (Grid 11) := box34500_2_gram2_run0Rows.map Grid.ofRows
private theorem box34500_2_gram2_run0_eq : (box34500_2_gram1_left.bind (run row34500Orientation.signs 2 0x70947490)) = box34500_2_gram2_run0 := by decide +kernel

private theorem box34500_2_gram2_run : box34500_2_gram1_left.bind (run row34500Orientation.signs 2 0x70947490) = box34500_2_gram2_run0 :=
  box34500_2_gram2_run0_eq

def box34500_2_gram2 : Tree 11 := .close 2 0x70947490
private theorem box34500_2_gram2_checked : box34500_2_gram2.checkToFrom row34500Orientation.signs (fun _ => false) box34500_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box34500_2_gram2_run (by decide +kernel)

private def box34500_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram1_right.bind (run row34500Orientation.signs 2 0x71947490))).map Grid.toRows)
private def box34500_2_gram3_run0 : Option (Grid 11) := box34500_2_gram3_run0Rows.map Grid.ofRows
private theorem box34500_2_gram3_run0_eq : (box34500_2_gram1_right.bind (run row34500Orientation.signs 2 0x71947490)) = box34500_2_gram3_run0 := by decide +kernel

private theorem box34500_2_gram3_run : box34500_2_gram1_right.bind (run row34500Orientation.signs 2 0x71947490) = box34500_2_gram3_run0 :=
  box34500_2_gram3_run0_eq

private def box34500_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_2_gram3_run0 0 0 0 7 (40569534647557) false).map Grid.toRows)
private def box34500_2_gram3_left : Option (Grid 11) := box34500_2_gram3_leftRows.map Grid.ofRows
private theorem box34500_2_gram3_left_eq : splitChild? row34500Orientation.signs box34500_2_gram3_run0 0 0 0 7 (40569534647557) false = box34500_2_gram3_left := by decide +kernel

private def box34500_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_2_gram3_run0 0 0 0 7 (40569534647557) true).map Grid.toRows)
private def box34500_2_gram3_right : Option (Grid 11) := box34500_2_gram3_rightRows.map Grid.ofRows
private theorem box34500_2_gram3_right_eq : splitChild? row34500Orientation.signs box34500_2_gram3_run0 0 0 0 7 (40569534647557) true = box34500_2_gram3_right := by decide +kernel

private def box34500_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram3_left.bind (run row34500Orientation.signs 8 0x712071947064762160217490213090878073327073407120))).map Grid.toRows)
private def box34500_2_gram4_run0 : Option (Grid 11) := box34500_2_gram4_run0Rows.map Grid.ofRows
private theorem box34500_2_gram4_run0_eq : (box34500_2_gram3_left.bind (run row34500Orientation.signs 8 0x712071947064762160217490213090878073327073407120)) = box34500_2_gram4_run0 := by decide +kernel

private def box34500_2_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram4_run0.bind (run row34500Orientation.signs 4 0x7120719470647621))).map Grid.toRows)
private def box34500_2_gram4_run8 : Option (Grid 11) := box34500_2_gram4_run8Rows.map Grid.ofRows
private theorem box34500_2_gram4_run8_eq : (box34500_2_gram4_run0.bind (run row34500Orientation.signs 4 0x7120719470647621)) = box34500_2_gram4_run8 := by decide +kernel

private theorem box34500_2_gram4_run : box34500_2_gram3_left.bind (run row34500Orientation.signs 12 0x712071947064762160217490213090878073327073407120) = box34500_2_gram4_run8 :=
  run_from_eq row34500Orientation.signs 8 4 0x712071947064762160217490213090878073327073407120 box34500_2_gram4_run0_eq (box34500_2_gram4_run8_eq)

def box34500_2_gram4 : Tree 11 := .close 12 0x712071947064762160217490213090878073327073407120
private theorem box34500_2_gram4_checked : box34500_2_gram4.checkToFrom row34500Orientation.signs (fun _ => false) box34500_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box34500_2_gram4_run (by decide +kernel)

private def box34500_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram3_right.bind (run row34500Orientation.signs 8 0x842184908290429092802180987082304230321032988093907292819870827021303210804390728470327073402130927480737490427032707340))).map Grid.toRows)
private def box34500_2_gram5_run0 : Option (Grid 11) := box34500_2_gram5_run0Rows.map Grid.ofRows
private theorem box34500_2_gram5_run0_eq : (box34500_2_gram3_right.bind (run row34500Orientation.signs 8 0x842184908290429092802180987082304230321032988093907292819870827021303210804390728470327073402130927480737490427032707340)) = box34500_2_gram5_run0 := by decide +kernel

private def box34500_2_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram5_run0.bind (run row34500Orientation.signs 8 0x8421849082904290928021809870823042303210329880939072928198708270213032108043907284703270))).map Grid.toRows)
private def box34500_2_gram5_run8 : Option (Grid 11) := box34500_2_gram5_run8Rows.map Grid.ofRows
private theorem box34500_2_gram5_run8_eq : (box34500_2_gram5_run0.bind (run row34500Orientation.signs 8 0x8421849082904290928021809870823042303210329880939072928198708270213032108043907284703270)) = box34500_2_gram5_run8 := by decide +kernel

private def box34500_2_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram5_run8.bind (run row34500Orientation.signs 8 0x84218490829042909280218098708230423032103298809390729281))).map Grid.toRows)
private def box34500_2_gram5_run16 : Option (Grid 11) := box34500_2_gram5_run16Rows.map Grid.ofRows
private theorem box34500_2_gram5_run16_eq : (box34500_2_gram5_run8.bind (run row34500Orientation.signs 8 0x84218490829042909280218098708230423032103298809390729281)) = box34500_2_gram5_run16 := by decide +kernel

private def box34500_2_gram5_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram5_run16.bind (run row34500Orientation.signs 6 0x842184908290429092802180))).map Grid.toRows)
private def box34500_2_gram5_run24 : Option (Grid 11) := box34500_2_gram5_run24Rows.map Grid.ofRows
private theorem box34500_2_gram5_run24_eq : (box34500_2_gram5_run16.bind (run row34500Orientation.signs 6 0x842184908290429092802180)) = box34500_2_gram5_run24 := by decide +kernel

private theorem box34500_2_gram5_run : box34500_2_gram3_right.bind (run row34500Orientation.signs 30 0x842184908290429092802180987082304230321032988093907292819870827021303210804390728470327073402130927480737490427032707340) = box34500_2_gram5_run24 :=
  run_from_eq row34500Orientation.signs 8 22 0x842184908290429092802180987082304230321032988093907292819870827021303210804390728470327073402130927480737490427032707340 box34500_2_gram5_run0_eq (run_from_eq row34500Orientation.signs 8 14 0x8421849082904290928021809870823042303210329880939072928198708270213032108043907284703270 box34500_2_gram5_run8_eq (run_from_eq row34500Orientation.signs 8 6 0x84218490829042909280218098708230423032103298809390729281 box34500_2_gram5_run16_eq (box34500_2_gram5_run24_eq)))

def box34500_2_gram5 : Tree 11 := .close 30 0x842184908290429092802180987082304230321032988093907292819870827021303210804390728470327073402130927480737490427032707340
private theorem box34500_2_gram5_checked : box34500_2_gram5.checkToFrom row34500Orientation.signs (fun _ => false) box34500_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box34500_2_gram5_run (by decide +kernel)

def box34500_2_gram3 : Tree 11 := .split 2 0x71947490 0 7 (40569534647557) box34500_2_gram4 box34500_2_gram5
private theorem box34500_2_gram3_checked : box34500_2_gram3.checkToFrom row34500Orientation.signs (fun _ => false) box34500_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box34500_2_gram3_run box34500_2_gram3_left_eq box34500_2_gram3_right_eq box34500_2_gram4_checked box34500_2_gram5_checked

def box34500_2_gram1 : Tree 11 := .split 1 0x9072 4 7 (-92215466141151) box34500_2_gram2 box34500_2_gram3
private theorem box34500_2_gram1_checked : box34500_2_gram1.checkToFrom row34500Orientation.signs (fun _ => false) box34500_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box34500_2_gram1_run box34500_2_gram1_left_eq box34500_2_gram1_right_eq box34500_2_gram2_checked box34500_2_gram3_checked

private theorem box34500_2_gram6_run : box34500_2_gram0_right.bind (run row34500Orientation.signs 0 0x0) = box34500_2_gram0_right :=
  run_from_zero row34500Orientation.signs 0 box34500_2_gram0_right

private def box34500_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_2_gram0_right 0 0 4 7 (-92215466141151) false).map Grid.toRows)
private def box34500_2_gram6_left : Option (Grid 11) := box34500_2_gram6_leftRows.map Grid.ofRows
private theorem box34500_2_gram6_left_eq : splitChild? row34500Orientation.signs box34500_2_gram0_right 0 0 4 7 (-92215466141151) false = box34500_2_gram6_left := by decide +kernel

private def box34500_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_2_gram0_right 0 0 4 7 (-92215466141151) true).map Grid.toRows)
private def box34500_2_gram6_right : Option (Grid 11) := box34500_2_gram6_rightRows.map Grid.ofRows
private theorem box34500_2_gram6_right_eq : splitChild? row34500Orientation.signs box34500_2_gram0_right 0 0 4 7 (-92215466141151) true = box34500_2_gram6_right := by decide +kernel

private theorem box34500_2_gram7_run : box34500_2_gram6_left.bind (run row34500Orientation.signs 0 0x0) = box34500_2_gram6_left :=
  run_from_zero row34500Orientation.signs 0 box34500_2_gram6_left

private def box34500_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_2_gram6_left 0 0 0 7 (143861397634743) false).map Grid.toRows)
private def box34500_2_gram7_left : Option (Grid 11) := box34500_2_gram7_leftRows.map Grid.ofRows
private theorem box34500_2_gram7_left_eq : splitChild? row34500Orientation.signs box34500_2_gram6_left 0 0 0 7 (143861397634743) false = box34500_2_gram7_left := by decide +kernel

private def box34500_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_2_gram6_left 0 0 0 7 (143861397634743) true).map Grid.toRows)
private def box34500_2_gram7_right : Option (Grid 11) := box34500_2_gram7_rightRows.map Grid.ofRows
private theorem box34500_2_gram7_right_eq : splitChild? row34500Orientation.signs box34500_2_gram6_left 0 0 0 7 (143861397634743) true = box34500_2_gram7_right := by decide +kernel

private def box34500_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram7_left.bind (run row34500Orientation.signs 1 0x9072))).map Grid.toRows)
private def box34500_2_gram8_run0 : Option (Grid 11) := box34500_2_gram8_run0Rows.map Grid.ofRows
private theorem box34500_2_gram8_run0_eq : (box34500_2_gram7_left.bind (run row34500Orientation.signs 1 0x9072)) = box34500_2_gram8_run0 := by decide +kernel

private theorem box34500_2_gram8_run : box34500_2_gram7_left.bind (run row34500Orientation.signs 1 0x9072) = box34500_2_gram8_run0 :=
  box34500_2_gram8_run0_eq

private def box34500_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_2_gram8_run0 0 0 4 7 (-143861397634744) false).map Grid.toRows)
private def box34500_2_gram8_left : Option (Grid 11) := box34500_2_gram8_leftRows.map Grid.ofRows
private theorem box34500_2_gram8_left_eq : splitChild? row34500Orientation.signs box34500_2_gram8_run0 0 0 4 7 (-143861397634744) false = box34500_2_gram8_left := by decide +kernel

private def box34500_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_2_gram8_run0 0 0 4 7 (-143861397634744) true).map Grid.toRows)
private def box34500_2_gram8_right : Option (Grid 11) := box34500_2_gram8_rightRows.map Grid.ofRows
private theorem box34500_2_gram8_right_eq : splitChild? row34500Orientation.signs box34500_2_gram8_run0 0 0 4 7 (-143861397634744) true = box34500_2_gram8_right := by decide +kernel

private def box34500_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram8_left.bind (run row34500Orientation.signs 8 0x9074907274909087987575939273807332707340))).map Grid.toRows)
private def box34500_2_gram9_run0 : Option (Grid 11) := box34500_2_gram9_run0Rows.map Grid.ofRows
private theorem box34500_2_gram9_run0_eq : (box34500_2_gram8_left.bind (run row34500Orientation.signs 8 0x9074907274909087987575939273807332707340)) = box34500_2_gram9_run0 := by decide +kernel

private def box34500_2_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram9_run0.bind (run row34500Orientation.signs 2 0x90749072))).map Grid.toRows)
private def box34500_2_gram9_run8 : Option (Grid 11) := box34500_2_gram9_run8Rows.map Grid.ofRows
private theorem box34500_2_gram9_run8_eq : (box34500_2_gram9_run0.bind (run row34500Orientation.signs 2 0x90749072)) = box34500_2_gram9_run8 := by decide +kernel

private theorem box34500_2_gram9_run : box34500_2_gram8_left.bind (run row34500Orientation.signs 10 0x9074907274909087987575939273807332707340) = box34500_2_gram9_run8 :=
  run_from_eq row34500Orientation.signs 8 2 0x9074907274909087987575939273807332707340 box34500_2_gram9_run0_eq (box34500_2_gram9_run8_eq)

def box34500_2_gram9 : Tree 11 := .close 10 0x9074907274909087987575939273807332707340
private theorem box34500_2_gram9_checked : box34500_2_gram9.checkToFrom row34500Orientation.signs (fun _ => false) box34500_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box34500_2_gram9_run (by decide +kernel)

private def box34500_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram8_right.bind (run row34500Orientation.signs 2 0x70949074))).map Grid.toRows)
private def box34500_2_gram10_run0 : Option (Grid 11) := box34500_2_gram10_run0Rows.map Grid.ofRows
private theorem box34500_2_gram10_run0_eq : (box34500_2_gram8_right.bind (run row34500Orientation.signs 2 0x70949074)) = box34500_2_gram10_run0 := by decide +kernel

private theorem box34500_2_gram10_run : box34500_2_gram8_right.bind (run row34500Orientation.signs 2 0x70949074) = box34500_2_gram10_run0 :=
  box34500_2_gram10_run0_eq

def box34500_2_gram10 : Tree 11 := .close 2 0x70949074
private theorem box34500_2_gram10_checked : box34500_2_gram10.checkToFrom row34500Orientation.signs (fun _ => false) box34500_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box34500_2_gram10_run (by decide +kernel)

def box34500_2_gram8 : Tree 11 := .split 1 0x9072 4 7 (-143861397634744) box34500_2_gram9 box34500_2_gram10
private theorem box34500_2_gram8_checked : box34500_2_gram8.checkToFrom row34500Orientation.signs (fun _ => false) box34500_2_gram7_left = true :=
  Tree.checkToFrom_split_eq box34500_2_gram8_run box34500_2_gram8_left_eq box34500_2_gram8_right_eq box34500_2_gram9_checked box34500_2_gram10_checked

private def box34500_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram7_right.bind (run row34500Orientation.signs 1 0x7340))).map Grid.toRows)
private def box34500_2_gram11_run0 : Option (Grid 11) := box34500_2_gram11_run0Rows.map Grid.ofRows
private theorem box34500_2_gram11_run0_eq : (box34500_2_gram7_right.bind (run row34500Orientation.signs 1 0x7340)) = box34500_2_gram11_run0 := by decide +kernel

private theorem box34500_2_gram11_run : box34500_2_gram7_right.bind (run row34500Orientation.signs 1 0x7340) = box34500_2_gram11_run0 :=
  box34500_2_gram11_run0_eq

private def box34500_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_2_gram11_run0 0 0 4 7 (-143861397634744) false).map Grid.toRows)
private def box34500_2_gram11_left : Option (Grid 11) := box34500_2_gram11_leftRows.map Grid.ofRows
private theorem box34500_2_gram11_left_eq : splitChild? row34500Orientation.signs box34500_2_gram11_run0 0 0 4 7 (-143861397634744) false = box34500_2_gram11_left := by decide +kernel

private def box34500_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_2_gram11_run0 0 0 4 7 (-143861397634744) true).map Grid.toRows)
private def box34500_2_gram11_right : Option (Grid 11) := box34500_2_gram11_rightRows.map Grid.ofRows
private theorem box34500_2_gram11_right_eq : splitChild? row34500Orientation.signs box34500_2_gram11_run0 0 0 4 7 (-143861397634744) true = box34500_2_gram11_right := by decide +kernel

private def box34500_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram11_left.bind (run row34500Orientation.signs 8 0x81a6a1959164a9638671967071609640762063109087987580436072716270628541549771a5a395a9758475769475937340))).map Grid.toRows)
private def box34500_2_gram12_run0 : Option (Grid 11) := box34500_2_gram12_run0Rows.map Grid.ofRows
private theorem box34500_2_gram12_run0_eq : (box34500_2_gram11_left.bind (run row34500Orientation.signs 8 0x81a6a1959164a9638671967071609640762063109087987580436072716270628541549771a5a395a9758475769475937340)) = box34500_2_gram12_run0 := by decide +kernel

private def box34500_2_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram12_run0.bind (run row34500Orientation.signs 8 0x81a6a1959164a9638671967071609640762063109087987580436072716270628541))).map Grid.toRows)
private def box34500_2_gram12_run8 : Option (Grid 11) := box34500_2_gram12_run8Rows.map Grid.ofRows
private theorem box34500_2_gram12_run8_eq : (box34500_2_gram12_run0.bind (run row34500Orientation.signs 8 0x81a6a1959164a9638671967071609640762063109087987580436072716270628541)) = box34500_2_gram12_run8 := by decide +kernel

private def box34500_2_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram12_run8.bind (run row34500Orientation.signs 8 0x81a6a1959164a96386719670716096407620))).map Grid.toRows)
private def box34500_2_gram12_run16 : Option (Grid 11) := box34500_2_gram12_run16Rows.map Grid.ofRows
private theorem box34500_2_gram12_run16_eq : (box34500_2_gram12_run8.bind (run row34500Orientation.signs 8 0x81a6a1959164a96386719670716096407620)) = box34500_2_gram12_run16 := by decide +kernel

private def box34500_2_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram12_run16.bind (run row34500Orientation.signs 1 0x81a6))).map Grid.toRows)
private def box34500_2_gram12_run24 : Option (Grid 11) := box34500_2_gram12_run24Rows.map Grid.ofRows
private theorem box34500_2_gram12_run24_eq : (box34500_2_gram12_run16.bind (run row34500Orientation.signs 1 0x81a6)) = box34500_2_gram12_run24 := by decide +kernel

private theorem box34500_2_gram12_run : box34500_2_gram11_left.bind (run row34500Orientation.signs 25 0x81a6a1959164a9638671967071609640762063109087987580436072716270628541549771a5a395a9758475769475937340) = box34500_2_gram12_run24 :=
  run_from_eq row34500Orientation.signs 8 17 0x81a6a1959164a9638671967071609640762063109087987580436072716270628541549771a5a395a9758475769475937340 box34500_2_gram12_run0_eq (run_from_eq row34500Orientation.signs 8 9 0x81a6a1959164a9638671967071609640762063109087987580436072716270628541 box34500_2_gram12_run8_eq (run_from_eq row34500Orientation.signs 8 1 0x81a6a1959164a96386719670716096407620 box34500_2_gram12_run16_eq (box34500_2_gram12_run24_eq)))

def box34500_2_gram12 : Tree 11 := .close 25 0x81a6a1959164a9638671967071609640762063109087987580436072716270628541549771a5a395a9758475769475937340
private theorem box34500_2_gram12_checked : box34500_2_gram12.checkToFrom row34500Orientation.signs (fun _ => false) box34500_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box34500_2_gram12_run (by decide +kernel)

private def box34500_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram11_right.bind (run row34500Orientation.signs 2 0x75947194))).map Grid.toRows)
private def box34500_2_gram13_run0 : Option (Grid 11) := box34500_2_gram13_run0Rows.map Grid.ofRows
private theorem box34500_2_gram13_run0_eq : (box34500_2_gram11_right.bind (run row34500Orientation.signs 2 0x75947194)) = box34500_2_gram13_run0 := by decide +kernel

private theorem box34500_2_gram13_run : box34500_2_gram11_right.bind (run row34500Orientation.signs 2 0x75947194) = box34500_2_gram13_run0 :=
  box34500_2_gram13_run0_eq

private def box34500_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_2_gram13_run0 0 0 0 7 (169684363381540) false).map Grid.toRows)
private def box34500_2_gram13_left : Option (Grid 11) := box34500_2_gram13_leftRows.map Grid.ofRows
private theorem box34500_2_gram13_left_eq : splitChild? row34500Orientation.signs box34500_2_gram13_run0 0 0 0 7 (169684363381540) false = box34500_2_gram13_left := by decide +kernel

private def box34500_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_2_gram13_run0 0 0 0 7 (169684363381540) true).map Grid.toRows)
private def box34500_2_gram13_right : Option (Grid 11) := box34500_2_gram13_rightRows.map Grid.ofRows
private theorem box34500_2_gram13_right_eq : splitChild? row34500Orientation.signs box34500_2_gram13_run0 0 0 0 7 (169684363381540) true = box34500_2_gram13_right := by decide +kernel

private def box34500_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram13_left.bind (run row34500Orientation.signs 8 0x709490749054504354717593734071407130))).map Grid.toRows)
private def box34500_2_gram14_run0 : Option (Grid 11) := box34500_2_gram14_run0Rows.map Grid.ofRows
private theorem box34500_2_gram14_run0_eq : (box34500_2_gram13_left.bind (run row34500Orientation.signs 8 0x709490749054504354717593734071407130)) = box34500_2_gram14_run0 := by decide +kernel

private def box34500_2_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram14_run0.bind (run row34500Orientation.signs 1 0x7094))).map Grid.toRows)
private def box34500_2_gram14_run8 : Option (Grid 11) := box34500_2_gram14_run8Rows.map Grid.ofRows
private theorem box34500_2_gram14_run8_eq : (box34500_2_gram14_run0.bind (run row34500Orientation.signs 1 0x7094)) = box34500_2_gram14_run8 := by decide +kernel

private theorem box34500_2_gram14_run : box34500_2_gram13_left.bind (run row34500Orientation.signs 9 0x709490749054504354717593734071407130) = box34500_2_gram14_run8 :=
  run_from_eq row34500Orientation.signs 8 1 0x709490749054504354717593734071407130 box34500_2_gram14_run0_eq (box34500_2_gram14_run8_eq)

def box34500_2_gram14 : Tree 11 := .close 9 0x709490749054504354717593734071407130
private theorem box34500_2_gram14_checked : box34500_2_gram14.checkToFrom row34500Orientation.signs (fun _ => false) box34500_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box34500_2_gram14_run (by decide +kernel)

private def box34500_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram13_right.bind (run row34500Orientation.signs 8 0x81a6a175a7818671a16565717621213076207593607232707340714071307320))).map Grid.toRows)
private def box34500_2_gram15_run0 : Option (Grid 11) := box34500_2_gram15_run0Rows.map Grid.ofRows
private theorem box34500_2_gram15_run0_eq : (box34500_2_gram13_right.bind (run row34500Orientation.signs 8 0x81a6a175a7818671a16565717621213076207593607232707340714071307320)) = box34500_2_gram15_run0 := by decide +kernel

private def box34500_2_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram15_run0.bind (run row34500Orientation.signs 8 0x81a6a175a7818671a165657176212130))).map Grid.toRows)
private def box34500_2_gram15_run8 : Option (Grid 11) := box34500_2_gram15_run8Rows.map Grid.ofRows
private theorem box34500_2_gram15_run8_eq : (box34500_2_gram15_run0.bind (run row34500Orientation.signs 8 0x81a6a175a7818671a165657176212130)) = box34500_2_gram15_run8 := by decide +kernel

private theorem box34500_2_gram15_run : box34500_2_gram13_right.bind (run row34500Orientation.signs 16 0x81a6a175a7818671a16565717621213076207593607232707340714071307320) = box34500_2_gram15_run8 :=
  run_from_eq row34500Orientation.signs 8 8 0x81a6a175a7818671a16565717621213076207593607232707340714071307320 box34500_2_gram15_run0_eq (box34500_2_gram15_run8_eq)

def box34500_2_gram15 : Tree 11 := .close 16 0x81a6a175a7818671a16565717621213076207593607232707340714071307320
private theorem box34500_2_gram15_checked : box34500_2_gram15.checkToFrom row34500Orientation.signs (fun _ => false) box34500_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box34500_2_gram15_run (by decide +kernel)

def box34500_2_gram13 : Tree 11 := .split 2 0x75947194 0 7 (169684363381540) box34500_2_gram14 box34500_2_gram15
private theorem box34500_2_gram13_checked : box34500_2_gram13.checkToFrom row34500Orientation.signs (fun _ => false) box34500_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box34500_2_gram13_run box34500_2_gram13_left_eq box34500_2_gram13_right_eq box34500_2_gram14_checked box34500_2_gram15_checked

def box34500_2_gram11 : Tree 11 := .split 1 0x7340 4 7 (-143861397634744) box34500_2_gram12 box34500_2_gram13
private theorem box34500_2_gram11_checked : box34500_2_gram11.checkToFrom row34500Orientation.signs (fun _ => false) box34500_2_gram7_right = true :=
  Tree.checkToFrom_split_eq box34500_2_gram11_run box34500_2_gram11_left_eq box34500_2_gram11_right_eq box34500_2_gram12_checked box34500_2_gram13_checked

def box34500_2_gram7 : Tree 11 := .split 0 0x0 0 7 (143861397634743) box34500_2_gram8 box34500_2_gram11
private theorem box34500_2_gram7_checked : box34500_2_gram7.checkToFrom row34500Orientation.signs (fun _ => false) box34500_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box34500_2_gram7_run box34500_2_gram7_left_eq box34500_2_gram7_right_eq box34500_2_gram8_checked box34500_2_gram11_checked

private theorem box34500_2_gram16_run : box34500_2_gram6_right.bind (run row34500Orientation.signs 0 0x0) = box34500_2_gram6_right :=
  run_from_zero row34500Orientation.signs 0 box34500_2_gram6_right

private def box34500_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_2_gram6_right 0 0 0 7 (143861397634743) false).map Grid.toRows)
private def box34500_2_gram16_left : Option (Grid 11) := box34500_2_gram16_leftRows.map Grid.ofRows
private theorem box34500_2_gram16_left_eq : splitChild? row34500Orientation.signs box34500_2_gram6_right 0 0 0 7 (143861397634743) false = box34500_2_gram16_left := by decide +kernel

private def box34500_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_2_gram6_right 0 0 0 7 (143861397634743) true).map Grid.toRows)
private def box34500_2_gram16_right : Option (Grid 11) := box34500_2_gram16_rightRows.map Grid.ofRows
private theorem box34500_2_gram16_right_eq : splitChild? row34500Orientation.signs box34500_2_gram6_right 0 0 0 7 (143861397634743) true = box34500_2_gram16_right := by decide +kernel

private def box34500_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram16_left.bind (run row34500Orientation.signs 4 0x9072927442707130))).map Grid.toRows)
private def box34500_2_gram17_run0 : Option (Grid 11) := box34500_2_gram17_run0Rows.map Grid.ofRows
private theorem box34500_2_gram17_run0_eq : (box34500_2_gram16_left.bind (run row34500Orientation.signs 4 0x9072927442707130)) = box34500_2_gram17_run0 := by decide +kernel

private theorem box34500_2_gram17_run : box34500_2_gram16_left.bind (run row34500Orientation.signs 4 0x9072927442707130) = box34500_2_gram17_run0 :=
  box34500_2_gram17_run0_eq

private def box34500_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_2_gram17_run0 0 0 4 7 (-40569534647558) false).map Grid.toRows)
private def box34500_2_gram17_left : Option (Grid 11) := box34500_2_gram17_leftRows.map Grid.ofRows
private theorem box34500_2_gram17_left_eq : splitChild? row34500Orientation.signs box34500_2_gram17_run0 0 0 4 7 (-40569534647558) false = box34500_2_gram17_left := by decide +kernel

private def box34500_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_2_gram17_run0 0 0 4 7 (-40569534647558) true).map Grid.toRows)
private def box34500_2_gram17_right : Option (Grid 11) := box34500_2_gram17_rightRows.map Grid.ofRows
private theorem box34500_2_gram17_right_eq : splitChild? row34500Orientation.signs box34500_2_gram17_run0 0 0 4 7 (-40569534647558) true = box34500_2_gram17_right := by decide +kernel

private def box34500_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram17_left.bind (run row34500Orientation.signs 2 0x70949074))).map Grid.toRows)
private def box34500_2_gram18_run0 : Option (Grid 11) := box34500_2_gram18_run0Rows.map Grid.ofRows
private theorem box34500_2_gram18_run0_eq : (box34500_2_gram17_left.bind (run row34500Orientation.signs 2 0x70949074)) = box34500_2_gram18_run0 := by decide +kernel

private theorem box34500_2_gram18_run : box34500_2_gram17_left.bind (run row34500Orientation.signs 2 0x70949074) = box34500_2_gram18_run0 :=
  box34500_2_gram18_run0_eq

def box34500_2_gram18 : Tree 11 := .close 2 0x70949074
private theorem box34500_2_gram18_checked : box34500_2_gram18.checkToFrom row34500Orientation.signs (fun _ => false) box34500_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box34500_2_gram18_run (by decide +kernel)

private def box34500_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram17_right.bind (run row34500Orientation.signs 8 0xa195a985a982a18298328591a2818271a2618261329092802180987093409140614060748043917290728271984176216021218084708270321092742174804384718041847042707140))).map Grid.toRows)
private def box34500_2_gram19_run0 : Option (Grid 11) := box34500_2_gram19_run0Rows.map Grid.ofRows
private theorem box34500_2_gram19_run0_eq : (box34500_2_gram17_right.bind (run row34500Orientation.signs 8 0xa195a985a982a18298328591a2818271a2618261329092802180987093409140614060748043917290728271984176216021218084708270321092742174804384718041847042707140)) = box34500_2_gram19_run0 := by decide +kernel

private def box34500_2_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram19_run0.bind (run row34500Orientation.signs 8 0xa195a985a982a18298328591a2818271a26182613290928021809870934091406140607480439172907282719841762160212180847082703210))).map Grid.toRows)
private def box34500_2_gram19_run8 : Option (Grid 11) := box34500_2_gram19_run8Rows.map Grid.ofRows
private theorem box34500_2_gram19_run8_eq : (box34500_2_gram19_run0.bind (run row34500Orientation.signs 8 0xa195a985a982a18298328591a2818271a26182613290928021809870934091406140607480439172907282719841762160212180847082703210)) = box34500_2_gram19_run8 := by decide +kernel

private def box34500_2_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram19_run8.bind (run row34500Orientation.signs 8 0xa195a985a982a18298328591a2818271a261826132909280218098709340914061406074804391729072))).map Grid.toRows)
private def box34500_2_gram19_run16 : Option (Grid 11) := box34500_2_gram19_run16Rows.map Grid.ofRows
private theorem box34500_2_gram19_run16_eq : (box34500_2_gram19_run8.bind (run row34500Orientation.signs 8 0xa195a985a982a18298328591a2818271a261826132909280218098709340914061406074804391729072)) = box34500_2_gram19_run16 := by decide +kernel

private def box34500_2_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram19_run16.bind (run row34500Orientation.signs 8 0xa195a985a982a18298328591a2818271a2618261329092802180))).map Grid.toRows)
private def box34500_2_gram19_run24 : Option (Grid 11) := box34500_2_gram19_run24Rows.map Grid.ofRows
private theorem box34500_2_gram19_run24_eq : (box34500_2_gram19_run16.bind (run row34500Orientation.signs 8 0xa195a985a982a18298328591a2818271a2618261329092802180)) = box34500_2_gram19_run24 := by decide +kernel

private def box34500_2_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram19_run24.bind (run row34500Orientation.signs 5 0xa195a985a982a1829832))).map Grid.toRows)
private def box34500_2_gram19_run32 : Option (Grid 11) := box34500_2_gram19_run32Rows.map Grid.ofRows
private theorem box34500_2_gram19_run32_eq : (box34500_2_gram19_run24.bind (run row34500Orientation.signs 5 0xa195a985a982a1829832)) = box34500_2_gram19_run32 := by decide +kernel

private theorem box34500_2_gram19_run : box34500_2_gram17_right.bind (run row34500Orientation.signs 37 0xa195a985a982a18298328591a2818271a2618261329092802180987093409140614060748043917290728271984176216021218084708270321092742174804384718041847042707140) = box34500_2_gram19_run32 :=
  run_from_eq row34500Orientation.signs 8 29 0xa195a985a982a18298328591a2818271a2618261329092802180987093409140614060748043917290728271984176216021218084708270321092742174804384718041847042707140 box34500_2_gram19_run0_eq (run_from_eq row34500Orientation.signs 8 21 0xa195a985a982a18298328591a2818271a26182613290928021809870934091406140607480439172907282719841762160212180847082703210 box34500_2_gram19_run8_eq (run_from_eq row34500Orientation.signs 8 13 0xa195a985a982a18298328591a2818271a261826132909280218098709340914061406074804391729072 box34500_2_gram19_run16_eq (run_from_eq row34500Orientation.signs 8 5 0xa195a985a982a18298328591a2818271a2618261329092802180 box34500_2_gram19_run24_eq (box34500_2_gram19_run32_eq))))

def box34500_2_gram19 : Tree 11 := .close 37 0xa195a985a982a18298328591a2818271a2618261329092802180987093409140614060748043917290728271984176216021218084708270321092742174804384718041847042707140
private theorem box34500_2_gram19_checked : box34500_2_gram19.checkToFrom row34500Orientation.signs (fun _ => false) box34500_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box34500_2_gram19_run (by decide +kernel)

def box34500_2_gram17 : Tree 11 := .split 4 0x9072927442707130 4 7 (-40569534647558) box34500_2_gram18 box34500_2_gram19
private theorem box34500_2_gram17_checked : box34500_2_gram17.checkToFrom row34500Orientation.signs (fun _ => false) box34500_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box34500_2_gram17_run box34500_2_gram17_left_eq box34500_2_gram17_right_eq box34500_2_gram18_checked box34500_2_gram19_checked

private def box34500_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram16_right.bind (run row34500Orientation.signs 2 0x71307320))).map Grid.toRows)
private def box34500_2_gram20_run0 : Option (Grid 11) := box34500_2_gram20_run0Rows.map Grid.ofRows
private theorem box34500_2_gram20_run0_eq : (box34500_2_gram16_right.bind (run row34500Orientation.signs 2 0x71307320)) = box34500_2_gram20_run0 := by decide +kernel

private theorem box34500_2_gram20_run : box34500_2_gram16_right.bind (run row34500Orientation.signs 2 0x71307320) = box34500_2_gram20_run0 :=
  box34500_2_gram20_run0_eq

private def box34500_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_2_gram20_run0 0 0 4 7 (-40569534647558) false).map Grid.toRows)
private def box34500_2_gram20_left : Option (Grid 11) := box34500_2_gram20_leftRows.map Grid.ofRows
private theorem box34500_2_gram20_left_eq : splitChild? row34500Orientation.signs box34500_2_gram20_run0 0 0 4 7 (-40569534647558) false = box34500_2_gram20_left := by decide +kernel

private def box34500_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_2_gram20_run0 0 0 4 7 (-40569534647558) true).map Grid.toRows)
private def box34500_2_gram20_right : Option (Grid 11) := box34500_2_gram20_rightRows.map Grid.ofRows
private theorem box34500_2_gram20_right_eq : splitChild? row34500Orientation.signs box34500_2_gram20_run0 0 0 4 7 (-40569534647558) true = box34500_2_gram20_right := by decide +kernel

private theorem box34500_2_gram21_run : box34500_2_gram20_left.bind (run row34500Orientation.signs 0 0x0) = box34500_2_gram20_left :=
  run_from_zero row34500Orientation.signs 0 box34500_2_gram20_left

private def box34500_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_2_gram20_left 0 0 0 7 (169684363381540) false).map Grid.toRows)
private def box34500_2_gram21_left : Option (Grid 11) := box34500_2_gram21_leftRows.map Grid.ofRows
private theorem box34500_2_gram21_left_eq : splitChild? row34500Orientation.signs box34500_2_gram20_left 0 0 0 7 (169684363381540) false = box34500_2_gram21_left := by decide +kernel

private def box34500_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_2_gram20_left 0 0 0 7 (169684363381540) true).map Grid.toRows)
private def box34500_2_gram21_right : Option (Grid 11) := box34500_2_gram21_rightRows.map Grid.ofRows
private theorem box34500_2_gram21_right_eq : splitChild? row34500Orientation.signs box34500_2_gram20_left 0 0 0 7 (169684363381540) true = box34500_2_gram21_right := by decide +kernel

private def box34500_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram21_left.bind (run row34500Orientation.signs 4 0x4097907292744270))).map Grid.toRows)
private def box34500_2_gram22_run0 : Option (Grid 11) := box34500_2_gram22_run0Rows.map Grid.ofRows
private theorem box34500_2_gram22_run0_eq : (box34500_2_gram21_left.bind (run row34500Orientation.signs 4 0x4097907292744270)) = box34500_2_gram22_run0 := by decide +kernel

private theorem box34500_2_gram22_run : box34500_2_gram21_left.bind (run row34500Orientation.signs 4 0x4097907292744270) = box34500_2_gram22_run0 :=
  box34500_2_gram22_run0_eq

def box34500_2_gram22 : Tree 11 := .close 4 0x4097907292744270
private theorem box34500_2_gram22_checked : box34500_2_gram22.checkToFrom row34500Orientation.signs (fun _ => false) box34500_2_gram21_left = true :=
  Tree.checkToFrom_close_eq box34500_2_gram22_run (by decide +kernel)

private def box34500_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram21_right.bind (run row34500Orientation.signs 8 0x70646072706276a1a781a1656540541065a85093854354915041934091408430907480438072607254918671847182719041762191746074918771949832827121309176967480737642427032707340714071307320))).map Grid.toRows)
private def box34500_2_gram23_run0 : Option (Grid 11) := box34500_2_gram23_run0Rows.map Grid.ofRows
private theorem box34500_2_gram23_run0_eq : (box34500_2_gram21_right.bind (run row34500Orientation.signs 8 0x70646072706276a1a781a1656540541065a85093854354915041934091408430907480438072607254918671847182719041762191746074918771949832827121309176967480737642427032707340714071307320)) = box34500_2_gram23_run0 := by decide +kernel

private def box34500_2_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram23_run0.bind (run row34500Orientation.signs 8 0x70646072706276a1a781a1656540541065a850938543549150419340914084309074804380726072549186718471827190417621917460749187719498328271213091769674))).map Grid.toRows)
private def box34500_2_gram23_run8 : Option (Grid 11) := box34500_2_gram23_run8Rows.map Grid.ofRows
private theorem box34500_2_gram23_run8_eq : (box34500_2_gram23_run0.bind (run row34500Orientation.signs 8 0x70646072706276a1a781a1656540541065a850938543549150419340914084309074804380726072549186718471827190417621917460749187719498328271213091769674)) = box34500_2_gram23_run8 := by decide +kernel

private def box34500_2_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram23_run8.bind (run row34500Orientation.signs 8 0x70646072706276a1a781a1656540541065a8509385435491504193409140843090748043807260725491867184718271904176219174))).map Grid.toRows)
private def box34500_2_gram23_run16 : Option (Grid 11) := box34500_2_gram23_run16Rows.map Grid.ofRows
private theorem box34500_2_gram23_run16_eq : (box34500_2_gram23_run8.bind (run row34500Orientation.signs 8 0x70646072706276a1a781a1656540541065a8509385435491504193409140843090748043807260725491867184718271904176219174)) = box34500_2_gram23_run16 := by decide +kernel

private def box34500_2_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram23_run16.bind (run row34500Orientation.signs 8 0x70646072706276a1a781a1656540541065a85093854354915041934091408430907480438072))).map Grid.toRows)
private def box34500_2_gram23_run24 : Option (Grid 11) := box34500_2_gram23_run24Rows.map Grid.ofRows
private theorem box34500_2_gram23_run24_eq : (box34500_2_gram23_run16.bind (run row34500Orientation.signs 8 0x70646072706276a1a781a1656540541065a85093854354915041934091408430907480438072)) = box34500_2_gram23_run24 := by decide +kernel

private def box34500_2_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram23_run24.bind (run row34500Orientation.signs 8 0x70646072706276a1a781a1656540541065a850938543))).map Grid.toRows)
private def box34500_2_gram23_run32 : Option (Grid 11) := box34500_2_gram23_run32Rows.map Grid.ofRows
private theorem box34500_2_gram23_run32_eq : (box34500_2_gram23_run24.bind (run row34500Orientation.signs 8 0x70646072706276a1a781a1656540541065a850938543)) = box34500_2_gram23_run32 := by decide +kernel

private def box34500_2_gram23_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram23_run32.bind (run row34500Orientation.signs 3 0x706460727062))).map Grid.toRows)
private def box34500_2_gram23_run40 : Option (Grid 11) := box34500_2_gram23_run40Rows.map Grid.ofRows
private theorem box34500_2_gram23_run40_eq : (box34500_2_gram23_run32.bind (run row34500Orientation.signs 3 0x706460727062)) = box34500_2_gram23_run40 := by decide +kernel

private theorem box34500_2_gram23_run : box34500_2_gram21_right.bind (run row34500Orientation.signs 43 0x70646072706276a1a781a1656540541065a85093854354915041934091408430907480438072607254918671847182719041762191746074918771949832827121309176967480737642427032707340714071307320) = box34500_2_gram23_run40 :=
  run_from_eq row34500Orientation.signs 8 35 0x70646072706276a1a781a1656540541065a85093854354915041934091408430907480438072607254918671847182719041762191746074918771949832827121309176967480737642427032707340714071307320 box34500_2_gram23_run0_eq (run_from_eq row34500Orientation.signs 8 27 0x70646072706276a1a781a1656540541065a850938543549150419340914084309074804380726072549186718471827190417621917460749187719498328271213091769674 box34500_2_gram23_run8_eq (run_from_eq row34500Orientation.signs 8 19 0x70646072706276a1a781a1656540541065a8509385435491504193409140843090748043807260725491867184718271904176219174 box34500_2_gram23_run16_eq (run_from_eq row34500Orientation.signs 8 11 0x70646072706276a1a781a1656540541065a85093854354915041934091408430907480438072 box34500_2_gram23_run24_eq (run_from_eq row34500Orientation.signs 8 3 0x70646072706276a1a781a1656540541065a850938543 box34500_2_gram23_run32_eq (box34500_2_gram23_run40_eq)))))

def box34500_2_gram23 : Tree 11 := .close 43 0x70646072706276a1a781a1656540541065a85093854354915041934091408430907480438072607254918671847182719041762191746074918771949832827121309176967480737642427032707340714071307320
private theorem box34500_2_gram23_checked : box34500_2_gram23.checkToFrom row34500Orientation.signs (fun _ => false) box34500_2_gram21_right = true :=
  Tree.checkToFrom_close_eq box34500_2_gram23_run (by decide +kernel)

def box34500_2_gram21 : Tree 11 := .split 0 0x0 0 7 (169684363381540) box34500_2_gram22 box34500_2_gram23
private theorem box34500_2_gram21_checked : box34500_2_gram21.checkToFrom row34500Orientation.signs (fun _ => false) box34500_2_gram20_left = true :=
  Tree.checkToFrom_split_eq box34500_2_gram21_run box34500_2_gram21_left_eq box34500_2_gram21_right_eq box34500_2_gram22_checked box34500_2_gram23_checked

private def box34500_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram20_right.bind (run row34500Orientation.signs 8 0x61a56593a1828271a261216096406340617460749072607276407620927460746072764242707140))).map Grid.toRows)
private def box34500_2_gram24_run0 : Option (Grid 11) := box34500_2_gram24_run0Rows.map Grid.ofRows
private theorem box34500_2_gram24_run0_eq : (box34500_2_gram20_right.bind (run row34500Orientation.signs 8 0x61a56593a1828271a261216096406340617460749072607276407620927460746072764242707140)) = box34500_2_gram24_run0 := by decide +kernel

private def box34500_2_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram24_run0.bind (run row34500Orientation.signs 8 0x61a56593a1828271a2612160964063406174607490726072))).map Grid.toRows)
private def box34500_2_gram24_run8 : Option (Grid 11) := box34500_2_gram24_run8Rows.map Grid.ofRows
private theorem box34500_2_gram24_run8_eq : (box34500_2_gram24_run0.bind (run row34500Orientation.signs 8 0x61a56593a1828271a2612160964063406174607490726072)) = box34500_2_gram24_run8 := by decide +kernel

private def box34500_2_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_2_gram24_run8.bind (run row34500Orientation.signs 4 0x61a56593a1828271))).map Grid.toRows)
private def box34500_2_gram24_run16 : Option (Grid 11) := box34500_2_gram24_run16Rows.map Grid.ofRows
private theorem box34500_2_gram24_run16_eq : (box34500_2_gram24_run8.bind (run row34500Orientation.signs 4 0x61a56593a1828271)) = box34500_2_gram24_run16 := by decide +kernel

private theorem box34500_2_gram24_run : box34500_2_gram20_right.bind (run row34500Orientation.signs 20 0x61a56593a1828271a261216096406340617460749072607276407620927460746072764242707140) = box34500_2_gram24_run16 :=
  run_from_eq row34500Orientation.signs 8 12 0x61a56593a1828271a261216096406340617460749072607276407620927460746072764242707140 box34500_2_gram24_run0_eq (run_from_eq row34500Orientation.signs 8 4 0x61a56593a1828271a2612160964063406174607490726072 box34500_2_gram24_run8_eq (box34500_2_gram24_run16_eq))

def box34500_2_gram24 : Tree 11 := .close 20 0x61a56593a1828271a261216096406340617460749072607276407620927460746072764242707140
private theorem box34500_2_gram24_checked : box34500_2_gram24.checkToFrom row34500Orientation.signs (fun _ => false) box34500_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box34500_2_gram24_run (by decide +kernel)

def box34500_2_gram20 : Tree 11 := .split 2 0x71307320 4 7 (-40569534647558) box34500_2_gram21 box34500_2_gram24
private theorem box34500_2_gram20_checked : box34500_2_gram20.checkToFrom row34500Orientation.signs (fun _ => false) box34500_2_gram16_right = true :=
  Tree.checkToFrom_split_eq box34500_2_gram20_run box34500_2_gram20_left_eq box34500_2_gram20_right_eq box34500_2_gram21_checked box34500_2_gram24_checked

def box34500_2_gram16 : Tree 11 := .split 0 0x0 0 7 (143861397634743) box34500_2_gram17 box34500_2_gram20
private theorem box34500_2_gram16_checked : box34500_2_gram16.checkToFrom row34500Orientation.signs (fun _ => false) box34500_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box34500_2_gram16_run box34500_2_gram16_left_eq box34500_2_gram16_right_eq box34500_2_gram17_checked box34500_2_gram20_checked

def box34500_2_gram6 : Tree 11 := .split 0 0x0 4 7 (-92215466141151) box34500_2_gram7 box34500_2_gram16
private theorem box34500_2_gram6_checked : box34500_2_gram6.checkToFrom row34500Orientation.signs (fun _ => false) box34500_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box34500_2_gram6_run box34500_2_gram6_left_eq box34500_2_gram6_right_eq box34500_2_gram7_checked box34500_2_gram16_checked

def box34500_2_gram0 : Tree 11 := .split 10 0x3210213032102130a16554939153904360418531 0 7 (92215466141150) box34500_2_gram1 box34500_2_gram6
private theorem box34500_2_gram0_checked : box34500_2_gram0.checkToFrom row34500Orientation.signs (fun _ => false) box34500_2_start = true :=
  Tree.checkToFrom_split_eq box34500_2_gram0_run box34500_2_gram0_left_eq box34500_2_gram0_right_eq box34500_2_gram1_checked box34500_2_gram6_checked

def box34500_2 : CoherenceTree 11 := .box box34500_2_gram0

theorem box34500_2_checked : box34500_2.withAngles row34500Pattern row34500Orientation.signs row34500Cuts
    (fun _ _ => false) (195077464062342, 195507329128337) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row34500Pattern) (s := row34500Orientation.signs) (cuts := row34500Cuts)
    (finish := (fun _ _ => false)) (b := (195077464062342, 195507329128337)) (t := box34500_2_gram0)
    box34500_2_start_eq box34500_2_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
