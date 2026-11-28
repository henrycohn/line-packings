module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27775Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27775Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27775 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27775_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27775Pattern row27775Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box27775_10_start : Option (Grid 12) := box27775_10_startRows.map Grid.ofRows
private theorem box27775_10_start_eq : (some (angleStart row27775Pattern row27775Cuts (208959985835573, 209329421742506))) = box27775_10_start := by decide +kernel

private def box27775_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_10_start.bind (run row27775Orientation.signs 1 0x8741))).map Grid.toRows)
private def box27775_10_gram0_run0 : Option (Grid 12) := box27775_10_gram0_run0Rows.map Grid.ofRows
private theorem box27775_10_gram0_run0_eq : (box27775_10_start.bind (run row27775Orientation.signs 1 0x8741)) = box27775_10_gram0_run0 := by decide +kernel

private theorem box27775_10_gram0_run : box27775_10_start.bind (run row27775Orientation.signs 1 0x8741) = box27775_10_gram0_run0 :=
  box27775_10_gram0_run0_eq

private def box27775_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_10_gram0_run0 0 0 3 4 (133202044065256) false).map Grid.toRows)
private def box27775_10_gram0_left : Option (Grid 12) := box27775_10_gram0_leftRows.map Grid.ofRows
private theorem box27775_10_gram0_left_eq : splitChild? row27775Orientation.signs box27775_10_gram0_run0 0 0 3 4 (133202044065256) false = box27775_10_gram0_left := by decide +kernel

private def box27775_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_10_gram0_run0 0 0 3 4 (133202044065256) true).map Grid.toRows)
private def box27775_10_gram0_right : Option (Grid 12) := box27775_10_gram0_rightRows.map Grid.ofRows
private theorem box27775_10_gram0_right_eq : splitChild? row27775Orientation.signs box27775_10_gram0_run0 0 0 3 4 (133202044065256) true = box27775_10_gram0_right := by decide +kernel

private theorem box27775_10_gram1_run : box27775_10_gram0_left.bind (run row27775Orientation.signs 0 0x0) = box27775_10_gram0_left :=
  run_from_zero row27775Orientation.signs 0 box27775_10_gram0_left

private def box27775_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_10_gram0_left 0 0 3 4 (95138355226631) false).map Grid.toRows)
private def box27775_10_gram1_left : Option (Grid 12) := box27775_10_gram1_leftRows.map Grid.ofRows
private theorem box27775_10_gram1_left_eq : splitChild? row27775Orientation.signs box27775_10_gram0_left 0 0 3 4 (95138355226631) false = box27775_10_gram1_left := by decide +kernel

private def box27775_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_10_gram0_left 0 0 3 4 (95138355226631) true).map Grid.toRows)
private def box27775_10_gram1_right : Option (Grid 12) := box27775_10_gram1_rightRows.map Grid.ofRows
private theorem box27775_10_gram1_right_eq : splitChild? row27775Orientation.signs box27775_10_gram0_left 0 0 3 4 (95138355226631) true = box27775_10_gram1_right := by decide +kernel

private def box27775_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_10_gram1_left.bind (run row27775Orientation.signs 32 0xb38464b3b4536453b38465b3b453b384b45387a1b384b453b3847184b45387a14381408153418490b38471848193b45391439043804387a14381408153418490b3847184819391439043804387a1438140818490819391439043804343814081819391438043))).map Grid.toRows)
private def box27775_10_gram2_run0 : Option (Grid 12) := box27775_10_gram2_run0Rows.map Grid.ofRows
private theorem box27775_10_gram2_run0_eq : (box27775_10_gram1_left.bind (run row27775Orientation.signs 32 0xb38464b3b4536453b38465b3b453b384b45387a1b384b453b3847184b45387a14381408153418490b38471848193b45391439043804387a14381408153418490b3847184819391439043804387a1438140818490819391439043804343814081819391438043)) = box27775_10_gram2_run0 := by decide +kernel

private def box27775_10_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_10_gram2_run0.bind (run row27775Orientation.signs 19 0xb38464b3b4536453b38465b3b453b384b45387a1b384b453b3847184b45387a1438140815341))).map Grid.toRows)
private def box27775_10_gram2_run32 : Option (Grid 12) := box27775_10_gram2_run32Rows.map Grid.ofRows
private theorem box27775_10_gram2_run32_eq : (box27775_10_gram2_run0.bind (run row27775Orientation.signs 19 0xb38464b3b4536453b38465b3b453b384b45387a1b384b453b3847184b45387a1438140815341)) = box27775_10_gram2_run32 := by decide +kernel

private theorem box27775_10_gram2_run : box27775_10_gram1_left.bind (run row27775Orientation.signs 51 0xb38464b3b4536453b38465b3b453b384b45387a1b384b453b3847184b45387a14381408153418490b38471848193b45391439043804387a14381408153418490b3847184819391439043804387a1438140818490819391439043804343814081819391438043) = box27775_10_gram2_run32 :=
  run_from_eq row27775Orientation.signs 32 19 0xb38464b3b4536453b38465b3b453b384b45387a1b384b453b3847184b45387a14381408153418490b38471848193b45391439043804387a14381408153418490b3847184819391439043804387a1438140818490819391439043804343814081819391438043 box27775_10_gram2_run0_eq (box27775_10_gram2_run32_eq)

private def box27775_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_10_gram2_run32 0 0 3 4 (78264244637447) false).map Grid.toRows)
private def box27775_10_gram2_left : Option (Grid 12) := box27775_10_gram2_leftRows.map Grid.ofRows
private theorem box27775_10_gram2_left_eq : splitChild? row27775Orientation.signs box27775_10_gram2_run32 0 0 3 4 (78264244637447) false = box27775_10_gram2_left := by decide +kernel

private def box27775_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_10_gram2_run32 0 0 3 4 (78264244637447) true).map Grid.toRows)
private def box27775_10_gram2_right : Option (Grid 12) := box27775_10_gram2_rightRows.map Grid.ofRows
private theorem box27775_10_gram2_right_eq : splitChild? row27775Orientation.signs box27775_10_gram2_run32 0 0 3 4 (78264244637447) true = box27775_10_gram2_right := by decide +kernel

private def box27775_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_10_gram2_left.bind (run row27775Orientation.signs 23 0x706276a16120a6b8a1b56195ba856094b1847184708465b364b38193b45386439543854391438043854153418431))).map Grid.toRows)
private def box27775_10_gram3_run0 : Option (Grid 12) := box27775_10_gram3_run0Rows.map Grid.ofRows
private theorem box27775_10_gram3_run0_eq : (box27775_10_gram2_left.bind (run row27775Orientation.signs 23 0x706276a16120a6b8a1b56195ba856094b1847184708465b364b38193b45386439543854391438043854153418431)) = box27775_10_gram3_run0 := by decide +kernel

private theorem box27775_10_gram3_run : box27775_10_gram2_left.bind (run row27775Orientation.signs 23 0x706276a16120a6b8a1b56195ba856094b1847184708465b364b38193b45386439543854391438043854153418431) = box27775_10_gram3_run0 :=
  box27775_10_gram3_run0_eq

def box27775_10_gram3 : Tree 12 := .close 23 0x706276a16120a6b8a1b56195ba856094b1847184708465b364b38193b45386439543854391438043854153418431
private theorem box27775_10_gram3_checked : box27775_10_gram3.checkToFrom row27775Orientation.signs (fun _ => false) box27775_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box27775_10_gram3_run (by decide +kernel)

private def box27775_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_10_gram2_right.bind (run row27775Orientation.signs 22 0x50969065609465b364b3b4535043607276a16120a6b8ba8561946094b384708464b38593b453864395435341))).map Grid.toRows)
private def box27775_10_gram4_run0 : Option (Grid 12) := box27775_10_gram4_run0Rows.map Grid.ofRows
private theorem box27775_10_gram4_run0_eq : (box27775_10_gram2_right.bind (run row27775Orientation.signs 22 0x50969065609465b364b3b4535043607276a16120a6b8ba8561946094b384708464b38593b453864395435341)) = box27775_10_gram4_run0 := by decide +kernel

private theorem box27775_10_gram4_run : box27775_10_gram2_right.bind (run row27775Orientation.signs 22 0x50969065609465b364b3b4535043607276a16120a6b8ba8561946094b384708464b38593b453864395435341) = box27775_10_gram4_run0 :=
  box27775_10_gram4_run0_eq

def box27775_10_gram4 : Tree 12 := .close 22 0x50969065609465b364b3b4535043607276a16120a6b8ba8561946094b384708464b38593b453864395435341
private theorem box27775_10_gram4_checked : box27775_10_gram4.checkToFrom row27775Orientation.signs (fun _ => false) box27775_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box27775_10_gram4_run (by decide +kernel)

def box27775_10_gram2 : Tree 12 := .split 51 0xb38464b3b4536453b38465b3b453b384b45387a1b384b453b3847184b45387a14381408153418490b38471848193b45391439043804387a14381408153418490b3847184819391439043804387a1438140818490819391439043804343814081819391438043 3 4 (78264244637447) box27775_10_gram3 box27775_10_gram4
private theorem box27775_10_gram2_checked : box27775_10_gram2.checkToFrom row27775Orientation.signs (fun _ => false) box27775_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box27775_10_gram2_run box27775_10_gram2_left_eq box27775_10_gram2_right_eq box27775_10_gram3_checked box27775_10_gram4_checked

private theorem box27775_10_gram5_run : box27775_10_gram1_right.bind (run row27775Orientation.signs 0 0x0) = box27775_10_gram1_right :=
  run_from_zero row27775Orientation.signs 0 box27775_10_gram1_right

private def box27775_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_10_gram1_right 0 0 3 4 (114170199645943) false).map Grid.toRows)
private def box27775_10_gram5_left : Option (Grid 12) := box27775_10_gram5_leftRows.map Grid.ofRows
private theorem box27775_10_gram5_left_eq : splitChild? row27775Orientation.signs box27775_10_gram1_right 0 0 3 4 (114170199645943) false = box27775_10_gram5_left := by decide +kernel

private def box27775_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_10_gram1_right 0 0 3 4 (114170199645943) true).map Grid.toRows)
private def box27775_10_gram5_right : Option (Grid 12) := box27775_10_gram5_rightRows.map Grid.ofRows
private theorem box27775_10_gram5_right_eq : splitChild? row27775Orientation.signs box27775_10_gram1_right 0 0 3 4 (114170199645943) true = box27775_10_gram5_right := by decide +kernel

private def box27775_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_10_gram5_left.bind (run row27775Orientation.signs 27 0x409664536053607276a1a69561947184708465b364b3b45387a1a6b8ba85b384859384938193b4538643914390438043504353414031))).map Grid.toRows)
private def box27775_10_gram6_run0 : Option (Grid 12) := box27775_10_gram6_run0Rows.map Grid.ofRows
private theorem box27775_10_gram6_run0_eq : (box27775_10_gram5_left.bind (run row27775Orientation.signs 27 0x409664536053607276a1a69561947184708465b364b3b45387a1a6b8ba85b384859384938193b4538643914390438043504353414031)) = box27775_10_gram6_run0 := by decide +kernel

private theorem box27775_10_gram6_run : box27775_10_gram5_left.bind (run row27775Orientation.signs 27 0x409664536053607276a1a69561947184708465b364b3b45387a1a6b8ba85b384859384938193b4538643914390438043504353414031) = box27775_10_gram6_run0 :=
  box27775_10_gram6_run0_eq

def box27775_10_gram6 : Tree 12 := .close 27 0x409664536053607276a1a69561947184708465b364b3b45387a1a6b8ba85b384859384938193b4538643914390438043504353414031
private theorem box27775_10_gram6_checked : box27775_10_gram6.checkToFrom row27775Orientation.signs (fun _ => false) box27775_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box27775_10_gram6_run (by decide +kernel)

private def box27775_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_10_gram5_right.bind (run row27775Orientation.signs 31 0x706276a1a6717620a1b5a695ba856194b1847184708465b3b45364536053804387a18541a6b5ba85b38465b3859384938193b45395439143504353414031))).map Grid.toRows)
private def box27775_10_gram7_run0 : Option (Grid 12) := box27775_10_gram7_run0Rows.map Grid.ofRows
private theorem box27775_10_gram7_run0_eq : (box27775_10_gram5_right.bind (run row27775Orientation.signs 31 0x706276a1a6717620a1b5a695ba856194b1847184708465b3b45364536053804387a18541a6b5ba85b38465b3859384938193b45395439143504353414031)) = box27775_10_gram7_run0 := by decide +kernel

private theorem box27775_10_gram7_run : box27775_10_gram5_right.bind (run row27775Orientation.signs 31 0x706276a1a6717620a1b5a695ba856194b1847184708465b3b45364536053804387a18541a6b5ba85b38465b3859384938193b45395439143504353414031) = box27775_10_gram7_run0 :=
  box27775_10_gram7_run0_eq

def box27775_10_gram7 : Tree 12 := .close 31 0x706276a1a6717620a1b5a695ba856194b1847184708465b3b45364536053804387a18541a6b5ba85b38465b3859384938193b45395439143504353414031
private theorem box27775_10_gram7_checked : box27775_10_gram7.checkToFrom row27775Orientation.signs (fun _ => false) box27775_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box27775_10_gram7_run (by decide +kernel)

def box27775_10_gram5 : Tree 12 := .split 0 0x0 3 4 (114170199645943) box27775_10_gram6 box27775_10_gram7
private theorem box27775_10_gram5_checked : box27775_10_gram5.checkToFrom row27775Orientation.signs (fun _ => false) box27775_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box27775_10_gram5_run box27775_10_gram5_left_eq box27775_10_gram5_right_eq box27775_10_gram6_checked box27775_10_gram7_checked

def box27775_10_gram1 : Tree 12 := .split 0 0x0 3 4 (95138355226631) box27775_10_gram2 box27775_10_gram5
private theorem box27775_10_gram1_checked : box27775_10_gram1.checkToFrom row27775Orientation.signs (fun _ => false) box27775_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27775_10_gram1_run box27775_10_gram1_left_eq box27775_10_gram1_right_eq box27775_10_gram2_checked box27775_10_gram5_checked

private theorem box27775_10_gram8_run : box27775_10_gram0_right.bind (run row27775Orientation.signs 0 0x0) = box27775_10_gram0_right :=
  run_from_zero row27775Orientation.signs 0 box27775_10_gram0_right

private def box27775_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_10_gram0_right 0 0 3 4 (171265732903881) false).map Grid.toRows)
private def box27775_10_gram8_left : Option (Grid 12) := box27775_10_gram8_leftRows.map Grid.ofRows
private theorem box27775_10_gram8_left_eq : splitChild? row27775Orientation.signs box27775_10_gram0_right 0 0 3 4 (171265732903881) false = box27775_10_gram8_left := by decide +kernel

private def box27775_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_10_gram0_right 0 0 3 4 (171265732903881) true).map Grid.toRows)
private def box27775_10_gram8_right : Option (Grid 12) := box27775_10_gram8_rightRows.map Grid.ofRows
private theorem box27775_10_gram8_right_eq : splitChild? row27775Orientation.signs box27775_10_gram0_right 0 0 3 4 (171265732903881) true = box27775_10_gram8_right := by decide +kernel

private def box27775_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_10_gram8_left.bind (run row27775Orientation.signs 7 0x87a165b381939143504353414031))).map Grid.toRows)
private def box27775_10_gram9_run0 : Option (Grid 12) := box27775_10_gram9_run0Rows.map Grid.ofRows
private theorem box27775_10_gram9_run0_eq : (box27775_10_gram8_left.bind (run row27775Orientation.signs 7 0x87a165b381939143504353414031)) = box27775_10_gram9_run0 := by decide +kernel

private theorem box27775_10_gram9_run : box27775_10_gram8_left.bind (run row27775Orientation.signs 7 0x87a165b381939143504353414031) = box27775_10_gram9_run0 :=
  box27775_10_gram9_run0_eq

private def box27775_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_10_gram9_run0 0 0 3 4 (152233888484568) false).map Grid.toRows)
private def box27775_10_gram9_left : Option (Grid 12) := box27775_10_gram9_leftRows.map Grid.ofRows
private theorem box27775_10_gram9_left_eq : splitChild? row27775Orientation.signs box27775_10_gram9_run0 0 0 3 4 (152233888484568) false = box27775_10_gram9_left := by decide +kernel

private def box27775_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_10_gram9_run0 0 0 3 4 (152233888484568) true).map Grid.toRows)
private def box27775_10_gram9_right : Option (Grid 12) := box27775_10_gram9_rightRows.map Grid.ofRows
private theorem box27775_10_gram9_right_eq : splitChild? row27775Orientation.signs box27775_10_gram9_run0 0 0 3 4 (152233888484568) true = box27775_10_gram9_right := by decide +kernel

private def box27775_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_10_gram9_left.bind (run row27775Orientation.signs 32 0x706276a17081a67187407620a695619571847084807465b36153605380436072706287a176a195415031a6b8b398a695869563956195ba8561947184708465b3859384938193b95364539153615360539543914380435043534150414031))).map Grid.toRows)
private def box27775_10_gram10_run0 : Option (Grid 12) := box27775_10_gram10_run0Rows.map Grid.ofRows
private theorem box27775_10_gram10_run0_eq : (box27775_10_gram9_left.bind (run row27775Orientation.signs 32 0x706276a17081a67187407620a695619571847084807465b36153605380436072706287a176a195415031a6b8b398a695869563956195ba8561947184708465b3859384938193b95364539153615360539543914380435043534150414031)) = box27775_10_gram10_run0 := by decide +kernel

private def box27775_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_10_gram10_run0.bind (run row27775Orientation.signs 15 0x706276a17081a67187407620a695619571847084807465b3615360538043))).map Grid.toRows)
private def box27775_10_gram10_run32 : Option (Grid 12) := box27775_10_gram10_run32Rows.map Grid.ofRows
private theorem box27775_10_gram10_run32_eq : (box27775_10_gram10_run0.bind (run row27775Orientation.signs 15 0x706276a17081a67187407620a695619571847084807465b3615360538043)) = box27775_10_gram10_run32 := by decide +kernel

private theorem box27775_10_gram10_run : box27775_10_gram9_left.bind (run row27775Orientation.signs 47 0x706276a17081a67187407620a695619571847084807465b36153605380436072706287a176a195415031a6b8b398a695869563956195ba8561947184708465b3859384938193b95364539153615360539543914380435043534150414031) = box27775_10_gram10_run32 :=
  run_from_eq row27775Orientation.signs 32 15 0x706276a17081a67187407620a695619571847084807465b36153605380436072706287a176a195415031a6b8b398a695869563956195ba8561947184708465b3859384938193b95364539153615360539543914380435043534150414031 box27775_10_gram10_run0_eq (box27775_10_gram10_run32_eq)

def box27775_10_gram10 : Tree 12 := .close 47 0x706276a17081a67187407620a695619571847084807465b36153605380436072706287a176a195415031a6b8b398a695869563956195ba8561947184708465b3859384938193b95364539153615360539543914380435043534150414031
private theorem box27775_10_gram10_checked : box27775_10_gram10.checkToFrom row27775Orientation.signs (fun _ => false) box27775_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box27775_10_gram10_run (by decide +kernel)

private def box27775_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_10_gram9_right.bind (run row27775Orientation.signs 32 0xa6717620a6b88695a19561956095ba857184705465b385939053706287a176a19540a6b8b398a69586956195ba8561947584859384938193b9536453915361539053605395439143534150414031))).map Grid.toRows)
private def box27775_10_gram11_run0 : Option (Grid 12) := box27775_10_gram11_run0Rows.map Grid.ofRows
private theorem box27775_10_gram11_run0_eq : (box27775_10_gram9_right.bind (run row27775Orientation.signs 32 0xa6717620a6b88695a19561956095ba857184705465b385939053706287a176a19540a6b8b398a69586956195ba8561947584859384938193b9536453915361539053605395439143534150414031)) = box27775_10_gram11_run0 := by decide +kernel

private def box27775_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_10_gram11_run0.bind (run row27775Orientation.signs 7 0xa6717620a6b88695a19561956095))).map Grid.toRows)
private def box27775_10_gram11_run32 : Option (Grid 12) := box27775_10_gram11_run32Rows.map Grid.ofRows
private theorem box27775_10_gram11_run32_eq : (box27775_10_gram11_run0.bind (run row27775Orientation.signs 7 0xa6717620a6b88695a19561956095)) = box27775_10_gram11_run32 := by decide +kernel

private theorem box27775_10_gram11_run : box27775_10_gram9_right.bind (run row27775Orientation.signs 39 0xa6717620a6b88695a19561956095ba857184705465b385939053706287a176a19540a6b8b398a69586956195ba8561947584859384938193b9536453915361539053605395439143534150414031) = box27775_10_gram11_run32 :=
  run_from_eq row27775Orientation.signs 32 7 0xa6717620a6b88695a19561956095ba857184705465b385939053706287a176a19540a6b8b398a69586956195ba8561947584859384938193b9536453915361539053605395439143534150414031 box27775_10_gram11_run0_eq (box27775_10_gram11_run32_eq)

def box27775_10_gram11 : Tree 12 := .close 39 0xa6717620a6b88695a19561956095ba857184705465b385939053706287a176a19540a6b8b398a69586956195ba8561947584859384938193b9536453915361539053605395439143534150414031
private theorem box27775_10_gram11_checked : box27775_10_gram11.checkToFrom row27775Orientation.signs (fun _ => false) box27775_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box27775_10_gram11_run (by decide +kernel)

def box27775_10_gram9 : Tree 12 := .split 7 0x87a165b381939143504353414031 3 4 (152233888484568) box27775_10_gram10 box27775_10_gram11
private theorem box27775_10_gram9_checked : box27775_10_gram9.checkToFrom row27775Orientation.signs (fun _ => false) box27775_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box27775_10_gram9_run box27775_10_gram9_left_eq box27775_10_gram9_right_eq box27775_10_gram10_checked box27775_10_gram11_checked

private def box27775_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_10_gram8_right.bind (run row27775Orientation.signs 32 0x76b37341b7a5639560957365715465b3756373417620b39863956095715465b37563b95360727062b9507620b398609576b3b05360727062b950b398b7a5639576b365b37563b953b053b95076207320b398b7a563956095705465b37563b953b0536053b9507620b39863956095705465b37563b953b0536053b95076207320b398639560957094705465b3b953b053b39897a5ba858593b953b9509540b39875848593b953b0539053b9509540b0848093b0539053b05180415031b18484935043734153414031))).map Grid.toRows)
private def box27775_10_gram12_run0 : Option (Grid 12) := box27775_10_gram12_run0Rows.map Grid.ofRows
private theorem box27775_10_gram12_run0_eq : (box27775_10_gram8_right.bind (run row27775Orientation.signs 32 0x76b37341b7a5639560957365715465b3756373417620b39863956095715465b37563b95360727062b9507620b398609576b3b05360727062b950b398b7a5639576b365b37563b953b053b95076207320b398b7a563956095705465b37563b953b0536053b9507620b39863956095705465b37563b953b0536053b95076207320b398639560957094705465b3b953b053b39897a5ba858593b953b9509540b39875848593b953b0539053b9509540b0848093b0539053b05180415031b18484935043734153414031)) = box27775_10_gram12_run0 := by decide +kernel

private def box27775_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_10_gram12_run0.bind (run row27775Orientation.signs 32 0x76b37341b7a5639560957365715465b3756373417620b39863956095715465b37563b95360727062b9507620b398609576b3b05360727062b950b398b7a5639576b365b37563b953b053b95076207320b398b7a563956095705465b37563b953b0536053b9507620b39863956095705465b37563b953b0536053b95076207320b398639560957094))).map Grid.toRows)
private def box27775_10_gram12_run32 : Option (Grid 12) := box27775_10_gram12_run32Rows.map Grid.ofRows
private theorem box27775_10_gram12_run32_eq : (box27775_10_gram12_run0.bind (run row27775Orientation.signs 32 0x76b37341b7a5639560957365715465b3756373417620b39863956095715465b37563b95360727062b9507620b398609576b3b05360727062b950b398b7a5639576b365b37563b953b053b95076207320b398b7a563956095705465b37563b953b0536053b9507620b39863956095705465b37563b953b0536053b95076207320b398639560957094)) = box27775_10_gram12_run32 := by decide +kernel

private def box27775_10_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_10_gram12_run32.bind (run row27775Orientation.signs 32 0x76b37341b7a5639560957365715465b3756373417620b39863956095715465b37563b95360727062b9507620b398609576b3b05360727062b950b398b7a5639576b365b37563b953))).map Grid.toRows)
private def box27775_10_gram12_run64 : Option (Grid 12) := box27775_10_gram12_run64Rows.map Grid.ofRows
private theorem box27775_10_gram12_run64_eq : (box27775_10_gram12_run32.bind (run row27775Orientation.signs 32 0x76b37341b7a5639560957365715465b3756373417620b39863956095715465b37563b95360727062b9507620b398609576b3b05360727062b950b398b7a5639576b365b37563b953)) = box27775_10_gram12_run64 := by decide +kernel

private def box27775_10_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_10_gram12_run64.bind (run row27775Orientation.signs 4 0x76b37341b7a56395))).map Grid.toRows)
private def box27775_10_gram12_run96 : Option (Grid 12) := box27775_10_gram12_run96Rows.map Grid.ofRows
private theorem box27775_10_gram12_run96_eq : (box27775_10_gram12_run64.bind (run row27775Orientation.signs 4 0x76b37341b7a56395)) = box27775_10_gram12_run96 := by decide +kernel

private theorem box27775_10_gram12_run : box27775_10_gram8_right.bind (run row27775Orientation.signs 100 0x76b37341b7a5639560957365715465b3756373417620b39863956095715465b37563b95360727062b9507620b398609576b3b05360727062b950b398b7a5639576b365b37563b953b053b95076207320b398b7a563956095705465b37563b953b0536053b9507620b39863956095705465b37563b953b0536053b95076207320b398639560957094705465b3b953b053b39897a5ba858593b953b9509540b39875848593b953b0539053b9509540b0848093b0539053b05180415031b18484935043734153414031) = box27775_10_gram12_run96 :=
  run_from_eq row27775Orientation.signs 32 68 0x76b37341b7a5639560957365715465b3756373417620b39863956095715465b37563b95360727062b9507620b398609576b3b05360727062b950b398b7a5639576b365b37563b953b053b95076207320b398b7a563956095705465b37563b953b0536053b9507620b39863956095705465b37563b953b0536053b95076207320b398639560957094705465b3b953b053b39897a5ba858593b953b9509540b39875848593b953b0539053b9509540b0848093b0539053b05180415031b18484935043734153414031 box27775_10_gram12_run0_eq (run_from_eq row27775Orientation.signs 32 36 0x76b37341b7a5639560957365715465b3756373417620b39863956095715465b37563b95360727062b9507620b398609576b3b05360727062b950b398b7a5639576b365b37563b953b053b95076207320b398b7a563956095705465b37563b953b0536053b9507620b39863956095705465b37563b953b0536053b95076207320b398639560957094 box27775_10_gram12_run32_eq (run_from_eq row27775Orientation.signs 32 4 0x76b37341b7a5639560957365715465b3756373417620b39863956095715465b37563b95360727062b9507620b398609576b3b05360727062b950b398b7a5639576b365b37563b953 box27775_10_gram12_run64_eq (box27775_10_gram12_run96_eq)))

private def box27775_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_10_gram12_run96 0 0 3 4 (190297577323193) false).map Grid.toRows)
private def box27775_10_gram12_left : Option (Grid 12) := box27775_10_gram12_leftRows.map Grid.ofRows
private theorem box27775_10_gram12_left_eq : splitChild? row27775Orientation.signs box27775_10_gram12_run96 0 0 3 4 (190297577323193) false = box27775_10_gram12_left := by decide +kernel

private def box27775_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_10_gram12_run96 0 0 3 4 (190297577323193) true).map Grid.toRows)
private def box27775_10_gram12_right : Option (Grid 12) := box27775_10_gram12_rightRows.map Grid.ofRows
private theorem box27775_10_gram12_right_eq : splitChild? row27775Orientation.signs box27775_10_gram12_run96 0 0 3 4 (190297577323193) true = box27775_10_gram12_right := by decide +kernel

private def box27775_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_10_gram12_left.bind (run row27775Orientation.signs 4 0x7054706250414031))).map Grid.toRows)
private def box27775_10_gram13_run0 : Option (Grid 12) := box27775_10_gram13_run0Rows.map Grid.ofRows
private theorem box27775_10_gram13_run0_eq : (box27775_10_gram12_left.bind (run row27775Orientation.signs 4 0x7054706250414031)) = box27775_10_gram13_run0 := by decide +kernel

private theorem box27775_10_gram13_run : box27775_10_gram12_left.bind (run row27775Orientation.signs 4 0x7054706250414031) = box27775_10_gram13_run0 :=
  box27775_10_gram13_run0_eq

def box27775_10_gram13 : Tree 12 := .close 4 0x7054706250414031
private theorem box27775_10_gram13_checked : box27775_10_gram13.checkToFrom row27775Orientation.signs (fun _ => false) box27775_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box27775_10_gram13_run (by decide +kernel)

private def box27775_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_10_gram12_right.bind (run row27775Orientation.signs 4 0x5074706250414031))).map Grid.toRows)
private def box27775_10_gram14_run0 : Option (Grid 12) := box27775_10_gram14_run0Rows.map Grid.ofRows
private theorem box27775_10_gram14_run0_eq : (box27775_10_gram12_right.bind (run row27775Orientation.signs 4 0x5074706250414031)) = box27775_10_gram14_run0 := by decide +kernel

private theorem box27775_10_gram14_run : box27775_10_gram12_right.bind (run row27775Orientation.signs 4 0x5074706250414031) = box27775_10_gram14_run0 :=
  box27775_10_gram14_run0_eq

def box27775_10_gram14 : Tree 12 := .close 4 0x5074706250414031
private theorem box27775_10_gram14_checked : box27775_10_gram14.checkToFrom row27775Orientation.signs (fun _ => false) box27775_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box27775_10_gram14_run (by decide +kernel)

def box27775_10_gram12 : Tree 12 := .split 100 0x76b37341b7a5639560957365715465b3756373417620b39863956095715465b37563b95360727062b9507620b398609576b3b05360727062b950b398b7a5639576b365b37563b953b053b95076207320b398b7a563956095705465b37563b953b0536053b9507620b39863956095705465b37563b953b0536053b95076207320b398639560957094705465b3b953b053b39897a5ba858593b953b9509540b39875848593b953b0539053b9509540b0848093b0539053b05180415031b18484935043734153414031 3 4 (190297577323193) box27775_10_gram13 box27775_10_gram14
private theorem box27775_10_gram12_checked : box27775_10_gram12.checkToFrom row27775Orientation.signs (fun _ => false) box27775_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box27775_10_gram12_run box27775_10_gram12_left_eq box27775_10_gram12_right_eq box27775_10_gram13_checked box27775_10_gram14_checked

def box27775_10_gram8 : Tree 12 := .split 0 0x0 3 4 (171265732903881) box27775_10_gram9 box27775_10_gram12
private theorem box27775_10_gram8_checked : box27775_10_gram8.checkToFrom row27775Orientation.signs (fun _ => false) box27775_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27775_10_gram8_run box27775_10_gram8_left_eq box27775_10_gram8_right_eq box27775_10_gram9_checked box27775_10_gram12_checked

def box27775_10_gram0 : Tree 12 := .split 1 0x8741 3 4 (133202044065256) box27775_10_gram1 box27775_10_gram8
private theorem box27775_10_gram0_checked : box27775_10_gram0.checkToFrom row27775Orientation.signs (fun _ => false) box27775_10_start = true :=
  Tree.checkToFrom_split_eq box27775_10_gram0_run box27775_10_gram0_left_eq box27775_10_gram0_right_eq box27775_10_gram1_checked box27775_10_gram8_checked

def box27775_10 : CoherenceTree 12 := .box box27775_10_gram0

theorem box27775_10_checked : box27775_10.withAngles row27775Pattern row27775Orientation.signs row27775Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27775Pattern) (s := row27775Orientation.signs) (cuts := row27775Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27775_10_gram0)
    box27775_10_start_eq box27775_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
