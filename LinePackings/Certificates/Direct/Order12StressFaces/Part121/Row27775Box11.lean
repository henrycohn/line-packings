module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27775Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27775Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27775 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27775_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27775Pattern row27775Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box27775_11_start : Option (Grid 12) := box27775_11_startRows.map Grid.ofRows
private theorem box27775_11_start_eq : (some (angleStart row27775Pattern row27775Cuts (209329421742506, 209698857649439))) = box27775_11_start := by decide +kernel

private def box27775_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_11_start.bind (run row27775Orientation.signs 2 0x65938741))).map Grid.toRows)
private def box27775_11_gram0_run0 : Option (Grid 12) := box27775_11_gram0_run0Rows.map Grid.ofRows
private theorem box27775_11_gram0_run0_eq : (box27775_11_start.bind (run row27775Orientation.signs 2 0x65938741)) = box27775_11_gram0_run0 := by decide +kernel

private theorem box27775_11_gram0_run : box27775_11_start.bind (run row27775Orientation.signs 2 0x65938741) = box27775_11_gram0_run0 :=
  box27775_11_gram0_run0_eq

private def box27775_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_11_gram0_run0 0 0 3 4 (133844419259796) false).map Grid.toRows)
private def box27775_11_gram0_left : Option (Grid 12) := box27775_11_gram0_leftRows.map Grid.ofRows
private theorem box27775_11_gram0_left_eq : splitChild? row27775Orientation.signs box27775_11_gram0_run0 0 0 3 4 (133844419259796) false = box27775_11_gram0_left := by decide +kernel

private def box27775_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_11_gram0_run0 0 0 3 4 (133844419259796) true).map Grid.toRows)
private def box27775_11_gram0_right : Option (Grid 12) := box27775_11_gram0_rightRows.map Grid.ofRows
private theorem box27775_11_gram0_right_eq : splitChild? row27775Orientation.signs box27775_11_gram0_run0 0 0 3 4 (133844419259796) true = box27775_11_gram0_right := by decide +kernel

private theorem box27775_11_gram1_run : box27775_11_gram0_left.bind (run row27775Orientation.signs 0 0x0) = box27775_11_gram0_left :=
  run_from_zero row27775Orientation.signs 0 box27775_11_gram0_left

private def box27775_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_11_gram0_left 0 0 3 4 (95917200064975) false).map Grid.toRows)
private def box27775_11_gram1_left : Option (Grid 12) := box27775_11_gram1_leftRows.map Grid.ofRows
private theorem box27775_11_gram1_left_eq : splitChild? row27775Orientation.signs box27775_11_gram0_left 0 0 3 4 (95917200064975) false = box27775_11_gram1_left := by decide +kernel

private def box27775_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_11_gram0_left 0 0 3 4 (95917200064975) true).map Grid.toRows)
private def box27775_11_gram1_right : Option (Grid 12) := box27775_11_gram1_rightRows.map Grid.ofRows
private theorem box27775_11_gram1_right_eq : splitChild? row27775Orientation.signs box27775_11_gram0_left 0 0 3 4 (95917200064975) true = box27775_11_gram1_right := by decide +kernel

private def box27775_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_11_gram1_left.bind (run row27775Orientation.signs 32 0xb38464b3b453b384b4536453b38465b3b453b384b45387a1b3847184b4534381408153418490819391439043804387a143814081b7a5ba8575847384819391438043438185418490819391438043))).map Grid.toRows)
private def box27775_11_gram2_run0 : Option (Grid 12) := box27775_11_gram2_run0Rows.map Grid.ofRows
private theorem box27775_11_gram2_run0_eq : (box27775_11_gram1_left.bind (run row27775Orientation.signs 32 0xb38464b3b453b384b4536453b38465b3b453b384b45387a1b3847184b4534381408153418490819391439043804387a143814081b7a5ba8575847384819391438043438185418490819391438043)) = box27775_11_gram2_run0 := by decide +kernel

private def box27775_11_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_11_gram2_run0.bind (run row27775Orientation.signs 7 0xb38464b3b453b384b4536453b384))).map Grid.toRows)
private def box27775_11_gram2_run32 : Option (Grid 12) := box27775_11_gram2_run32Rows.map Grid.ofRows
private theorem box27775_11_gram2_run32_eq : (box27775_11_gram2_run0.bind (run row27775Orientation.signs 7 0xb38464b3b453b384b4536453b384)) = box27775_11_gram2_run32 := by decide +kernel

private theorem box27775_11_gram2_run : box27775_11_gram1_left.bind (run row27775Orientation.signs 39 0xb38464b3b453b384b4536453b38465b3b453b384b45387a1b3847184b4534381408153418490819391439043804387a143814081b7a5ba8575847384819391438043438185418490819391438043) = box27775_11_gram2_run32 :=
  run_from_eq row27775Orientation.signs 32 7 0xb38464b3b453b384b4536453b38465b3b453b384b45387a1b3847184b4534381408153418490819391439043804387a143814081b7a5ba8575847384819391438043438185418490819391438043 box27775_11_gram2_run0_eq (box27775_11_gram2_run32_eq)

private def box27775_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_11_gram2_run32 0 0 3 4 (79148198379504) false).map Grid.toRows)
private def box27775_11_gram2_left : Option (Grid 12) := box27775_11_gram2_leftRows.map Grid.ofRows
private theorem box27775_11_gram2_left_eq : splitChild? row27775Orientation.signs box27775_11_gram2_run32 0 0 3 4 (79148198379504) false = box27775_11_gram2_left := by decide +kernel

private def box27775_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_11_gram2_run32 0 0 3 4 (79148198379504) true).map Grid.toRows)
private def box27775_11_gram2_right : Option (Grid 12) := box27775_11_gram2_rightRows.map Grid.ofRows
private theorem box27775_11_gram2_right_eq : splitChild? row27775Orientation.signs box27775_11_gram2_run32 0 0 3 4 (79148198379504) true = box27775_11_gram2_right := by decide +kernel

private def box27775_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_11_gram2_left.bind (run row27775Orientation.signs 32 0x4096609464b3b453607276a1438140818490a6b8a1b563956195ba8553946194b384b1847184708465b38193b453864395438543914390438043854153418431))).map Grid.toRows)
private def box27775_11_gram3_run0 : Option (Grid 12) := box27775_11_gram3_run0Rows.map Grid.ofRows
private theorem box27775_11_gram3_run0_eq : (box27775_11_gram2_left.bind (run row27775Orientation.signs 32 0x4096609464b3b453607276a1438140818490a6b8a1b563956195ba8553946194b384b1847184708465b38193b453864395438543914390438043854153418431)) = box27775_11_gram3_run0 := by decide +kernel

private theorem box27775_11_gram3_run : box27775_11_gram2_left.bind (run row27775Orientation.signs 32 0x4096609464b3b453607276a1438140818490a6b8a1b563956195ba8553946194b384b1847184708465b38193b453864395438543914390438043854153418431) = box27775_11_gram3_run0 :=
  box27775_11_gram3_run0_eq

def box27775_11_gram3 : Tree 12 := .close 32 0x4096609464b3b453607276a1438140818490a6b8a1b563956195ba8553946194b384b1847184708465b38193b453864395438543914390438043854153418431
private theorem box27775_11_gram3_checked : box27775_11_gram3.checkToFrom row27775Orientation.signs (fun _ => false) box27775_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box27775_11_gram3_run (by decide +kernel)

private def box27775_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_11_gram2_right.bind (run row27775Orientation.signs 32 0x706276a171806130a6b886a56395a165609465b364b3ba6360727062a67176206120a3b563956094b3847184708476b365b364b3b4536072706287a176a140818490a6b8ba8573b461946094b784b384708464b385938193b453864395439143904380435341))).map Grid.toRows)
private def box27775_11_gram4_run0 : Option (Grid 12) := box27775_11_gram4_run0Rows.map Grid.ofRows
private theorem box27775_11_gram4_run0_eq : (box27775_11_gram2_right.bind (run row27775Orientation.signs 32 0x706276a171806130a6b886a56395a165609465b364b3ba6360727062a67176206120a3b563956094b3847184708476b365b364b3b4536072706287a176a140818490a6b8ba8573b461946094b784b384708464b385938193b453864395439143904380435341)) = box27775_11_gram4_run0 := by decide +kernel

private def box27775_11_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_11_gram4_run0.bind (run row27775Orientation.signs 19 0x706276a171806130a6b886a56395a165609465b364b3ba6360727062a67176206120a3b56395))).map Grid.toRows)
private def box27775_11_gram4_run32 : Option (Grid 12) := box27775_11_gram4_run32Rows.map Grid.ofRows
private theorem box27775_11_gram4_run32_eq : (box27775_11_gram4_run0.bind (run row27775Orientation.signs 19 0x706276a171806130a6b886a56395a165609465b364b3ba6360727062a67176206120a3b56395)) = box27775_11_gram4_run32 := by decide +kernel

private theorem box27775_11_gram4_run : box27775_11_gram2_right.bind (run row27775Orientation.signs 51 0x706276a171806130a6b886a56395a165609465b364b3ba6360727062a67176206120a3b563956094b3847184708476b365b364b3b4536072706287a176a140818490a6b8ba8573b461946094b784b384708464b385938193b453864395439143904380435341) = box27775_11_gram4_run32 :=
  run_from_eq row27775Orientation.signs 32 19 0x706276a171806130a6b886a56395a165609465b364b3ba6360727062a67176206120a3b563956094b3847184708476b365b364b3b4536072706287a176a140818490a6b8ba8573b461946094b784b384708464b385938193b453864395439143904380435341 box27775_11_gram4_run0_eq (box27775_11_gram4_run32_eq)

def box27775_11_gram4 : Tree 12 := .close 51 0x706276a171806130a6b886a56395a165609465b364b3ba6360727062a67176206120a3b563956094b3847184708476b365b364b3b4536072706287a176a140818490a6b8ba8573b461946094b784b384708464b385938193b453864395439143904380435341
private theorem box27775_11_gram4_checked : box27775_11_gram4.checkToFrom row27775Orientation.signs (fun _ => false) box27775_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box27775_11_gram4_run (by decide +kernel)

def box27775_11_gram2 : Tree 12 := .split 39 0xb38464b3b453b384b4536453b38465b3b453b384b45387a1b3847184b4534381408153418490819391439043804387a143814081b7a5ba8575847384819391438043438185418490819391438043 3 4 (79148198379504) box27775_11_gram3 box27775_11_gram4
private theorem box27775_11_gram2_checked : box27775_11_gram2.checkToFrom row27775Orientation.signs (fun _ => false) box27775_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box27775_11_gram2_run box27775_11_gram2_left_eq box27775_11_gram2_right_eq box27775_11_gram3_checked box27775_11_gram4_checked

private def box27775_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_11_gram1_right.bind (run row27775Orientation.signs 7 0x87a1b7a5ba85758465b385935341))).map Grid.toRows)
private def box27775_11_gram5_run0 : Option (Grid 12) := box27775_11_gram5_run0Rows.map Grid.ofRows
private theorem box27775_11_gram5_run0_eq : (box27775_11_gram1_right.bind (run row27775Orientation.signs 7 0x87a1b7a5ba85758465b385935341)) = box27775_11_gram5_run0 := by decide +kernel

private theorem box27775_11_gram5_run : box27775_11_gram1_right.bind (run row27775Orientation.signs 7 0x87a1b7a5ba85758465b385935341) = box27775_11_gram5_run0 :=
  box27775_11_gram5_run0_eq

private def box27775_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_11_gram5_run0 0 0 3 4 (114880809662385) false).map Grid.toRows)
private def box27775_11_gram5_left : Option (Grid 12) := box27775_11_gram5_leftRows.map Grid.ofRows
private theorem box27775_11_gram5_left_eq : splitChild? row27775Orientation.signs box27775_11_gram5_run0 0 0 3 4 (114880809662385) false = box27775_11_gram5_left := by decide +kernel

private def box27775_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_11_gram5_run0 0 0 3 4 (114880809662385) true).map Grid.toRows)
private def box27775_11_gram5_right : Option (Grid 12) := box27775_11_gram5_rightRows.map Grid.ofRows
private theorem box27775_11_gram5_right_eq : splitChild? row27775Orientation.signs box27775_11_gram5_run0 0 0 3 4 (114880809662385) true = box27775_11_gram5_right := by decide +kernel

private def box27775_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_11_gram5_left.bind (run row27775Orientation.signs 18 0x40636072708476b373b4b78464b3b45387a1b384738484938193b4539143804353414031))).map Grid.toRows)
private def box27775_11_gram6_run0 : Option (Grid 12) := box27775_11_gram6_run0Rows.map Grid.ofRows
private theorem box27775_11_gram6_run0_eq : (box27775_11_gram5_left.bind (run row27775Orientation.signs 18 0x40636072708476b373b4b78464b3b45387a1b384738484938193b4539143804353414031)) = box27775_11_gram6_run0 := by decide +kernel

private theorem box27775_11_gram6_run : box27775_11_gram5_left.bind (run row27775Orientation.signs 18 0x40636072708476b373b4b78464b3b45387a1b384738484938193b4539143804353414031) = box27775_11_gram6_run0 :=
  box27775_11_gram6_run0_eq

def box27775_11_gram6 : Tree 12 := .close 18 0x40636072708476b373b4b78464b3b45387a1b384738484938193b4539143804353414031
private theorem box27775_11_gram6_checked : box27775_11_gram6.checkToFrom row27775Orientation.signs (fun _ => false) box27775_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box27775_11_gram6_run (by decide +kernel)

private def box27775_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_11_gram5_right.bind (run row27775Orientation.signs 32 0x10545063406364536053607276a1a6717620a1b5a69563956195ba85b1847184708465b3b453615360538043706287a176a195418541a6b8a6958695ba8561946094b384718465b3859384938193b4536453605395439143504353414031))).map Grid.toRows)
private def box27775_11_gram7_run0 : Option (Grid 12) := box27775_11_gram7_run0Rows.map Grid.ofRows
private theorem box27775_11_gram7_run0_eq : (box27775_11_gram5_right.bind (run row27775Orientation.signs 32 0x10545063406364536053607276a1a6717620a1b5a69563956195ba85b1847184708465b3b453615360538043706287a176a195418541a6b8a6958695ba8561946094b384718465b3859384938193b4536453605395439143504353414031)) = box27775_11_gram7_run0 := by decide +kernel

private def box27775_11_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_11_gram7_run0.bind (run row27775Orientation.signs 15 0x10545063406364536053607276a1a6717620a1b5a69563956195ba85b184))).map Grid.toRows)
private def box27775_11_gram7_run32 : Option (Grid 12) := box27775_11_gram7_run32Rows.map Grid.ofRows
private theorem box27775_11_gram7_run32_eq : (box27775_11_gram7_run0.bind (run row27775Orientation.signs 15 0x10545063406364536053607276a1a6717620a1b5a69563956195ba85b184)) = box27775_11_gram7_run32 := by decide +kernel

private theorem box27775_11_gram7_run : box27775_11_gram5_right.bind (run row27775Orientation.signs 47 0x10545063406364536053607276a1a6717620a1b5a69563956195ba85b1847184708465b3b453615360538043706287a176a195418541a6b8a6958695ba8561946094b384718465b3859384938193b4536453605395439143504353414031) = box27775_11_gram7_run32 :=
  run_from_eq row27775Orientation.signs 32 15 0x10545063406364536053607276a1a6717620a1b5a69563956195ba85b1847184708465b3b453615360538043706287a176a195418541a6b8a6958695ba8561946094b384718465b3859384938193b4536453605395439143504353414031 box27775_11_gram7_run0_eq (box27775_11_gram7_run32_eq)

def box27775_11_gram7 : Tree 12 := .close 47 0x10545063406364536053607276a1a6717620a1b5a69563956195ba85b1847184708465b3b453615360538043706287a176a195418541a6b8a6958695ba8561946094b384718465b3859384938193b4536453605395439143504353414031
private theorem box27775_11_gram7_checked : box27775_11_gram7.checkToFrom row27775Orientation.signs (fun _ => false) box27775_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box27775_11_gram7_run (by decide +kernel)

def box27775_11_gram5 : Tree 12 := .split 7 0x87a1b7a5ba85758465b385935341 3 4 (114880809662385) box27775_11_gram6 box27775_11_gram7
private theorem box27775_11_gram5_checked : box27775_11_gram5.checkToFrom row27775Orientation.signs (fun _ => false) box27775_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box27775_11_gram5_run box27775_11_gram5_left_eq box27775_11_gram5_right_eq box27775_11_gram6_checked box27775_11_gram7_checked

def box27775_11_gram1 : Tree 12 := .split 0 0x0 3 4 (95917200064975) box27775_11_gram2 box27775_11_gram5
private theorem box27775_11_gram1_checked : box27775_11_gram1.checkToFrom row27775Orientation.signs (fun _ => false) box27775_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27775_11_gram1_run box27775_11_gram1_left_eq box27775_11_gram1_right_eq box27775_11_gram2_checked box27775_11_gram5_checked

private theorem box27775_11_gram8_run : box27775_11_gram0_right.bind (run row27775Orientation.signs 0 0x0) = box27775_11_gram0_right :=
  run_from_zero row27775Orientation.signs 0 box27775_11_gram0_right

private def box27775_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_11_gram0_right 0 0 3 4 (171771638454617) false).map Grid.toRows)
private def box27775_11_gram8_left : Option (Grid 12) := box27775_11_gram8_leftRows.map Grid.ofRows
private theorem box27775_11_gram8_left_eq : splitChild? row27775Orientation.signs box27775_11_gram0_right 0 0 3 4 (171771638454617) false = box27775_11_gram8_left := by decide +kernel

private def box27775_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_11_gram0_right 0 0 3 4 (171771638454617) true).map Grid.toRows)
private def box27775_11_gram8_right : Option (Grid 12) := box27775_11_gram8_rightRows.map Grid.ofRows
private theorem box27775_11_gram8_right_eq : splitChild? row27775Orientation.signs box27775_11_gram0_right 0 0 3 4 (171771638454617) true = box27775_11_gram8_right := by decide +kernel

private def box27775_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_11_gram8_left.bind (run row27775Orientation.signs 12 0x87a173a8b7a5ba8575848593819391539143504353414031))).map Grid.toRows)
private def box27775_11_gram9_run0 : Option (Grid 12) := box27775_11_gram9_run0Rows.map Grid.ofRows
private theorem box27775_11_gram9_run0_eq : (box27775_11_gram8_left.bind (run row27775Orientation.signs 12 0x87a173a8b7a5ba8575848593819391539143504353414031)) = box27775_11_gram9_run0 := by decide +kernel

private theorem box27775_11_gram9_run : box27775_11_gram8_left.bind (run row27775Orientation.signs 12 0x87a173a8b7a5ba8575848593819391539143504353414031) = box27775_11_gram9_run0 :=
  box27775_11_gram9_run0_eq

private def box27775_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_11_gram9_run0 0 0 3 4 (152808028857206) false).map Grid.toRows)
private def box27775_11_gram9_left : Option (Grid 12) := box27775_11_gram9_leftRows.map Grid.ofRows
private theorem box27775_11_gram9_left_eq : splitChild? row27775Orientation.signs box27775_11_gram9_run0 0 0 3 4 (152808028857206) false = box27775_11_gram9_left := by decide +kernel

private def box27775_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_11_gram9_run0 0 0 3 4 (152808028857206) true).map Grid.toRows)
private def box27775_11_gram9_right : Option (Grid 12) := box27775_11_gram9_rightRows.map Grid.ofRows
private theorem box27775_11_gram9_right_eq : splitChild? row27775Orientation.signs box27775_11_gram9_run0 0 0 3 4 (152808028857206) true = box27775_11_gram9_right := by decide +kernel

private def box27775_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_11_gram9_left.bind (run row27775Orientation.signs 22 0x8074706287a1718476b36053804387a1b784b38473847184735465b384938193b45391435043534150414031))).map Grid.toRows)
private def box27775_11_gram10_run0 : Option (Grid 12) := box27775_11_gram10_run0Rows.map Grid.ofRows
private theorem box27775_11_gram10_run0_eq : (box27775_11_gram9_left.bind (run row27775Orientation.signs 22 0x8074706287a1718476b36053804387a1b784b38473847184735465b384938193b45391435043534150414031)) = box27775_11_gram10_run0 := by decide +kernel

private theorem box27775_11_gram10_run : box27775_11_gram9_left.bind (run row27775Orientation.signs 22 0x8074706287a1718476b36053804387a1b784b38473847184735465b384938193b45391435043534150414031) = box27775_11_gram10_run0 :=
  box27775_11_gram10_run0_eq

def box27775_11_gram10 : Tree 12 := .close 22 0x8074706287a1718476b36053804387a1b784b38473847184735465b384938193b45391435043534150414031
private theorem box27775_11_gram10_checked : box27775_11_gram10.checkToFrom row27775Orientation.signs (fun _ => false) box27775_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box27775_11_gram10_run (by decide +kernel)

private def box27775_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_11_gram9_right.bind (run row27775Orientation.signs 26 0x706276a1a6b8a6958695a1956095ba857184705485936153905387a19540758465b3859384938193905395439143534150414031))).map Grid.toRows)
private def box27775_11_gram11_run0 : Option (Grid 12) := box27775_11_gram11_run0Rows.map Grid.ofRows
private theorem box27775_11_gram11_run0_eq : (box27775_11_gram9_right.bind (run row27775Orientation.signs 26 0x706276a1a6b8a6958695a1956095ba857184705485936153905387a19540758465b3859384938193905395439143534150414031)) = box27775_11_gram11_run0 := by decide +kernel

private theorem box27775_11_gram11_run : box27775_11_gram9_right.bind (run row27775Orientation.signs 26 0x706276a1a6b8a6958695a1956095ba857184705485936153905387a19540758465b3859384938193905395439143534150414031) = box27775_11_gram11_run0 :=
  box27775_11_gram11_run0_eq

def box27775_11_gram11 : Tree 12 := .close 26 0x706276a1a6b8a6958695a1956095ba857184705485936153905387a19540758465b3859384938193905395439143534150414031
private theorem box27775_11_gram11_checked : box27775_11_gram11.checkToFrom row27775Orientation.signs (fun _ => false) box27775_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box27775_11_gram11_run (by decide +kernel)

def box27775_11_gram9 : Tree 12 := .split 12 0x87a173a8b7a5ba8575848593819391539143504353414031 3 4 (152808028857206) box27775_11_gram10 box27775_11_gram11
private theorem box27775_11_gram9_checked : box27775_11_gram9.checkToFrom row27775Orientation.signs (fun _ => false) box27775_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box27775_11_gram9_run box27775_11_gram9_left_eq box27775_11_gram9_right_eq box27775_11_gram10_checked box27775_11_gram11_checked

private def box27775_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_11_gram8_right.bind (run row27775Orientation.signs 32 0xb398639565b3b953b398639565b3b953b950b398b953b053b398b9506150954075848593b05390539540b0848093b063905360535031a6b88695ba8565b385935043534180414031))).map Grid.toRows)
private def box27775_11_gram12_run0 : Option (Grid 12) := box27775_11_gram12_run0Rows.map Grid.ofRows
private theorem box27775_11_gram12_run0_eq : (box27775_11_gram8_right.bind (run row27775Orientation.signs 32 0xb398639565b3b953b398639565b3b953b950b398b953b053b398b9506150954075848593b05390539540b0848093b063905360535031a6b88695ba8565b385935043534180414031)) = box27775_11_gram12_run0 := by decide +kernel

private def box27775_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_11_gram12_run0.bind (run row27775Orientation.signs 4 0xb398639565b3b953))).map Grid.toRows)
private def box27775_11_gram12_run32 : Option (Grid 12) := box27775_11_gram12_run32Rows.map Grid.ofRows
private theorem box27775_11_gram12_run32_eq : (box27775_11_gram12_run0.bind (run row27775Orientation.signs 4 0xb398639565b3b953)) = box27775_11_gram12_run32 := by decide +kernel

private theorem box27775_11_gram12_run : box27775_11_gram8_right.bind (run row27775Orientation.signs 36 0xb398639565b3b953b398639565b3b953b950b398b953b053b398b9506150954075848593b05390539540b0848093b063905360535031a6b88695ba8565b385935043534180414031) = box27775_11_gram12_run32 :=
  run_from_eq row27775Orientation.signs 32 4 0xb398639565b3b953b398639565b3b953b950b398b953b053b398b9506150954075848593b05390539540b0848093b063905360535031a6b88695ba8565b385935043534180414031 box27775_11_gram12_run0_eq (box27775_11_gram12_run32_eq)

private def box27775_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_11_gram12_run32 0 0 3 4 (190735248052028) false).map Grid.toRows)
private def box27775_11_gram12_left : Option (Grid 12) := box27775_11_gram12_leftRows.map Grid.ofRows
private theorem box27775_11_gram12_left_eq : splitChild? row27775Orientation.signs box27775_11_gram12_run32 0 0 3 4 (190735248052028) false = box27775_11_gram12_left := by decide +kernel

private def box27775_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_11_gram12_run32 0 0 3 4 (190735248052028) true).map Grid.toRows)
private def box27775_11_gram12_right : Option (Grid 12) := box27775_11_gram12_rightRows.map Grid.ofRows
private theorem box27775_11_gram12_right_eq : splitChild? row27775Orientation.signs box27775_11_gram12_run32 0 0 3 4 (190735248052028) true = box27775_11_gram12_right := by decide +kernel

private def box27775_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_11_gram12_left.bind (run row27775Orientation.signs 22 0x70547563706276a1a67176207320a695a195619560957354705465b391536153905360539143534150414031))).map Grid.toRows)
private def box27775_11_gram13_run0 : Option (Grid 12) := box27775_11_gram13_run0Rows.map Grid.ofRows
private theorem box27775_11_gram13_run0_eq : (box27775_11_gram12_left.bind (run row27775Orientation.signs 22 0x70547563706276a1a67176207320a695a195619560957354705465b391536153905360539143534150414031)) = box27775_11_gram13_run0 := by decide +kernel

private theorem box27775_11_gram13_run : box27775_11_gram12_left.bind (run row27775Orientation.signs 22 0x70547563706276a1a67176207320a695a195619560957354705465b391536153905360539143534150414031) = box27775_11_gram13_run0 :=
  box27775_11_gram13_run0_eq

def box27775_11_gram13 : Tree 12 := .close 22 0x70547563706276a1a67176207320a695a195619560957354705465b391536153905360539143534150414031
private theorem box27775_11_gram13_checked : box27775_11_gram13.checkToFrom row27775Orientation.signs (fun _ => false) box27775_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box27775_11_gram13_run (by decide +kernel)

private def box27775_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_11_gram12_right.bind (run row27775Orientation.signs 23 0x706276a1a671762061a9a695a1956095705465b395409140a9b8b398ba85758485938493b9539143534150414031))).map Grid.toRows)
private def box27775_11_gram14_run0 : Option (Grid 12) := box27775_11_gram14_run0Rows.map Grid.ofRows
private theorem box27775_11_gram14_run0_eq : (box27775_11_gram12_right.bind (run row27775Orientation.signs 23 0x706276a1a671762061a9a695a1956095705465b395409140a9b8b398ba85758485938493b9539143534150414031)) = box27775_11_gram14_run0 := by decide +kernel

private theorem box27775_11_gram14_run : box27775_11_gram12_right.bind (run row27775Orientation.signs 23 0x706276a1a671762061a9a695a1956095705465b395409140a9b8b398ba85758485938493b9539143534150414031) = box27775_11_gram14_run0 :=
  box27775_11_gram14_run0_eq

def box27775_11_gram14 : Tree 12 := .close 23 0x706276a1a671762061a9a695a1956095705465b395409140a9b8b398ba85758485938493b9539143534150414031
private theorem box27775_11_gram14_checked : box27775_11_gram14.checkToFrom row27775Orientation.signs (fun _ => false) box27775_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box27775_11_gram14_run (by decide +kernel)

def box27775_11_gram12 : Tree 12 := .split 36 0xb398639565b3b953b398639565b3b953b950b398b953b053b398b9506150954075848593b05390539540b0848093b063905360535031a6b88695ba8565b385935043534180414031 3 4 (190735248052028) box27775_11_gram13 box27775_11_gram14
private theorem box27775_11_gram12_checked : box27775_11_gram12.checkToFrom row27775Orientation.signs (fun _ => false) box27775_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box27775_11_gram12_run box27775_11_gram12_left_eq box27775_11_gram12_right_eq box27775_11_gram13_checked box27775_11_gram14_checked

def box27775_11_gram8 : Tree 12 := .split 0 0x0 3 4 (171771638454617) box27775_11_gram9 box27775_11_gram12
private theorem box27775_11_gram8_checked : box27775_11_gram8.checkToFrom row27775Orientation.signs (fun _ => false) box27775_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27775_11_gram8_run box27775_11_gram8_left_eq box27775_11_gram8_right_eq box27775_11_gram9_checked box27775_11_gram12_checked

def box27775_11_gram0 : Tree 12 := .split 2 0x65938741 3 4 (133844419259796) box27775_11_gram1 box27775_11_gram8
private theorem box27775_11_gram0_checked : box27775_11_gram0.checkToFrom row27775Orientation.signs (fun _ => false) box27775_11_start = true :=
  Tree.checkToFrom_split_eq box27775_11_gram0_run box27775_11_gram0_left_eq box27775_11_gram0_right_eq box27775_11_gram1_checked box27775_11_gram8_checked

def box27775_11 : CoherenceTree 12 := .box box27775_11_gram0

theorem box27775_11_checked : box27775_11.withAngles row27775Pattern row27775Orientation.signs row27775Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27775Pattern) (s := row27775Orientation.signs) (cuts := row27775Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27775_11_gram0)
    box27775_11_start_eq box27775_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
