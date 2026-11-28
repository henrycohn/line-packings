module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13175 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13175_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13175Pattern row13175Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box13175_5_start : Option (Grid 12) := box13175_5_startRows.map Grid.ofRows
private theorem box13175_5_start_eq : (some (angleStart row13175Pattern row13175Cuts (205635062673177, 206004498580110))) = box13175_5_start := by decide +kernel

private def box13175_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_5_start.bind (run row13175Orientation.signs 7 0x9083213043b993b853b851a73270))).map Grid.toRows)
private def box13175_5_gram0_run0 : Option (Grid 12) := box13175_5_gram0_run0Rows.map Grid.ofRows
private theorem box13175_5_gram0_run0_eq : (box13175_5_start.bind (run row13175Orientation.signs 7 0x9083213043b993b853b851a73270)) = box13175_5_gram0_run0 := by decide +kernel

private theorem box13175_5_gram0_run : box13175_5_start.bind (run row13175Orientation.signs 7 0x9083213043b993b853b851a73270) = box13175_5_gram0_run0 :=
  box13175_5_gram0_run0_eq

private def box13175_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_5_gram0_run0 0 0 4 7 (-117183125769715) false).map Grid.toRows)
private def box13175_5_gram0_left : Option (Grid 12) := box13175_5_gram0_leftRows.map Grid.ofRows
private theorem box13175_5_gram0_left_eq : splitChild? row13175Orientation.signs box13175_5_gram0_run0 0 0 4 7 (-117183125769715) false = box13175_5_gram0_left := by decide +kernel

private def box13175_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_5_gram0_run0 0 0 4 7 (-117183125769715) true).map Grid.toRows)
private def box13175_5_gram0_right : Option (Grid 12) := box13175_5_gram0_rightRows.map Grid.ofRows
private theorem box13175_5_gram0_right_eq : splitChild? row13175Orientation.signs box13175_5_gram0_run0 0 0 4 7 (-117183125769715) true = box13175_5_gram0_right := by decide +kernel

private def box13175_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_5_gram0_left.bind (run row13175Orientation.signs 4 0x75b454b774b554b7))).map Grid.toRows)
private def box13175_5_gram1_run0 : Option (Grid 12) := box13175_5_gram1_run0Rows.map Grid.ofRows
private theorem box13175_5_gram1_run0_eq : (box13175_5_gram0_left.bind (run row13175Orientation.signs 4 0x75b454b774b554b7)) = box13175_5_gram1_run0 := by decide +kernel

private theorem box13175_5_gram1_run : box13175_5_gram0_left.bind (run row13175Orientation.signs 4 0x75b454b774b554b7) = box13175_5_gram1_run0 :=
  box13175_5_gram1_run0_eq

def box13175_5_gram1 : Tree 12 := .close 4 0x75b454b774b554b7
private theorem box13175_5_gram1_checked : box13175_5_gram1.checkToFrom row13175Orientation.signs (fun _ => false) box13175_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box13175_5_gram1_run (by decide +kernel)

private def box13175_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_5_gram0_right.bind (run row13175Orientation.signs 6 0x74a5ba7454b774a554a797b4))).map Grid.toRows)
private def box13175_5_gram2_run0 : Option (Grid 12) := box13175_5_gram2_run0Rows.map Grid.ofRows
private theorem box13175_5_gram2_run0_eq : (box13175_5_gram0_right.bind (run row13175Orientation.signs 6 0x74a5ba7454b774a554a797b4)) = box13175_5_gram2_run0 := by decide +kernel

private theorem box13175_5_gram2_run : box13175_5_gram0_right.bind (run row13175Orientation.signs 6 0x74a5ba7454b774a554a797b4) = box13175_5_gram2_run0 :=
  box13175_5_gram2_run0_eq

private def box13175_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_5_gram2_run0 0 0 3 4 (87172145310032) false).map Grid.toRows)
private def box13175_5_gram2_left : Option (Grid 12) := box13175_5_gram2_leftRows.map Grid.ofRows
private theorem box13175_5_gram2_left_eq : splitChild? row13175Orientation.signs box13175_5_gram2_run0 0 0 3 4 (87172145310032) false = box13175_5_gram2_left := by decide +kernel

private def box13175_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_5_gram2_run0 0 0 3 4 (87172145310032) true).map Grid.toRows)
private def box13175_5_gram2_right : Option (Grid 12) := box13175_5_gram2_rightRows.map Grid.ofRows
private theorem box13175_5_gram2_right_eq : splitChild? row13175Orientation.signs box13175_5_gram2_run0 0 0 3 4 (87172145310032) true = box13175_5_gram2_right := by decide +kernel

private def box13175_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_5_gram2_left.bind (run row13175Orientation.signs 1 0x4031))).map Grid.toRows)
private def box13175_5_gram3_run0 : Option (Grid 12) := box13175_5_gram3_run0Rows.map Grid.ofRows
private theorem box13175_5_gram3_run0_eq : (box13175_5_gram2_left.bind (run row13175Orientation.signs 1 0x4031)) = box13175_5_gram3_run0 := by decide +kernel

private theorem box13175_5_gram3_run : box13175_5_gram2_left.bind (run row13175Orientation.signs 1 0x4031) = box13175_5_gram3_run0 :=
  box13175_5_gram3_run0_eq

private def box13175_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_5_gram3_run0 0 0 4 7 (-78783892374805) false).map Grid.toRows)
private def box13175_5_gram3_left : Option (Grid 12) := box13175_5_gram3_leftRows.map Grid.ofRows
private theorem box13175_5_gram3_left_eq : splitChild? row13175Orientation.signs box13175_5_gram3_run0 0 0 4 7 (-78783892374805) false = box13175_5_gram3_left := by decide +kernel

private def box13175_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_5_gram3_run0 0 0 4 7 (-78783892374805) true).map Grid.toRows)
private def box13175_5_gram3_right : Option (Grid 12) := box13175_5_gram3_rightRows.map Grid.ofRows
private theorem box13175_5_gram3_right_eq : splitChild? row13175Orientation.signs box13175_5_gram3_run0 0 0 4 7 (-78783892374805) true = box13175_5_gram3_right := by decide +kernel

private def box13175_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_5_gram3_left.bind (run row13175Orientation.signs 1 0x54b7))).map Grid.toRows)
private def box13175_5_gram4_run0 : Option (Grid 12) := box13175_5_gram4_run0Rows.map Grid.ofRows
private theorem box13175_5_gram4_run0_eq : (box13175_5_gram3_left.bind (run row13175Orientation.signs 1 0x54b7)) = box13175_5_gram4_run0 := by decide +kernel

private theorem box13175_5_gram4_run : box13175_5_gram3_left.bind (run row13175Orientation.signs 1 0x54b7) = box13175_5_gram4_run0 :=
  box13175_5_gram4_run0_eq

private def box13175_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_5_gram4_run0 0 0 3 4 (53077849773859) false).map Grid.toRows)
private def box13175_5_gram4_left : Option (Grid 12) := box13175_5_gram4_leftRows.map Grid.ofRows
private theorem box13175_5_gram4_left_eq : splitChild? row13175Orientation.signs box13175_5_gram4_run0 0 0 3 4 (53077849773859) false = box13175_5_gram4_left := by decide +kernel

private def box13175_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_5_gram4_run0 0 0 3 4 (53077849773859) true).map Grid.toRows)
private def box13175_5_gram4_right : Option (Grid 12) := box13175_5_gram4_rightRows.map Grid.ofRows
private theorem box13175_5_gram4_right_eq : splitChild? row13175Orientation.signs box13175_5_gram4_run0 0 0 3 4 (53077849773859) true = box13175_5_gram4_right := by decide +kernel

private def box13175_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_5_gram4_left.bind (run row13175Orientation.signs 12 0x93b897b451b4a3547054b183b94381435043537484b34031))).map Grid.toRows)
private def box13175_5_gram5_run0 : Option (Grid 12) := box13175_5_gram5_run0Rows.map Grid.ofRows
private theorem box13175_5_gram5_run0_eq : (box13175_5_gram4_left.bind (run row13175Orientation.signs 12 0x93b897b451b4a3547054b183b94381435043537484b34031)) = box13175_5_gram5_run0 := by decide +kernel

private theorem box13175_5_gram5_run : box13175_5_gram4_left.bind (run row13175Orientation.signs 12 0x93b897b451b4a3547054b183b94381435043537484b34031) = box13175_5_gram5_run0 :=
  box13175_5_gram5_run0_eq

private def box13175_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_5_gram5_run0 0 0 4 7 (-97983509072260) false).map Grid.toRows)
private def box13175_5_gram5_left : Option (Grid 12) := box13175_5_gram5_leftRows.map Grid.ofRows
private theorem box13175_5_gram5_left_eq : splitChild? row13175Orientation.signs box13175_5_gram5_run0 0 0 4 7 (-97983509072260) false = box13175_5_gram5_left := by decide +kernel

private def box13175_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_5_gram5_run0 0 0 4 7 (-97983509072260) true).map Grid.toRows)
private def box13175_5_gram5_right : Option (Grid 12) := box13175_5_gram5_rightRows.map Grid.ofRows
private theorem box13175_5_gram5_right_eq : splitChild? row13175Orientation.signs box13175_5_gram5_run0 0 0 4 7 (-97983509072260) true = box13175_5_gram5_right := by decide +kernel

private def box13175_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_5_gram5_left.bind (run row13175Orientation.signs 28 0xa9629271a2512130329792a6a974517497439143a271327093b8a9b754b7a27674b5a1b4b183b9439743a5b754b7b3a7b1a7a3b4a1b4ba74))).map Grid.toRows)
private def box13175_5_gram6_run0 : Option (Grid 12) := box13175_5_gram6_run0Rows.map Grid.ofRows
private theorem box13175_5_gram6_run0_eq : (box13175_5_gram5_left.bind (run row13175Orientation.signs 28 0xa9629271a2512130329792a6a974517497439143a271327093b8a9b754b7a27674b5a1b4b183b9439743a5b754b7b3a7b1a7a3b4a1b4ba74)) = box13175_5_gram6_run0 := by decide +kernel

private theorem box13175_5_gram6_run : box13175_5_gram5_left.bind (run row13175Orientation.signs 28 0xa9629271a2512130329792a6a974517497439143a271327093b8a9b754b7a27674b5a1b4b183b9439743a5b754b7b3a7b1a7a3b4a1b4ba74) = box13175_5_gram6_run0 :=
  box13175_5_gram6_run0_eq

def box13175_5_gram6 : Tree 12 := .close 28 0xa9629271a2512130329792a6a974517497439143a271327093b8a9b754b7a27674b5a1b4b183b9439743a5b754b7b3a7b1a7a3b4a1b4ba74
private theorem box13175_5_gram6_checked : box13175_5_gram6.checkToFrom row13175Orientation.signs (fun _ => false) box13175_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box13175_5_gram6_run (by decide +kernel)

private def box13175_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_5_gram5_right.bind (run row13175Orientation.signs 32 0x207472544293709390729052407142512130321093b8329792a642a6a276a9859785b8755174a8738753b9439543704392714071a251217093b8a5b754b7b3a76497a1b4ba74a3745374b174517497437043))).map Grid.toRows)
private def box13175_5_gram7_run0 : Option (Grid 12) := box13175_5_gram7_run0Rows.map Grid.ofRows
private theorem box13175_5_gram7_run0_eq : (box13175_5_gram5_right.bind (run row13175Orientation.signs 32 0x207472544293709390729052407142512130321093b8329792a642a6a276a9859785b8755174a8738753b9439543704392714071a251217093b8a5b754b7b3a76497a1b4ba74a3745374b174517497437043)) = box13175_5_gram7_run0 := by decide +kernel

private def box13175_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_5_gram7_run0.bind (run row13175Orientation.signs 9 0x207472544293709390729052407142512130))).map Grid.toRows)
private def box13175_5_gram7_run32 : Option (Grid 12) := box13175_5_gram7_run32Rows.map Grid.ofRows
private theorem box13175_5_gram7_run32_eq : (box13175_5_gram7_run0.bind (run row13175Orientation.signs 9 0x207472544293709390729052407142512130)) = box13175_5_gram7_run32 := by decide +kernel

private theorem box13175_5_gram7_run : box13175_5_gram5_right.bind (run row13175Orientation.signs 41 0x207472544293709390729052407142512130321093b8329792a642a6a276a9859785b8755174a8738753b9439543704392714071a251217093b8a5b754b7b3a76497a1b4ba74a3745374b174517497437043) = box13175_5_gram7_run32 :=
  run_from_eq row13175Orientation.signs 32 9 0x207472544293709390729052407142512130321093b8329792a642a6a276a9859785b8755174a8738753b9439543704392714071a251217093b8a5b754b7b3a76497a1b4ba74a3745374b174517497437043 box13175_5_gram7_run0_eq (box13175_5_gram7_run32_eq)

def box13175_5_gram7 : Tree 12 := .close 41 0x207472544293709390729052407142512130321093b8329792a642a6a276a9859785b8755174a8738753b9439543704392714071a251217093b8a5b754b7b3a76497a1b4ba74a3745374b174517497437043
private theorem box13175_5_gram7_checked : box13175_5_gram7.checkToFrom row13175Orientation.signs (fun _ => false) box13175_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box13175_5_gram7_run (by decide +kernel)

def box13175_5_gram5 : Tree 12 := .split 12 0x93b897b451b4a3547054b183b94381435043537484b34031 4 7 (-97983509072260) box13175_5_gram6 box13175_5_gram7
private theorem box13175_5_gram5_checked : box13175_5_gram5.checkToFrom row13175Orientation.signs (fun _ => false) box13175_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box13175_5_gram5_run box13175_5_gram5_left_eq box13175_5_gram5_right_eq box13175_5_gram6_checked box13175_5_gram7_checked

private def box13175_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_5_gram4_right.bind (run row13175Orientation.signs 14 0x97a43270a94053405140a0547054b1939143904370435043a0414031))).map Grid.toRows)
private def box13175_5_gram8_run0 : Option (Grid 12) := box13175_5_gram8_run0Rows.map Grid.ofRows
private theorem box13175_5_gram8_run0_eq : (box13175_5_gram4_right.bind (run row13175Orientation.signs 14 0x97a43270a94053405140a0547054b1939143904370435043a0414031)) = box13175_5_gram8_run0 := by decide +kernel

private theorem box13175_5_gram8_run : box13175_5_gram4_right.bind (run row13175Orientation.signs 14 0x97a43270a94053405140a0547054b1939143904370435043a0414031) = box13175_5_gram8_run0 :=
  box13175_5_gram8_run0_eq

private def box13175_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_5_gram8_run0 0 0 4 7 (-97983509072260) false).map Grid.toRows)
private def box13175_5_gram8_left : Option (Grid 12) := box13175_5_gram8_leftRows.map Grid.ofRows
private theorem box13175_5_gram8_left_eq : splitChild? row13175Orientation.signs box13175_5_gram8_run0 0 0 4 7 (-97983509072260) false = box13175_5_gram8_left := by decide +kernel

private def box13175_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_5_gram8_run0 0 0 4 7 (-97983509072260) true).map Grid.toRows)
private def box13175_5_gram8_right : Option (Grid 12) := box13175_5_gram8_rightRows.map Grid.ofRows
private theorem box13175_5_gram8_right_eq : splitChild? row13175Orientation.signs box13175_5_gram8_run0 0 0 4 7 (-97983509072260) true = box13175_5_gram8_right := by decide +kernel

private def box13175_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_5_gram8_left.bind (run row13175Orientation.signs 14 0x31203297219792a697a4a974a27193b8a9b7a1b4b9a4ba74b1749743))).map Grid.toRows)
private def box13175_5_gram9_run0 : Option (Grid 12) := box13175_5_gram9_run0Rows.map Grid.ofRows
private theorem box13175_5_gram9_run0_eq : (box13175_5_gram8_left.bind (run row13175Orientation.signs 14 0x31203297219792a697a4a974a27193b8a9b7a1b4b9a4ba74b1749743)) = box13175_5_gram9_run0 := by decide +kernel

private theorem box13175_5_gram9_run : box13175_5_gram8_left.bind (run row13175Orientation.signs 14 0x31203297219792a697a4a974a27193b8a9b7a1b4b9a4ba74b1749743) = box13175_5_gram9_run0 :=
  box13175_5_gram9_run0_eq

def box13175_5_gram9 : Tree 12 := .close 14 0x31203297219792a697a4a974a27193b8a9b7a1b4b9a4ba74b1749743
private theorem box13175_5_gram9_checked : box13175_5_gram9.checkToFrom row13175Orientation.signs (fun _ => false) box13175_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box13175_5_gram9_run (by decide +kernel)

private def box13175_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_5_gram8_right.bind (run row13175Orientation.signs 32 0xa052a5425042a251423121303210a29642a521a5a254a154a0544293924351a25042a97132402130321042a7a29621a597a49174a154a9b39743914392714270213093b8b3a7a29697a4a3945174a3545043a97192714271425132702130a5b754b7a1b497a4ba745374b1749174517497437043))).map Grid.toRows)
private def box13175_5_gram10_run0 : Option (Grid 12) := box13175_5_gram10_run0Rows.map Grid.ofRows
private theorem box13175_5_gram10_run0_eq : (box13175_5_gram8_right.bind (run row13175Orientation.signs 32 0xa052a5425042a251423121303210a29642a521a5a254a154a0544293924351a25042a97132402130321042a7a29621a597a49174a154a9b39743914392714270213093b8b3a7a29697a4a3945174a3545043a97192714271425132702130a5b754b7a1b497a4ba745374b1749174517497437043)) = box13175_5_gram10_run0 := by decide +kernel

private def box13175_5_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_5_gram10_run0.bind (run row13175Orientation.signs 26 0xa052a5425042a251423121303210a29642a521a5a254a154a0544293924351a25042a97132402130321042a7a29621a597a49174))).map Grid.toRows)
private def box13175_5_gram10_run32 : Option (Grid 12) := box13175_5_gram10_run32Rows.map Grid.ofRows
private theorem box13175_5_gram10_run32_eq : (box13175_5_gram10_run0.bind (run row13175Orientation.signs 26 0xa052a5425042a251423121303210a29642a521a5a254a154a0544293924351a25042a97132402130321042a7a29621a597a49174)) = box13175_5_gram10_run32 := by decide +kernel

private theorem box13175_5_gram10_run : box13175_5_gram8_right.bind (run row13175Orientation.signs 58 0xa052a5425042a251423121303210a29642a521a5a254a154a0544293924351a25042a97132402130321042a7a29621a597a49174a154a9b39743914392714270213093b8b3a7a29697a4a3945174a3545043a97192714271425132702130a5b754b7a1b497a4ba745374b1749174517497437043) = box13175_5_gram10_run32 :=
  run_from_eq row13175Orientation.signs 32 26 0xa052a5425042a251423121303210a29642a521a5a254a154a0544293924351a25042a97132402130321042a7a29621a597a49174a154a9b39743914392714270213093b8b3a7a29697a4a3945174a3545043a97192714271425132702130a5b754b7a1b497a4ba745374b1749174517497437043 box13175_5_gram10_run0_eq (box13175_5_gram10_run32_eq)

def box13175_5_gram10 : Tree 12 := .close 58 0xa052a5425042a251423121303210a29642a521a5a254a154a0544293924351a25042a97132402130321042a7a29621a597a49174a154a9b39743914392714270213093b8b3a7a29697a4a3945174a3545043a97192714271425132702130a5b754b7a1b497a4ba745374b1749174517497437043
private theorem box13175_5_gram10_checked : box13175_5_gram10.checkToFrom row13175Orientation.signs (fun _ => false) box13175_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box13175_5_gram10_run (by decide +kernel)

def box13175_5_gram8 : Tree 12 := .split 14 0x97a43270a94053405140a0547054b1939143904370435043a0414031 4 7 (-97983509072260) box13175_5_gram9 box13175_5_gram10
private theorem box13175_5_gram8_checked : box13175_5_gram8.checkToFrom row13175Orientation.signs (fun _ => false) box13175_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box13175_5_gram8_run box13175_5_gram8_left_eq box13175_5_gram8_right_eq box13175_5_gram9_checked box13175_5_gram10_checked

def box13175_5_gram4 : Tree 12 := .split 1 0x54b7 3 4 (53077849773859) box13175_5_gram5 box13175_5_gram8
private theorem box13175_5_gram4_checked : box13175_5_gram4.checkToFrom row13175Orientation.signs (fun _ => false) box13175_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box13175_5_gram4_run box13175_5_gram4_left_eq box13175_5_gram4_right_eq box13175_5_gram5_checked box13175_5_gram8_checked

private def box13175_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_5_gram3_right.bind (run row13175Orientation.signs 21 0x9785b875a87570548753954342714251a5b7a8b5a1b4ba745374b174517474a551b4a5b754a7b1a7ba74))).map Grid.toRows)
private def box13175_5_gram11_run0 : Option (Grid 12) := box13175_5_gram11_run0Rows.map Grid.ofRows
private theorem box13175_5_gram11_run0_eq : (box13175_5_gram3_right.bind (run row13175Orientation.signs 21 0x9785b875a87570548753954342714251a5b7a8b5a1b4ba745374b174517474a551b4a5b754a7b1a7ba74)) = box13175_5_gram11_run0 := by decide +kernel

private theorem box13175_5_gram11_run : box13175_5_gram3_right.bind (run row13175Orientation.signs 21 0x9785b875a87570548753954342714251a5b7a8b5a1b4ba745374b174517474a551b4a5b754a7b1a7ba74) = box13175_5_gram11_run0 :=
  box13175_5_gram11_run0_eq

private def box13175_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_5_gram11_run0 0 0 3 4 (53077849773859) false).map Grid.toRows)
private def box13175_5_gram11_left : Option (Grid 12) := box13175_5_gram11_leftRows.map Grid.ofRows
private theorem box13175_5_gram11_left_eq : splitChild? row13175Orientation.signs box13175_5_gram11_run0 0 0 3 4 (53077849773859) false = box13175_5_gram11_left := by decide +kernel

private def box13175_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_5_gram11_run0 0 0 3 4 (53077849773859) true).map Grid.toRows)
private def box13175_5_gram11_right : Option (Grid 12) := box13175_5_gram11_rightRows.map Grid.ofRows
private theorem box13175_5_gram11_right_eq : splitChild? row13175Orientation.signs box13175_5_gram11_run0 0 0 3 4 (53077849773859) true = box13175_5_gram11_right := by decide +kernel

private def box13175_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_5_gram11_left.bind (run row13175Orientation.signs 13 0xa296a985a87395439271a25121709174a3549743514370434031))).map Grid.toRows)
private def box13175_5_gram12_run0 : Option (Grid 12) := box13175_5_gram12_run0Rows.map Grid.ofRows
private theorem box13175_5_gram12_run0_eq : (box13175_5_gram11_left.bind (run row13175Orientation.signs 13 0xa296a985a87395439271a25121709174a3549743514370434031)) = box13175_5_gram12_run0 := by decide +kernel

private theorem box13175_5_gram12_run : box13175_5_gram11_left.bind (run row13175Orientation.signs 13 0xa296a985a87395439271a25121709174a3549743514370434031) = box13175_5_gram12_run0 :=
  box13175_5_gram12_run0_eq

def box13175_5_gram12 : Tree 12 := .close 13 0xa296a985a87395439271a25121709174a3549743514370434031
private theorem box13175_5_gram12_checked : box13175_5_gram12.checkToFrom row13175Orientation.signs (fun _ => false) box13175_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box13175_5_gram12_run (by decide +kernel)

private def box13175_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_5_gram11_right.bind (run row13175Orientation.signs 27 0x321032b993b8b3a7219792a6a9859785a394a354b254a873875395439143a2514270217093b8b3a7a9855374a3549743954370434031))).map Grid.toRows)
private def box13175_5_gram13_run0 : Option (Grid 12) := box13175_5_gram13_run0Rows.map Grid.ofRows
private theorem box13175_5_gram13_run0_eq : (box13175_5_gram11_right.bind (run row13175Orientation.signs 27 0x321032b993b8b3a7219792a6a9859785a394a354b254a873875395439143a2514270217093b8b3a7a9855374a3549743954370434031)) = box13175_5_gram13_run0 := by decide +kernel

private theorem box13175_5_gram13_run : box13175_5_gram11_right.bind (run row13175Orientation.signs 27 0x321032b993b8b3a7219792a6a9859785a394a354b254a873875395439143a2514270217093b8b3a7a9855374a3549743954370434031) = box13175_5_gram13_run0 :=
  box13175_5_gram13_run0_eq

def box13175_5_gram13 : Tree 12 := .close 27 0x321032b993b8b3a7219792a6a9859785a394a354b254a873875395439143a2514270217093b8b3a7a9855374a3549743954370434031
private theorem box13175_5_gram13_checked : box13175_5_gram13.checkToFrom row13175Orientation.signs (fun _ => false) box13175_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box13175_5_gram13_run (by decide +kernel)

def box13175_5_gram11 : Tree 12 := .split 21 0x9785b875a87570548753954342714251a5b7a8b5a1b4ba745374b174517474a551b4a5b754a7b1a7ba74 3 4 (53077849773859) box13175_5_gram12 box13175_5_gram13
private theorem box13175_5_gram11_checked : box13175_5_gram11.checkToFrom row13175Orientation.signs (fun _ => false) box13175_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box13175_5_gram11_run box13175_5_gram11_left_eq box13175_5_gram11_right_eq box13175_5_gram12_checked box13175_5_gram13_checked

def box13175_5_gram3 : Tree 12 := .split 1 0x4031 4 7 (-78783892374805) box13175_5_gram4 box13175_5_gram11
private theorem box13175_5_gram3_checked : box13175_5_gram3.checkToFrom row13175Orientation.signs (fun _ => false) box13175_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box13175_5_gram3_run box13175_5_gram3_left_eq box13175_5_gram3_right_eq box13175_5_gram4_checked box13175_5_gram11_checked

private def box13175_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_5_gram2_right.bind (run row13175Orientation.signs 32 0xb154b14354a251a242315140a23021304310321042a721a7a296a1b4a0b4a394b143b043504392314031a9403240b14021304310421042a6a296a0b49143b0439043927140313270a9404310a0b4b094b19397439143b04390437043403143104031))).map Grid.toRows)
private def box13175_5_gram14_run0 : Option (Grid 12) := box13175_5_gram14_run0Rows.map Grid.ofRows
private theorem box13175_5_gram14_run0_eq : (box13175_5_gram2_right.bind (run row13175Orientation.signs 32 0xb154b14354a251a242315140a23021304310321042a721a7a296a1b4a0b4a394b143b043504392314031a9403240b14021304310421042a6a296a0b49143b0439043927140313270a9404310a0b4b094b19397439143b04390437043403143104031)) = box13175_5_gram14_run0 := by decide +kernel

private def box13175_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_5_gram14_run0.bind (run row13175Orientation.signs 17 0xb154b14354a251a242315140a23021304310321042a721a7a296a1b4a0b4a394b143))).map Grid.toRows)
private def box13175_5_gram14_run32 : Option (Grid 12) := box13175_5_gram14_run32Rows.map Grid.ofRows
private theorem box13175_5_gram14_run32_eq : (box13175_5_gram14_run0.bind (run row13175Orientation.signs 17 0xb154b14354a251a242315140a23021304310321042a721a7a296a1b4a0b4a394b143)) = box13175_5_gram14_run32 := by decide +kernel

private theorem box13175_5_gram14_run : box13175_5_gram2_right.bind (run row13175Orientation.signs 49 0xb154b14354a251a242315140a23021304310321042a721a7a296a1b4a0b4a394b143b043504392314031a9403240b14021304310421042a6a296a0b49143b0439043927140313270a9404310a0b4b094b19397439143b04390437043403143104031) = box13175_5_gram14_run32 :=
  run_from_eq row13175Orientation.signs 32 17 0xb154b14354a251a242315140a23021304310321042a721a7a296a1b4a0b4a394b143b043504392314031a9403240b14021304310421042a6a296a0b49143b0439043927140313270a9404310a0b4b094b19397439143b04390437043403143104031 box13175_5_gram14_run0_eq (box13175_5_gram14_run32_eq)

def box13175_5_gram14 : Tree 12 := .close 49 0xb154b14354a251a242315140a23021304310321042a721a7a296a1b4a0b4a394b143b043504392314031a9403240b14021304310421042a6a296a0b49143b0439043927140313270a9404310a0b4b094b19397439143b04390437043403143104031
private theorem box13175_5_gram14_checked : box13175_5_gram14.checkToFrom row13175Orientation.signs (fun _ => false) box13175_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box13175_5_gram14_run (by decide +kernel)

def box13175_5_gram2 : Tree 12 := .split 6 0x74a5ba7454b774a554a797b4 3 4 (87172145310032) box13175_5_gram3 box13175_5_gram14
private theorem box13175_5_gram2_checked : box13175_5_gram2.checkToFrom row13175Orientation.signs (fun _ => false) box13175_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box13175_5_gram2_run box13175_5_gram2_left_eq box13175_5_gram2_right_eq box13175_5_gram3_checked box13175_5_gram14_checked

def box13175_5_gram0 : Tree 12 := .split 7 0x9083213043b993b853b851a73270 4 7 (-117183125769715) box13175_5_gram1 box13175_5_gram2
private theorem box13175_5_gram0_checked : box13175_5_gram0.checkToFrom row13175Orientation.signs (fun _ => false) box13175_5_start = true :=
  Tree.checkToFrom_split_eq box13175_5_gram0_run box13175_5_gram0_left_eq box13175_5_gram0_right_eq box13175_5_gram1_checked box13175_5_gram2_checked

def box13175_5 : CoherenceTree 12 := .box box13175_5_gram0

theorem box13175_5_checked : box13175_5.withAngles row13175Pattern row13175Orientation.signs row13175Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13175Pattern) (s := row13175Orientation.signs) (cuts := row13175Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box13175_5_gram0)
    box13175_5_start_eq box13175_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
