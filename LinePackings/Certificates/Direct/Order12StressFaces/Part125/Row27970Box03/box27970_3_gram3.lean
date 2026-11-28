module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box03.Bounds

/-! # Gram checks for row 27970 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27970_3_gram3_run : box27970_3_gram2_left.bind (run row27970Orientation.signs 0 0x0) = box27970_3_gram2_left :=
  run_from_zero row27970Orientation.signs 0 box27970_3_gram2_left

private def box27970_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram2_left 0 0 3 11 (-158156286363845) false).map Grid.toRows)
private def box27970_3_gram3_left : Option (Grid 12) := box27970_3_gram3_leftRows.map Grid.ofRows
private theorem box27970_3_gram3_left_eq : splitChild? row27970Orientation.signs box27970_3_gram2_left 0 0 3 11 (-158156286363845) false = box27970_3_gram3_left := by decide +kernel

private def box27970_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram2_left 0 0 3 11 (-158156286363845) true).map Grid.toRows)
private def box27970_3_gram3_right : Option (Grid 12) := box27970_3_gram3_rightRows.map Grid.ofRows
private theorem box27970_3_gram3_right_eq : splitChild? row27970Orientation.signs box27970_3_gram2_left 0 0 3 11 (-158156286363845) true = box27970_3_gram3_right := by decide +kernel

private def box27970_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram3_left.bind (run row27970Orientation.signs 2 0x809398b3))).map Grid.toRows)
private def box27970_3_gram4_run0 : Option (Grid 12) := box27970_3_gram4_run0Rows.map Grid.ofRows
private theorem box27970_3_gram4_run0_eq : (box27970_3_gram3_left.bind (run row27970Orientation.signs 2 0x809398b3)) = box27970_3_gram4_run0 := by decide +kernel

private theorem box27970_3_gram4_run : box27970_3_gram3_left.bind (run row27970Orientation.signs 2 0x809398b3) = box27970_3_gram4_run0 :=
  box27970_3_gram4_run0_eq

private def box27970_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram4_run0 0 0 1 11 (40382935357842) false).map Grid.toRows)
private def box27970_3_gram4_left : Option (Grid 12) := box27970_3_gram4_leftRows.map Grid.ofRows
private theorem box27970_3_gram4_left_eq : splitChild? row27970Orientation.signs box27970_3_gram4_run0 0 0 1 11 (40382935357842) false = box27970_3_gram4_left := by decide +kernel

private def box27970_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram4_run0 0 0 1 11 (40382935357842) true).map Grid.toRows)
private def box27970_3_gram4_right : Option (Grid 12) := box27970_3_gram4_rightRows.map Grid.ofRows
private theorem box27970_3_gram4_right_eq : splitChild? row27970Orientation.signs box27970_3_gram4_run0 0 0 1 11 (40382935357842) true = box27970_3_gram4_right := by decide +kernel

private def box27970_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram4_left.bind (run row27970Orientation.signs 2 0x63a9b781))).map Grid.toRows)
private def box27970_3_gram5_run0 : Option (Grid 12) := box27970_3_gram5_run0Rows.map Grid.ofRows
private theorem box27970_3_gram5_run0_eq : (box27970_3_gram4_left.bind (run row27970Orientation.signs 2 0x63a9b781)) = box27970_3_gram5_run0 := by decide +kernel

private theorem box27970_3_gram5_run : box27970_3_gram4_left.bind (run row27970Orientation.signs 2 0x63a9b781) = box27970_3_gram5_run0 :=
  box27970_3_gram5_run0_eq

private def box27970_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram5_run0 0 0 3 11 (-181710956565045) false).map Grid.toRows)
private def box27970_3_gram5_left : Option (Grid 12) := box27970_3_gram5_leftRows.map Grid.ofRows
private theorem box27970_3_gram5_left_eq : splitChild? row27970Orientation.signs box27970_3_gram5_run0 0 0 3 11 (-181710956565045) false = box27970_3_gram5_left := by decide +kernel

private def box27970_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram5_run0 0 0 3 11 (-181710956565045) true).map Grid.toRows)
private def box27970_3_gram5_right : Option (Grid 12) := box27970_3_gram5_rightRows.map Grid.ofRows
private theorem box27970_3_gram5_right_eq : splitChild? row27970Orientation.signs box27970_3_gram5_run0 0 0 3 11 (-181710956565045) true = box27970_3_gram5_right := by decide +kernel

private def box27970_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram5_left.bind (run row27970Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27970_3_gram6_run0 : Option (Grid 12) := box27970_3_gram6_run0Rows.map Grid.ofRows
private theorem box27970_3_gram6_run0_eq : (box27970_3_gram5_left.bind (run row27970Orientation.signs 1 0xb031)) = box27970_3_gram6_run0 := by decide +kernel

private theorem box27970_3_gram6_run : box27970_3_gram5_left.bind (run row27970Orientation.signs 1 0xb031) = box27970_3_gram6_run0 :=
  box27970_3_gram6_run0_eq

def box27970_3_gram6 : Tree 12 := .close 1 0xb031
private theorem box27970_3_gram6_checked : box27970_3_gram6.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box27970_3_gram6_run (by decide +kernel)

private def box27970_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram5_right.bind (run row27970Orientation.signs 6 0x73b8619898b391b361b3b083))).map Grid.toRows)
private def box27970_3_gram7_run0 : Option (Grid 12) := box27970_3_gram7_run0Rows.map Grid.ofRows
private theorem box27970_3_gram7_run0_eq : (box27970_3_gram5_right.bind (run row27970Orientation.signs 6 0x73b8619898b391b361b3b083)) = box27970_3_gram7_run0 := by decide +kernel

private theorem box27970_3_gram7_run : box27970_3_gram5_right.bind (run row27970Orientation.signs 6 0x73b8619898b391b361b3b083) = box27970_3_gram7_run0 :=
  box27970_3_gram7_run0_eq

private def box27970_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram7_run0 0 0 1 11 (28605600257242) false).map Grid.toRows)
private def box27970_3_gram7_left : Option (Grid 12) := box27970_3_gram7_leftRows.map Grid.ofRows
private theorem box27970_3_gram7_left_eq : splitChild? row27970Orientation.signs box27970_3_gram7_run0 0 0 1 11 (28605600257242) false = box27970_3_gram7_left := by decide +kernel

private def box27970_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram7_run0 0 0 1 11 (28605600257242) true).map Grid.toRows)
private def box27970_3_gram7_right : Option (Grid 12) := box27970_3_gram7_rightRows.map Grid.ofRows
private theorem box27970_3_gram7_right_eq : splitChild? row27970Orientation.signs box27970_3_gram7_run0 0 0 1 11 (28605600257242) true = box27970_3_gram7_right := by decide +kernel

private def box27970_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram7_left.bind (run row27970Orientation.signs 22 0x60a9a0b6ba74a053607276b170b150b1b7819681a3b971b461b4ba74b083a75375b153b180b1b781b451b031))).map Grid.toRows)
private def box27970_3_gram8_run0 : Option (Grid 12) := box27970_3_gram8_run0Rows.map Grid.ofRows
private theorem box27970_3_gram8_run0_eq : (box27970_3_gram7_left.bind (run row27970Orientation.signs 22 0x60a9a0b6ba74a053607276b170b150b1b7819681a3b971b461b4ba74b083a75375b153b180b1b781b451b031)) = box27970_3_gram8_run0 := by decide +kernel

private theorem box27970_3_gram8_run : box27970_3_gram7_left.bind (run row27970Orientation.signs 22 0x60a9a0b6ba74a053607276b170b150b1b7819681a3b971b461b4ba74b083a75375b153b180b1b781b451b031) = box27970_3_gram8_run0 :=
  box27970_3_gram8_run0_eq

def box27970_3_gram8 : Tree 12 := .close 22 0x60a9a0b6ba74a053607276b170b150b1b7819681a3b971b461b4ba74b083a75375b153b180b1b781b451b031
private theorem box27970_3_gram8_checked : box27970_3_gram8.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box27970_3_gram8_run (by decide +kernel)

private def box27970_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram7_right.bind (run row27970Orientation.signs 26 0xb0a6ba53a0536072a062706276b170b160b150b1b781a3b9619871b461b4ba7491b3b083a75360b275b164b153b180b1b451b031))).map Grid.toRows)
private def box27970_3_gram9_run0 : Option (Grid 12) := box27970_3_gram9_run0Rows.map Grid.ofRows
private theorem box27970_3_gram9_run0_eq : (box27970_3_gram7_right.bind (run row27970Orientation.signs 26 0xb0a6ba53a0536072a062706276b170b160b150b1b781a3b9619871b461b4ba7491b3b083a75360b275b164b153b180b1b451b031)) = box27970_3_gram9_run0 := by decide +kernel

private theorem box27970_3_gram9_run : box27970_3_gram7_right.bind (run row27970Orientation.signs 26 0xb0a6ba53a0536072a062706276b170b160b150b1b781a3b9619871b461b4ba7491b3b083a75360b275b164b153b180b1b451b031) = box27970_3_gram9_run0 :=
  box27970_3_gram9_run0_eq

def box27970_3_gram9 : Tree 12 := .close 26 0xb0a6ba53a0536072a062706276b170b160b150b1b781a3b9619871b461b4ba7491b3b083a75360b275b164b153b180b1b451b031
private theorem box27970_3_gram9_checked : box27970_3_gram9.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box27970_3_gram9_run (by decide +kernel)

def box27970_3_gram7 : Tree 12 := .split 6 0x73b8619898b391b361b3b083 1 11 (28605600257242) box27970_3_gram8 box27970_3_gram9
private theorem box27970_3_gram7_checked : box27970_3_gram7.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box27970_3_gram7_run box27970_3_gram7_left_eq box27970_3_gram7_right_eq box27970_3_gram8_checked box27970_3_gram9_checked

def box27970_3_gram5 : Tree 12 := .split 2 0x63a9b781 3 11 (-181710956565045) box27970_3_gram6 box27970_3_gram7
private theorem box27970_3_gram5_checked : box27970_3_gram5.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box27970_3_gram5_run box27970_3_gram5_left_eq box27970_3_gram5_right_eq box27970_3_gram6_checked box27970_3_gram7_checked

private def box27970_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram4_right.bind (run row27970Orientation.signs 32 0xa062a2b1b261ba3160b961b4a1b3a053905360b250b196816451a3b96198ba7498b391b381b3b083ba53a753b34173b8a39561b480b461b384b153b143b1b781b451b031))).map Grid.toRows)
private def box27970_3_gram10_run0 : Option (Grid 12) := box27970_3_gram10_run0Rows.map Grid.ofRows
private theorem box27970_3_gram10_run0_eq : (box27970_3_gram4_right.bind (run row27970Orientation.signs 32 0xa062a2b1b261ba3160b961b4a1b3a053905360b250b196816451a3b96198ba7498b391b381b3b083ba53a753b34173b8a39561b480b461b384b153b143b1b781b451b031)) = box27970_3_gram10_run0 := by decide +kernel

private def box27970_3_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram10_run0.bind (run row27970Orientation.signs 2 0xa062a2b1))).map Grid.toRows)
private def box27970_3_gram10_run32 : Option (Grid 12) := box27970_3_gram10_run32Rows.map Grid.ofRows
private theorem box27970_3_gram10_run32_eq : (box27970_3_gram10_run0.bind (run row27970Orientation.signs 2 0xa062a2b1)) = box27970_3_gram10_run32 := by decide +kernel

private theorem box27970_3_gram10_run : box27970_3_gram4_right.bind (run row27970Orientation.signs 34 0xa062a2b1b261ba3160b961b4a1b3a053905360b250b196816451a3b96198ba7498b391b381b3b083ba53a753b34173b8a39561b480b461b384b153b143b1b781b451b031) = box27970_3_gram10_run32 :=
  run_from_eq row27970Orientation.signs 32 2 0xa062a2b1b261ba3160b961b4a1b3a053905360b250b196816451a3b96198ba7498b391b381b3b083ba53a753b34173b8a39561b480b461b384b153b143b1b781b451b031 box27970_3_gram10_run0_eq (box27970_3_gram10_run32_eq)

def box27970_3_gram10 : Tree 12 := .close 34 0xa062a2b1b261ba3160b961b4a1b3a053905360b250b196816451a3b96198ba7498b391b381b3b083ba53a753b34173b8a39561b480b461b384b153b143b1b781b451b031
private theorem box27970_3_gram10_checked : box27970_3_gram10.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box27970_3_gram10_run (by decide +kernel)

def box27970_3_gram4 : Tree 12 := .split 2 0x809398b3 1 11 (40382935357842) box27970_3_gram5 box27970_3_gram10
private theorem box27970_3_gram4_checked : box27970_3_gram4.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box27970_3_gram4_run box27970_3_gram4_left_eq box27970_3_gram4_right_eq box27970_3_gram5_checked box27970_3_gram10_checked

private theorem box27970_3_gram11_run : box27970_3_gram3_right.bind (run row27970Orientation.signs 0 0x0) = box27970_3_gram3_right :=
  run_from_zero row27970Orientation.signs 0 box27970_3_gram3_right

private def box27970_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram3_right 0 0 3 11 (-134601616162645) false).map Grid.toRows)
private def box27970_3_gram11_left : Option (Grid 12) := box27970_3_gram11_leftRows.map Grid.ofRows
private theorem box27970_3_gram11_left_eq : splitChild? row27970Orientation.signs box27970_3_gram3_right 0 0 3 11 (-134601616162645) false = box27970_3_gram11_left := by decide +kernel

private def box27970_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram3_right 0 0 3 11 (-134601616162645) true).map Grid.toRows)
private def box27970_3_gram11_right : Option (Grid 12) := box27970_3_gram11_rightRows.map Grid.ofRows
private theorem box27970_3_gram11_right_eq : splitChild? row27970Orientation.signs box27970_3_gram3_right 0 0 3 11 (-134601616162645) true = box27970_3_gram11_right := by decide +kernel

private def box27970_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram11_left.bind (run row27970Orientation.signs 5 0x63b9b0838593809398b3))).map Grid.toRows)
private def box27970_3_gram12_run0 : Option (Grid 12) := box27970_3_gram12_run0Rows.map Grid.ofRows
private theorem box27970_3_gram12_run0_eq : (box27970_3_gram11_left.bind (run row27970Orientation.signs 5 0x63b9b0838593809398b3)) = box27970_3_gram12_run0 := by decide +kernel

private theorem box27970_3_gram12_run : box27970_3_gram11_left.bind (run row27970Orientation.signs 5 0x63b9b0838593809398b3) = box27970_3_gram12_run0 :=
  box27970_3_gram12_run0_eq

private def box27970_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram12_run0 0 0 1 11 (40382935357842) false).map Grid.toRows)
private def box27970_3_gram12_left : Option (Grid 12) := box27970_3_gram12_leftRows.map Grid.ofRows
private theorem box27970_3_gram12_left_eq : splitChild? row27970Orientation.signs box27970_3_gram12_run0 0 0 1 11 (40382935357842) false = box27970_3_gram12_left := by decide +kernel

private def box27970_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram12_run0 0 0 1 11 (40382935357842) true).map Grid.toRows)
private def box27970_3_gram12_right : Option (Grid 12) := box27970_3_gram12_rightRows.map Grid.ofRows
private theorem box27970_3_gram12_right_eq : splitChild? row27970Orientation.signs box27970_3_gram12_run0 0 0 1 11 (40382935357842) true = box27970_3_gram12_right := by decide +kernel

private def box27970_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram12_left.bind (run row27970Orientation.signs 6 0x61b363b996a573b86598b781))).map Grid.toRows)
private def box27970_3_gram13_run0 : Option (Grid 12) := box27970_3_gram13_run0Rows.map Grid.ofRows
private theorem box27970_3_gram13_run0_eq : (box27970_3_gram12_left.bind (run row27970Orientation.signs 6 0x61b363b996a573b86598b781)) = box27970_3_gram13_run0 := by decide +kernel

private theorem box27970_3_gram13_run : box27970_3_gram12_left.bind (run row27970Orientation.signs 6 0x61b363b996a573b86598b781) = box27970_3_gram13_run0 :=
  box27970_3_gram13_run0_eq

private def box27970_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram13_run0 0 0 1 11 (28605600257242) false).map Grid.toRows)
private def box27970_3_gram13_left : Option (Grid 12) := box27970_3_gram13_leftRows.map Grid.ofRows
private theorem box27970_3_gram13_left_eq : splitChild? row27970Orientation.signs box27970_3_gram13_run0 0 0 1 11 (28605600257242) false = box27970_3_gram13_left := by decide +kernel

private def box27970_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram13_run0 0 0 1 11 (28605600257242) true).map Grid.toRows)
private def box27970_3_gram13_right : Option (Grid 12) := box27970_3_gram13_rightRows.map Grid.ofRows
private theorem box27970_3_gram13_right_eq : splitChild? row27970Orientation.signs box27970_3_gram13_run0 0 0 1 11 (28605600257242) true = box27970_3_gram13_right := by decide +kernel

private def box27970_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram13_left.bind (run row27970Orientation.signs 26 0xa430431040a9a0b6ba74a753607276b175b170b1b78194b0a3b943b8a09571b461b4ba74a75375b184b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_3_gram14_run0 : Option (Grid 12) := box27970_3_gram14_run0Rows.map Grid.ofRows
private theorem box27970_3_gram14_run0_eq : (box27970_3_gram13_left.bind (run row27970Orientation.signs 26 0xa430431040a9a0b6ba74a753607276b175b170b1b78194b0a3b943b8a09571b461b4ba74a75375b184b150b140b1b781b451b031)) = box27970_3_gram14_run0 := by decide +kernel

private theorem box27970_3_gram14_run : box27970_3_gram13_left.bind (run row27970Orientation.signs 26 0xa430431040a9a0b6ba74a753607276b175b170b1b78194b0a3b943b8a09571b461b4ba74a75375b184b150b140b1b781b451b031) = box27970_3_gram14_run0 :=
  box27970_3_gram14_run0_eq

def box27970_3_gram14 : Tree 12 := .close 26 0xa430431040a9a0b6ba74a753607276b175b170b1b78194b0a3b943b8a09571b461b4ba74a75375b184b150b140b1b781b451b031
private theorem box27970_3_gram14_checked : box27970_3_gram14.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box27970_3_gram14_run (by decide +kernel)

private def box27970_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram13_right.bind (run row27970Orientation.signs 17 0xa0b6a095ba74a753607276b175b170b150b1b78171b461b461b3b08380b1b451b031))).map Grid.toRows)
private def box27970_3_gram15_run0 : Option (Grid 12) := box27970_3_gram15_run0Rows.map Grid.ofRows
private theorem box27970_3_gram15_run0_eq : (box27970_3_gram13_right.bind (run row27970Orientation.signs 17 0xa0b6a095ba74a753607276b175b170b150b1b78171b461b461b3b08380b1b451b031)) = box27970_3_gram15_run0 := by decide +kernel

private theorem box27970_3_gram15_run : box27970_3_gram13_right.bind (run row27970Orientation.signs 17 0xa0b6a095ba74a753607276b175b170b150b1b78171b461b461b3b08380b1b451b031) = box27970_3_gram15_run0 :=
  box27970_3_gram15_run0_eq

def box27970_3_gram15 : Tree 12 := .close 17 0xa0b6a095ba74a753607276b175b170b150b1b78171b461b461b3b08380b1b451b031
private theorem box27970_3_gram15_checked : box27970_3_gram15.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box27970_3_gram15_run (by decide +kernel)

def box27970_3_gram13 : Tree 12 := .split 6 0x61b363b996a573b86598b781 1 11 (28605600257242) box27970_3_gram14 box27970_3_gram15
private theorem box27970_3_gram13_checked : box27970_3_gram13.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box27970_3_gram13_run box27970_3_gram13_left_eq box27970_3_gram13_right_eq box27970_3_gram14_checked box27970_3_gram15_checked

private def box27970_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram12_right.bind (run row27970Orientation.signs 8 0x71b4b78171b4619891b361b3b781b451))).map Grid.toRows)
private def box27970_3_gram16_run0 : Option (Grid 12) := box27970_3_gram16_run0Rows.map Grid.ofRows
private theorem box27970_3_gram16_run0_eq : (box27970_3_gram12_right.bind (run row27970Orientation.signs 8 0x71b4b78171b4619891b361b3b781b451)) = box27970_3_gram16_run0 := by decide +kernel

private theorem box27970_3_gram16_run : box27970_3_gram12_right.bind (run row27970Orientation.signs 8 0x71b4b78171b4619891b361b3b781b451) = box27970_3_gram16_run0 :=
  box27970_3_gram16_run0_eq

private def box27970_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram16_run0 0 0 1 11 (52160270458442) false).map Grid.toRows)
private def box27970_3_gram16_left : Option (Grid 12) := box27970_3_gram16_leftRows.map Grid.ofRows
private theorem box27970_3_gram16_left_eq : splitChild? row27970Orientation.signs box27970_3_gram16_run0 0 0 1 11 (52160270458442) false = box27970_3_gram16_left := by decide +kernel

private def box27970_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram16_run0 0 0 1 11 (52160270458442) true).map Grid.toRows)
private def box27970_3_gram16_right : Option (Grid 12) := box27970_3_gram16_rightRows.map Grid.ofRows
private theorem box27970_3_gram16_right_eq : splitChild? row27970Orientation.signs box27970_3_gram16_run0 0 0 1 11 (52160270458442) true = box27970_3_gram16_right := by decide +kernel

private def box27970_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram16_left.bind (run row27970Orientation.signs 30 0xa34143a0a130a3b9a0b6a095ba74b083a753607276b175b180b170b150b140b1b781534173b843b871b461b4b08384b164b143b180b1b781b451b031))).map Grid.toRows)
private def box27970_3_gram17_run0 : Option (Grid 12) := box27970_3_gram17_run0Rows.map Grid.ofRows
private theorem box27970_3_gram17_run0_eq : (box27970_3_gram16_left.bind (run row27970Orientation.signs 30 0xa34143a0a130a3b9a0b6a095ba74b083a753607276b175b180b170b150b140b1b781534173b843b871b461b4b08384b164b143b180b1b781b451b031)) = box27970_3_gram17_run0 := by decide +kernel

private theorem box27970_3_gram17_run : box27970_3_gram16_left.bind (run row27970Orientation.signs 30 0xa34143a0a130a3b9a0b6a095ba74b083a753607276b175b180b170b150b140b1b781534173b843b871b461b4b08384b164b143b180b1b781b451b031) = box27970_3_gram17_run0 :=
  box27970_3_gram17_run0_eq

def box27970_3_gram17 : Tree 12 := .close 30 0xa34143a0a130a3b9a0b6a095ba74b083a753607276b175b180b170b150b140b1b781534173b843b871b461b4b08384b164b143b180b1b781b451b031
private theorem box27970_3_gram17_checked : box27970_3_gram17.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram16_left = true :=
  Tree.checkToFrom_close_eq box27970_3_gram17_run (by decide +kernel)

private def box27970_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram16_right.bind (run row27970Orientation.signs 32 0xa53252b1b271327152b032502130732052b6b2a632a671b470b4ba7465a3a753a25350b140b1a3b963b9ba74b0835273a753b78196815341a3b973b843b875b463b471b461b480b4ba5491b384b164b143b152b1b781b451b031))).map Grid.toRows)
private def box27970_3_gram18_run0 : Option (Grid 12) := box27970_3_gram18_run0Rows.map Grid.ofRows
private theorem box27970_3_gram18_run0_eq : (box27970_3_gram16_right.bind (run row27970Orientation.signs 32 0xa53252b1b271327152b032502130732052b6b2a632a671b470b4ba7465a3a753a25350b140b1a3b963b9ba74b0835273a753b78196815341a3b973b843b875b463b471b461b480b4ba5491b384b164b143b152b1b781b451b031)) = box27970_3_gram18_run0 := by decide +kernel

private def box27970_3_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram18_run0.bind (run row27970Orientation.signs 13 0xa53252b1b271327152b032502130732052b6b2a632a671b470b4))).map Grid.toRows)
private def box27970_3_gram18_run32 : Option (Grid 12) := box27970_3_gram18_run32Rows.map Grid.ofRows
private theorem box27970_3_gram18_run32_eq : (box27970_3_gram18_run0.bind (run row27970Orientation.signs 13 0xa53252b1b271327152b032502130732052b6b2a632a671b470b4)) = box27970_3_gram18_run32 := by decide +kernel

private theorem box27970_3_gram18_run : box27970_3_gram16_right.bind (run row27970Orientation.signs 45 0xa53252b1b271327152b032502130732052b6b2a632a671b470b4ba7465a3a753a25350b140b1a3b963b9ba74b0835273a753b78196815341a3b973b843b875b463b471b461b480b4ba5491b384b164b143b152b1b781b451b031) = box27970_3_gram18_run32 :=
  run_from_eq row27970Orientation.signs 32 13 0xa53252b1b271327152b032502130732052b6b2a632a671b470b4ba7465a3a753a25350b140b1a3b963b9ba74b0835273a753b78196815341a3b973b843b875b463b471b461b480b4ba5491b384b164b143b152b1b781b451b031 box27970_3_gram18_run0_eq (box27970_3_gram18_run32_eq)

def box27970_3_gram18 : Tree 12 := .close 45 0xa53252b1b271327152b032502130732052b6b2a632a671b470b4ba7465a3a753a25350b140b1a3b963b9ba74b0835273a753b78196815341a3b973b843b875b463b471b461b480b4ba5491b384b164b143b152b1b781b451b031
private theorem box27970_3_gram18_checked : box27970_3_gram18.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box27970_3_gram18_run (by decide +kernel)

def box27970_3_gram16 : Tree 12 := .split 8 0x71b4b78171b4619891b361b3b781b451 1 11 (52160270458442) box27970_3_gram17 box27970_3_gram18
private theorem box27970_3_gram16_checked : box27970_3_gram16.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram12_right = true :=
  Tree.checkToFrom_split_eq box27970_3_gram16_run box27970_3_gram16_left_eq box27970_3_gram16_right_eq box27970_3_gram17_checked box27970_3_gram18_checked

def box27970_3_gram12 : Tree 12 := .split 5 0x63b9b0838593809398b3 1 11 (40382935357842) box27970_3_gram13 box27970_3_gram16
private theorem box27970_3_gram12_checked : box27970_3_gram12.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram11_left = true :=
  Tree.checkToFrom_split_eq box27970_3_gram12_run box27970_3_gram12_left_eq box27970_3_gram12_right_eq box27970_3_gram13_checked box27970_3_gram16_checked

private def box27970_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram11_right.bind (run row27970Orientation.signs 4 0xb083a893809398b3))).map Grid.toRows)
private def box27970_3_gram19_run0 : Option (Grid 12) := box27970_3_gram19_run0Rows.map Grid.ofRows
private theorem box27970_3_gram19_run0_eq : (box27970_3_gram11_right.bind (run row27970Orientation.signs 4 0xb083a893809398b3)) = box27970_3_gram19_run0 := by decide +kernel

private theorem box27970_3_gram19_run : box27970_3_gram11_right.bind (run row27970Orientation.signs 4 0xb083a893809398b3) = box27970_3_gram19_run0 :=
  box27970_3_gram19_run0_eq

private def box27970_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram19_run0 0 0 1 11 (40382935357842) false).map Grid.toRows)
private def box27970_3_gram19_left : Option (Grid 12) := box27970_3_gram19_leftRows.map Grid.ofRows
private theorem box27970_3_gram19_left_eq : splitChild? row27970Orientation.signs box27970_3_gram19_run0 0 0 1 11 (40382935357842) false = box27970_3_gram19_left := by decide +kernel

private def box27970_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram19_run0 0 0 1 11 (40382935357842) true).map Grid.toRows)
private def box27970_3_gram19_right : Option (Grid 12) := box27970_3_gram19_rightRows.map Grid.ofRows
private theorem box27970_3_gram19_right_eq : splitChild? row27970Orientation.signs box27970_3_gram19_run0 0 0 1 11 (40382935357842) true = box27970_3_gram19_right := by decide +kernel

private def box27970_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram19_left.bind (run row27970Orientation.signs 4 0x819391b391b861b8))).map Grid.toRows)
private def box27970_3_gram20_run0 : Option (Grid 12) := box27970_3_gram20_run0Rows.map Grid.ofRows
private theorem box27970_3_gram20_run0_eq : (box27970_3_gram19_left.bind (run row27970Orientation.signs 4 0x819391b391b861b8)) = box27970_3_gram20_run0 := by decide +kernel

private theorem box27970_3_gram20_run : box27970_3_gram19_left.bind (run row27970Orientation.signs 4 0x819391b391b861b8) = box27970_3_gram20_run0 :=
  box27970_3_gram20_run0_eq

private def box27970_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram20_run0 0 0 3 11 (-122824281062045) false).map Grid.toRows)
private def box27970_3_gram20_left : Option (Grid 12) := box27970_3_gram20_leftRows.map Grid.ofRows
private theorem box27970_3_gram20_left_eq : splitChild? row27970Orientation.signs box27970_3_gram20_run0 0 0 3 11 (-122824281062045) false = box27970_3_gram20_left := by decide +kernel

private def box27970_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram20_run0 0 0 3 11 (-122824281062045) true).map Grid.toRows)
private def box27970_3_gram20_right : Option (Grid 12) := box27970_3_gram20_rightRows.map Grid.ofRows
private theorem box27970_3_gram20_right_eq : splitChild? row27970Orientation.signs box27970_3_gram20_run0 0 0 3 11 (-122824281062045) true = box27970_3_gram20_right := by decide +kernel

private def box27970_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram20_left.bind (run row27970Orientation.signs 23 0x108680636372607276b161b073b8619861b3607280b170b1b781768163b996a8a8958593819361b098b391b3b031))).map Grid.toRows)
private def box27970_3_gram21_run0 : Option (Grid 12) := box27970_3_gram21_run0Rows.map Grid.ofRows
private theorem box27970_3_gram21_run0_eq : (box27970_3_gram20_left.bind (run row27970Orientation.signs 23 0x108680636372607276b161b073b8619861b3607280b170b1b781768163b996a8a8958593819361b098b391b3b031)) = box27970_3_gram21_run0 := by decide +kernel

private theorem box27970_3_gram21_run : box27970_3_gram20_left.bind (run row27970Orientation.signs 23 0x108680636372607276b161b073b8619861b3607280b170b1b781768163b996a8a8958593819361b098b391b3b031) = box27970_3_gram21_run0 :=
  box27970_3_gram21_run0_eq

def box27970_3_gram21 : Tree 12 := .close 23 0x108680636372607276b161b073b8619861b3607280b170b1b781768163b996a8a8958593819361b098b391b3b031
private theorem box27970_3_gram21_checked : box27970_3_gram21.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram20_left = true :=
  Tree.checkToFrom_close_eq box27970_3_gram21_run (by decide +kernel)

private def box27970_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram20_right.bind (run row27970Orientation.signs 21 0x108661b38063607263b180b170b1b781768161b063b9819360729681768161b098b391b370b1b781b031))).map Grid.toRows)
private def box27970_3_gram22_run0 : Option (Grid 12) := box27970_3_gram22_run0Rows.map Grid.ofRows
private theorem box27970_3_gram22_run0_eq : (box27970_3_gram20_right.bind (run row27970Orientation.signs 21 0x108661b38063607263b180b170b1b781768161b063b9819360729681768161b098b391b370b1b781b031)) = box27970_3_gram22_run0 := by decide +kernel

private theorem box27970_3_gram22_run : box27970_3_gram20_right.bind (run row27970Orientation.signs 21 0x108661b38063607263b180b170b1b781768161b063b9819360729681768161b098b391b370b1b781b031) = box27970_3_gram22_run0 :=
  box27970_3_gram22_run0_eq

def box27970_3_gram22 : Tree 12 := .close 21 0x108661b38063607263b180b170b1b781768161b063b9819360729681768161b098b391b370b1b781b031
private theorem box27970_3_gram22_checked : box27970_3_gram22.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram20_right = true :=
  Tree.checkToFrom_close_eq box27970_3_gram22_run (by decide +kernel)

def box27970_3_gram20 : Tree 12 := .split 4 0x819391b391b861b8 3 11 (-122824281062045) box27970_3_gram21 box27970_3_gram22
private theorem box27970_3_gram20_checked : box27970_3_gram20.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram19_left = true :=
  Tree.checkToFrom_split_eq box27970_3_gram20_run box27970_3_gram20_left_eq box27970_3_gram20_right_eq box27970_3_gram21_checked box27970_3_gram22_checked

private def box27970_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram19_right.bind (run row27970Orientation.signs 5 0x63b996b443b884b1b451))).map Grid.toRows)
private def box27970_3_gram23_run0 : Option (Grid 12) := box27970_3_gram23_run0Rows.map Grid.ofRows
private theorem box27970_3_gram23_run0_eq : (box27970_3_gram19_right.bind (run row27970Orientation.signs 5 0x63b996b443b884b1b451)) = box27970_3_gram23_run0 := by decide +kernel

private theorem box27970_3_gram23_run : box27970_3_gram19_right.bind (run row27970Orientation.signs 5 0x63b996b443b884b1b451) = box27970_3_gram23_run0 :=
  box27970_3_gram23_run0_eq

private def box27970_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram23_run0 0 0 3 11 (-122824281062045) false).map Grid.toRows)
private def box27970_3_gram23_left : Option (Grid 12) := box27970_3_gram23_leftRows.map Grid.ofRows
private theorem box27970_3_gram23_left_eq : splitChild? row27970Orientation.signs box27970_3_gram23_run0 0 0 3 11 (-122824281062045) false = box27970_3_gram23_left := by decide +kernel

private def box27970_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram23_run0 0 0 3 11 (-122824281062045) true).map Grid.toRows)
private def box27970_3_gram23_right : Option (Grid 12) := box27970_3_gram23_rightRows.map Grid.ofRows
private theorem box27970_3_gram23_right_eq : splitChild? row27970Orientation.signs box27970_3_gram23_run0 0 0 3 11 (-122824281062045) true = box27970_3_gram23_right := by decide +kernel

private def box27970_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram23_left.bind (run row27970Orientation.signs 7 0xb083809371b498b381b361b3b781))).map Grid.toRows)
private def box27970_3_gram24_run0 : Option (Grid 12) := box27970_3_gram24_run0Rows.map Grid.ofRows
private theorem box27970_3_gram24_run0_eq : (box27970_3_gram23_left.bind (run row27970Orientation.signs 7 0xb083809371b498b381b361b3b781)) = box27970_3_gram24_run0 := by decide +kernel

private theorem box27970_3_gram24_run : box27970_3_gram23_left.bind (run row27970Orientation.signs 7 0xb083809371b498b381b361b3b781) = box27970_3_gram24_run0 :=
  box27970_3_gram24_run0_eq

private def box27970_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram24_run0 0 0 1 11 (52160270458442) false).map Grid.toRows)
private def box27970_3_gram24_left : Option (Grid 12) := box27970_3_gram24_leftRows.map Grid.ofRows
private theorem box27970_3_gram24_left_eq : splitChild? row27970Orientation.signs box27970_3_gram24_run0 0 0 1 11 (52160270458442) false = box27970_3_gram24_left := by decide +kernel

private def box27970_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram24_run0 0 0 1 11 (52160270458442) true).map Grid.toRows)
private def box27970_3_gram24_right : Option (Grid 12) := box27970_3_gram24_rightRows.map Grid.ofRows
private theorem box27970_3_gram24_right_eq : splitChild? row27970Orientation.signs box27970_3_gram24_run0 0 0 1 11 (52160270458442) true = box27970_3_gram24_right := by decide +kernel

private def box27970_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram24_left.bind (run row27970Orientation.signs 14 0x706276b170b160b1b78161b0619871b491b381b3607270b1b781b031))).map Grid.toRows)
private def box27970_3_gram25_run0 : Option (Grid 12) := box27970_3_gram25_run0Rows.map Grid.ofRows
private theorem box27970_3_gram25_run0_eq : (box27970_3_gram24_left.bind (run row27970Orientation.signs 14 0x706276b170b160b1b78161b0619871b491b381b3607270b1b781b031)) = box27970_3_gram25_run0 := by decide +kernel

private theorem box27970_3_gram25_run : box27970_3_gram24_left.bind (run row27970Orientation.signs 14 0x706276b170b160b1b78161b0619871b491b381b3607270b1b781b031) = box27970_3_gram25_run0 :=
  box27970_3_gram25_run0_eq

def box27970_3_gram25 : Tree 12 := .close 14 0x706276b170b160b1b78161b0619871b491b381b3607270b1b781b031
private theorem box27970_3_gram25_checked : box27970_3_gram25.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram24_left = true :=
  Tree.checkToFrom_close_eq box27970_3_gram25_run (by decide +kernel)

private def box27970_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram24_right.bind (run row27970Orientation.signs 26 0xa0b6a095ba7495b3607276b153b170b1b7815341a7406198a09571b461b470b491b381b3908343b180b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_3_gram26_run0 : Option (Grid 12) := box27970_3_gram26_run0Rows.map Grid.ofRows
private theorem box27970_3_gram26_run0_eq : (box27970_3_gram24_right.bind (run row27970Orientation.signs 26 0xa0b6a095ba7495b3607276b153b170b1b7815341a7406198a09571b461b470b491b381b3908343b180b150b140b1b781b451b031)) = box27970_3_gram26_run0 := by decide +kernel

private theorem box27970_3_gram26_run : box27970_3_gram24_right.bind (run row27970Orientation.signs 26 0xa0b6a095ba7495b3607276b153b170b1b7815341a7406198a09571b461b470b491b381b3908343b180b150b140b1b781b451b031) = box27970_3_gram26_run0 :=
  box27970_3_gram26_run0_eq

def box27970_3_gram26 : Tree 12 := .close 26 0xa0b6a095ba7495b3607276b153b170b1b7815341a7406198a09571b461b470b491b381b3908343b180b150b140b1b781b451b031
private theorem box27970_3_gram26_checked : box27970_3_gram26.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram24_right = true :=
  Tree.checkToFrom_close_eq box27970_3_gram26_run (by decide +kernel)

def box27970_3_gram24 : Tree 12 := .split 7 0xb083809371b498b381b361b3b781 1 11 (52160270458442) box27970_3_gram25 box27970_3_gram26
private theorem box27970_3_gram24_checked : box27970_3_gram24.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram23_left = true :=
  Tree.checkToFrom_split_eq box27970_3_gram24_run box27970_3_gram24_left_eq box27970_3_gram24_right_eq box27970_3_gram25_checked box27970_3_gram26_checked

private def box27970_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram23_right.bind (run row27970Orientation.signs 32 0x60b5b07465a3506363726072706276b165b160b1b78161b0a3b973b861988193ba43607276b170b1b78171b461b464b391b350b140b1b781b03163b991b8619896b471b498b394b391b381b361b3b04343b1b781))).map Grid.toRows)
private def box27970_3_gram27_run0 : Option (Grid 12) := box27970_3_gram27_run0Rows.map Grid.ofRows
private theorem box27970_3_gram27_run0_eq : (box27970_3_gram23_right.bind (run row27970Orientation.signs 32 0x60b5b07465a3506363726072706276b165b160b1b78161b0a3b973b861988193ba43607276b170b1b78171b461b464b391b350b140b1b781b03163b991b8619896b471b498b394b391b381b361b3b04343b1b781)) = box27970_3_gram27_run0 := by decide +kernel

private def box27970_3_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram27_run0.bind (run row27970Orientation.signs 10 0x60b5b07465a3506363726072706276b165b160b1))).map Grid.toRows)
private def box27970_3_gram27_run32 : Option (Grid 12) := box27970_3_gram27_run32Rows.map Grid.ofRows
private theorem box27970_3_gram27_run32_eq : (box27970_3_gram27_run0.bind (run row27970Orientation.signs 10 0x60b5b07465a3506363726072706276b165b160b1)) = box27970_3_gram27_run32 := by decide +kernel

private theorem box27970_3_gram27_run : box27970_3_gram23_right.bind (run row27970Orientation.signs 42 0x60b5b07465a3506363726072706276b165b160b1b78161b0a3b973b861988193ba43607276b170b1b78171b461b464b391b350b140b1b781b03163b991b8619896b471b498b394b391b381b361b3b04343b1b781) = box27970_3_gram27_run32 :=
  run_from_eq row27970Orientation.signs 32 10 0x60b5b07465a3506363726072706276b165b160b1b78161b0a3b973b861988193ba43607276b170b1b78171b461b464b391b350b140b1b781b03163b991b8619896b471b498b394b391b381b361b3b04343b1b781 box27970_3_gram27_run0_eq (box27970_3_gram27_run32_eq)

def box27970_3_gram27 : Tree 12 := .close 42 0x60b5b07465a3506363726072706276b165b160b1b78161b0a3b973b861988193ba43607276b170b1b78171b461b464b391b350b140b1b781b03163b991b8619896b471b498b394b391b381b361b3b04343b1b781
private theorem box27970_3_gram27_checked : box27970_3_gram27.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram23_right = true :=
  Tree.checkToFrom_close_eq box27970_3_gram27_run (by decide +kernel)

def box27970_3_gram23 : Tree 12 := .split 5 0x63b996b443b884b1b451 3 11 (-122824281062045) box27970_3_gram24 box27970_3_gram27
private theorem box27970_3_gram23_checked : box27970_3_gram23.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram19_right = true :=
  Tree.checkToFrom_split_eq box27970_3_gram23_run box27970_3_gram23_left_eq box27970_3_gram23_right_eq box27970_3_gram24_checked box27970_3_gram27_checked

def box27970_3_gram19 : Tree 12 := .split 4 0xb083a893809398b3 1 11 (40382935357842) box27970_3_gram20 box27970_3_gram23
private theorem box27970_3_gram19_checked : box27970_3_gram19.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram11_right = true :=
  Tree.checkToFrom_split_eq box27970_3_gram19_run box27970_3_gram19_left_eq box27970_3_gram19_right_eq box27970_3_gram20_checked box27970_3_gram23_checked

def box27970_3_gram11 : Tree 12 := .split 0 0x0 3 11 (-134601616162645) box27970_3_gram12 box27970_3_gram19
private theorem box27970_3_gram11_checked : box27970_3_gram11.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box27970_3_gram11_run box27970_3_gram11_left_eq box27970_3_gram11_right_eq box27970_3_gram12_checked box27970_3_gram19_checked

def box27970_3_gram3 : Tree 12 := .split 0 0x0 3 11 (-158156286363845) box27970_3_gram4 box27970_3_gram11
theorem box27970_3_gram3_checked : box27970_3_gram3.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box27970_3_gram3_run box27970_3_gram3_left_eq box27970_3_gram3_right_eq box27970_3_gram4_checked box27970_3_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
