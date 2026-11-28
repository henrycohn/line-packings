module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box02.Bounds

/-! # Gram checks for row 27970 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27970_2_gram3_run : box27970_2_gram2_left.bind (run row27970Orientation.signs 0 0x0) = box27970_2_gram2_left :=
  run_from_zero row27970Orientation.signs 0 box27970_2_gram2_left

private def box27970_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram2_left 0 0 3 11 (-157610525625456) false).map Grid.toRows)
private def box27970_2_gram3_left : Option (Grid 12) := box27970_2_gram3_leftRows.map Grid.ofRows
private theorem box27970_2_gram3_left_eq : splitChild? row27970Orientation.signs box27970_2_gram2_left 0 0 3 11 (-157610525625456) false = box27970_2_gram3_left := by decide +kernel

private def box27970_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram2_left 0 0 3 11 (-157610525625456) true).map Grid.toRows)
private def box27970_2_gram3_right : Option (Grid 12) := box27970_2_gram3_rightRows.map Grid.ofRows
private theorem box27970_2_gram3_right_eq : splitChild? row27970Orientation.signs box27970_2_gram2_left 0 0 3 11 (-157610525625456) true = box27970_2_gram3_right := by decide +kernel

private def box27970_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram3_left.bind (run row27970Orientation.signs 2 0x809398b3))).map Grid.toRows)
private def box27970_2_gram4_run0 : Option (Grid 12) := box27970_2_gram4_run0Rows.map Grid.ofRows
private theorem box27970_2_gram4_run0_eq : (box27970_2_gram3_left.bind (run row27970Orientation.signs 2 0x809398b3)) = box27970_2_gram4_run0 := by decide +kernel

private theorem box27970_2_gram4_run : box27970_2_gram3_left.bind (run row27970Orientation.signs 2 0x809398b3) = box27970_2_gram4_run0 :=
  box27970_2_gram4_run0_eq

private def box27970_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram4_run0 0 0 1 11 (39396362540814) false).map Grid.toRows)
private def box27970_2_gram4_left : Option (Grid 12) := box27970_2_gram4_leftRows.map Grid.ofRows
private theorem box27970_2_gram4_left_eq : splitChild? row27970Orientation.signs box27970_2_gram4_run0 0 0 1 11 (39396362540814) false = box27970_2_gram4_left := by decide +kernel

private def box27970_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram4_run0 0 0 1 11 (39396362540814) true).map Grid.toRows)
private def box27970_2_gram4_right : Option (Grid 12) := box27970_2_gram4_rightRows.map Grid.ofRows
private theorem box27970_2_gram4_right_eq : splitChild? row27970Orientation.signs box27970_2_gram4_run0 0 0 1 11 (39396362540814) true = box27970_2_gram4_right := by decide +kernel

private def box27970_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram4_left.bind (run row27970Orientation.signs 1 0x63a9))).map Grid.toRows)
private def box27970_2_gram5_run0 : Option (Grid 12) := box27970_2_gram5_run0Rows.map Grid.ofRows
private theorem box27970_2_gram5_run0_eq : (box27970_2_gram4_left.bind (run row27970Orientation.signs 1 0x63a9)) = box27970_2_gram5_run0 := by decide +kernel

private theorem box27970_2_gram5_run : box27970_2_gram4_left.bind (run row27970Orientation.signs 1 0x63a9) = box27970_2_gram5_run0 :=
  box27970_2_gram5_run0_eq

private def box27970_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram5_run0 0 0 3 11 (-181253358242384) false).map Grid.toRows)
private def box27970_2_gram5_left : Option (Grid 12) := box27970_2_gram5_leftRows.map Grid.ofRows
private theorem box27970_2_gram5_left_eq : splitChild? row27970Orientation.signs box27970_2_gram5_run0 0 0 3 11 (-181253358242384) false = box27970_2_gram5_left := by decide +kernel

private def box27970_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram5_run0 0 0 3 11 (-181253358242384) true).map Grid.toRows)
private def box27970_2_gram5_right : Option (Grid 12) := box27970_2_gram5_rightRows.map Grid.ofRows
private theorem box27970_2_gram5_right_eq : splitChild? row27970Orientation.signs box27970_2_gram5_run0 0 0 3 11 (-181253358242384) true = box27970_2_gram5_right := by decide +kernel

private def box27970_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram5_left.bind (run row27970Orientation.signs 1 0xb831))).map Grid.toRows)
private def box27970_2_gram6_run0 : Option (Grid 12) := box27970_2_gram6_run0Rows.map Grid.ofRows
private theorem box27970_2_gram6_run0_eq : (box27970_2_gram5_left.bind (run row27970Orientation.signs 1 0xb831)) = box27970_2_gram6_run0 := by decide +kernel

private theorem box27970_2_gram6_run : box27970_2_gram5_left.bind (run row27970Orientation.signs 1 0xb831) = box27970_2_gram6_run0 :=
  box27970_2_gram6_run0_eq

def box27970_2_gram6 : Tree 12 := .close 1 0xb831
private theorem box27970_2_gram6_checked : box27970_2_gram6.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box27970_2_gram6_run (by decide +kernel)

private def box27970_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram5_right.bind (run row27970Orientation.signs 8 0x9183b08396b8619898b391b361b3ba93))).map Grid.toRows)
private def box27970_2_gram7_run0 : Option (Grid 12) := box27970_2_gram7_run0Rows.map Grid.ofRows
private theorem box27970_2_gram7_run0_eq : (box27970_2_gram5_right.bind (run row27970Orientation.signs 8 0x9183b08396b8619898b391b361b3ba93)) = box27970_2_gram7_run0 := by decide +kernel

private theorem box27970_2_gram7_run : box27970_2_gram5_right.bind (run row27970Orientation.signs 8 0x9183b08396b8619898b391b361b3ba93) = box27970_2_gram7_run0 :=
  box27970_2_gram7_run0_eq

private def box27970_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram7_run0 0 0 1 11 (27574946232350) false).map Grid.toRows)
private def box27970_2_gram7_left : Option (Grid 12) := box27970_2_gram7_leftRows.map Grid.ofRows
private theorem box27970_2_gram7_left_eq : splitChild? row27970Orientation.signs box27970_2_gram7_run0 0 0 1 11 (27574946232350) false = box27970_2_gram7_left := by decide +kernel

private def box27970_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram7_run0 0 0 1 11 (27574946232350) true).map Grid.toRows)
private def box27970_2_gram7_right : Option (Grid 12) := box27970_2_gram7_rightRows.map Grid.ofRows
private theorem box27970_2_gram7_right_eq : splitChild? row27970Orientation.signs box27970_2_gram7_run0 0 0 1 11 (27574946232350) true = box27970_2_gram7_right := by decide +kernel

private def box27970_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram7_left.bind (run row27970Orientation.signs 20 0x60a9a0b6a095ba74a753607276b175b170b150b1b781968173b871b461b4b08380b1b781b451b031))).map Grid.toRows)
private def box27970_2_gram8_run0 : Option (Grid 12) := box27970_2_gram8_run0Rows.map Grid.ofRows
private theorem box27970_2_gram8_run0_eq : (box27970_2_gram7_left.bind (run row27970Orientation.signs 20 0x60a9a0b6a095ba74a753607276b175b170b150b1b781968173b871b461b4b08380b1b781b451b031)) = box27970_2_gram8_run0 := by decide +kernel

private theorem box27970_2_gram8_run : box27970_2_gram7_left.bind (run row27970Orientation.signs 20 0x60a9a0b6a095ba74a753607276b175b170b150b1b781968173b871b461b4b08380b1b781b451b031) = box27970_2_gram8_run0 :=
  box27970_2_gram8_run0_eq

def box27970_2_gram8 : Tree 12 := .close 20 0x60a9a0b6a095ba74a753607276b175b170b150b1b781968173b871b461b4b08380b1b781b451b031
private theorem box27970_2_gram8_checked : box27970_2_gram8.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box27970_2_gram8_run (by decide +kernel)

private def box27970_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram7_right.bind (run row27970Orientation.signs 30 0xb0a6a0b4ba746083a753a0536072706276b175b170b160b150b1b78163a973b86198a39563b471b461b491b3b08364b153b143b180b1b781b451b031))).map Grid.toRows)
private def box27970_2_gram9_run0 : Option (Grid 12) := box27970_2_gram9_run0Rows.map Grid.ofRows
private theorem box27970_2_gram9_run0_eq : (box27970_2_gram7_right.bind (run row27970Orientation.signs 30 0xb0a6a0b4ba746083a753a0536072706276b175b170b160b150b1b78163a973b86198a39563b471b461b491b3b08364b153b143b180b1b781b451b031)) = box27970_2_gram9_run0 := by decide +kernel

private theorem box27970_2_gram9_run : box27970_2_gram7_right.bind (run row27970Orientation.signs 30 0xb0a6a0b4ba746083a753a0536072706276b175b170b160b150b1b78163a973b86198a39563b471b461b491b3b08364b153b143b180b1b781b451b031) = box27970_2_gram9_run0 :=
  box27970_2_gram9_run0_eq

def box27970_2_gram9 : Tree 12 := .close 30 0xb0a6a0b4ba746083a753a0536072706276b175b170b160b150b1b78163a973b86198a39563b471b461b491b3b08364b153b143b180b1b781b451b031
private theorem box27970_2_gram9_checked : box27970_2_gram9.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box27970_2_gram9_run (by decide +kernel)

def box27970_2_gram7 : Tree 12 := .split 8 0x9183b08396b8619898b391b361b3ba93 1 11 (27574946232350) box27970_2_gram8 box27970_2_gram9
private theorem box27970_2_gram7_checked : box27970_2_gram7.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box27970_2_gram7_run box27970_2_gram7_left_eq box27970_2_gram7_right_eq box27970_2_gram8_checked box27970_2_gram9_checked

def box27970_2_gram5 : Tree 12 := .split 1 0x63a9 3 11 (-181253358242384) box27970_2_gram6 box27970_2_gram7
private theorem box27970_2_gram5_checked : box27970_2_gram5.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box27970_2_gram5_run box27970_2_gram5_left_eq box27970_2_gram5_right_eq box27970_2_gram6_checked box27970_2_gram7_checked

private def box27970_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram4_right.bind (run row27970Orientation.signs 32 0xa062a2b160b9b2a6ba74a1b3b083ba53a253a053905360b250b18091b7819681b3415341a740a3b943b871b461b470b4ba7498b391b3ba93b0835273a753a05375b143b1b781b34173b8a39575b471b480b461b384b153b143b152b150b1b781b451b031))).map Grid.toRows)
private def box27970_2_gram10_run0 : Option (Grid 12) := box27970_2_gram10_run0Rows.map Grid.ofRows
private theorem box27970_2_gram10_run0_eq : (box27970_2_gram4_right.bind (run row27970Orientation.signs 32 0xa062a2b160b9b2a6ba74a1b3b083ba53a253a053905360b250b18091b7819681b3415341a740a3b943b871b461b470b4ba7498b391b3ba93b0835273a753a05375b143b1b781b34173b8a39575b471b480b461b384b153b143b152b150b1b781b451b031)) = box27970_2_gram10_run0 := by decide +kernel

private def box27970_2_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram10_run0.bind (run row27970Orientation.signs 18 0xa062a2b160b9b2a6ba74a1b3b083ba53a253a053905360b250b18091b7819681b3415341))).map Grid.toRows)
private def box27970_2_gram10_run32 : Option (Grid 12) := box27970_2_gram10_run32Rows.map Grid.ofRows
private theorem box27970_2_gram10_run32_eq : (box27970_2_gram10_run0.bind (run row27970Orientation.signs 18 0xa062a2b160b9b2a6ba74a1b3b083ba53a253a053905360b250b18091b7819681b3415341)) = box27970_2_gram10_run32 := by decide +kernel

private theorem box27970_2_gram10_run : box27970_2_gram4_right.bind (run row27970Orientation.signs 50 0xa062a2b160b9b2a6ba74a1b3b083ba53a253a053905360b250b18091b7819681b3415341a740a3b943b871b461b470b4ba7498b391b3ba93b0835273a753a05375b143b1b781b34173b8a39575b471b480b461b384b153b143b152b150b1b781b451b031) = box27970_2_gram10_run32 :=
  run_from_eq row27970Orientation.signs 32 18 0xa062a2b160b9b2a6ba74a1b3b083ba53a253a053905360b250b18091b7819681b3415341a740a3b943b871b461b470b4ba7498b391b3ba93b0835273a753a05375b143b1b781b34173b8a39575b471b480b461b384b153b143b152b150b1b781b451b031 box27970_2_gram10_run0_eq (box27970_2_gram10_run32_eq)

def box27970_2_gram10 : Tree 12 := .close 50 0xa062a2b160b9b2a6ba74a1b3b083ba53a253a053905360b250b18091b7819681b3415341a740a3b943b871b461b470b4ba7498b391b3ba93b0835273a753a05375b143b1b781b34173b8a39575b471b480b461b384b153b143b152b150b1b781b451b031
private theorem box27970_2_gram10_checked : box27970_2_gram10.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box27970_2_gram10_run (by decide +kernel)

def box27970_2_gram4 : Tree 12 := .split 2 0x809398b3 1 11 (39396362540814) box27970_2_gram5 box27970_2_gram10
private theorem box27970_2_gram4_checked : box27970_2_gram4.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box27970_2_gram4_run box27970_2_gram4_left_eq box27970_2_gram4_right_eq box27970_2_gram5_checked box27970_2_gram10_checked

private theorem box27970_2_gram11_run : box27970_2_gram3_right.bind (run row27970Orientation.signs 0 0x0) = box27970_2_gram3_right :=
  run_from_zero row27970Orientation.signs 0 box27970_2_gram3_right

private def box27970_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram3_right 0 0 3 11 (-133967693008528) false).map Grid.toRows)
private def box27970_2_gram11_left : Option (Grid 12) := box27970_2_gram11_leftRows.map Grid.ofRows
private theorem box27970_2_gram11_left_eq : splitChild? row27970Orientation.signs box27970_2_gram3_right 0 0 3 11 (-133967693008528) false = box27970_2_gram11_left := by decide +kernel

private def box27970_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram3_right 0 0 3 11 (-133967693008528) true).map Grid.toRows)
private def box27970_2_gram11_right : Option (Grid 12) := box27970_2_gram11_rightRows.map Grid.ofRows
private theorem box27970_2_gram11_right_eq : splitChild? row27970Orientation.signs box27970_2_gram3_right 0 0 3 11 (-133967693008528) true = box27970_2_gram11_right := by decide +kernel

private def box27970_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram11_left.bind (run row27970Orientation.signs 8 0x61b363b996a5b08365988593809398b3))).map Grid.toRows)
private def box27970_2_gram12_run0 : Option (Grid 12) := box27970_2_gram12_run0Rows.map Grid.ofRows
private theorem box27970_2_gram12_run0_eq : (box27970_2_gram11_left.bind (run row27970Orientation.signs 8 0x61b363b996a5b08365988593809398b3)) = box27970_2_gram12_run0 := by decide +kernel

private theorem box27970_2_gram12_run : box27970_2_gram11_left.bind (run row27970Orientation.signs 8 0x61b363b996a5b08365988593809398b3) = box27970_2_gram12_run0 :=
  box27970_2_gram12_run0_eq

private def box27970_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram12_run0 0 0 1 11 (39396362540814) false).map Grid.toRows)
private def box27970_2_gram12_left : Option (Grid 12) := box27970_2_gram12_leftRows.map Grid.ofRows
private theorem box27970_2_gram12_left_eq : splitChild? row27970Orientation.signs box27970_2_gram12_run0 0 0 1 11 (39396362540814) false = box27970_2_gram12_left := by decide +kernel

private def box27970_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram12_run0 0 0 1 11 (39396362540814) true).map Grid.toRows)
private def box27970_2_gram12_right : Option (Grid 12) := box27970_2_gram12_rightRows.map Grid.ofRows
private theorem box27970_2_gram12_right_eq : splitChild? row27970Orientation.signs box27970_2_gram12_run0 0 0 1 11 (39396362540814) true = box27970_2_gram12_right := by decide +kernel

private def box27970_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram12_left.bind (run row27970Orientation.signs 2 0x73b8b781))).map Grid.toRows)
private def box27970_2_gram13_run0 : Option (Grid 12) := box27970_2_gram13_run0Rows.map Grid.ofRows
private theorem box27970_2_gram13_run0_eq : (box27970_2_gram12_left.bind (run row27970Orientation.signs 2 0x73b8b781)) = box27970_2_gram13_run0 := by decide +kernel

private theorem box27970_2_gram13_run : box27970_2_gram12_left.bind (run row27970Orientation.signs 2 0x73b8b781) = box27970_2_gram13_run0 :=
  box27970_2_gram13_run0_eq

private def box27970_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram13_run0 0 0 1 11 (27574946232350) false).map Grid.toRows)
private def box27970_2_gram13_left : Option (Grid 12) := box27970_2_gram13_leftRows.map Grid.ofRows
private theorem box27970_2_gram13_left_eq : splitChild? row27970Orientation.signs box27970_2_gram13_run0 0 0 1 11 (27574946232350) false = box27970_2_gram13_left := by decide +kernel

private def box27970_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram13_run0 0 0 1 11 (27574946232350) true).map Grid.toRows)
private def box27970_2_gram13_right : Option (Grid 12) := box27970_2_gram13_rightRows.map Grid.ofRows
private theorem box27970_2_gram13_right_eq : splitChild? row27970Orientation.signs box27970_2_gram13_run0 0 0 1 11 (27574946232350) true = box27970_2_gram13_right := by decide +kernel

private def box27970_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram13_left.bind (run row27970Orientation.signs 16 0x40a9a0b6ba74a753607276b175b170b1b78194b0a09571b461b4b781b451b031))).map Grid.toRows)
private def box27970_2_gram14_run0 : Option (Grid 12) := box27970_2_gram14_run0Rows.map Grid.ofRows
private theorem box27970_2_gram14_run0_eq : (box27970_2_gram13_left.bind (run row27970Orientation.signs 16 0x40a9a0b6ba74a753607276b175b170b1b78194b0a09571b461b4b781b451b031)) = box27970_2_gram14_run0 := by decide +kernel

private theorem box27970_2_gram14_run : box27970_2_gram13_left.bind (run row27970Orientation.signs 16 0x40a9a0b6ba74a753607276b175b170b1b78194b0a09571b461b4b781b451b031) = box27970_2_gram14_run0 :=
  box27970_2_gram14_run0_eq

def box27970_2_gram14 : Tree 12 := .close 16 0x40a9a0b6ba74a753607276b175b170b1b78194b0a09571b461b4b781b451b031
private theorem box27970_2_gram14_checked : box27970_2_gram14.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box27970_2_gram14_run (by decide +kernel)

private def box27970_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram13_right.bind (run row27970Orientation.signs 15 0xa0b6ba74a753607276b175b171b461b470b461b3a05350b140b1b451b031))).map Grid.toRows)
private def box27970_2_gram15_run0 : Option (Grid 12) := box27970_2_gram15_run0Rows.map Grid.ofRows
private theorem box27970_2_gram15_run0_eq : (box27970_2_gram13_right.bind (run row27970Orientation.signs 15 0xa0b6ba74a753607276b175b171b461b470b461b3a05350b140b1b451b031)) = box27970_2_gram15_run0 := by decide +kernel

private theorem box27970_2_gram15_run : box27970_2_gram13_right.bind (run row27970Orientation.signs 15 0xa0b6ba74a753607276b175b171b461b470b461b3a05350b140b1b451b031) = box27970_2_gram15_run0 :=
  box27970_2_gram15_run0_eq

def box27970_2_gram15 : Tree 12 := .close 15 0xa0b6ba74a753607276b175b171b461b470b461b3a05350b140b1b451b031
private theorem box27970_2_gram15_checked : box27970_2_gram15.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box27970_2_gram15_run (by decide +kernel)

def box27970_2_gram13 : Tree 12 := .split 2 0x73b8b781 1 11 (27574946232350) box27970_2_gram14 box27970_2_gram15
private theorem box27970_2_gram13_checked : box27970_2_gram13.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box27970_2_gram13_run box27970_2_gram13_left_eq box27970_2_gram13_right_eq box27970_2_gram14_checked box27970_2_gram15_checked

private def box27970_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram12_right.bind (run row27970Orientation.signs 18 0x71b4b78171b4b78171b4b78163b996b471b4b78194b073b861b575b471b4b781b451b031))).map Grid.toRows)
private def box27970_2_gram16_run0 : Option (Grid 12) := box27970_2_gram16_run0Rows.map Grid.ofRows
private theorem box27970_2_gram16_run0_eq : (box27970_2_gram12_right.bind (run row27970Orientation.signs 18 0x71b4b78171b4b78171b4b78163b996b471b4b78194b073b861b575b471b4b781b451b031)) = box27970_2_gram16_run0 := by decide +kernel

private theorem box27970_2_gram16_run : box27970_2_gram12_right.bind (run row27970Orientation.signs 18 0x71b4b78171b4b78171b4b78163b996b471b4b78194b073b861b575b471b4b781b451b031) = box27970_2_gram16_run0 :=
  box27970_2_gram16_run0_eq

private def box27970_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram16_run0 0 0 1 11 (51217778849278) false).map Grid.toRows)
private def box27970_2_gram16_left : Option (Grid 12) := box27970_2_gram16_leftRows.map Grid.ofRows
private theorem box27970_2_gram16_left_eq : splitChild? row27970Orientation.signs box27970_2_gram16_run0 0 0 1 11 (51217778849278) false = box27970_2_gram16_left := by decide +kernel

private def box27970_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram16_run0 0 0 1 11 (51217778849278) true).map Grid.toRows)
private def box27970_2_gram16_right : Option (Grid 12) := box27970_2_gram16_rightRows.map Grid.ofRows
private theorem box27970_2_gram16_right_eq : splitChild? row27970Orientation.signs box27970_2_gram16_run0 0 0 1 11 (51217778849278) true = box27970_2_gram16_right := by decide +kernel

private def box27970_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram16_left.bind (run row27970Orientation.signs 22 0xa0b6ba74ba93b083a753a053607276b175b180b150b1b781a3b971b461b470b4ba74a75375b140b1b781b451))).map Grid.toRows)
private def box27970_2_gram17_run0 : Option (Grid 12) := box27970_2_gram17_run0Rows.map Grid.ofRows
private theorem box27970_2_gram17_run0_eq : (box27970_2_gram16_left.bind (run row27970Orientation.signs 22 0xa0b6ba74ba93b083a753a053607276b175b180b150b1b781a3b971b461b470b4ba74a75375b140b1b781b451)) = box27970_2_gram17_run0 := by decide +kernel

private theorem box27970_2_gram17_run : box27970_2_gram16_left.bind (run row27970Orientation.signs 22 0xa0b6ba74ba93b083a753a053607276b175b180b150b1b781a3b971b461b470b4ba74a75375b140b1b781b451) = box27970_2_gram17_run0 :=
  box27970_2_gram17_run0_eq

def box27970_2_gram17 : Tree 12 := .close 22 0xa0b6ba74ba93b083a753a053607276b175b180b150b1b781a3b971b461b470b4ba74a75375b140b1b781b451
private theorem box27970_2_gram17_checked : box27970_2_gram17.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram16_left = true :=
  Tree.checkToFrom_close_eq box27970_2_gram17_run (by decide +kernel)

private def box27970_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram16_right.bind (run row27970Orientation.signs 32 0xb0a9a0b6b0a6ba74ba93b083a753a05390536072a06276b150b1b781a3b971b461b480b470b4ba74b0836083a753a253607276b164b1b78153414031a3b973b843b8619863b471b461b480b470b4ba5491b3527375b184b143b152b140b1b781b451b031))).map Grid.toRows)
private def box27970_2_gram18_run0 : Option (Grid 12) := box27970_2_gram18_run0Rows.map Grid.ofRows
private theorem box27970_2_gram18_run0_eq : (box27970_2_gram16_right.bind (run row27970Orientation.signs 32 0xb0a9a0b6b0a6ba74ba93b083a753a05390536072a06276b150b1b781a3b971b461b480b470b4ba74b0836083a753a253607276b164b1b78153414031a3b973b843b8619863b471b461b480b470b4ba5491b3527375b184b143b152b140b1b781b451b031)) = box27970_2_gram18_run0 := by decide +kernel

private def box27970_2_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram18_run0.bind (run row27970Orientation.signs 18 0xb0a9a0b6b0a6ba74ba93b083a753a05390536072a06276b150b1b781a3b971b461b480b4))).map Grid.toRows)
private def box27970_2_gram18_run32 : Option (Grid 12) := box27970_2_gram18_run32Rows.map Grid.ofRows
private theorem box27970_2_gram18_run32_eq : (box27970_2_gram18_run0.bind (run row27970Orientation.signs 18 0xb0a9a0b6b0a6ba74ba93b083a753a05390536072a06276b150b1b781a3b971b461b480b4)) = box27970_2_gram18_run32 := by decide +kernel

private theorem box27970_2_gram18_run : box27970_2_gram16_right.bind (run row27970Orientation.signs 50 0xb0a9a0b6b0a6ba74ba93b083a753a05390536072a06276b150b1b781a3b971b461b480b470b4ba74b0836083a753a253607276b164b1b78153414031a3b973b843b8619863b471b461b480b470b4ba5491b3527375b184b143b152b140b1b781b451b031) = box27970_2_gram18_run32 :=
  run_from_eq row27970Orientation.signs 32 18 0xb0a9a0b6b0a6ba74ba93b083a753a05390536072a06276b150b1b781a3b971b461b480b470b4ba74b0836083a753a253607276b164b1b78153414031a3b973b843b8619863b471b461b480b470b4ba5491b3527375b184b143b152b140b1b781b451b031 box27970_2_gram18_run0_eq (box27970_2_gram18_run32_eq)

def box27970_2_gram18 : Tree 12 := .close 50 0xb0a9a0b6b0a6ba74ba93b083a753a05390536072a06276b150b1b781a3b971b461b480b470b4ba74b0836083a753a253607276b164b1b78153414031a3b973b843b8619863b471b461b480b470b4ba5491b3527375b184b143b152b140b1b781b451b031
private theorem box27970_2_gram18_checked : box27970_2_gram18.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box27970_2_gram18_run (by decide +kernel)

def box27970_2_gram16 : Tree 12 := .split 18 0x71b4b78171b4b78171b4b78163b996b471b4b78194b073b861b575b471b4b781b451b031 1 11 (51217778849278) box27970_2_gram17 box27970_2_gram18
private theorem box27970_2_gram16_checked : box27970_2_gram16.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box27970_2_gram16_run box27970_2_gram16_left_eq box27970_2_gram16_right_eq box27970_2_gram17_checked box27970_2_gram18_checked

def box27970_2_gram12 : Tree 12 := .split 8 0x61b363b996a5b08365988593809398b3 1 11 (39396362540814) box27970_2_gram13 box27970_2_gram16
private theorem box27970_2_gram12_checked : box27970_2_gram12.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram11_left = true :=
  Tree.checkToFrom_split_eq box27970_2_gram12_run box27970_2_gram12_left_eq box27970_2_gram12_right_eq box27970_2_gram13_checked box27970_2_gram16_checked

private def box27970_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram11_right.bind (run row27970Orientation.signs 3 0xb083809398b3))).map Grid.toRows)
private def box27970_2_gram19_run0 : Option (Grid 12) := box27970_2_gram19_run0Rows.map Grid.ofRows
private theorem box27970_2_gram19_run0_eq : (box27970_2_gram11_right.bind (run row27970Orientation.signs 3 0xb083809398b3)) = box27970_2_gram19_run0 := by decide +kernel

private theorem box27970_2_gram19_run : box27970_2_gram11_right.bind (run row27970Orientation.signs 3 0xb083809398b3) = box27970_2_gram19_run0 :=
  box27970_2_gram19_run0_eq

private def box27970_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram19_run0 0 0 1 11 (39396362540814) false).map Grid.toRows)
private def box27970_2_gram19_left : Option (Grid 12) := box27970_2_gram19_leftRows.map Grid.ofRows
private theorem box27970_2_gram19_left_eq : splitChild? row27970Orientation.signs box27970_2_gram19_run0 0 0 1 11 (39396362540814) false = box27970_2_gram19_left := by decide +kernel

private def box27970_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram19_run0 0 0 1 11 (39396362540814) true).map Grid.toRows)
private def box27970_2_gram19_right : Option (Grid 12) := box27970_2_gram19_rightRows.map Grid.ofRows
private theorem box27970_2_gram19_right_eq : splitChild? row27970Orientation.signs box27970_2_gram19_run0 0 0 1 11 (39396362540814) true = box27970_2_gram19_right := by decide +kernel

private def box27970_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram19_left.bind (run row27970Orientation.signs 32 0x6130631063b960988096908661b38063607263b180b19681768161b063b960729681768161b091b861b88193607270b1b781768191b861b8819391b361b091b8b031))).map Grid.toRows)
private def box27970_2_gram20_run0 : Option (Grid 12) := box27970_2_gram20_run0Rows.map Grid.ofRows
private theorem box27970_2_gram20_run0_eq : (box27970_2_gram19_left.bind (run row27970Orientation.signs 32 0x6130631063b960988096908661b38063607263b180b19681768161b063b960729681768161b091b861b88193607270b1b781768191b861b8819391b361b091b8b031)) = box27970_2_gram20_run0 := by decide +kernel

private def box27970_2_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram20_run0.bind (run row27970Orientation.signs 1 0x6130))).map Grid.toRows)
private def box27970_2_gram20_run32 : Option (Grid 12) := box27970_2_gram20_run32Rows.map Grid.ofRows
private theorem box27970_2_gram20_run32_eq : (box27970_2_gram20_run0.bind (run row27970Orientation.signs 1 0x6130)) = box27970_2_gram20_run32 := by decide +kernel

private theorem box27970_2_gram20_run : box27970_2_gram19_left.bind (run row27970Orientation.signs 33 0x6130631063b960988096908661b38063607263b180b19681768161b063b960729681768161b091b861b88193607270b1b781768191b861b8819391b361b091b8b031) = box27970_2_gram20_run32 :=
  run_from_eq row27970Orientation.signs 32 1 0x6130631063b960988096908661b38063607263b180b19681768161b063b960729681768161b091b861b88193607270b1b781768191b861b8819391b361b091b8b031 box27970_2_gram20_run0_eq (box27970_2_gram20_run32_eq)

def box27970_2_gram20 : Tree 12 := .close 33 0x6130631063b960988096908661b38063607263b180b19681768161b063b960729681768161b091b861b88193607270b1b781768191b861b8819391b361b091b8b031
private theorem box27970_2_gram20_checked : box27970_2_gram20.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram19_left = true :=
  Tree.checkToFrom_close_eq box27970_2_gram20_run (by decide +kernel)

private def box27970_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram19_right.bind (run row27970Orientation.signs 4 0x43b861b884b1b451))).map Grid.toRows)
private def box27970_2_gram21_run0 : Option (Grid 12) := box27970_2_gram21_run0Rows.map Grid.ofRows
private theorem box27970_2_gram21_run0_eq : (box27970_2_gram19_right.bind (run row27970Orientation.signs 4 0x43b861b884b1b451)) = box27970_2_gram21_run0 := by decide +kernel

private theorem box27970_2_gram21_run : box27970_2_gram19_right.bind (run row27970Orientation.signs 4 0x43b861b884b1b451) = box27970_2_gram21_run0 :=
  box27970_2_gram21_run0_eq

private def box27970_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram21_run0 0 0 3 11 (-122146276700064) false).map Grid.toRows)
private def box27970_2_gram21_left : Option (Grid 12) := box27970_2_gram21_leftRows.map Grid.ofRows
private theorem box27970_2_gram21_left_eq : splitChild? row27970Orientation.signs box27970_2_gram21_run0 0 0 3 11 (-122146276700064) false = box27970_2_gram21_left := by decide +kernel

private def box27970_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_2_gram21_run0 0 0 3 11 (-122146276700064) true).map Grid.toRows)
private def box27970_2_gram21_right : Option (Grid 12) := box27970_2_gram21_rightRows.map Grid.ofRows
private theorem box27970_2_gram21_right_eq : splitChild? row27970Orientation.signs box27970_2_gram21_run0 0 0 3 11 (-122146276700064) true = box27970_2_gram21_right := by decide +kernel

private def box27970_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram21_left.bind (run row27970Orientation.signs 32 0x321032b921b792b6b2a6a2819281a871827121b0b2a6ba74a8b3a7b3a1b3ba93a893a253a3b992b752b6ba74a7b3ba939781a3b9ba74a7b3ba93a3b9ba74a7b3ba93a3b973b8ba74b781a740a09571b470b450b140b1b781b03171b4b04343b1b78197b843b8659871b4859384b1b78198b391b381b3))).map Grid.toRows)
private def box27970_2_gram22_run0 : Option (Grid 12) := box27970_2_gram22_run0Rows.map Grid.ofRows
private theorem box27970_2_gram22_run0_eq : (box27970_2_gram21_left.bind (run row27970Orientation.signs 32 0x321032b921b792b6b2a6a2819281a871827121b0b2a6ba74a8b3a7b3a1b3ba93a893a253a3b992b752b6ba74a7b3ba939781a3b9ba74a7b3ba93a3b9ba74a7b3ba93a3b973b8ba74b781a740a09571b470b450b140b1b781b03171b4b04343b1b78197b843b8659871b4859384b1b78198b391b381b3)) = box27970_2_gram22_run0 := by decide +kernel

private def box27970_2_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram22_run0.bind (run row27970Orientation.signs 27 0x321032b921b792b6b2a6a2819281a871827121b0b2a6ba74a8b3a7b3a1b3ba93a893a253a3b992b752b6ba74a7b3ba939781a3b9ba74))).map Grid.toRows)
private def box27970_2_gram22_run32 : Option (Grid 12) := box27970_2_gram22_run32Rows.map Grid.ofRows
private theorem box27970_2_gram22_run32_eq : (box27970_2_gram22_run0.bind (run row27970Orientation.signs 27 0x321032b921b792b6b2a6a2819281a871827121b0b2a6ba74a8b3a7b3a1b3ba93a893a253a3b992b752b6ba74a7b3ba939781a3b9ba74)) = box27970_2_gram22_run32 := by decide +kernel

private theorem box27970_2_gram22_run : box27970_2_gram21_left.bind (run row27970Orientation.signs 59 0x321032b921b792b6b2a6a2819281a871827121b0b2a6ba74a8b3a7b3a1b3ba93a893a253a3b992b752b6ba74a7b3ba939781a3b9ba74a7b3ba93a3b9ba74a7b3ba93a3b973b8ba74b781a740a09571b470b450b140b1b781b03171b4b04343b1b78197b843b8659871b4859384b1b78198b391b381b3) = box27970_2_gram22_run32 :=
  run_from_eq row27970Orientation.signs 32 27 0x321032b921b792b6b2a6a2819281a871827121b0b2a6ba74a8b3a7b3a1b3ba93a893a253a3b992b752b6ba74a7b3ba939781a3b9ba74a7b3ba93a3b9ba74a7b3ba93a3b973b8ba74b781a740a09571b470b450b140b1b781b03171b4b04343b1b78197b843b8659871b4859384b1b78198b391b381b3 box27970_2_gram22_run0_eq (box27970_2_gram22_run32_eq)

def box27970_2_gram22 : Tree 12 := .close 59 0x321032b921b792b6b2a6a2819281a871827121b0b2a6ba74a8b3a7b3a1b3ba93a893a253a3b992b752b6ba74a7b3ba939781a3b9ba74a7b3ba93a3b9ba74a7b3ba93a3b973b8ba74b781a740a09571b470b450b140b1b781b03171b4b04343b1b78197b843b8659871b4859384b1b78198b391b381b3
private theorem box27970_2_gram22_checked : box27970_2_gram22.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram21_left = true :=
  Tree.checkToFrom_close_eq box27970_2_gram22_run (by decide +kernel)

private def box27970_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_2_gram21_right.bind (run row27970Orientation.signs 30 0xa0b6ba74a7b3ba93a043607276b170b160b1b781a3b973b871b461b48193ba43b78191b86198a09596b471b498b394b391b381b343b140b1b781b031))).map Grid.toRows)
private def box27970_2_gram23_run0 : Option (Grid 12) := box27970_2_gram23_run0Rows.map Grid.ofRows
private theorem box27970_2_gram23_run0_eq : (box27970_2_gram21_right.bind (run row27970Orientation.signs 30 0xa0b6ba74a7b3ba93a043607276b170b160b1b781a3b973b871b461b48193ba43b78191b86198a09596b471b498b394b391b381b343b140b1b781b031)) = box27970_2_gram23_run0 := by decide +kernel

private theorem box27970_2_gram23_run : box27970_2_gram21_right.bind (run row27970Orientation.signs 30 0xa0b6ba74a7b3ba93a043607276b170b160b1b781a3b973b871b461b48193ba43b78191b86198a09596b471b498b394b391b381b343b140b1b781b031) = box27970_2_gram23_run0 :=
  box27970_2_gram23_run0_eq

def box27970_2_gram23 : Tree 12 := .close 30 0xa0b6ba74a7b3ba93a043607276b170b160b1b781a3b973b871b461b48193ba43b78191b86198a09596b471b498b394b391b381b343b140b1b781b031
private theorem box27970_2_gram23_checked : box27970_2_gram23.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram21_right = true :=
  Tree.checkToFrom_close_eq box27970_2_gram23_run (by decide +kernel)

def box27970_2_gram21 : Tree 12 := .split 4 0x43b861b884b1b451 3 11 (-122146276700064) box27970_2_gram22 box27970_2_gram23
private theorem box27970_2_gram21_checked : box27970_2_gram21.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram19_right = true :=
  Tree.checkToFrom_split_eq box27970_2_gram21_run box27970_2_gram21_left_eq box27970_2_gram21_right_eq box27970_2_gram22_checked box27970_2_gram23_checked

def box27970_2_gram19 : Tree 12 := .split 3 0xb083809398b3 1 11 (39396362540814) box27970_2_gram20 box27970_2_gram21
private theorem box27970_2_gram19_checked : box27970_2_gram19.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box27970_2_gram19_run box27970_2_gram19_left_eq box27970_2_gram19_right_eq box27970_2_gram20_checked box27970_2_gram21_checked

def box27970_2_gram11 : Tree 12 := .split 0 0x0 3 11 (-133967693008528) box27970_2_gram12 box27970_2_gram19
private theorem box27970_2_gram11_checked : box27970_2_gram11.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box27970_2_gram11_run box27970_2_gram11_left_eq box27970_2_gram11_right_eq box27970_2_gram12_checked box27970_2_gram19_checked

def box27970_2_gram3 : Tree 12 := .split 0 0x0 3 11 (-157610525625456) box27970_2_gram4 box27970_2_gram11
theorem box27970_2_gram3_checked : box27970_2_gram3.checkToFrom row27970Orientation.signs (fun _ => false) box27970_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box27970_2_gram3_run box27970_2_gram3_left_eq box27970_2_gram3_right_eq box27970_2_gram4_checked box27970_2_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
