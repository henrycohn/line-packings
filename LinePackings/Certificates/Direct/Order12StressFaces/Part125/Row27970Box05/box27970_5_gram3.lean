module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box05.Bounds

/-! # Gram checks for row 27970 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27970_5_gram3_run : box27970_5_gram2_left.bind (run row27970Orientation.signs 0 0x0) = box27970_5_gram2_left :=
  run_from_zero row27970Orientation.signs 0 box27970_5_gram2_left

private def box27970_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram2_left 0 0 3 11 (-159249262494504) false).map Grid.toRows)
private def box27970_5_gram3_left : Option (Grid 12) := box27970_5_gram3_leftRows.map Grid.ofRows
private theorem box27970_5_gram3_left_eq : splitChild? row27970Orientation.signs box27970_5_gram2_left 0 0 3 11 (-159249262494504) false = box27970_5_gram3_left := by decide +kernel

private def box27970_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram2_left 0 0 3 11 (-159249262494504) true).map Grid.toRows)
private def box27970_5_gram3_right : Option (Grid 12) := box27970_5_gram3_rightRows.map Grid.ofRows
private theorem box27970_5_gram3_right_eq : splitChild? row27970Orientation.signs box27970_5_gram2_left 0 0 3 11 (-159249262494504) true = box27970_5_gram3_right := by decide +kernel

private theorem box27970_5_gram4_run : box27970_5_gram3_left.bind (run row27970Orientation.signs 0 0x0) = box27970_5_gram3_left :=
  run_from_zero row27970Orientation.signs 0 box27970_5_gram3_left

private def box27970_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram3_left 0 0 1 11 (42361172280489) false).map Grid.toRows)
private def box27970_5_gram4_left : Option (Grid 12) := box27970_5_gram4_leftRows.map Grid.ofRows
private theorem box27970_5_gram4_left_eq : splitChild? row27970Orientation.signs box27970_5_gram3_left 0 0 1 11 (42361172280489) false = box27970_5_gram4_left := by decide +kernel

private def box27970_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram3_left 0 0 1 11 (42361172280489) true).map Grid.toRows)
private def box27970_5_gram4_right : Option (Grid 12) := box27970_5_gram4_rightRows.map Grid.ofRows
private theorem box27970_5_gram4_right_eq : splitChild? row27970Orientation.signs box27970_5_gram3_left 0 0 1 11 (42361172280489) true = box27970_5_gram4_right := by decide +kernel

private def box27970_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram4_left.bind (run row27970Orientation.signs 3 0x63a9b781b031))).map Grid.toRows)
private def box27970_5_gram5_run0 : Option (Grid 12) := box27970_5_gram5_run0Rows.map Grid.ofRows
private theorem box27970_5_gram5_run0_eq : (box27970_5_gram4_left.bind (run row27970Orientation.signs 3 0x63a9b781b031)) = box27970_5_gram5_run0 := by decide +kernel

private theorem box27970_5_gram5_run : box27970_5_gram4_left.bind (run row27970Orientation.signs 3 0x63a9b781b031) = box27970_5_gram5_run0 :=
  box27970_5_gram5_run0_eq

private def box27970_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram5_run0 0 0 3 11 (-182626880537307) false).map Grid.toRows)
private def box27970_5_gram5_left : Option (Grid 12) := box27970_5_gram5_leftRows.map Grid.ofRows
private theorem box27970_5_gram5_left_eq : splitChild? row27970Orientation.signs box27970_5_gram5_run0 0 0 3 11 (-182626880537307) false = box27970_5_gram5_left := by decide +kernel

private def box27970_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram5_run0 0 0 3 11 (-182626880537307) true).map Grid.toRows)
private def box27970_5_gram5_right : Option (Grid 12) := box27970_5_gram5_rightRows.map Grid.ofRows
private theorem box27970_5_gram5_right_eq : splitChild? row27970Orientation.signs box27970_5_gram5_run0 0 0 3 11 (-182626880537307) true = box27970_5_gram5_right := by decide +kernel

private def box27970_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram5_left.bind (run row27970Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27970_5_gram6_run0 : Option (Grid 12) := box27970_5_gram6_run0Rows.map Grid.ofRows
private theorem box27970_5_gram6_run0_eq : (box27970_5_gram5_left.bind (run row27970Orientation.signs 1 0xb031)) = box27970_5_gram6_run0 := by decide +kernel

private theorem box27970_5_gram6_run : box27970_5_gram5_left.bind (run row27970Orientation.signs 1 0xb031) = box27970_5_gram6_run0 :=
  box27970_5_gram6_run0_eq

def box27970_5_gram6 : Tree 12 := .close 1 0xb031
private theorem box27970_5_gram6_checked : box27970_5_gram6.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box27970_5_gram6_run (by decide +kernel)

private def box27970_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram5_right.bind (run row27970Orientation.signs 11 0xb08380b1b08380b1b083809173b8619898b391b361b3))).map Grid.toRows)
private def box27970_5_gram7_run0 : Option (Grid 12) := box27970_5_gram7_run0Rows.map Grid.ofRows
private theorem box27970_5_gram7_run0_eq : (box27970_5_gram5_right.bind (run row27970Orientation.signs 11 0xb08380b1b08380b1b083809173b8619898b391b361b3)) = box27970_5_gram7_run0 := by decide +kernel

private theorem box27970_5_gram7_run : box27970_5_gram5_right.bind (run row27970Orientation.signs 11 0xb08380b1b08380b1b083809173b8619898b391b361b3) = box27970_5_gram7_run0 :=
  box27970_5_gram7_run0_eq

private def box27970_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram7_run0 0 0 1 11 (30672363259087) false).map Grid.toRows)
private def box27970_5_gram7_left : Option (Grid 12) := box27970_5_gram7_leftRows.map Grid.ofRows
private theorem box27970_5_gram7_left_eq : splitChild? row27970Orientation.signs box27970_5_gram7_run0 0 0 1 11 (30672363259087) false = box27970_5_gram7_left := by decide +kernel

private def box27970_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram7_run0 0 0 1 11 (30672363259087) true).map Grid.toRows)
private def box27970_5_gram7_right : Option (Grid 12) := box27970_5_gram7_rightRows.map Grid.ofRows
private theorem box27970_5_gram7_right_eq : splitChild? row27970Orientation.signs box27970_5_gram7_run0 0 0 1 11 (30672363259087) true = box27970_5_gram7_right := by decide +kernel

private def box27970_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram7_left.bind (run row27970Orientation.signs 15 0x1063607276b163b161b063b9607276b170b1b781968171b461b4b781b451))).map Grid.toRows)
private def box27970_5_gram8_run0 : Option (Grid 12) := box27970_5_gram8_run0Rows.map Grid.ofRows
private theorem box27970_5_gram8_run0_eq : (box27970_5_gram7_left.bind (run row27970Orientation.signs 15 0x1063607276b163b161b063b9607276b170b1b781968171b461b4b781b451)) = box27970_5_gram8_run0 := by decide +kernel

private theorem box27970_5_gram8_run : box27970_5_gram7_left.bind (run row27970Orientation.signs 15 0x1063607276b163b161b063b9607276b170b1b781968171b461b4b781b451) = box27970_5_gram8_run0 :=
  box27970_5_gram8_run0_eq

def box27970_5_gram8 : Tree 12 := .close 15 0x1063607276b163b161b063b9607276b170b1b781968171b461b4b781b451
private theorem box27970_5_gram8_checked : box27970_5_gram8.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box27970_5_gram8_run (by decide +kernel)

private def box27970_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram7_right.bind (run row27970Orientation.signs 25 0xb0a6ba74ba53a753a0536072a06276b170b160b1b781a3b9619871b461b4ba7491b3a75360b275b164b153b150b1b451b031))).map Grid.toRows)
private def box27970_5_gram9_run0 : Option (Grid 12) := box27970_5_gram9_run0Rows.map Grid.ofRows
private theorem box27970_5_gram9_run0_eq : (box27970_5_gram7_right.bind (run row27970Orientation.signs 25 0xb0a6ba74ba53a753a0536072a06276b170b160b1b781a3b9619871b461b4ba7491b3a75360b275b164b153b150b1b451b031)) = box27970_5_gram9_run0 := by decide +kernel

private theorem box27970_5_gram9_run : box27970_5_gram7_right.bind (run row27970Orientation.signs 25 0xb0a6ba74ba53a753a0536072a06276b170b160b1b781a3b9619871b461b4ba7491b3a75360b275b164b153b150b1b451b031) = box27970_5_gram9_run0 :=
  box27970_5_gram9_run0_eq

def box27970_5_gram9 : Tree 12 := .close 25 0xb0a6ba74ba53a753a0536072a06276b170b160b1b781a3b9619871b461b4ba7491b3a75360b275b164b153b150b1b451b031
private theorem box27970_5_gram9_checked : box27970_5_gram9.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box27970_5_gram9_run (by decide +kernel)

def box27970_5_gram7 : Tree 12 := .split 11 0xb08380b1b08380b1b083809173b8619898b391b361b3 1 11 (30672363259087) box27970_5_gram8 box27970_5_gram9
private theorem box27970_5_gram7_checked : box27970_5_gram7.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box27970_5_gram7_run box27970_5_gram7_left_eq box27970_5_gram7_right_eq box27970_5_gram8_checked box27970_5_gram9_checked

def box27970_5_gram5 : Tree 12 := .split 3 0x63a9b781b031 3 11 (-182626880537307) box27970_5_gram6 box27970_5_gram7
private theorem box27970_5_gram5_checked : box27970_5_gram5.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box27970_5_gram5_run box27970_5_gram5_left_eq box27970_5_gram5_right_eq box27970_5_gram6_checked box27970_5_gram7_checked

private def box27970_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram4_right.bind (run row27970Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27970_5_gram10_run0 : Option (Grid 12) := box27970_5_gram10_run0Rows.map Grid.ofRows
private theorem box27970_5_gram10_run0_eq : (box27970_5_gram4_right.bind (run row27970Orientation.signs 1 0xb031)) = box27970_5_gram10_run0 := by decide +kernel

private theorem box27970_5_gram10_run : box27970_5_gram4_right.bind (run row27970Orientation.signs 1 0xb031) = box27970_5_gram10_run0 :=
  box27970_5_gram10_run0_eq

def box27970_5_gram10 : Tree 12 := .close 1 0xb031
private theorem box27970_5_gram10_checked : box27970_5_gram10.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box27970_5_gram10_run (by decide +kernel)

def box27970_5_gram4 : Tree 12 := .split 0 0x0 1 11 (42361172280489) box27970_5_gram5 box27970_5_gram10
private theorem box27970_5_gram4_checked : box27970_5_gram4.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box27970_5_gram4_run box27970_5_gram4_left_eq box27970_5_gram4_right_eq box27970_5_gram5_checked box27970_5_gram10_checked

private theorem box27970_5_gram11_run : box27970_5_gram3_right.bind (run row27970Orientation.signs 0 0x0) = box27970_5_gram3_right :=
  run_from_zero row27970Orientation.signs 0 box27970_5_gram3_right

private def box27970_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram3_right 0 0 1 11 (42361172280489) false).map Grid.toRows)
private def box27970_5_gram11_left : Option (Grid 12) := box27970_5_gram11_leftRows.map Grid.ofRows
private theorem box27970_5_gram11_left_eq : splitChild? row27970Orientation.signs box27970_5_gram3_right 0 0 1 11 (42361172280489) false = box27970_5_gram11_left := by decide +kernel

private def box27970_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram3_right 0 0 1 11 (42361172280489) true).map Grid.toRows)
private def box27970_5_gram11_right : Option (Grid 12) := box27970_5_gram11_rightRows.map Grid.ofRows
private theorem box27970_5_gram11_right_eq : splitChild? row27970Orientation.signs box27970_5_gram3_right 0 0 1 11 (42361172280489) true = box27970_5_gram11_right := by decide +kernel

private def box27970_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram11_left.bind (run row27970Orientation.signs 1 0xb451))).map Grid.toRows)
private def box27970_5_gram12_run0 : Option (Grid 12) := box27970_5_gram12_run0Rows.map Grid.ofRows
private theorem box27970_5_gram12_run0_eq : (box27970_5_gram11_left.bind (run row27970Orientation.signs 1 0xb451)) = box27970_5_gram12_run0 := by decide +kernel

private theorem box27970_5_gram12_run : box27970_5_gram11_left.bind (run row27970Orientation.signs 1 0xb451) = box27970_5_gram12_run0 :=
  box27970_5_gram12_run0_eq

private def box27970_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram12_run0 0 0 3 11 (-135871644451701) false).map Grid.toRows)
private def box27970_5_gram12_left : Option (Grid 12) := box27970_5_gram12_leftRows.map Grid.ofRows
private theorem box27970_5_gram12_left_eq : splitChild? row27970Orientation.signs box27970_5_gram12_run0 0 0 3 11 (-135871644451701) false = box27970_5_gram12_left := by decide +kernel

private def box27970_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram12_run0 0 0 3 11 (-135871644451701) true).map Grid.toRows)
private def box27970_5_gram12_right : Option (Grid 12) := box27970_5_gram12_rightRows.map Grid.ofRows
private theorem box27970_5_gram12_right_eq : splitChild? row27970Orientation.signs box27970_5_gram12_run0 0 0 3 11 (-135871644451701) true = box27970_5_gram12_right := by decide +kernel

private def box27970_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram12_left.bind (run row27970Orientation.signs 19 0xb08380b1b08380b1b08380b1619861b3b08380b163b996a5b08365988593809398b391b3b031))).map Grid.toRows)
private def box27970_5_gram13_run0 : Option (Grid 12) := box27970_5_gram13_run0Rows.map Grid.ofRows
private theorem box27970_5_gram13_run0_eq : (box27970_5_gram12_left.bind (run row27970Orientation.signs 19 0xb08380b1b08380b1b08380b1619861b3b08380b163b996a5b08365988593809398b391b3b031)) = box27970_5_gram13_run0 := by decide +kernel

private theorem box27970_5_gram13_run : box27970_5_gram12_left.bind (run row27970Orientation.signs 19 0xb08380b1b08380b1b08380b1619861b3b08380b163b996a5b08365988593809398b391b3b031) = box27970_5_gram13_run0 :=
  box27970_5_gram13_run0_eq

private def box27970_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram13_run0 0 0 1 11 (30672363259087) false).map Grid.toRows)
private def box27970_5_gram13_left : Option (Grid 12) := box27970_5_gram13_leftRows.map Grid.ofRows
private theorem box27970_5_gram13_left_eq : splitChild? row27970Orientation.signs box27970_5_gram13_run0 0 0 1 11 (30672363259087) false = box27970_5_gram13_left := by decide +kernel

private def box27970_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram13_run0 0 0 1 11 (30672363259087) true).map Grid.toRows)
private def box27970_5_gram13_right : Option (Grid 12) := box27970_5_gram13_rightRows.map Grid.ofRows
private theorem box27970_5_gram13_right_eq : splitChild? row27970Orientation.signs box27970_5_gram13_run0 0 0 1 11 (30672363259087) true = box27970_5_gram13_right := by decide +kernel

private def box27970_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram13_left.bind (run row27970Orientation.signs 22 0x6083607276b163b170b1b78161b063b996b471b4607276b170b1b78194b071b461b480b140b1b781b451b031))).map Grid.toRows)
private def box27970_5_gram14_run0 : Option (Grid 12) := box27970_5_gram14_run0Rows.map Grid.ofRows
private theorem box27970_5_gram14_run0_eq : (box27970_5_gram13_left.bind (run row27970Orientation.signs 22 0x6083607276b163b170b1b78161b063b996b471b4607276b170b1b78194b071b461b480b140b1b781b451b031)) = box27970_5_gram14_run0 := by decide +kernel

private theorem box27970_5_gram14_run : box27970_5_gram13_left.bind (run row27970Orientation.signs 22 0x6083607276b163b170b1b78161b063b996b471b4607276b170b1b78194b071b461b480b140b1b781b451b031) = box27970_5_gram14_run0 :=
  box27970_5_gram14_run0_eq

def box27970_5_gram14 : Tree 12 := .close 22 0x6083607276b163b170b1b78161b063b996b471b4607276b170b1b78194b071b461b480b140b1b781b451b031
private theorem box27970_5_gram14_checked : box27970_5_gram14.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box27970_5_gram14_run (by decide +kernel)

private def box27970_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram13_right.bind (run row27970Orientation.signs 27 0x40a9a0b6a095ba74b083a753607276b175b180b170b150b140b1b78194b073b8619871b461b491b3b08364b180b140b1b781b451b031))).map Grid.toRows)
private def box27970_5_gram15_run0 : Option (Grid 12) := box27970_5_gram15_run0Rows.map Grid.ofRows
private theorem box27970_5_gram15_run0_eq : (box27970_5_gram13_right.bind (run row27970Orientation.signs 27 0x40a9a0b6a095ba74b083a753607276b175b180b170b150b140b1b78194b073b8619871b461b491b3b08364b180b140b1b781b451b031)) = box27970_5_gram15_run0 := by decide +kernel

private theorem box27970_5_gram15_run : box27970_5_gram13_right.bind (run row27970Orientation.signs 27 0x40a9a0b6a095ba74b083a753607276b175b180b170b150b140b1b78194b073b8619871b461b491b3b08364b180b140b1b781b451b031) = box27970_5_gram15_run0 :=
  box27970_5_gram15_run0_eq

def box27970_5_gram15 : Tree 12 := .close 27 0x40a9a0b6a095ba74b083a753607276b175b180b170b150b140b1b78194b073b8619871b461b491b3b08364b180b140b1b781b451b031
private theorem box27970_5_gram15_checked : box27970_5_gram15.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box27970_5_gram15_run (by decide +kernel)

def box27970_5_gram13 : Tree 12 := .split 19 0xb08380b1b08380b1b08380b1619861b3b08380b163b996a5b08365988593809398b391b3b031 1 11 (30672363259087) box27970_5_gram14 box27970_5_gram15
private theorem box27970_5_gram13_checked : box27970_5_gram13.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram12_left = true :=
  Tree.checkToFrom_split_eq box27970_5_gram13_run box27970_5_gram13_left_eq box27970_5_gram13_right_eq box27970_5_gram14_checked box27970_5_gram15_checked

private def box27970_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram12_right.bind (run row27970Orientation.signs 16 0x73b8b781819384b191b861b88193b03191b88193b08391b3a893809391b898b3))).map Grid.toRows)
private def box27970_5_gram16_run0 : Option (Grid 12) := box27970_5_gram16_run0Rows.map Grid.ofRows
private theorem box27970_5_gram16_run0_eq : (box27970_5_gram12_right.bind (run row27970Orientation.signs 16 0x73b8b781819384b191b861b88193b03191b88193b08391b3a893809391b898b3)) = box27970_5_gram16_run0 := by decide +kernel

private theorem box27970_5_gram16_run : box27970_5_gram12_right.bind (run row27970Orientation.signs 16 0x73b8b781819384b191b861b88193b03191b88193b08391b3a893809391b898b3) = box27970_5_gram16_run0 :=
  box27970_5_gram16_run0_eq

private def box27970_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram16_run0 0 0 1 11 (30672363259087) false).map Grid.toRows)
private def box27970_5_gram16_left : Option (Grid 12) := box27970_5_gram16_leftRows.map Grid.ofRows
private theorem box27970_5_gram16_left_eq : splitChild? row27970Orientation.signs box27970_5_gram16_run0 0 0 1 11 (30672363259087) false = box27970_5_gram16_left := by decide +kernel

private def box27970_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram16_run0 0 0 1 11 (30672363259087) true).map Grid.toRows)
private def box27970_5_gram16_right : Option (Grid 12) := box27970_5_gram16_rightRows.map Grid.ofRows
private theorem box27970_5_gram16_right_eq : splitChild? row27970Orientation.signs box27970_5_gram16_run0 0 0 1 11 (30672363259087) true = box27970_5_gram16_right := by decide +kernel

private def box27970_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram16_left.bind (run row27970Orientation.signs 31 0x86b186906130631063b9609861b3968380636372607276b173b170b1b781768161b063b996b471b494b3607276b143b180b170b1b7814381b451b03161b0))).map Grid.toRows)
private def box27970_5_gram17_run0 : Option (Grid 12) := box27970_5_gram17_run0Rows.map Grid.ofRows
private theorem box27970_5_gram17_run0_eq : (box27970_5_gram16_left.bind (run row27970Orientation.signs 31 0x86b186906130631063b9609861b3968380636372607276b173b170b1b781768161b063b996b471b494b3607276b143b180b170b1b7814381b451b03161b0)) = box27970_5_gram17_run0 := by decide +kernel

private theorem box27970_5_gram17_run : box27970_5_gram16_left.bind (run row27970Orientation.signs 31 0x86b186906130631063b9609861b3968380636372607276b173b170b1b781768161b063b996b471b494b3607276b143b180b170b1b7814381b451b03161b0) = box27970_5_gram17_run0 :=
  box27970_5_gram17_run0_eq

def box27970_5_gram17 : Tree 12 := .close 31 0x86b186906130631063b9609861b3968380636372607276b173b170b1b781768161b063b996b471b494b3607276b143b180b170b1b7814381b451b03161b0
private theorem box27970_5_gram17_checked : box27970_5_gram17.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box27970_5_gram17_run (by decide +kernel)

private def box27970_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram16_right.bind (run row27970Orientation.signs 32 0xa086a095a874908360838063a7536372607276b175b173b170b1b7813270a3b963b973b861b8a89596b471b461b470b494b3ba4385b184b143b180b170b150b140b1b7814381b451b031))).map Grid.toRows)
private def box27970_5_gram18_run0 : Option (Grid 12) := box27970_5_gram18_run0Rows.map Grid.ofRows
private theorem box27970_5_gram18_run0_eq : (box27970_5_gram16_right.bind (run row27970Orientation.signs 32 0xa086a095a874908360838063a7536372607276b175b173b170b1b7813270a3b963b973b861b8a89596b471b461b470b494b3ba4385b184b143b180b170b150b140b1b7814381b451b031)) = box27970_5_gram18_run0 := by decide +kernel

private def box27970_5_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram18_run0.bind (run row27970Orientation.signs 5 0xa086a095a87490836083))).map Grid.toRows)
private def box27970_5_gram18_run32 : Option (Grid 12) := box27970_5_gram18_run32Rows.map Grid.ofRows
private theorem box27970_5_gram18_run32_eq : (box27970_5_gram18_run0.bind (run row27970Orientation.signs 5 0xa086a095a87490836083)) = box27970_5_gram18_run32 := by decide +kernel

private theorem box27970_5_gram18_run : box27970_5_gram16_right.bind (run row27970Orientation.signs 37 0xa086a095a874908360838063a7536372607276b175b173b170b1b7813270a3b963b973b861b8a89596b471b461b470b494b3ba4385b184b143b180b170b150b140b1b7814381b451b031) = box27970_5_gram18_run32 :=
  run_from_eq row27970Orientation.signs 32 5 0xa086a095a874908360838063a7536372607276b175b173b170b1b7813270a3b963b973b861b8a89596b471b461b470b494b3ba4385b184b143b180b170b150b140b1b7814381b451b031 box27970_5_gram18_run0_eq (box27970_5_gram18_run32_eq)

def box27970_5_gram18 : Tree 12 := .close 37 0xa086a095a874908360838063a7536372607276b175b173b170b1b7813270a3b963b973b861b8a89596b471b461b470b494b3ba4385b184b143b180b170b150b140b1b7814381b451b031
private theorem box27970_5_gram18_checked : box27970_5_gram18.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box27970_5_gram18_run (by decide +kernel)

def box27970_5_gram16 : Tree 12 := .split 16 0x73b8b781819384b191b861b88193b03191b88193b08391b3a893809391b898b3 1 11 (30672363259087) box27970_5_gram17 box27970_5_gram18
private theorem box27970_5_gram16_checked : box27970_5_gram16.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram12_right = true :=
  Tree.checkToFrom_split_eq box27970_5_gram16_run box27970_5_gram16_left_eq box27970_5_gram16_right_eq box27970_5_gram17_checked box27970_5_gram18_checked

def box27970_5_gram12 : Tree 12 := .split 1 0xb451 3 11 (-135871644451701) box27970_5_gram13 box27970_5_gram16
private theorem box27970_5_gram12_checked : box27970_5_gram12.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram11_left = true :=
  Tree.checkToFrom_split_eq box27970_5_gram12_run box27970_5_gram12_left_eq box27970_5_gram12_right_eq box27970_5_gram13_checked box27970_5_gram16_checked

private def box27970_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram11_right.bind (run row27970Orientation.signs 4 0x61b884b1b451b031))).map Grid.toRows)
private def box27970_5_gram19_run0 : Option (Grid 12) := box27970_5_gram19_run0Rows.map Grid.ofRows
private theorem box27970_5_gram19_run0_eq : (box27970_5_gram11_right.bind (run row27970Orientation.signs 4 0x61b884b1b451b031)) = box27970_5_gram19_run0 := by decide +kernel

private theorem box27970_5_gram19_run : box27970_5_gram11_right.bind (run row27970Orientation.signs 4 0x61b884b1b451b031) = box27970_5_gram19_run0 :=
  box27970_5_gram19_run0_eq

private def box27970_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram19_run0 0 0 3 11 (-135871644451701) false).map Grid.toRows)
private def box27970_5_gram19_left : Option (Grid 12) := box27970_5_gram19_leftRows.map Grid.ofRows
private theorem box27970_5_gram19_left_eq : splitChild? row27970Orientation.signs box27970_5_gram19_run0 0 0 3 11 (-135871644451701) false = box27970_5_gram19_left := by decide +kernel

private def box27970_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram19_run0 0 0 3 11 (-135871644451701) true).map Grid.toRows)
private def box27970_5_gram19_right : Option (Grid 12) := box27970_5_gram19_rightRows.map Grid.ofRows
private theorem box27970_5_gram19_right_eq : splitChild? row27970Orientation.signs box27970_5_gram19_run0 0 0 3 11 (-135871644451701) true = box27970_5_gram19_right := by decide +kernel

private def box27970_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram19_left.bind (run row27970Orientation.signs 5 0xb0838091619898b391b3))).map Grid.toRows)
private def box27970_5_gram20_run0 : Option (Grid 12) := box27970_5_gram20_run0Rows.map Grid.ofRows
private theorem box27970_5_gram20_run0_eq : (box27970_5_gram19_left.bind (run row27970Orientation.signs 5 0xb0838091619898b391b3)) = box27970_5_gram20_run0 := by decide +kernel

private theorem box27970_5_gram20_run : box27970_5_gram19_left.bind (run row27970Orientation.signs 5 0xb0838091619898b391b3) = box27970_5_gram20_run0 :=
  box27970_5_gram20_run0_eq

private def box27970_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram20_run0 0 0 1 11 (54049981301890) false).map Grid.toRows)
private def box27970_5_gram20_left : Option (Grid 12) := box27970_5_gram20_leftRows.map Grid.ofRows
private theorem box27970_5_gram20_left_eq : splitChild? row27970Orientation.signs box27970_5_gram20_run0 0 0 1 11 (54049981301890) false = box27970_5_gram20_left := by decide +kernel

private def box27970_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram20_run0 0 0 1 11 (54049981301890) true).map Grid.toRows)
private def box27970_5_gram20_right : Option (Grid 12) := box27970_5_gram20_rightRows.map Grid.ofRows
private theorem box27970_5_gram20_right_eq : splitChild? row27970Orientation.signs box27970_5_gram20_run0 0 0 1 11 (54049981301890) true = box27970_5_gram20_right := by decide +kernel

private def box27970_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram20_left.bind (run row27970Orientation.signs 32 0xb0a6ba74ba93b083a753a0536072706276b180b150b1b78161b0a3b9a0b671b470b4ba7461b3b0836083a753607276b175b180b1b781a3b963b973b896b471b470b4ba7440b1b781534194b0a74043b863b471b461b470b4b083a05384b164b143b180b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_5_gram21_run0 : Option (Grid 12) := box27970_5_gram21_run0Rows.map Grid.ofRows
private theorem box27970_5_gram21_run0_eq : (box27970_5_gram20_left.bind (run row27970Orientation.signs 32 0xb0a6ba74ba93b083a753a0536072706276b180b150b1b78161b0a3b9a0b671b470b4ba7461b3b0836083a753607276b175b180b1b781a3b963b973b896b471b470b4ba7440b1b781534194b0a74043b863b471b461b470b4b083a05384b164b143b180b150b140b1b781b451b031)) = box27970_5_gram21_run0 := by decide +kernel

private def box27970_5_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram21_run0.bind (run row27970Orientation.signs 23 0xb0a6ba74ba93b083a753a0536072706276b180b150b1b78161b0a3b9a0b671b470b4ba7461b3b0836083a7536072))).map Grid.toRows)
private def box27970_5_gram21_run32 : Option (Grid 12) := box27970_5_gram21_run32Rows.map Grid.ofRows
private theorem box27970_5_gram21_run32_eq : (box27970_5_gram21_run0.bind (run row27970Orientation.signs 23 0xb0a6ba74ba93b083a753a0536072706276b180b150b1b78161b0a3b9a0b671b470b4ba7461b3b0836083a7536072)) = box27970_5_gram21_run32 := by decide +kernel

private theorem box27970_5_gram21_run : box27970_5_gram20_left.bind (run row27970Orientation.signs 55 0xb0a6ba74ba93b083a753a0536072706276b180b150b1b78161b0a3b9a0b671b470b4ba7461b3b0836083a753607276b175b180b1b781a3b963b973b896b471b470b4ba7440b1b781534194b0a74043b863b471b461b470b4b083a05384b164b143b180b150b140b1b781b451b031) = box27970_5_gram21_run32 :=
  run_from_eq row27970Orientation.signs 32 23 0xb0a6ba74ba93b083a753a0536072706276b180b150b1b78161b0a3b9a0b671b470b4ba7461b3b0836083a753607276b175b180b1b781a3b963b973b896b471b470b4ba7440b1b781534194b0a74043b863b471b461b470b4b083a05384b164b143b180b150b140b1b781b451b031 box27970_5_gram21_run0_eq (box27970_5_gram21_run32_eq)

def box27970_5_gram21 : Tree 12 := .close 55 0xb0a6ba74ba93b083a753a0536072706276b180b150b1b78161b0a3b9a0b671b470b4ba7461b3b0836083a753607276b175b180b1b781a3b963b973b896b471b470b4ba7440b1b781534194b0a74043b863b471b461b470b4b083a05384b164b143b180b150b140b1b781b451b031
private theorem box27970_5_gram21_checked : box27970_5_gram21.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram20_left = true :=
  Tree.checkToFrom_close_eq box27970_5_gram21_run (by decide +kernel)

private def box27970_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram20_right.bind (run row27970Orientation.signs 32 0x732073b832a670b4b0a3ba93a253a053a062a231a1b032502130a3b963b952b632a6ba7465a36083a753a253a05350b140b1b78196815341a3b963b943b86198ba7498b391b38193b0835273a7539681b3415341a3b973b843b875b463b461b480b4ba5491b360b284b164b143b152b1b781b451b031))).map Grid.toRows)
private def box27970_5_gram22_run0 : Option (Grid 12) := box27970_5_gram22_run0Rows.map Grid.ofRows
private theorem box27970_5_gram22_run0_eq : (box27970_5_gram20_right.bind (run row27970Orientation.signs 32 0x732073b832a670b4b0a3ba93a253a053a062a231a1b032502130a3b963b952b632a6ba7465a36083a753a253a05350b140b1b78196815341a3b963b943b86198ba7498b391b38193b0835273a7539681b3415341a3b973b843b875b463b461b480b4ba5491b360b284b164b143b152b1b781b451b031)) = box27970_5_gram22_run0 := by decide +kernel

private def box27970_5_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram22_run0.bind (run row27970Orientation.signs 27 0x732073b832a670b4b0a3ba93a253a053a062a231a1b032502130a3b963b952b632a6ba7465a36083a753a253a05350b140b1b7819681))).map Grid.toRows)
private def box27970_5_gram22_run32 : Option (Grid 12) := box27970_5_gram22_run32Rows.map Grid.ofRows
private theorem box27970_5_gram22_run32_eq : (box27970_5_gram22_run0.bind (run row27970Orientation.signs 27 0x732073b832a670b4b0a3ba93a253a053a062a231a1b032502130a3b963b952b632a6ba7465a36083a753a253a05350b140b1b7819681)) = box27970_5_gram22_run32 := by decide +kernel

private theorem box27970_5_gram22_run : box27970_5_gram20_right.bind (run row27970Orientation.signs 59 0x732073b832a670b4b0a3ba93a253a053a062a231a1b032502130a3b963b952b632a6ba7465a36083a753a253a05350b140b1b78196815341a3b963b943b86198ba7498b391b38193b0835273a7539681b3415341a3b973b843b875b463b461b480b4ba5491b360b284b164b143b152b1b781b451b031) = box27970_5_gram22_run32 :=
  run_from_eq row27970Orientation.signs 32 27 0x732073b832a670b4b0a3ba93a253a053a062a231a1b032502130a3b963b952b632a6ba7465a36083a753a253a05350b140b1b78196815341a3b963b943b86198ba7498b391b38193b0835273a7539681b3415341a3b973b843b875b463b461b480b4ba5491b360b284b164b143b152b1b781b451b031 box27970_5_gram22_run0_eq (box27970_5_gram22_run32_eq)

def box27970_5_gram22 : Tree 12 := .close 59 0x732073b832a670b4b0a3ba93a253a053a062a231a1b032502130a3b963b952b632a6ba7465a36083a753a253a05350b140b1b78196815341a3b963b943b86198ba7498b391b38193b0835273a7539681b3415341a3b973b843b875b463b461b480b4ba5491b360b284b164b143b152b1b781b451b031
private theorem box27970_5_gram22_checked : box27970_5_gram22.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram20_right = true :=
  Tree.checkToFrom_close_eq box27970_5_gram22_run (by decide +kernel)

def box27970_5_gram20 : Tree 12 := .split 5 0xb0838091619898b391b3 1 11 (54049981301890) box27970_5_gram21 box27970_5_gram22
private theorem box27970_5_gram20_checked : box27970_5_gram20.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram19_left = true :=
  Tree.checkToFrom_split_eq box27970_5_gram20_run box27970_5_gram20_left_eq box27970_5_gram20_right_eq box27970_5_gram21_checked box27970_5_gram22_checked

private def box27970_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram19_right.bind (run row27970Orientation.signs 8 0x61b363b996b494b0b083809343b898b3))).map Grid.toRows)
private def box27970_5_gram23_run0 : Option (Grid 12) := box27970_5_gram23_run0Rows.map Grid.ofRows
private theorem box27970_5_gram23_run0_eq : (box27970_5_gram19_right.bind (run row27970Orientation.signs 8 0x61b363b996b494b0b083809343b898b3)) = box27970_5_gram23_run0 := by decide +kernel

private theorem box27970_5_gram23_run : box27970_5_gram19_right.bind (run row27970Orientation.signs 8 0x61b363b996b494b0b083809343b898b3) = box27970_5_gram23_run0 :=
  box27970_5_gram23_run0_eq

private def box27970_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram23_run0 0 0 1 11 (54049981301890) false).map Grid.toRows)
private def box27970_5_gram23_left : Option (Grid 12) := box27970_5_gram23_leftRows.map Grid.ofRows
private theorem box27970_5_gram23_left_eq : splitChild? row27970Orientation.signs box27970_5_gram23_run0 0 0 1 11 (54049981301890) false = box27970_5_gram23_left := by decide +kernel

private def box27970_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram23_run0 0 0 1 11 (54049981301890) true).map Grid.toRows)
private def box27970_5_gram23_right : Option (Grid 12) := box27970_5_gram23_rightRows.map Grid.ofRows
private theorem box27970_5_gram23_right_eq : splitChild? row27970Orientation.signs box27970_5_gram23_run0 0 0 1 11 (54049981301890) true = box27970_5_gram23_right := by decide +kernel

private def box27970_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram23_left.bind (run row27970Orientation.signs 30 0xb0a6607276b160b161b0ba40a0b661b3ba43a043607276b170b140b1b781b031a3b963b9a09596b471b461b494b381b3ba43b04343b150b1b781b451))).map Grid.toRows)
private def box27970_5_gram24_run0 : Option (Grid 12) := box27970_5_gram24_run0Rows.map Grid.ofRows
private theorem box27970_5_gram24_run0_eq : (box27970_5_gram23_left.bind (run row27970Orientation.signs 30 0xb0a6607276b160b161b0ba40a0b661b3ba43a043607276b170b140b1b781b031a3b963b9a09596b471b461b494b381b3ba43b04343b150b1b781b451)) = box27970_5_gram24_run0 := by decide +kernel

private theorem box27970_5_gram24_run : box27970_5_gram23_left.bind (run row27970Orientation.signs 30 0xb0a6607276b160b161b0ba40a0b661b3ba43a043607276b170b140b1b781b031a3b963b9a09596b471b461b494b381b3ba43b04343b150b1b781b451) = box27970_5_gram24_run0 :=
  box27970_5_gram24_run0_eq

def box27970_5_gram24 : Tree 12 := .close 30 0xb0a6607276b160b161b0ba40a0b661b3ba43a043607276b170b140b1b781b031a3b963b9a09596b471b461b494b381b3ba43b04343b150b1b781b451
private theorem box27970_5_gram24_checked : box27970_5_gram24.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box27970_5_gram24_run (by decide +kernel)

private def box27970_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram23_right.bind (run row27970Orientation.signs 14 0xb08380b461b3b08363b996b480b4b27494b873b884b1b781b451b031))).map Grid.toRows)
private def box27970_5_gram25_run0 : Option (Grid 12) := box27970_5_gram25_run0Rows.map Grid.ofRows
private theorem box27970_5_gram25_run0_eq : (box27970_5_gram23_right.bind (run row27970Orientation.signs 14 0xb08380b461b3b08363b996b480b4b27494b873b884b1b781b451b031)) = box27970_5_gram25_run0 := by decide +kernel

private theorem box27970_5_gram25_run : box27970_5_gram23_right.bind (run row27970Orientation.signs 14 0xb08380b461b3b08363b996b480b4b27494b873b884b1b781b451b031) = box27970_5_gram25_run0 :=
  box27970_5_gram25_run0_eq

private def box27970_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram25_run0 0 0 3 11 (-124182835430300) false).map Grid.toRows)
private def box27970_5_gram25_left : Option (Grid 12) := box27970_5_gram25_leftRows.map Grid.ofRows
private theorem box27970_5_gram25_left_eq : splitChild? row27970Orientation.signs box27970_5_gram25_run0 0 0 3 11 (-124182835430300) false = box27970_5_gram25_left := by decide +kernel

private def box27970_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_5_gram25_run0 0 0 3 11 (-124182835430300) true).map Grid.toRows)
private def box27970_5_gram25_right : Option (Grid 12) := box27970_5_gram25_rightRows.map Grid.ofRows
private theorem box27970_5_gram25_right_eq : splitChild? row27970Orientation.signs box27970_5_gram25_run0 0 0 3 11 (-124182835430300) true = box27970_5_gram25_right := by decide +kernel

private def box27970_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram25_left.bind (run row27970Orientation.signs 32 0x90a4a062a2b094a0b2a6ba93a253a05360b2a06252b152b0a3b9b2a6ba74a25394b0a740a3b960b952b6ba7465b390835273a753a05353413270a3b973b875b470b4ba74607243b1b781a7404310a09580b470b481939683908380b150b140b1b03163b498b391b381b3b08343b180b1b031))).map Grid.toRows)
private def box27970_5_gram26_run0 : Option (Grid 12) := box27970_5_gram26_run0Rows.map Grid.ofRows
private theorem box27970_5_gram26_run0_eq : (box27970_5_gram25_left.bind (run row27970Orientation.signs 32 0x90a4a062a2b094a0b2a6ba93a253a05360b2a06252b152b0a3b9b2a6ba74a25394b0a740a3b960b952b6ba7465b390835273a753a05353413270a3b973b875b470b4ba74607243b1b781a7404310a09580b470b481939683908380b150b140b1b03163b498b391b381b3b08343b180b1b031)) = box27970_5_gram26_run0 := by decide +kernel

private def box27970_5_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram26_run0.bind (run row27970Orientation.signs 25 0x90a4a062a2b094a0b2a6ba93a253a05360b2a06252b152b0a3b9b2a6ba74a25394b0a740a3b960b952b6ba7465b390835273))).map Grid.toRows)
private def box27970_5_gram26_run32 : Option (Grid 12) := box27970_5_gram26_run32Rows.map Grid.ofRows
private theorem box27970_5_gram26_run32_eq : (box27970_5_gram26_run0.bind (run row27970Orientation.signs 25 0x90a4a062a2b094a0b2a6ba93a253a05360b2a06252b152b0a3b9b2a6ba74a25394b0a740a3b960b952b6ba7465b390835273)) = box27970_5_gram26_run32 := by decide +kernel

private theorem box27970_5_gram26_run : box27970_5_gram25_left.bind (run row27970Orientation.signs 57 0x90a4a062a2b094a0b2a6ba93a253a05360b2a06252b152b0a3b9b2a6ba74a25394b0a740a3b960b952b6ba7465b390835273a753a05353413270a3b973b875b470b4ba74607243b1b781a7404310a09580b470b481939683908380b150b140b1b03163b498b391b381b3b08343b180b1b031) = box27970_5_gram26_run32 :=
  run_from_eq row27970Orientation.signs 32 25 0x90a4a062a2b094a0b2a6ba93a253a05360b2a06252b152b0a3b9b2a6ba74a25394b0a740a3b960b952b6ba7465b390835273a753a05353413270a3b973b875b470b4ba74607243b1b781a7404310a09580b470b481939683908380b150b140b1b03163b498b391b381b3b08343b180b1b031 box27970_5_gram26_run0_eq (box27970_5_gram26_run32_eq)

def box27970_5_gram26 : Tree 12 := .close 57 0x90a4a062a2b094a0b2a6ba93a253a05360b2a06252b152b0a3b9b2a6ba74a25394b0a740a3b960b952b6ba7465b390835273a753a05353413270a3b973b875b470b4ba74607243b1b781a7404310a09580b470b481939683908380b150b140b1b03163b498b391b381b3b08343b180b1b031
private theorem box27970_5_gram26_checked : box27970_5_gram26.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram25_left = true :=
  Tree.checkToFrom_close_eq box27970_5_gram26_run (by decide +kernel)

private def box27970_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram25_right.bind (run row27970Orientation.signs 32 0x62b1b2818271b261826161b021b0b2a671b4ba74a7b361b3ba93a253607276b153b170b160b1b781534152b0a3b963b9619896b461b498b394b391b381b3ba4364b143b150b1b031))).map Grid.toRows)
private def box27970_5_gram27_run0 : Option (Grid 12) := box27970_5_gram27_run0Rows.map Grid.ofRows
private theorem box27970_5_gram27_run0_eq : (box27970_5_gram25_right.bind (run row27970Orientation.signs 32 0x62b1b2818271b261826161b021b0b2a671b4ba74a7b361b3ba93a253607276b153b170b160b1b781534152b0a3b963b9619896b461b498b394b391b381b3ba4364b143b150b1b031)) = box27970_5_gram27_run0 := by decide +kernel

private def box27970_5_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_5_gram27_run0.bind (run row27970Orientation.signs 4 0x62b1b2818271b261))).map Grid.toRows)
private def box27970_5_gram27_run32 : Option (Grid 12) := box27970_5_gram27_run32Rows.map Grid.ofRows
private theorem box27970_5_gram27_run32_eq : (box27970_5_gram27_run0.bind (run row27970Orientation.signs 4 0x62b1b2818271b261)) = box27970_5_gram27_run32 := by decide +kernel

private theorem box27970_5_gram27_run : box27970_5_gram25_right.bind (run row27970Orientation.signs 36 0x62b1b2818271b261826161b021b0b2a671b4ba74a7b361b3ba93a253607276b153b170b160b1b781534152b0a3b963b9619896b461b498b394b391b381b3ba4364b143b150b1b031) = box27970_5_gram27_run32 :=
  run_from_eq row27970Orientation.signs 32 4 0x62b1b2818271b261826161b021b0b2a671b4ba74a7b361b3ba93a253607276b153b170b160b1b781534152b0a3b963b9619896b461b498b394b391b381b3ba4364b143b150b1b031 box27970_5_gram27_run0_eq (box27970_5_gram27_run32_eq)

def box27970_5_gram27 : Tree 12 := .close 36 0x62b1b2818271b261826161b021b0b2a671b4ba74a7b361b3ba93a253607276b153b170b160b1b781534152b0a3b963b9619896b461b498b394b391b381b3ba4364b143b150b1b031
private theorem box27970_5_gram27_checked : box27970_5_gram27.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram25_right = true :=
  Tree.checkToFrom_close_eq box27970_5_gram27_run (by decide +kernel)

def box27970_5_gram25 : Tree 12 := .split 14 0xb08380b461b3b08363b996b480b4b27494b873b884b1b781b451b031 3 11 (-124182835430300) box27970_5_gram26 box27970_5_gram27
private theorem box27970_5_gram25_checked : box27970_5_gram25.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram23_right = true :=
  Tree.checkToFrom_split_eq box27970_5_gram25_run box27970_5_gram25_left_eq box27970_5_gram25_right_eq box27970_5_gram26_checked box27970_5_gram27_checked

def box27970_5_gram23 : Tree 12 := .split 8 0x61b363b996b494b0b083809343b898b3 1 11 (54049981301890) box27970_5_gram24 box27970_5_gram25
private theorem box27970_5_gram23_checked : box27970_5_gram23.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram19_right = true :=
  Tree.checkToFrom_split_eq box27970_5_gram23_run box27970_5_gram23_left_eq box27970_5_gram23_right_eq box27970_5_gram24_checked box27970_5_gram25_checked

def box27970_5_gram19 : Tree 12 := .split 4 0x61b884b1b451b031 3 11 (-135871644451701) box27970_5_gram20 box27970_5_gram23
private theorem box27970_5_gram19_checked : box27970_5_gram19.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram11_right = true :=
  Tree.checkToFrom_split_eq box27970_5_gram19_run box27970_5_gram19_left_eq box27970_5_gram19_right_eq box27970_5_gram20_checked box27970_5_gram23_checked

def box27970_5_gram11 : Tree 12 := .split 0 0x0 1 11 (42361172280489) box27970_5_gram12 box27970_5_gram19
private theorem box27970_5_gram11_checked : box27970_5_gram11.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box27970_5_gram11_run box27970_5_gram11_left_eq box27970_5_gram11_right_eq box27970_5_gram12_checked box27970_5_gram19_checked

def box27970_5_gram3 : Tree 12 := .split 0 0x0 3 11 (-159249262494504) box27970_5_gram4 box27970_5_gram11
theorem box27970_5_gram3_checked : box27970_5_gram3.checkToFrom row27970Orientation.signs (fun _ => false) box27970_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box27970_5_gram3_run box27970_5_gram3_left_eq box27970_5_gram3_right_eq box27970_5_gram4_checked box27970_5_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
