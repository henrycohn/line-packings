module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

/-! # Gram checks for row 30328 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_28_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram673_left.bind (run row30328Orientation.signs 4 0x3270b2a572a5ba75))).map Grid.toRows)
private def box30328_28_gram674_run0 : Option (Grid 12) := box30328_28_gram674_run0Rows.map Grid.ofRows
private theorem box30328_28_gram674_run0_eq : (box30328_28_gram673_left.bind (run row30328Orientation.signs 4 0x3270b2a572a5ba75)) = box30328_28_gram674_run0 := by decide +kernel

private theorem box30328_28_gram674_run : box30328_28_gram673_left.bind (run row30328Orientation.signs 4 0x3270b2a572a5ba75) = box30328_28_gram674_run0 :=
  box30328_28_gram674_run0_eq

private def box30328_28_gram674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram674_run0 0 0 0 5 (141507325715165) false).map Grid.toRows)
private def box30328_28_gram674_left : Option (Grid 12) := box30328_28_gram674_leftRows.map Grid.ofRows
private theorem box30328_28_gram674_left_eq : splitChild? row30328Orientation.signs box30328_28_gram674_run0 0 0 0 5 (141507325715165) false = box30328_28_gram674_left := by decide +kernel

private def box30328_28_gram674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram674_run0 0 0 0 5 (141507325715165) true).map Grid.toRows)
private def box30328_28_gram674_right : Option (Grid 12) := box30328_28_gram674_rightRows.map Grid.ofRows
private theorem box30328_28_gram674_right_eq : splitChild? row30328Orientation.signs box30328_28_gram674_run0 0 0 0 5 (141507325715165) true = box30328_28_gram674_right := by decide +kernel

private def box30328_28_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram674_left.bind (run row30328Orientation.signs 7 0x637232a0a37232a0a372a0b5b052))).map Grid.toRows)
private def box30328_28_gram675_run0 : Option (Grid 12) := box30328_28_gram675_run0Rows.map Grid.ofRows
private theorem box30328_28_gram675_run0_eq : (box30328_28_gram674_left.bind (run row30328Orientation.signs 7 0x637232a0a37232a0a372a0b5b052)) = box30328_28_gram675_run0 := by decide +kernel

private theorem box30328_28_gram675_run : box30328_28_gram674_left.bind (run row30328Orientation.signs 7 0x637232a0a37232a0a372a0b5b052) = box30328_28_gram675_run0 :=
  box30328_28_gram675_run0_eq

private def box30328_28_gram675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram675_run0 0 0 0 7 (141507325715165) false).map Grid.toRows)
private def box30328_28_gram675_left : Option (Grid 12) := box30328_28_gram675_leftRows.map Grid.ofRows
private theorem box30328_28_gram675_left_eq : splitChild? row30328Orientation.signs box30328_28_gram675_run0 0 0 0 7 (141507325715165) false = box30328_28_gram675_left := by decide +kernel

private def box30328_28_gram675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram675_run0 0 0 0 7 (141507325715165) true).map Grid.toRows)
private def box30328_28_gram675_right : Option (Grid 12) := box30328_28_gram675_rightRows.map Grid.ofRows
private theorem box30328_28_gram675_right_eq : splitChild? row30328Orientation.signs box30328_28_gram675_run0 0 0 0 7 (141507325715165) true = box30328_28_gram675_right := by decide +kernel

private def box30328_28_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram675_left.bind (run row30328Orientation.signs 1 0x6572))).map Grid.toRows)
private def box30328_28_gram676_run0 : Option (Grid 12) := box30328_28_gram676_run0Rows.map Grid.ofRows
private theorem box30328_28_gram676_run0_eq : (box30328_28_gram675_left.bind (run row30328Orientation.signs 1 0x6572)) = box30328_28_gram676_run0 := by decide +kernel

private theorem box30328_28_gram676_run : box30328_28_gram675_left.bind (run row30328Orientation.signs 1 0x6572) = box30328_28_gram676_run0 :=
  box30328_28_gram676_run0_eq

private def box30328_28_gram676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram676_run0 0 0 5 7 (-189036698875532) false).map Grid.toRows)
private def box30328_28_gram676_left : Option (Grid 12) := box30328_28_gram676_leftRows.map Grid.ofRows
private theorem box30328_28_gram676_left_eq : splitChild? row30328Orientation.signs box30328_28_gram676_run0 0 0 5 7 (-189036698875532) false = box30328_28_gram676_left := by decide +kernel

private def box30328_28_gram676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram676_run0 0 0 5 7 (-189036698875532) true).map Grid.toRows)
private def box30328_28_gram676_right : Option (Grid 12) := box30328_28_gram676_rightRows.map Grid.ofRows
private theorem box30328_28_gram676_right_eq : splitChild? row30328Orientation.signs box30328_28_gram676_run0 0 0 5 7 (-189036698875532) true = box30328_28_gram676_right := by decide +kernel

private def box30328_28_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram676_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_28_gram677_run0 : Option (Grid 12) := box30328_28_gram677_run0Rows.map Grid.ofRows
private theorem box30328_28_gram677_run0_eq : (box30328_28_gram676_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_28_gram677_run0 := by decide +kernel

private theorem box30328_28_gram677_run : box30328_28_gram676_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_28_gram677_run0 :=
  box30328_28_gram677_run0_eq

def box30328_28_gram677 : Tree 12 := .close 1 0x7150
private theorem box30328_28_gram677_checked : box30328_28_gram677.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram676_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram677_run (by decide +kernel)

private def box30328_28_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram676_right.bind (run row30328Orientation.signs 3 0xb2a7b0a5ba75))).map Grid.toRows)
private def box30328_28_gram678_run0 : Option (Grid 12) := box30328_28_gram678_run0Rows.map Grid.ofRows
private theorem box30328_28_gram678_run0_eq : (box30328_28_gram676_right.bind (run row30328Orientation.signs 3 0xb2a7b0a5ba75)) = box30328_28_gram678_run0 := by decide +kernel

private theorem box30328_28_gram678_run : box30328_28_gram676_right.bind (run row30328Orientation.signs 3 0xb2a7b0a5ba75) = box30328_28_gram678_run0 :=
  box30328_28_gram678_run0_eq

private def box30328_28_gram678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram678_run0 0 0 0 5 (130234429369519) false).map Grid.toRows)
private def box30328_28_gram678_left : Option (Grid 12) := box30328_28_gram678_leftRows.map Grid.ofRows
private theorem box30328_28_gram678_left_eq : splitChild? row30328Orientation.signs box30328_28_gram678_run0 0 0 0 5 (130234429369519) false = box30328_28_gram678_left := by decide +kernel

private def box30328_28_gram678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram678_run0 0 0 0 5 (130234429369519) true).map Grid.toRows)
private def box30328_28_gram678_right : Option (Grid 12) := box30328_28_gram678_rightRows.map Grid.ofRows
private theorem box30328_28_gram678_right_eq : splitChild? row30328Orientation.signs box30328_28_gram678_run0 0 0 0 5 (130234429369519) true = box30328_28_gram678_right := by decide +kernel

private def box30328_28_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram678_left.bind (run row30328Orientation.signs 32 0xa0b5b073a372b052b3a032a0b210a0b5b073b052b3a0b210b073a372b052b3a032a0b210a0b5b073a372b052b3a032a0b210a0b5b073b3a0a372b052b210b073b3a032a0a0b5b052b210b073b3a0a0b5b0526052b2106572a372327072502150))).map Grid.toRows)
private def box30328_28_gram679_run0 : Option (Grid 12) := box30328_28_gram679_run0Rows.map Grid.ofRows
private theorem box30328_28_gram679_run0_eq : (box30328_28_gram678_left.bind (run row30328Orientation.signs 32 0xa0b5b073a372b052b3a032a0b210a0b5b073b052b3a0b210b073a372b052b3a032a0b210a0b5b073a372b052b3a032a0b210a0b5b073b3a0a372b052b210b073b3a032a0a0b5b052b210b073b3a0a0b5b0526052b2106572a372327072502150)) = box30328_28_gram679_run0 := by decide +kernel

private def box30328_28_gram679_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram679_run0.bind (run row30328Orientation.signs 16 0xa0b5b073a372b052b3a032a0b210a0b5b073b052b3a0b210b073a372b052b3a0))).map Grid.toRows)
private def box30328_28_gram679_run32 : Option (Grid 12) := box30328_28_gram679_run32Rows.map Grid.ofRows
private theorem box30328_28_gram679_run32_eq : (box30328_28_gram679_run0.bind (run row30328Orientation.signs 16 0xa0b5b073a372b052b3a032a0b210a0b5b073b052b3a0b210b073a372b052b3a0)) = box30328_28_gram679_run32 := by decide +kernel

private theorem box30328_28_gram679_run : box30328_28_gram678_left.bind (run row30328Orientation.signs 48 0xa0b5b073a372b052b3a032a0b210a0b5b073b052b3a0b210b073a372b052b3a032a0b210a0b5b073a372b052b3a032a0b210a0b5b073b3a0a372b052b210b073b3a032a0a0b5b052b210b073b3a0a0b5b0526052b2106572a372327072502150) = box30328_28_gram679_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0xa0b5b073a372b052b3a032a0b210a0b5b073b052b3a0b210b073a372b052b3a032a0b210a0b5b073a372b052b3a032a0b210a0b5b073b3a0a372b052b210b073b3a032a0a0b5b052b210b073b3a0a0b5b0526052b2106572a372327072502150 box30328_28_gram679_run0_eq (box30328_28_gram679_run32_eq)

private def box30328_28_gram679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram679_run32 0 0 0 7 (130234429369519) false).map Grid.toRows)
private def box30328_28_gram679_left : Option (Grid 12) := box30328_28_gram679_leftRows.map Grid.ofRows
private theorem box30328_28_gram679_left_eq : splitChild? row30328Orientation.signs box30328_28_gram679_run32 0 0 0 7 (130234429369519) false = box30328_28_gram679_left := by decide +kernel

private def box30328_28_gram679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram679_run32 0 0 0 7 (130234429369519) true).map Grid.toRows)
private def box30328_28_gram679_right : Option (Grid 12) := box30328_28_gram679_rightRows.map Grid.ofRows
private theorem box30328_28_gram679_right_eq : splitChild? row30328Orientation.signs box30328_28_gram679_run32 0 0 0 7 (130234429369519) true = box30328_28_gram679_right := by decide +kernel

private def box30328_28_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram679_left.bind (run row30328Orientation.signs 32 0x8563538263703270726082507630652063b880b68276807360738653873287b032a08730532063b882b680b68653a372a07232a08650532063b872b580738753a37265b032a063708650b25053b7b073a372b052605265b065a0b3a032a0b210b0736572a372a072b052b3a07250b210))).map Grid.toRows)
private def box30328_28_gram680_run0 : Option (Grid 12) := box30328_28_gram680_run0Rows.map Grid.ofRows
private theorem box30328_28_gram680_run0_eq : (box30328_28_gram679_left.bind (run row30328Orientation.signs 32 0x8563538263703270726082507630652063b880b68276807360738653873287b032a08730532063b882b680b68653a372a07232a08650532063b872b580738753a37265b032a063708650b25053b7b073a372b052605265b065a0b3a032a0b210b0736572a372a072b052b3a07250b210)) = box30328_28_gram680_run0 := by decide +kernel

private def box30328_28_gram680_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram680_run0.bind (run row30328Orientation.signs 24 0x8563538263703270726082507630652063b880b68276807360738653873287b032a08730532063b882b680b68653a372))).map Grid.toRows)
private def box30328_28_gram680_run32 : Option (Grid 12) := box30328_28_gram680_run32Rows.map Grid.ofRows
private theorem box30328_28_gram680_run32_eq : (box30328_28_gram680_run0.bind (run row30328Orientation.signs 24 0x8563538263703270726082507630652063b880b68276807360738653873287b032a08730532063b882b680b68653a372)) = box30328_28_gram680_run32 := by decide +kernel

private theorem box30328_28_gram680_run : box30328_28_gram679_left.bind (run row30328Orientation.signs 56 0x8563538263703270726082507630652063b880b68276807360738653873287b032a08730532063b882b680b68653a372a07232a08650532063b872b580738753a37265b032a063708650b25053b7b073a372b052605265b065a0b3a032a0b210b0736572a372a072b052b3a07250b210) = box30328_28_gram680_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x8563538263703270726082507630652063b880b68276807360738653873287b032a08730532063b882b680b68653a372a07232a08650532063b872b580738753a37265b032a063708650b25053b7b073a372b052605265b065a0b3a032a0b210b0736572a372a072b052b3a07250b210 box30328_28_gram680_run0_eq (box30328_28_gram680_run32_eq)

def box30328_28_gram680 : Tree 12 := .close 56 0x8563538263703270726082507630652063b880b68276807360738653873287b032a08730532063b882b680b68653a372a07232a08650532063b872b580738753a37265b032a063708650b25053b7b073a372b052605265b065a0b3a032a0b210b0736572a372a072b052b3a07250b210
private theorem box30328_28_gram680_checked : box30328_28_gram680.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram679_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram680_run (by decide +kernel)

private def box30328_28_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram679_right.bind (run row30328Orientation.signs 25 0x763063b8865363725372605286a065a0b3a03210a8b7a0738073a8538753a67265723172a072607253703270725071507230))).map Grid.toRows)
private def box30328_28_gram681_run0 : Option (Grid 12) := box30328_28_gram681_run0Rows.map Grid.ofRows
private theorem box30328_28_gram681_run0_eq : (box30328_28_gram679_right.bind (run row30328Orientation.signs 25 0x763063b8865363725372605286a065a0b3a03210a8b7a0738073a8538753a67265723172a072607253703270725071507230)) = box30328_28_gram681_run0 := by decide +kernel

private theorem box30328_28_gram681_run : box30328_28_gram679_right.bind (run row30328Orientation.signs 25 0x763063b8865363725372605286a065a0b3a03210a8b7a0738073a8538753a67265723172a072607253703270725071507230) = box30328_28_gram681_run0 :=
  box30328_28_gram681_run0_eq

def box30328_28_gram681 : Tree 12 := .close 25 0x763063b8865363725372605286a065a0b3a03210a8b7a0738073a8538753a67265723172a072607253703270725071507230
private theorem box30328_28_gram681_checked : box30328_28_gram681.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram679_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram681_run (by decide +kernel)

def box30328_28_gram679 : Tree 12 := .split 48 0xa0b5b073a372b052b3a032a0b210a0b5b073b052b3a0b210b073a372b052b3a032a0b210a0b5b073a372b052b3a032a0b210a0b5b073b3a0a372b052b210b073b3a032a0a0b5b052b210b073b3a0a0b5b0526052b2106572a372327072502150 0 7 (130234429369519) box30328_28_gram680 box30328_28_gram681
private theorem box30328_28_gram679_checked : box30328_28_gram679.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram678_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram679_run box30328_28_gram679_left_eq box30328_28_gram679_right_eq box30328_28_gram680_checked box30328_28_gram681_checked

private def box30328_28_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram678_right.bind (run row30328Orientation.signs 32 0x8520821080b68276807360738763637087508730763063b882b680b68653865063b880b6865080738753b05265b0637053b7605265a0b3a0b2a0a0b5b0a56572a372b0526052b27153703270725071502150))).map Grid.toRows)
private def box30328_28_gram682_run0 : Option (Grid 12) := box30328_28_gram682_run0Rows.map Grid.ofRows
private theorem box30328_28_gram682_run0_eq : (box30328_28_gram678_right.bind (run row30328Orientation.signs 32 0x8520821080b68276807360738763637087508730763063b882b680b68653865063b880b6865080738753b05265b0637053b7605265a0b3a0b2a0a0b5b0a56572a372b0526052b27153703270725071502150)) = box30328_28_gram682_run0 := by decide +kernel

private def box30328_28_gram682_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram682_run0.bind (run row30328Orientation.signs 9 0x8520821080b6827680736073876363708750))).map Grid.toRows)
private def box30328_28_gram682_run32 : Option (Grid 12) := box30328_28_gram682_run32Rows.map Grid.ofRows
private theorem box30328_28_gram682_run32_eq : (box30328_28_gram682_run0.bind (run row30328Orientation.signs 9 0x8520821080b6827680736073876363708750)) = box30328_28_gram682_run32 := by decide +kernel

private theorem box30328_28_gram682_run : box30328_28_gram678_right.bind (run row30328Orientation.signs 41 0x8520821080b68276807360738763637087508730763063b882b680b68653865063b880b6865080738753b05265b0637053b7605265a0b3a0b2a0a0b5b0a56572a372b0526052b27153703270725071502150) = box30328_28_gram682_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x8520821080b68276807360738763637087508730763063b882b680b68653865063b880b6865080738753b05265b0637053b7605265a0b3a0b2a0a0b5b0a56572a372b0526052b27153703270725071502150 box30328_28_gram682_run0_eq (box30328_28_gram682_run32_eq)

def box30328_28_gram682 : Tree 12 := .close 41 0x8520821080b68276807360738763637087508730763063b882b680b68653865063b880b6865080738753b05265b0637053b7605265a0b3a0b2a0a0b5b0a56572a372b0526052b27153703270725071502150
private theorem box30328_28_gram682_checked : box30328_28_gram682.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram678_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram682_run (by decide +kernel)

def box30328_28_gram678 : Tree 12 := .split 3 0xb2a7b0a5ba75 0 5 (130234429369519) box30328_28_gram679 box30328_28_gram682
private theorem box30328_28_gram678_checked : box30328_28_gram678.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram676_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram678_run box30328_28_gram678_left_eq box30328_28_gram678_right_eq box30328_28_gram679_checked box30328_28_gram682_checked

def box30328_28_gram676 : Tree 12 := .split 1 0x6572 5 7 (-189036698875532) box30328_28_gram677 box30328_28_gram678
private theorem box30328_28_gram676_checked : box30328_28_gram676.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram675_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram676_run box30328_28_gram676_left_eq box30328_28_gram676_right_eq box30328_28_gram677_checked box30328_28_gram678_checked

private def box30328_28_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram675_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_28_gram683_run0 : Option (Grid 12) := box30328_28_gram683_run0Rows.map Grid.ofRows
private theorem box30328_28_gram683_run0_eq : (box30328_28_gram675_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_28_gram683_run0 := by decide +kernel

private theorem box30328_28_gram683_run : box30328_28_gram675_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_28_gram683_run0 :=
  box30328_28_gram683_run0_eq

def box30328_28_gram683 : Tree 12 := .close 1 0x7150
private theorem box30328_28_gram683_checked : box30328_28_gram683.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram675_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram683_run (by decide +kernel)

def box30328_28_gram675 : Tree 12 := .split 7 0x637232a0a37232a0a372a0b5b052 0 7 (141507325715165) box30328_28_gram676 box30328_28_gram683
private theorem box30328_28_gram675_checked : box30328_28_gram675.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram674_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram675_run box30328_28_gram675_left_eq box30328_28_gram675_right_eq box30328_28_gram676_checked box30328_28_gram683_checked

private def box30328_28_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram674_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_28_gram684_run0 : Option (Grid 12) := box30328_28_gram684_run0Rows.map Grid.ofRows
private theorem box30328_28_gram684_run0_eq : (box30328_28_gram674_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_28_gram684_run0 := by decide +kernel

private theorem box30328_28_gram684_run : box30328_28_gram674_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_28_gram684_run0 :=
  box30328_28_gram684_run0_eq

def box30328_28_gram684 : Tree 12 := .close 1 0x7150
private theorem box30328_28_gram684_checked : box30328_28_gram684.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram674_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram684_run (by decide +kernel)

def box30328_28_gram674 : Tree 12 := .split 4 0x3270b2a572a5ba75 0 5 (141507325715165) box30328_28_gram675 box30328_28_gram684
theorem box30328_28_gram674_checked : box30328_28_gram674.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram673_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram674_run box30328_28_gram674_left_eq box30328_28_gram674_right_eq box30328_28_gram675_checked box30328_28_gram684_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
