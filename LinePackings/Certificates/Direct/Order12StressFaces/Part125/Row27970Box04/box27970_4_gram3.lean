module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box04.Bounds

/-! # Gram checks for row 27970 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27970_4_gram3_run : box27970_4_gram2_left.bind (run row27970Orientation.signs 0 0x0) = box27970_4_gram2_left :=
  run_from_zero row27970Orientation.signs 0 box27970_4_gram2_left

private def box27970_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram2_left 0 0 3 11 (-158702531986861) false).map Grid.toRows)
private def box27970_4_gram3_left : Option (Grid 12) := box27970_4_gram3_leftRows.map Grid.ofRows
private theorem box27970_4_gram3_left_eq : splitChild? row27970Orientation.signs box27970_4_gram2_left 0 0 3 11 (-158702531986861) false = box27970_4_gram3_left := by decide +kernel

private def box27970_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram2_left 0 0 3 11 (-158702531986861) true).map Grid.toRows)
private def box27970_4_gram3_right : Option (Grid 12) := box27970_4_gram3_rightRows.map Grid.ofRows
private theorem box27970_4_gram3_right_eq : splitChild? row27970Orientation.signs box27970_4_gram2_left 0 0 3 11 (-158702531986861) true = box27970_4_gram3_right := by decide +kernel

private theorem box27970_4_gram4_run : box27970_4_gram3_left.bind (run row27970Orientation.signs 0 0x0) = box27970_4_gram3_left :=
  run_from_zero row27970Orientation.signs 0 box27970_4_gram3_left

private def box27970_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram3_left 0 0 1 11 (41371205271068) false).map Grid.toRows)
private def box27970_4_gram4_left : Option (Grid 12) := box27970_4_gram4_leftRows.map Grid.ofRows
private theorem box27970_4_gram4_left_eq : splitChild? row27970Orientation.signs box27970_4_gram3_left 0 0 1 11 (41371205271068) false = box27970_4_gram4_left := by decide +kernel

private def box27970_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram3_left 0 0 1 11 (41371205271068) true).map Grid.toRows)
private def box27970_4_gram4_right : Option (Grid 12) := box27970_4_gram4_rightRows.map Grid.ofRows
private theorem box27970_4_gram4_right_eq : splitChild? row27970Orientation.signs box27970_4_gram3_left 0 0 1 11 (41371205271068) true = box27970_4_gram4_right := by decide +kernel

private def box27970_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram4_left.bind (run row27970Orientation.signs 2 0x63a9b781))).map Grid.toRows)
private def box27970_4_gram5_run0 : Option (Grid 12) := box27970_4_gram5_run0Rows.map Grid.ofRows
private theorem box27970_4_gram5_run0_eq : (box27970_4_gram4_left.bind (run row27970Orientation.signs 2 0x63a9b781)) = box27970_4_gram5_run0 := by decide +kernel

private theorem box27970_4_gram5_run : box27970_4_gram4_left.bind (run row27970Orientation.signs 2 0x63a9b781) = box27970_4_gram5_run0 :=
  box27970_4_gram5_run0_eq

private def box27970_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram5_run0 0 0 3 11 (-182168797330019) false).map Grid.toRows)
private def box27970_4_gram5_left : Option (Grid 12) := box27970_4_gram5_leftRows.map Grid.ofRows
private theorem box27970_4_gram5_left_eq : splitChild? row27970Orientation.signs box27970_4_gram5_run0 0 0 3 11 (-182168797330019) false = box27970_4_gram5_left := by decide +kernel

private def box27970_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram5_run0 0 0 3 11 (-182168797330019) true).map Grid.toRows)
private def box27970_4_gram5_right : Option (Grid 12) := box27970_4_gram5_rightRows.map Grid.ofRows
private theorem box27970_4_gram5_right_eq : splitChild? row27970Orientation.signs box27970_4_gram5_run0 0 0 3 11 (-182168797330019) true = box27970_4_gram5_right := by decide +kernel

private def box27970_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram5_left.bind (run row27970Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27970_4_gram6_run0 : Option (Grid 12) := box27970_4_gram6_run0Rows.map Grid.ofRows
private theorem box27970_4_gram6_run0_eq : (box27970_4_gram5_left.bind (run row27970Orientation.signs 1 0xb031)) = box27970_4_gram6_run0 := by decide +kernel

private theorem box27970_4_gram6_run : box27970_4_gram5_left.bind (run row27970Orientation.signs 1 0xb031) = box27970_4_gram6_run0 :=
  box27970_4_gram6_run0_eq

def box27970_4_gram6 : Tree 12 := .close 1 0xb031
private theorem box27970_4_gram6_checked : box27970_4_gram6.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box27970_4_gram6_run (by decide +kernel)

private def box27970_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram5_right.bind (run row27970Orientation.signs 10 0x80939183b083809196b873b8619898b391b361b3))).map Grid.toRows)
private def box27970_4_gram7_run0 : Option (Grid 12) := box27970_4_gram7_run0Rows.map Grid.ofRows
private theorem box27970_4_gram7_run0_eq : (box27970_4_gram5_right.bind (run row27970Orientation.signs 10 0x80939183b083809196b873b8619898b391b361b3)) = box27970_4_gram7_run0 := by decide +kernel

private theorem box27970_4_gram7_run : box27970_4_gram5_right.bind (run row27970Orientation.signs 10 0x80939183b083809196b873b8619898b391b361b3) = box27970_4_gram7_run0 :=
  box27970_4_gram7_run0_eq

private def box27970_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram7_run0 0 0 1 11 (29638072599489) false).map Grid.toRows)
private def box27970_4_gram7_left : Option (Grid 12) := box27970_4_gram7_leftRows.map Grid.ofRows
private theorem box27970_4_gram7_left_eq : splitChild? row27970Orientation.signs box27970_4_gram7_run0 0 0 1 11 (29638072599489) false = box27970_4_gram7_left := by decide +kernel

private def box27970_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram7_run0 0 0 1 11 (29638072599489) true).map Grid.toRows)
private def box27970_4_gram7_right : Option (Grid 12) := box27970_4_gram7_rightRows.map Grid.ofRows
private theorem box27970_4_gram7_right_eq : splitChild? row27970Orientation.signs box27970_4_gram7_run0 0 0 1 11 (29638072599489) true = box27970_4_gram7_right := by decide +kernel

private def box27970_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram7_left.bind (run row27970Orientation.signs 31 0xb1606130631063a9b0a960a9a0b6a095ba746083607276b170b150b1b7819681a3b963a9a39563b471b461b4ba74b083a75375b153b180b1b781b451b031))).map Grid.toRows)
private def box27970_4_gram8_run0 : Option (Grid 12) := box27970_4_gram8_run0Rows.map Grid.ofRows
private theorem box27970_4_gram8_run0_eq : (box27970_4_gram7_left.bind (run row27970Orientation.signs 31 0xb1606130631063a9b0a960a9a0b6a095ba746083607276b170b150b1b7819681a3b963a9a39563b471b461b4ba74b083a75375b153b180b1b781b451b031)) = box27970_4_gram8_run0 := by decide +kernel

private theorem box27970_4_gram8_run : box27970_4_gram7_left.bind (run row27970Orientation.signs 31 0xb1606130631063a9b0a960a9a0b6a095ba746083607276b170b150b1b7819681a3b963a9a39563b471b461b4ba74b083a75375b153b180b1b781b451b031) = box27970_4_gram8_run0 :=
  box27970_4_gram8_run0_eq

def box27970_4_gram8 : Tree 12 := .close 31 0xb1606130631063a9b0a960a9a0b6a095ba746083607276b170b150b1b7819681a3b963a9a39563b471b461b4ba74b083a75375b153b180b1b781b451b031
private theorem box27970_4_gram8_checked : box27970_4_gram8.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box27970_4_gram8_run (by decide +kernel)

private def box27970_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram7_right.bind (run row27970Orientation.signs 23 0xb0a6ba74ba53a753a0536072a06276b175b170b150b1b781a3b971b461b4ba74b083a75360b275b180b1b451b031))).map Grid.toRows)
private def box27970_4_gram9_run0 : Option (Grid 12) := box27970_4_gram9_run0Rows.map Grid.ofRows
private theorem box27970_4_gram9_run0_eq : (box27970_4_gram7_right.bind (run row27970Orientation.signs 23 0xb0a6ba74ba53a753a0536072a06276b175b170b150b1b781a3b971b461b4ba74b083a75360b275b180b1b451b031)) = box27970_4_gram9_run0 := by decide +kernel

private theorem box27970_4_gram9_run : box27970_4_gram7_right.bind (run row27970Orientation.signs 23 0xb0a6ba74ba53a753a0536072a06276b175b170b150b1b781a3b971b461b4ba74b083a75360b275b180b1b451b031) = box27970_4_gram9_run0 :=
  box27970_4_gram9_run0_eq

def box27970_4_gram9 : Tree 12 := .close 23 0xb0a6ba74ba53a753a0536072a06276b175b170b150b1b781a3b971b461b4ba74b083a75360b275b180b1b451b031
private theorem box27970_4_gram9_checked : box27970_4_gram9.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box27970_4_gram9_run (by decide +kernel)

def box27970_4_gram7 : Tree 12 := .split 10 0x80939183b083809196b873b8619898b391b361b3 1 11 (29638072599489) box27970_4_gram8 box27970_4_gram9
private theorem box27970_4_gram7_checked : box27970_4_gram7.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box27970_4_gram7_run box27970_4_gram7_left_eq box27970_4_gram7_right_eq box27970_4_gram8_checked box27970_4_gram9_checked

def box27970_4_gram5 : Tree 12 := .split 2 0x63a9b781 3 11 (-182168797330019) box27970_4_gram6 box27970_4_gram7
private theorem box27970_4_gram5_checked : box27970_4_gram5.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box27970_4_gram5_run box27970_4_gram5_left_eq box27970_4_gram5_right_eq box27970_4_gram6_checked box27970_4_gram7_checked

private def box27970_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram4_right.bind (run row27970Orientation.signs 32 0xa053a062a2b160b150b1b261ba31a1b061b021b02130a3b9a0b96198ba7498b391b381b361b390b3b083ba53a75360b232b1b341b21073b8a39580b484b153b143b1b781b451b031))).map Grid.toRows)
private def box27970_4_gram10_run0 : Option (Grid 12) := box27970_4_gram10_run0Rows.map Grid.ofRows
private theorem box27970_4_gram10_run0_eq : (box27970_4_gram4_right.bind (run row27970Orientation.signs 32 0xa053a062a2b160b150b1b261ba31a1b061b021b02130a3b9a0b96198ba7498b391b381b361b390b3b083ba53a75360b232b1b341b21073b8a39580b484b153b143b1b781b451b031)) = box27970_4_gram10_run0 := by decide +kernel

private def box27970_4_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram10_run0.bind (run row27970Orientation.signs 4 0xa053a062a2b160b1))).map Grid.toRows)
private def box27970_4_gram10_run32 : Option (Grid 12) := box27970_4_gram10_run32Rows.map Grid.ofRows
private theorem box27970_4_gram10_run32_eq : (box27970_4_gram10_run0.bind (run row27970Orientation.signs 4 0xa053a062a2b160b1)) = box27970_4_gram10_run32 := by decide +kernel

private theorem box27970_4_gram10_run : box27970_4_gram4_right.bind (run row27970Orientation.signs 36 0xa053a062a2b160b150b1b261ba31a1b061b021b02130a3b9a0b96198ba7498b391b381b361b390b3b083ba53a75360b232b1b341b21073b8a39580b484b153b143b1b781b451b031) = box27970_4_gram10_run32 :=
  run_from_eq row27970Orientation.signs 32 4 0xa053a062a2b160b150b1b261ba31a1b061b021b02130a3b9a0b96198ba7498b391b381b361b390b3b083ba53a75360b232b1b341b21073b8a39580b484b153b143b1b781b451b031 box27970_4_gram10_run0_eq (box27970_4_gram10_run32_eq)

def box27970_4_gram10 : Tree 12 := .close 36 0xa053a062a2b160b150b1b261ba31a1b061b021b02130a3b9a0b96198ba7498b391b381b361b390b3b083ba53a75360b232b1b341b21073b8a39580b484b153b143b1b781b451b031
private theorem box27970_4_gram10_checked : box27970_4_gram10.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box27970_4_gram10_run (by decide +kernel)

def box27970_4_gram4 : Tree 12 := .split 0 0x0 1 11 (41371205271068) box27970_4_gram5 box27970_4_gram10
private theorem box27970_4_gram4_checked : box27970_4_gram4.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box27970_4_gram4_run box27970_4_gram4_left_eq box27970_4_gram4_right_eq box27970_4_gram5_checked box27970_4_gram10_checked

private theorem box27970_4_gram11_run : box27970_4_gram3_right.bind (run row27970Orientation.signs 0 0x0) = box27970_4_gram3_right :=
  run_from_zero row27970Orientation.signs 0 box27970_4_gram3_right

private def box27970_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram3_right 0 0 3 11 (-135236266643703) false).map Grid.toRows)
private def box27970_4_gram11_left : Option (Grid 12) := box27970_4_gram11_leftRows.map Grid.ofRows
private theorem box27970_4_gram11_left_eq : splitChild? row27970Orientation.signs box27970_4_gram3_right 0 0 3 11 (-135236266643703) false = box27970_4_gram11_left := by decide +kernel

private def box27970_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram3_right 0 0 3 11 (-135236266643703) true).map Grid.toRows)
private def box27970_4_gram11_right : Option (Grid 12) := box27970_4_gram11_rightRows.map Grid.ofRows
private theorem box27970_4_gram11_right_eq : splitChild? row27970Orientation.signs box27970_4_gram3_right 0 0 3 11 (-135236266643703) true = box27970_4_gram11_right := by decide +kernel

private def box27970_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram11_left.bind (run row27970Orientation.signs 10 0x619861b363b996a5659885938093918398b391b3))).map Grid.toRows)
private def box27970_4_gram12_run0 : Option (Grid 12) := box27970_4_gram12_run0Rows.map Grid.ofRows
private theorem box27970_4_gram12_run0_eq : (box27970_4_gram11_left.bind (run row27970Orientation.signs 10 0x619861b363b996a5659885938093918398b391b3)) = box27970_4_gram12_run0 := by decide +kernel

private theorem box27970_4_gram12_run : box27970_4_gram11_left.bind (run row27970Orientation.signs 10 0x619861b363b996a5659885938093918398b391b3) = box27970_4_gram12_run0 :=
  box27970_4_gram12_run0_eq

private def box27970_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram12_run0 0 0 1 11 (41371205271068) false).map Grid.toRows)
private def box27970_4_gram12_left : Option (Grid 12) := box27970_4_gram12_leftRows.map Grid.ofRows
private theorem box27970_4_gram12_left_eq : splitChild? row27970Orientation.signs box27970_4_gram12_run0 0 0 1 11 (41371205271068) false = box27970_4_gram12_left := by decide +kernel

private def box27970_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram12_run0 0 0 1 11 (41371205271068) true).map Grid.toRows)
private def box27970_4_gram12_right : Option (Grid 12) := box27970_4_gram12_rightRows.map Grid.ofRows
private theorem box27970_4_gram12_right_eq : splitChild? row27970Orientation.signs box27970_4_gram12_run0 0 0 1 11 (41371205271068) true = box27970_4_gram12_right := by decide +kernel

private def box27970_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram12_left.bind (run row27970Orientation.signs 1 0xb083))).map Grid.toRows)
private def box27970_4_gram13_run0 : Option (Grid 12) := box27970_4_gram13_run0Rows.map Grid.ofRows
private theorem box27970_4_gram13_run0_eq : (box27970_4_gram12_left.bind (run row27970Orientation.signs 1 0xb083)) = box27970_4_gram13_run0 := by decide +kernel

private theorem box27970_4_gram13_run : box27970_4_gram12_left.bind (run row27970Orientation.signs 1 0xb083) = box27970_4_gram13_run0 :=
  box27970_4_gram13_run0_eq

private def box27970_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram13_run0 0 0 1 11 (29638072599489) false).map Grid.toRows)
private def box27970_4_gram13_left : Option (Grid 12) := box27970_4_gram13_leftRows.map Grid.ofRows
private theorem box27970_4_gram13_left_eq : splitChild? row27970Orientation.signs box27970_4_gram13_run0 0 0 1 11 (29638072599489) false = box27970_4_gram13_left := by decide +kernel

private def box27970_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram13_run0 0 0 1 11 (29638072599489) true).map Grid.toRows)
private def box27970_4_gram13_right : Option (Grid 12) := box27970_4_gram13_rightRows.map Grid.ofRows
private theorem box27970_4_gram13_right_eq : splitChild? row27970Orientation.signs box27970_4_gram13_run0 0 0 1 11 (29638072599489) true = box27970_4_gram13_right := by decide +kernel

private def box27970_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram13_left.bind (run row27970Orientation.signs 17 0x706276b1603161b0631063b996b4607276b170b1b78194b071b461b4b781b451b031))).map Grid.toRows)
private def box27970_4_gram14_run0 : Option (Grid 12) := box27970_4_gram14_run0Rows.map Grid.ofRows
private theorem box27970_4_gram14_run0_eq : (box27970_4_gram13_left.bind (run row27970Orientation.signs 17 0x706276b1603161b0631063b996b4607276b170b1b78194b071b461b4b781b451b031)) = box27970_4_gram14_run0 := by decide +kernel

private theorem box27970_4_gram14_run : box27970_4_gram13_left.bind (run row27970Orientation.signs 17 0x706276b1603161b0631063b996b4607276b170b1b78194b071b461b4b781b451b031) = box27970_4_gram14_run0 :=
  box27970_4_gram14_run0_eq

def box27970_4_gram14 : Tree 12 := .close 17 0x706276b1603161b0631063b996b4607276b170b1b78194b071b461b4b781b451b031
private theorem box27970_4_gram14_checked : box27970_4_gram14.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box27970_4_gram14_run (by decide +kernel)

private def box27970_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram13_right.bind (run row27970Orientation.signs 21 0x40a9a0b6a095ba74b083a753607276b175b180b170b150b140b1b78194b073b871b461b4b781b451b031))).map Grid.toRows)
private def box27970_4_gram15_run0 : Option (Grid 12) := box27970_4_gram15_run0Rows.map Grid.ofRows
private theorem box27970_4_gram15_run0_eq : (box27970_4_gram13_right.bind (run row27970Orientation.signs 21 0x40a9a0b6a095ba74b083a753607276b175b180b170b150b140b1b78194b073b871b461b4b781b451b031)) = box27970_4_gram15_run0 := by decide +kernel

private theorem box27970_4_gram15_run : box27970_4_gram13_right.bind (run row27970Orientation.signs 21 0x40a9a0b6a095ba74b083a753607276b175b180b170b150b140b1b78194b073b871b461b4b781b451b031) = box27970_4_gram15_run0 :=
  box27970_4_gram15_run0_eq

def box27970_4_gram15 : Tree 12 := .close 21 0x40a9a0b6a095ba74b083a753607276b175b180b170b150b140b1b78194b073b871b461b4b781b451b031
private theorem box27970_4_gram15_checked : box27970_4_gram15.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box27970_4_gram15_run (by decide +kernel)

def box27970_4_gram13 : Tree 12 := .split 1 0xb083 1 11 (29638072599489) box27970_4_gram14 box27970_4_gram15
private theorem box27970_4_gram13_checked : box27970_4_gram13.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box27970_4_gram13_run box27970_4_gram13_left_eq box27970_4_gram13_right_eq box27970_4_gram14_checked box27970_4_gram15_checked

private def box27970_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram12_right.bind (run row27970Orientation.signs 4 0xb0838091619891b3))).map Grid.toRows)
private def box27970_4_gram16_run0 : Option (Grid 12) := box27970_4_gram16_run0Rows.map Grid.ofRows
private theorem box27970_4_gram16_run0_eq : (box27970_4_gram12_right.bind (run row27970Orientation.signs 4 0xb0838091619891b3)) = box27970_4_gram16_run0 := by decide +kernel

private theorem box27970_4_gram16_run : box27970_4_gram12_right.bind (run row27970Orientation.signs 4 0xb0838091619891b3) = box27970_4_gram16_run0 :=
  box27970_4_gram16_run0_eq

private def box27970_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram16_run0 0 0 1 11 (53104337942647) false).map Grid.toRows)
private def box27970_4_gram16_left : Option (Grid 12) := box27970_4_gram16_leftRows.map Grid.ofRows
private theorem box27970_4_gram16_left_eq : splitChild? row27970Orientation.signs box27970_4_gram16_run0 0 0 1 11 (53104337942647) false = box27970_4_gram16_left := by decide +kernel

private def box27970_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram16_run0 0 0 1 11 (53104337942647) true).map Grid.toRows)
private def box27970_4_gram16_right : Option (Grid 12) := box27970_4_gram16_rightRows.map Grid.ofRows
private theorem box27970_4_gram16_right_eq : splitChild? row27970Orientation.signs box27970_4_gram16_run0 0 0 1 11 (53104337942647) true = box27970_4_gram16_right := by decide +kernel

private def box27970_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram16_left.bind (run row27970Orientation.signs 32 0xb0a6ba74ba93b0836083a753a0536072a06276b175b180b150b1b78161b0a3b963b973b896b471b470b4ba74b083607276b180b170b140b1b78194b0a74063b471b461b470b4b083a05364b143b180b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_4_gram17_run0 : Option (Grid 12) := box27970_4_gram17_run0Rows.map Grid.ofRows
private theorem box27970_4_gram17_run0_eq : (box27970_4_gram16_left.bind (run row27970Orientation.signs 32 0xb0a6ba74ba93b0836083a753a0536072a06276b175b180b150b1b78161b0a3b963b973b896b471b470b4ba74b083607276b180b170b140b1b78194b0a74063b471b461b470b4b083a05364b143b180b150b140b1b781b451b031)) = box27970_4_gram17_run0 := by decide +kernel

private def box27970_4_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram17_run0.bind (run row27970Orientation.signs 13 0xb0a6ba74ba93b0836083a753a0536072a06276b175b180b150b1))).map Grid.toRows)
private def box27970_4_gram17_run32 : Option (Grid 12) := box27970_4_gram17_run32Rows.map Grid.ofRows
private theorem box27970_4_gram17_run32_eq : (box27970_4_gram17_run0.bind (run row27970Orientation.signs 13 0xb0a6ba74ba93b0836083a753a0536072a06276b175b180b150b1)) = box27970_4_gram17_run32 := by decide +kernel

private theorem box27970_4_gram17_run : box27970_4_gram16_left.bind (run row27970Orientation.signs 45 0xb0a6ba74ba93b0836083a753a0536072a06276b175b180b150b1b78161b0a3b963b973b896b471b470b4ba74b083607276b180b170b140b1b78194b0a74063b471b461b470b4b083a05364b143b180b150b140b1b781b451b031) = box27970_4_gram17_run32 :=
  run_from_eq row27970Orientation.signs 32 13 0xb0a6ba74ba93b0836083a753a0536072a06276b175b180b150b1b78161b0a3b963b973b896b471b470b4ba74b083607276b180b170b140b1b78194b0a74063b471b461b470b4b083a05364b143b180b150b140b1b781b451b031 box27970_4_gram17_run0_eq (box27970_4_gram17_run32_eq)

def box27970_4_gram17 : Tree 12 := .close 45 0xb0a6ba74ba93b0836083a753a0536072a06276b175b180b150b1b78161b0a3b963b973b896b471b470b4ba74b083607276b180b170b140b1b78194b0a74063b471b461b470b4b083a05364b143b180b150b140b1b781b451b031
private theorem box27970_4_gram17_checked : box27970_4_gram17.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box27970_4_gram17_run (by decide +kernel)

private def box27970_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram16_right.bind (run row27970Orientation.signs 32 0xa053a06250b1a23132502130a3b952b632a6a1b4ba74a1b365a3ba93b0836083a753a253a3b963b9ba745273a75360b29681b3415341a3b973b843b875b463b461b480b4b274ba5491b384b143b152b150b1b781b451b031))).map Grid.toRows)
private def box27970_4_gram18_run0 : Option (Grid 12) := box27970_4_gram18_run0Rows.map Grid.ofRows
private theorem box27970_4_gram18_run0_eq : (box27970_4_gram16_right.bind (run row27970Orientation.signs 32 0xa053a06250b1a23132502130a3b952b632a6a1b4ba74a1b365a3ba93b0836083a753a253a3b963b9ba745273a75360b29681b3415341a3b973b843b875b463b461b480b4b274ba5491b384b143b152b150b1b781b451b031)) = box27970_4_gram18_run0 := by decide +kernel

private def box27970_4_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram18_run0.bind (run row27970Orientation.signs 12 0xa053a06250b1a23132502130a3b952b632a6a1b4ba74a1b3))).map Grid.toRows)
private def box27970_4_gram18_run32 : Option (Grid 12) := box27970_4_gram18_run32Rows.map Grid.ofRows
private theorem box27970_4_gram18_run32_eq : (box27970_4_gram18_run0.bind (run row27970Orientation.signs 12 0xa053a06250b1a23132502130a3b952b632a6a1b4ba74a1b3)) = box27970_4_gram18_run32 := by decide +kernel

private theorem box27970_4_gram18_run : box27970_4_gram16_right.bind (run row27970Orientation.signs 44 0xa053a06250b1a23132502130a3b952b632a6a1b4ba74a1b365a3ba93b0836083a753a253a3b963b9ba745273a75360b29681b3415341a3b973b843b875b463b461b480b4b274ba5491b384b143b152b150b1b781b451b031) = box27970_4_gram18_run32 :=
  run_from_eq row27970Orientation.signs 32 12 0xa053a06250b1a23132502130a3b952b632a6a1b4ba74a1b365a3ba93b0836083a753a253a3b963b9ba745273a75360b29681b3415341a3b973b843b875b463b461b480b4b274ba5491b384b143b152b150b1b781b451b031 box27970_4_gram18_run0_eq (box27970_4_gram18_run32_eq)

def box27970_4_gram18 : Tree 12 := .close 44 0xa053a06250b1a23132502130a3b952b632a6a1b4ba74a1b365a3ba93b0836083a753a253a3b963b9ba745273a75360b29681b3415341a3b973b843b875b463b461b480b4b274ba5491b384b143b152b150b1b781b451b031
private theorem box27970_4_gram18_checked : box27970_4_gram18.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box27970_4_gram18_run (by decide +kernel)

def box27970_4_gram16 : Tree 12 := .split 4 0xb0838091619891b3 1 11 (53104337942647) box27970_4_gram17 box27970_4_gram18
private theorem box27970_4_gram16_checked : box27970_4_gram16.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box27970_4_gram16_run box27970_4_gram16_left_eq box27970_4_gram16_right_eq box27970_4_gram17_checked box27970_4_gram18_checked

def box27970_4_gram12 : Tree 12 := .split 10 0x619861b363b996a5659885938093918398b391b3 1 11 (41371205271068) box27970_4_gram13 box27970_4_gram16
private theorem box27970_4_gram12_checked : box27970_4_gram12.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram11_left = true :=
  Tree.checkToFrom_split_eq box27970_4_gram12_run box27970_4_gram12_left_eq box27970_4_gram12_right_eq box27970_4_gram13_checked box27970_4_gram16_checked

private def box27970_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram11_right.bind (run row27970Orientation.signs 5 0xb083a8938593809398b3))).map Grid.toRows)
private def box27970_4_gram19_run0 : Option (Grid 12) := box27970_4_gram19_run0Rows.map Grid.ofRows
private theorem box27970_4_gram19_run0_eq : (box27970_4_gram11_right.bind (run row27970Orientation.signs 5 0xb083a8938593809398b3)) = box27970_4_gram19_run0 := by decide +kernel

private theorem box27970_4_gram19_run : box27970_4_gram11_right.bind (run row27970Orientation.signs 5 0xb083a8938593809398b3) = box27970_4_gram19_run0 :=
  box27970_4_gram19_run0_eq

private def box27970_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram19_run0 0 0 1 11 (41371205271068) false).map Grid.toRows)
private def box27970_4_gram19_left : Option (Grid 12) := box27970_4_gram19_leftRows.map Grid.ofRows
private theorem box27970_4_gram19_left_eq : splitChild? row27970Orientation.signs box27970_4_gram19_run0 0 0 1 11 (41371205271068) false = box27970_4_gram19_left := by decide +kernel

private def box27970_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram19_run0 0 0 1 11 (41371205271068) true).map Grid.toRows)
private def box27970_4_gram19_right : Option (Grid 12) := box27970_4_gram19_rightRows.map Grid.ofRows
private theorem box27970_4_gram19_right_eq : splitChild? row27970Orientation.signs box27970_4_gram19_run0 0 0 1 11 (41371205271068) true = box27970_4_gram19_right := by decide +kernel

private def box27970_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram19_left.bind (run row27970Orientation.signs 9 0xb78161b8819384b191b8819391b391b8b451))).map Grid.toRows)
private def box27970_4_gram20_run0 : Option (Grid 12) := box27970_4_gram20_run0Rows.map Grid.ofRows
private theorem box27970_4_gram20_run0_eq : (box27970_4_gram19_left.bind (run row27970Orientation.signs 9 0xb78161b8819384b191b8819391b391b8b451)) = box27970_4_gram20_run0 := by decide +kernel

private theorem box27970_4_gram20_run : box27970_4_gram19_left.bind (run row27970Orientation.signs 9 0xb78161b8819384b191b8819391b391b8b451) = box27970_4_gram20_run0 :=
  box27970_4_gram20_run0_eq

private def box27970_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram20_run0 0 0 3 11 (-123503133972124) false).map Grid.toRows)
private def box27970_4_gram20_left : Option (Grid 12) := box27970_4_gram20_leftRows.map Grid.ofRows
private theorem box27970_4_gram20_left_eq : splitChild? row27970Orientation.signs box27970_4_gram20_run0 0 0 3 11 (-123503133972124) false = box27970_4_gram20_left := by decide +kernel

private def box27970_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram20_run0 0 0 3 11 (-123503133972124) true).map Grid.toRows)
private def box27970_4_gram20_right : Option (Grid 12) := box27970_4_gram20_rightRows.map Grid.ofRows
private theorem box27970_4_gram20_right_eq : splitChild? row27970Orientation.signs box27970_4_gram20_run0 0 0 3 11 (-123503133972124) true = box27970_4_gram20_right := by decide +kernel

private def box27970_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram20_left.bind (run row27970Orientation.signs 29 0x614064306130631063b996836372607276b160b161b073b8607270b1b78176814381619861b3819361b063b996a86098a89598b391b380b1b031))).map Grid.toRows)
private def box27970_4_gram21_run0 : Option (Grid 12) := box27970_4_gram21_run0Rows.map Grid.ofRows
private theorem box27970_4_gram21_run0_eq : (box27970_4_gram20_left.bind (run row27970Orientation.signs 29 0x614064306130631063b996836372607276b160b161b073b8607270b1b78176814381619861b3819361b063b996a86098a89598b391b380b1b031)) = box27970_4_gram21_run0 := by decide +kernel

private theorem box27970_4_gram21_run : box27970_4_gram20_left.bind (run row27970Orientation.signs 29 0x614064306130631063b996836372607276b160b161b073b8607270b1b78176814381619861b3819361b063b996a86098a89598b391b380b1b031) = box27970_4_gram21_run0 :=
  box27970_4_gram21_run0_eq

def box27970_4_gram21 : Tree 12 := .close 29 0x614064306130631063b996836372607276b160b161b073b8607270b1b78176814381619861b3819361b063b996a86098a89598b391b380b1b031
private theorem box27970_4_gram21_checked : box27970_4_gram21.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram20_left = true :=
  Tree.checkToFrom_close_eq box27970_4_gram21_run (by decide +kernel)

private def box27970_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram20_right.bind (run row27970Orientation.signs 30 0x8096908696838063607263b180b170b1b781768161b063b9609861b38193809360729681768161b063b996b498b394b391b343b180b170b14381b031))).map Grid.toRows)
private def box27970_4_gram22_run0 : Option (Grid 12) := box27970_4_gram22_run0Rows.map Grid.ofRows
private theorem box27970_4_gram22_run0_eq : (box27970_4_gram20_right.bind (run row27970Orientation.signs 30 0x8096908696838063607263b180b170b1b781768161b063b9609861b38193809360729681768161b063b996b498b394b391b343b180b170b14381b031)) = box27970_4_gram22_run0 := by decide +kernel

private theorem box27970_4_gram22_run : box27970_4_gram20_right.bind (run row27970Orientation.signs 30 0x8096908696838063607263b180b170b1b781768161b063b9609861b38193809360729681768161b063b996b498b394b391b343b180b170b14381b031) = box27970_4_gram22_run0 :=
  box27970_4_gram22_run0_eq

def box27970_4_gram22 : Tree 12 := .close 30 0x8096908696838063607263b180b170b1b781768161b063b9609861b38193809360729681768161b063b996b498b394b391b343b180b170b14381b031
private theorem box27970_4_gram22_checked : box27970_4_gram22.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram20_right = true :=
  Tree.checkToFrom_close_eq box27970_4_gram22_run (by decide +kernel)

def box27970_4_gram20 : Tree 12 := .split 9 0xb78161b8819384b191b8819391b391b8b451 3 11 (-123503133972124) box27970_4_gram21 box27970_4_gram22
private theorem box27970_4_gram20_checked : box27970_4_gram20.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram19_left = true :=
  Tree.checkToFrom_split_eq box27970_4_gram20_run box27970_4_gram20_left_eq box27970_4_gram20_right_eq box27970_4_gram21_checked box27970_4_gram22_checked

private def box27970_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram19_right.bind (run row27970Orientation.signs 4 0x43b884b1b781b451))).map Grid.toRows)
private def box27970_4_gram23_run0 : Option (Grid 12) := box27970_4_gram23_run0Rows.map Grid.ofRows
private theorem box27970_4_gram23_run0_eq : (box27970_4_gram19_right.bind (run row27970Orientation.signs 4 0x43b884b1b781b451)) = box27970_4_gram23_run0 := by decide +kernel

private theorem box27970_4_gram23_run : box27970_4_gram19_right.bind (run row27970Orientation.signs 4 0x43b884b1b781b451) = box27970_4_gram23_run0 :=
  box27970_4_gram23_run0_eq

private def box27970_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram23_run0 0 0 3 11 (-123503133972124) false).map Grid.toRows)
private def box27970_4_gram23_left : Option (Grid 12) := box27970_4_gram23_leftRows.map Grid.ofRows
private theorem box27970_4_gram23_left_eq : splitChild? row27970Orientation.signs box27970_4_gram23_run0 0 0 3 11 (-123503133972124) false = box27970_4_gram23_left := by decide +kernel

private def box27970_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram23_run0 0 0 3 11 (-123503133972124) true).map Grid.toRows)
private def box27970_4_gram23_right : Option (Grid 12) := box27970_4_gram23_rightRows.map Grid.ofRows
private theorem box27970_4_gram23_right_eq : splitChild? row27970Orientation.signs box27970_4_gram23_run0 0 0 3 11 (-123503133972124) true = box27970_4_gram23_right := by decide +kernel

private def box27970_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram23_left.bind (run row27970Orientation.signs 12 0x61b3b083809163b99683918363b973b863b498b391b343b1))).map Grid.toRows)
private def box27970_4_gram24_run0 : Option (Grid 12) := box27970_4_gram24_run0Rows.map Grid.ofRows
private theorem box27970_4_gram24_run0_eq : (box27970_4_gram23_left.bind (run row27970Orientation.signs 12 0x61b3b083809163b99683918363b973b863b498b391b343b1)) = box27970_4_gram24_run0 := by decide +kernel

private theorem box27970_4_gram24_run : box27970_4_gram23_left.bind (run row27970Orientation.signs 12 0x61b3b083809163b99683918363b973b863b498b391b343b1) = box27970_4_gram24_run0 :=
  box27970_4_gram24_run0_eq

private def box27970_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram24_run0 0 0 1 11 (53104337942647) false).map Grid.toRows)
private def box27970_4_gram24_left : Option (Grid 12) := box27970_4_gram24_leftRows.map Grid.ofRows
private theorem box27970_4_gram24_left_eq : splitChild? row27970Orientation.signs box27970_4_gram24_run0 0 0 1 11 (53104337942647) false = box27970_4_gram24_left := by decide +kernel

private def box27970_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram24_run0 0 0 1 11 (53104337942647) true).map Grid.toRows)
private def box27970_4_gram24_right : Option (Grid 12) := box27970_4_gram24_rightRows.map Grid.ofRows
private theorem box27970_4_gram24_right_eq : splitChild? row27970Orientation.signs box27970_4_gram24_run0 0 0 1 11 (53104337942647) true = box27970_4_gram24_right := by decide +kernel

private def box27970_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram24_left.bind (run row27970Orientation.signs 21 0xb06464a36372607276b173b1b7813270a3b973b471b461b470b481b3ba4364b143b140b1b781b451b031))).map Grid.toRows)
private def box27970_4_gram25_run0 : Option (Grid 12) := box27970_4_gram25_run0Rows.map Grid.ofRows
private theorem box27970_4_gram25_run0_eq : (box27970_4_gram24_left.bind (run row27970Orientation.signs 21 0xb06464a36372607276b173b1b7813270a3b973b471b461b470b481b3ba4364b143b140b1b781b451b031)) = box27970_4_gram25_run0 := by decide +kernel

private theorem box27970_4_gram25_run : box27970_4_gram24_left.bind (run row27970Orientation.signs 21 0xb06464a36372607276b173b1b7813270a3b973b471b461b470b481b3ba4364b143b140b1b781b451b031) = box27970_4_gram25_run0 :=
  box27970_4_gram25_run0_eq

def box27970_4_gram25 : Tree 12 := .close 21 0xb06464a36372607276b173b1b7813270a3b973b471b461b470b481b3ba4364b143b140b1b781b451b031
private theorem box27970_4_gram25_checked : box27970_4_gram25.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram24_left = true :=
  Tree.checkToFrom_close_eq box27970_4_gram25_run (by decide +kernel)

private def box27970_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram24_right.bind (run row27970Orientation.signs 32 0x20a660b4b06464a3a253a0536072a06276b1b78152b0a3b960b9b2a671b461b470b4ba7461b3a2536072b78153413270a74063b973b8a395a09571b470b496839083527364b143b180b150b140b1b7815341b03143b875b463b471b481b361b3b08343b152b180b1b781b451b031))).map Grid.toRows)
private def box27970_4_gram26_run0 : Option (Grid 12) := box27970_4_gram26_run0Rows.map Grid.ofRows
private theorem box27970_4_gram26_run0_eq : (box27970_4_gram24_right.bind (run row27970Orientation.signs 32 0x20a660b4b06464a3a253a0536072a06276b1b78152b0a3b960b9b2a671b461b470b4ba7461b3a2536072b78153413270a74063b973b8a395a09571b470b496839083527364b143b180b150b140b1b7815341b03143b875b463b471b481b361b3b08343b152b180b1b781b451b031)) = box27970_4_gram26_run0 := by decide +kernel

private def box27970_4_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram26_run0.bind (run row27970Orientation.signs 23 0x20a660b4b06464a3a253a0536072a06276b1b78152b0a3b960b9b2a671b461b470b4ba7461b3a2536072b7815341))).map Grid.toRows)
private def box27970_4_gram26_run32 : Option (Grid 12) := box27970_4_gram26_run32Rows.map Grid.ofRows
private theorem box27970_4_gram26_run32_eq : (box27970_4_gram26_run0.bind (run row27970Orientation.signs 23 0x20a660b4b06464a3a253a0536072a06276b1b78152b0a3b960b9b2a671b461b470b4ba7461b3a2536072b7815341)) = box27970_4_gram26_run32 := by decide +kernel

private theorem box27970_4_gram26_run : box27970_4_gram24_right.bind (run row27970Orientation.signs 55 0x20a660b4b06464a3a253a0536072a06276b1b78152b0a3b960b9b2a671b461b470b4ba7461b3a2536072b78153413270a74063b973b8a395a09571b470b496839083527364b143b180b150b140b1b7815341b03143b875b463b471b481b361b3b08343b152b180b1b781b451b031) = box27970_4_gram26_run32 :=
  run_from_eq row27970Orientation.signs 32 23 0x20a660b4b06464a3a253a0536072a06276b1b78152b0a3b960b9b2a671b461b470b4ba7461b3a2536072b78153413270a74063b973b8a395a09571b470b496839083527364b143b180b150b140b1b7815341b03143b875b463b471b481b361b3b08343b152b180b1b781b451b031 box27970_4_gram26_run0_eq (box27970_4_gram26_run32_eq)

def box27970_4_gram26 : Tree 12 := .close 55 0x20a660b4b06464a3a253a0536072a06276b1b78152b0a3b960b9b2a671b461b470b4ba7461b3a2536072b78153413270a74063b973b8a395a09571b470b496839083527364b143b180b150b140b1b7815341b03143b875b463b471b481b361b3b08343b152b180b1b781b451b031
private theorem box27970_4_gram26_checked : box27970_4_gram26.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram24_right = true :=
  Tree.checkToFrom_close_eq box27970_4_gram26_run (by decide +kernel)

def box27970_4_gram24 : Tree 12 := .split 12 0x61b3b083809163b99683918363b973b863b498b391b343b1 1 11 (53104337942647) box27970_4_gram25 box27970_4_gram26
private theorem box27970_4_gram24_checked : box27970_4_gram24.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram23_left = true :=
  Tree.checkToFrom_split_eq box27970_4_gram24_run box27970_4_gram24_left_eq box27970_4_gram24_right_eq box27970_4_gram25_checked box27970_4_gram26_checked

private def box27970_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram23_right.bind (run row27970Orientation.signs 32 0x40a9a0b6ba74a7b3607276b170b1b781a3b973b8619871b4ba938193ba43b7819031a3b971b461b491b361b3ba4340b1b781b03163b991b898b394b381b3b04343b1))).map Grid.toRows)
private def box27970_4_gram27_run0 : Option (Grid 12) := box27970_4_gram27_run0Rows.map Grid.ofRows
private theorem box27970_4_gram27_run0_eq : (box27970_4_gram23_right.bind (run row27970Orientation.signs 32 0x40a9a0b6ba74a7b3607276b170b1b781a3b973b8619871b4ba938193ba43b7819031a3b971b461b491b361b3ba4340b1b781b03163b991b898b394b381b3b04343b1)) = box27970_4_gram27_run0 := by decide +kernel

private def box27970_4_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram27_run0.bind (run row27970Orientation.signs 1 0x40a9))).map Grid.toRows)
private def box27970_4_gram27_run32 : Option (Grid 12) := box27970_4_gram27_run32Rows.map Grid.ofRows
private theorem box27970_4_gram27_run32_eq : (box27970_4_gram27_run0.bind (run row27970Orientation.signs 1 0x40a9)) = box27970_4_gram27_run32 := by decide +kernel

private theorem box27970_4_gram27_run : box27970_4_gram23_right.bind (run row27970Orientation.signs 33 0x40a9a0b6ba74a7b3607276b170b1b781a3b973b8619871b4ba938193ba43b7819031a3b971b461b491b361b3ba4340b1b781b03163b991b898b394b381b3b04343b1) = box27970_4_gram27_run32 :=
  run_from_eq row27970Orientation.signs 32 1 0x40a9a0b6ba74a7b3607276b170b1b781a3b973b8619871b4ba938193ba43b7819031a3b971b461b491b361b3ba4340b1b781b03163b991b898b394b381b3b04343b1 box27970_4_gram27_run0_eq (box27970_4_gram27_run32_eq)

def box27970_4_gram27 : Tree 12 := .close 33 0x40a9a0b6ba74a7b3607276b170b1b781a3b973b8619871b4ba938193ba43b7819031a3b971b461b491b361b3ba4340b1b781b03163b991b898b394b381b3b04343b1
private theorem box27970_4_gram27_checked : box27970_4_gram27.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram23_right = true :=
  Tree.checkToFrom_close_eq box27970_4_gram27_run (by decide +kernel)

def box27970_4_gram23 : Tree 12 := .split 4 0x43b884b1b781b451 3 11 (-123503133972124) box27970_4_gram24 box27970_4_gram27
private theorem box27970_4_gram23_checked : box27970_4_gram23.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram19_right = true :=
  Tree.checkToFrom_split_eq box27970_4_gram23_run box27970_4_gram23_left_eq box27970_4_gram23_right_eq box27970_4_gram24_checked box27970_4_gram27_checked

def box27970_4_gram19 : Tree 12 := .split 5 0xb083a8938593809398b3 1 11 (41371205271068) box27970_4_gram20 box27970_4_gram23
private theorem box27970_4_gram19_checked : box27970_4_gram19.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram11_right = true :=
  Tree.checkToFrom_split_eq box27970_4_gram19_run box27970_4_gram19_left_eq box27970_4_gram19_right_eq box27970_4_gram20_checked box27970_4_gram23_checked

def box27970_4_gram11 : Tree 12 := .split 0 0x0 3 11 (-135236266643703) box27970_4_gram12 box27970_4_gram19
private theorem box27970_4_gram11_checked : box27970_4_gram11.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box27970_4_gram11_run box27970_4_gram11_left_eq box27970_4_gram11_right_eq box27970_4_gram12_checked box27970_4_gram19_checked

def box27970_4_gram3 : Tree 12 := .split 0 0x0 3 11 (-158702531986861) box27970_4_gram4 box27970_4_gram11
theorem box27970_4_gram3_checked : box27970_4_gram3.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box27970_4_gram3_run box27970_4_gram3_left_eq box27970_4_gram3_right_eq box27970_4_gram4_checked box27970_4_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
