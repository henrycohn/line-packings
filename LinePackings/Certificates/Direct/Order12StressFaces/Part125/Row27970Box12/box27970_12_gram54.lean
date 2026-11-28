module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box12.Bounds

/-! # Gram checks for row 27970 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram53_left.bind (run row27970Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27970_12_gram54_run0 : Option (Grid 12) := box27970_12_gram54_run0Rows.map Grid.ofRows
private theorem box27970_12_gram54_run0_eq : (box27970_12_gram53_left.bind (run row27970Orientation.signs 1 0x98b3)) = box27970_12_gram54_run0 := by decide +kernel

private theorem box27970_12_gram54_run : box27970_12_gram53_left.bind (run row27970Orientation.signs 1 0x98b3) = box27970_12_gram54_run0 :=
  box27970_12_gram54_run0_eq

private def box27970_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram54_run0 0 0 1 11 (48370867256456) false).map Grid.toRows)
private def box27970_12_gram54_left : Option (Grid 12) := box27970_12_gram54_leftRows.map Grid.ofRows
private theorem box27970_12_gram54_left_eq : splitChild? row27970Orientation.signs box27970_12_gram54_run0 0 0 1 11 (48370867256456) false = box27970_12_gram54_left := by decide +kernel

private def box27970_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram54_run0 0 0 1 11 (48370867256456) true).map Grid.toRows)
private def box27970_12_gram54_right : Option (Grid 12) := box27970_12_gram54_rightRows.map Grid.ofRows
private theorem box27970_12_gram54_right_eq : splitChild? row27970Orientation.signs box27970_12_gram54_run0 0 0 1 11 (48370867256456) true = box27970_12_gram54_right := by decide +kernel

private def box27970_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram54_left.bind (run row27970Orientation.signs 6 0x437173b1b78191b881b3b451))).map Grid.toRows)
private def box27970_12_gram55_run0 : Option (Grid 12) := box27970_12_gram55_run0Rows.map Grid.ofRows
private theorem box27970_12_gram55_run0_eq : (box27970_12_gram54_left.bind (run row27970Orientation.signs 6 0x437173b1b78191b881b3b451)) = box27970_12_gram55_run0 := by decide +kernel

private theorem box27970_12_gram55_run : box27970_12_gram54_left.bind (run row27970Orientation.signs 6 0x437173b1b78191b881b3b451) = box27970_12_gram55_run0 :=
  box27970_12_gram55_run0_eq

private def box27970_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram55_run0 0 0 3 11 (-106214206428788) false).map Grid.toRows)
private def box27970_12_gram55_left : Option (Grid 12) := box27970_12_gram55_leftRows.map Grid.ofRows
private theorem box27970_12_gram55_left_eq : splitChild? row27970Orientation.signs box27970_12_gram55_run0 0 0 3 11 (-106214206428788) false = box27970_12_gram55_left := by decide +kernel

private def box27970_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram55_run0 0 0 3 11 (-106214206428788) true).map Grid.toRows)
private def box27970_12_gram55_right : Option (Grid 12) := box27970_12_gram55_rightRows.map Grid.ofRows
private theorem box27970_12_gram55_right_eq : splitChild? row27970Orientation.signs box27970_12_gram55_run0 0 0 3 11 (-106214206428788) true = box27970_12_gram55_right := by decide +kernel

private def box27970_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram55_left.bind (run row27970Orientation.signs 18 0x63b9b281827121b096a571b465b3b781b28163b996a565b361b3819363b998b391b3b031))).map Grid.toRows)
private def box27970_12_gram56_run0 : Option (Grid 12) := box27970_12_gram56_run0Rows.map Grid.ofRows
private theorem box27970_12_gram56_run0_eq : (box27970_12_gram55_left.bind (run row27970Orientation.signs 18 0x63b9b281827121b096a571b465b3b781b28163b996a565b361b3819363b998b391b3b031)) = box27970_12_gram56_run0 := by decide +kernel

private theorem box27970_12_gram56_run : box27970_12_gram55_left.bind (run row27970Orientation.signs 18 0x63b9b281827121b096a571b465b3b781b28163b996a565b361b3819363b998b391b3b031) = box27970_12_gram56_run0 :=
  box27970_12_gram56_run0_eq

private def box27970_12_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram56_run0 0 0 1 11 (37479514370457) false).map Grid.toRows)
private def box27970_12_gram56_left : Option (Grid 12) := box27970_12_gram56_leftRows.map Grid.ofRows
private theorem box27970_12_gram56_left_eq : splitChild? row27970Orientation.signs box27970_12_gram56_run0 0 0 1 11 (37479514370457) false = box27970_12_gram56_left := by decide +kernel

private def box27970_12_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram56_run0 0 0 1 11 (37479514370457) true).map Grid.toRows)
private def box27970_12_gram56_right : Option (Grid 12) := box27970_12_gram56_rightRows.map Grid.ofRows
private theorem box27970_12_gram56_right_eq : splitChild? row27970Orientation.signs box27970_12_gram56_run0 0 0 1 11 (37479514370457) true = box27970_12_gram56_right := by decide +kernel

private def box27970_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram56_left.bind (run row27970Orientation.signs 30 0x631063b960b961b3968361826372607270b1b78176818271903161b021b0b210321063b973b896b471b4607276b170b1b781b281b451b03161b021b0))).map Grid.toRows)
private def box27970_12_gram57_run0 : Option (Grid 12) := box27970_12_gram57_run0Rows.map Grid.ofRows
private theorem box27970_12_gram57_run0_eq : (box27970_12_gram56_left.bind (run row27970Orientation.signs 30 0x631063b960b961b3968361826372607270b1b78176818271903161b021b0b210321063b973b896b471b4607276b170b1b781b281b451b03161b021b0)) = box27970_12_gram57_run0 := by decide +kernel

private theorem box27970_12_gram57_run : box27970_12_gram56_left.bind (run row27970Orientation.signs 30 0x631063b960b961b3968361826372607270b1b78176818271903161b021b0b210321063b973b896b471b4607276b170b1b781b281b451b03161b021b0) = box27970_12_gram57_run0 :=
  box27970_12_gram57_run0_eq

def box27970_12_gram57 : Tree 12 := .close 30 0x631063b960b961b3968361826372607270b1b78176818271903161b021b0b210321063b973b896b471b4607276b170b1b781b281b451b03161b021b0
private theorem box27970_12_gram57_checked : box27970_12_gram57.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram56_left = true :=
  Tree.checkToFrom_close_eq box27970_12_gram57_run (by decide +kernel)

private def box27970_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram56_right.bind (run row27970Orientation.signs 22 0x40636372607276b173b170b1b78161b0321063b973b896b471b494b364b361b343b140b1b781b451b03121b0))).map Grid.toRows)
private def box27970_12_gram58_run0 : Option (Grid 12) := box27970_12_gram58_run0Rows.map Grid.ofRows
private theorem box27970_12_gram58_run0_eq : (box27970_12_gram56_right.bind (run row27970Orientation.signs 22 0x40636372607276b173b170b1b78161b0321063b973b896b471b494b364b361b343b140b1b781b451b03121b0)) = box27970_12_gram58_run0 := by decide +kernel

private theorem box27970_12_gram58_run : box27970_12_gram56_right.bind (run row27970Orientation.signs 22 0x40636372607276b173b170b1b78161b0321063b973b896b471b494b364b361b343b140b1b781b451b03121b0) = box27970_12_gram58_run0 :=
  box27970_12_gram58_run0_eq

def box27970_12_gram58 : Tree 12 := .close 22 0x40636372607276b173b170b1b78161b0321063b973b896b471b494b364b361b343b140b1b781b451b03121b0
private theorem box27970_12_gram58_checked : box27970_12_gram58.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram56_right = true :=
  Tree.checkToFrom_close_eq box27970_12_gram58_run (by decide +kernel)

def box27970_12_gram56 : Tree 12 := .split 18 0x63b9b281827121b096a571b465b3b781b28163b996a565b361b3819363b998b391b3b031 1 11 (37479514370457) box27970_12_gram57 box27970_12_gram58
private theorem box27970_12_gram56_checked : box27970_12_gram56.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram55_left = true :=
  Tree.checkToFrom_split_eq box27970_12_gram56_run box27970_12_gram56_left_eq box27970_12_gram56_right_eq box27970_12_gram57_checked box27970_12_gram58_checked

private def box27970_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram55_right.bind (run row27970Orientation.signs 11 0xb281827121b0b21061b88193b27163b998b391b3b031))).map Grid.toRows)
private def box27970_12_gram59_run0 : Option (Grid 12) := box27970_12_gram59_run0Rows.map Grid.ofRows
private theorem box27970_12_gram59_run0_eq : (box27970_12_gram55_right.bind (run row27970Orientation.signs 11 0xb281827121b0b21061b88193b27163b998b391b3b031)) = box27970_12_gram59_run0 := by decide +kernel

private theorem box27970_12_gram59_run : box27970_12_gram55_right.bind (run row27970Orientation.signs 11 0xb281827121b0b21061b88193b27163b998b391b3b031) = box27970_12_gram59_run0 :=
  box27970_12_gram59_run0_eq

private def box27970_12_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram59_run0 0 0 1 11 (37479514370457) false).map Grid.toRows)
private def box27970_12_gram59_left : Option (Grid 12) := box27970_12_gram59_leftRows.map Grid.ofRows
private theorem box27970_12_gram59_left_eq : splitChild? row27970Orientation.signs box27970_12_gram59_run0 0 0 1 11 (37479514370457) false = box27970_12_gram59_left := by decide +kernel

private def box27970_12_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram59_run0 0 0 1 11 (37479514370457) true).map Grid.toRows)
private def box27970_12_gram59_right : Option (Grid 12) := box27970_12_gram59_rightRows.map Grid.ofRows
private theorem box27970_12_gram59_right_eq : splitChild? row27970Orientation.signs box27970_12_gram59_run0 0 0 1 11 (37479514370457) true = box27970_12_gram59_right := by decide +kernel

private def box27970_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram59_left.bind (run row27970Orientation.signs 32 0x763273b132b17681b261762161b02180321063b961b3968360826372607276b170b1b781827161b021b0b210321063b973b896b471b494b343b180b1b781b281b451b03121b0))).map Grid.toRows)
private def box27970_12_gram60_run0 : Option (Grid 12) := box27970_12_gram60_run0Rows.map Grid.ofRows
private theorem box27970_12_gram60_run0_eq : (box27970_12_gram59_left.bind (run row27970Orientation.signs 32 0x763273b132b17681b261762161b02180321063b961b3968360826372607276b170b1b781827161b021b0b210321063b973b896b471b494b343b180b1b781b281b451b03121b0)) = box27970_12_gram60_run0 := by decide +kernel

private def box27970_12_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram60_run0.bind (run row27970Orientation.signs 3 0x763273b132b1))).map Grid.toRows)
private def box27970_12_gram60_run32 : Option (Grid 12) := box27970_12_gram60_run32Rows.map Grid.ofRows
private theorem box27970_12_gram60_run32_eq : (box27970_12_gram60_run0.bind (run row27970Orientation.signs 3 0x763273b132b1)) = box27970_12_gram60_run32 := by decide +kernel

private theorem box27970_12_gram60_run : box27970_12_gram59_left.bind (run row27970Orientation.signs 35 0x763273b132b17681b261762161b02180321063b961b3968360826372607276b170b1b781827161b021b0b210321063b973b896b471b494b343b180b1b781b281b451b03121b0) = box27970_12_gram60_run32 :=
  run_from_eq row27970Orientation.signs 32 3 0x763273b132b17681b261762161b02180321063b961b3968360826372607276b170b1b781827161b021b0b210321063b973b896b471b494b343b180b1b781b281b451b03121b0 box27970_12_gram60_run0_eq (box27970_12_gram60_run32_eq)

def box27970_12_gram60 : Tree 12 := .close 35 0x763273b132b17681b261762161b02180321063b961b3968360826372607276b170b1b781827161b021b0b210321063b973b896b471b494b343b180b1b781b281b451b03121b0
private theorem box27970_12_gram60_checked : box27970_12_gram60.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram59_left = true :=
  Tree.checkToFrom_close_eq box27970_12_gram60_run (by decide +kernel)

private def box27970_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram59_right.bind (run row27970Orientation.signs 32 0x90a6a086a89560b464b364a396838063a043604360826372607276b185b132b170b1b781b2818271b2614051903161b021b0b2103210a8b963b973b861b8a395a09596b471b4a05495b394b364b391b3ba4353b143b180b150b140b1b781b281b451b03121b0))).map Grid.toRows)
private def box27970_12_gram61_run0 : Option (Grid 12) := box27970_12_gram61_run0Rows.map Grid.ofRows
private theorem box27970_12_gram61_run0_eq : (box27970_12_gram59_right.bind (run row27970Orientation.signs 32 0x90a6a086a89560b464b364a396838063a043604360826372607276b185b132b170b1b781b2818271b2614051903161b021b0b2103210a8b963b973b861b8a395a09596b471b4a05495b394b364b391b3ba4353b143b180b150b140b1b781b281b451b03121b0)) = box27970_12_gram61_run0 := by decide +kernel

private def box27970_12_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram61_run0.bind (run row27970Orientation.signs 19 0x90a6a086a89560b464b364a396838063a043604360826372607276b185b132b170b1b781b281))).map Grid.toRows)
private def box27970_12_gram61_run32 : Option (Grid 12) := box27970_12_gram61_run32Rows.map Grid.ofRows
private theorem box27970_12_gram61_run32_eq : (box27970_12_gram61_run0.bind (run row27970Orientation.signs 19 0x90a6a086a89560b464b364a396838063a043604360826372607276b185b132b170b1b781b281)) = box27970_12_gram61_run32 := by decide +kernel

private theorem box27970_12_gram61_run : box27970_12_gram59_right.bind (run row27970Orientation.signs 51 0x90a6a086a89560b464b364a396838063a043604360826372607276b185b132b170b1b781b2818271b2614051903161b021b0b2103210a8b963b973b861b8a395a09596b471b4a05495b394b364b391b3ba4353b143b180b150b140b1b781b281b451b03121b0) = box27970_12_gram61_run32 :=
  run_from_eq row27970Orientation.signs 32 19 0x90a6a086a89560b464b364a396838063a043604360826372607276b185b132b170b1b781b2818271b2614051903161b021b0b2103210a8b963b973b861b8a395a09596b471b4a05495b394b364b391b3ba4353b143b180b150b140b1b781b281b451b03121b0 box27970_12_gram61_run0_eq (box27970_12_gram61_run32_eq)

def box27970_12_gram61 : Tree 12 := .close 51 0x90a6a086a89560b464b364a396838063a043604360826372607276b185b132b170b1b781b2818271b2614051903161b021b0b2103210a8b963b973b861b8a395a09596b471b4a05495b394b364b391b3ba4353b143b180b150b140b1b781b281b451b03121b0
private theorem box27970_12_gram61_checked : box27970_12_gram61.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram59_right = true :=
  Tree.checkToFrom_close_eq box27970_12_gram61_run (by decide +kernel)

def box27970_12_gram59 : Tree 12 := .split 11 0xb281827121b0b21061b88193b27163b998b391b3b031 1 11 (37479514370457) box27970_12_gram60 box27970_12_gram61
private theorem box27970_12_gram59_checked : box27970_12_gram59.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram55_right = true :=
  Tree.checkToFrom_split_eq box27970_12_gram59_run box27970_12_gram59_left_eq box27970_12_gram59_right_eq box27970_12_gram60_checked box27970_12_gram61_checked

def box27970_12_gram55 : Tree 12 := .split 6 0x437173b1b78191b881b3b451 3 11 (-106214206428788) box27970_12_gram56 box27970_12_gram59
private theorem box27970_12_gram55_checked : box27970_12_gram55.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram54_left = true :=
  Tree.checkToFrom_split_eq box27970_12_gram55_run box27970_12_gram55_left_eq box27970_12_gram55_right_eq box27970_12_gram56_checked box27970_12_gram59_checked

private def box27970_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram54_right.bind (run row27970Orientation.signs 3 0x43b875b4b451))).map Grid.toRows)
private def box27970_12_gram62_run0 : Option (Grid 12) := box27970_12_gram62_run0Rows.map Grid.ofRows
private theorem box27970_12_gram62_run0_eq : (box27970_12_gram54_right.bind (run row27970Orientation.signs 3 0x43b875b4b451)) = box27970_12_gram62_run0 := by decide +kernel

private theorem box27970_12_gram62_run : box27970_12_gram54_right.bind (run row27970Orientation.signs 3 0x43b875b4b451) = box27970_12_gram62_run0 :=
  box27970_12_gram62_run0_eq

private def box27970_12_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram62_run0 0 0 3 11 (-106214206428788) false).map Grid.toRows)
private def box27970_12_gram62_left : Option (Grid 12) := box27970_12_gram62_leftRows.map Grid.ofRows
private theorem box27970_12_gram62_left_eq : splitChild? row27970Orientation.signs box27970_12_gram62_run0 0 0 3 11 (-106214206428788) false = box27970_12_gram62_left := by decide +kernel

private def box27970_12_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram62_run0 0 0 3 11 (-106214206428788) true).map Grid.toRows)
private def box27970_12_gram62_right : Option (Grid 12) := box27970_12_gram62_rightRows.map Grid.ofRows
private theorem box27970_12_gram62_right_eq : splitChild? row27970Orientation.signs box27970_12_gram62_run0 0 0 3 11 (-106214206428788) true = box27970_12_gram62_right := by decide +kernel

private def box27970_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram62_left.bind (run row27970Orientation.signs 22 0x71b4b78171b4b78171b4b78171b4b781819363b996b461b494b391b361b3b04343b163b943b891b898b381b3))).map Grid.toRows)
private def box27970_12_gram63_run0 : Option (Grid 12) := box27970_12_gram63_run0Rows.map Grid.ofRows
private theorem box27970_12_gram63_run0_eq : (box27970_12_gram62_left.bind (run row27970Orientation.signs 22 0x71b4b78171b4b78171b4b78171b4b781819363b996b461b494b391b361b3b04343b163b943b891b898b381b3)) = box27970_12_gram63_run0 := by decide +kernel

private theorem box27970_12_gram63_run : box27970_12_gram62_left.bind (run row27970Orientation.signs 22 0x71b4b78171b4b78171b4b78171b4b781819363b996b461b494b391b361b3b04343b163b943b891b898b381b3) = box27970_12_gram63_run0 :=
  box27970_12_gram63_run0_eq

private def box27970_12_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram63_run0 0 0 1 11 (59262220142455) false).map Grid.toRows)
private def box27970_12_gram63_left : Option (Grid 12) := box27970_12_gram63_leftRows.map Grid.ofRows
private theorem box27970_12_gram63_left_eq : splitChild? row27970Orientation.signs box27970_12_gram63_run0 0 0 1 11 (59262220142455) false = box27970_12_gram63_left := by decide +kernel

private def box27970_12_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram63_run0 0 0 1 11 (59262220142455) true).map Grid.toRows)
private def box27970_12_gram63_right : Option (Grid 12) := box27970_12_gram63_rightRows.map Grid.ofRows
private theorem box27970_12_gram63_right_eq : splitChild? row27970Orientation.signs box27970_12_gram63_run0 0 0 1 11 (59262220142455) true = box27970_12_gram63_right := by decide +kernel

private def box27970_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram63_left.bind (run row27970Orientation.signs 21 0x40a9a0b6a095ba43607276b170b160b1b78171b461b4a05494b3908343b180b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_12_gram64_run0 : Option (Grid 12) := box27970_12_gram64_run0Rows.map Grid.ofRows
private theorem box27970_12_gram64_run0_eq : (box27970_12_gram63_left.bind (run row27970Orientation.signs 21 0x40a9a0b6a095ba43607276b170b160b1b78171b461b4a05494b3908343b180b150b140b1b781b451b031)) = box27970_12_gram64_run0 := by decide +kernel

private theorem box27970_12_gram64_run : box27970_12_gram63_left.bind (run row27970Orientation.signs 21 0x40a9a0b6a095ba43607276b170b160b1b78171b461b4a05494b3908343b180b150b140b1b781b451b031) = box27970_12_gram64_run0 :=
  box27970_12_gram64_run0_eq

def box27970_12_gram64 : Tree 12 := .close 21 0x40a9a0b6a095ba43607276b170b160b1b78171b461b4a05494b3908343b180b150b140b1b781b451b031
private theorem box27970_12_gram64_checked : box27970_12_gram64.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram63_left = true :=
  Tree.checkToFrom_close_eq box27970_12_gram64_run (by decide +kernel)

private def box27970_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram63_right.bind (run row27970Orientation.signs 32 0x106363726172607276b1b78161b021b03270762073b8b2a671b470b461b3a253ba43607276b153b1b7815271534121b03270a3b963b960b973b896b471b461b470b4b27494b364b361b39083ba4375b143b152b142b180b160b140b1b781b451b031))).map Grid.toRows)
private def box27970_12_gram65_run0 : Option (Grid 12) := box27970_12_gram65_run0Rows.map Grid.ofRows
private theorem box27970_12_gram65_run0_eq : (box27970_12_gram63_right.bind (run row27970Orientation.signs 32 0x106363726172607276b1b78161b021b03270762073b8b2a671b470b461b3a253ba43607276b153b1b7815271534121b03270a3b963b960b973b896b471b461b470b4b27494b364b361b39083ba4375b143b152b142b180b160b140b1b781b451b031)) = box27970_12_gram65_run0 := by decide +kernel

private def box27970_12_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram65_run0.bind (run row27970Orientation.signs 17 0x106363726172607276b1b78161b021b03270762073b8b2a671b470b461b3a253ba43))).map Grid.toRows)
private def box27970_12_gram65_run32 : Option (Grid 12) := box27970_12_gram65_run32Rows.map Grid.ofRows
private theorem box27970_12_gram65_run32_eq : (box27970_12_gram65_run0.bind (run row27970Orientation.signs 17 0x106363726172607276b1b78161b021b03270762073b8b2a671b470b461b3a253ba43)) = box27970_12_gram65_run32 := by decide +kernel

private theorem box27970_12_gram65_run : box27970_12_gram63_right.bind (run row27970Orientation.signs 49 0x106363726172607276b1b78161b021b03270762073b8b2a671b470b461b3a253ba43607276b153b1b7815271534121b03270a3b963b960b973b896b471b461b470b4b27494b364b361b39083ba4375b143b152b142b180b160b140b1b781b451b031) = box27970_12_gram65_run32 :=
  run_from_eq row27970Orientation.signs 32 17 0x106363726172607276b1b78161b021b03270762073b8b2a671b470b461b3a253ba43607276b153b1b7815271534121b03270a3b963b960b973b896b471b461b470b4b27494b364b361b39083ba4375b143b152b142b180b160b140b1b781b451b031 box27970_12_gram65_run0_eq (box27970_12_gram65_run32_eq)

def box27970_12_gram65 : Tree 12 := .close 49 0x106363726172607276b1b78161b021b03270762073b8b2a671b470b461b3a253ba43607276b153b1b7815271534121b03270a3b963b960b973b896b471b461b470b4b27494b364b361b39083ba4375b143b152b142b180b160b140b1b781b451b031
private theorem box27970_12_gram65_checked : box27970_12_gram65.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram63_right = true :=
  Tree.checkToFrom_close_eq box27970_12_gram65_run (by decide +kernel)

def box27970_12_gram63 : Tree 12 := .split 22 0x71b4b78171b4b78171b4b78171b4b781819363b996b461b494b391b361b3b04343b163b943b891b898b381b3 1 11 (59262220142455) box27970_12_gram64 box27970_12_gram65
private theorem box27970_12_gram63_checked : box27970_12_gram63.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram62_left = true :=
  Tree.checkToFrom_split_eq box27970_12_gram63_run box27970_12_gram63_left_eq box27970_12_gram63_right_eq box27970_12_gram64_checked box27970_12_gram65_checked

private def box27970_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram62_right.bind (run row27970Orientation.signs 17 0x73b871b4b274b7818193a093903191b361b3b03163b991b896b498b394b3b04343b1))).map Grid.toRows)
private def box27970_12_gram66_run0 : Option (Grid 12) := box27970_12_gram66_run0Rows.map Grid.ofRows
private theorem box27970_12_gram66_run0_eq : (box27970_12_gram62_right.bind (run row27970Orientation.signs 17 0x73b871b4b274b7818193a093903191b361b3b03163b991b896b498b394b3b04343b1)) = box27970_12_gram66_run0 := by decide +kernel

private theorem box27970_12_gram66_run : box27970_12_gram62_right.bind (run row27970Orientation.signs 17 0x73b871b4b274b7818193a093903191b361b3b03163b991b896b498b394b3b04343b1) = box27970_12_gram66_run0 :=
  box27970_12_gram66_run0_eq

private def box27970_12_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram66_run0 0 0 1 11 (59262220142455) false).map Grid.toRows)
private def box27970_12_gram66_left : Option (Grid 12) := box27970_12_gram66_leftRows.map Grid.ofRows
private theorem box27970_12_gram66_left_eq : splitChild? row27970Orientation.signs box27970_12_gram66_run0 0 0 1 11 (59262220142455) false = box27970_12_gram66_left := by decide +kernel

private def box27970_12_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram66_run0 0 0 1 11 (59262220142455) true).map Grid.toRows)
private def box27970_12_gram66_right : Option (Grid 12) := box27970_12_gram66_rightRows.map Grid.ofRows
private theorem box27970_12_gram66_right_eq : splitChild? row27970Orientation.signs box27970_12_gram66_run0 0 0 1 11 (59262220142455) true = box27970_12_gram66_right := by decide +kernel

private def box27970_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram66_left.bind (run row27970Orientation.signs 28 0x806464b364a380636372607276b173b170b1b78161b0321063b9a39596b471b495b394b384b164b153b143b180b140b1b781b451b03121b0))).map Grid.toRows)
private def box27970_12_gram67_run0 : Option (Grid 12) := box27970_12_gram67_run0Rows.map Grid.ofRows
private theorem box27970_12_gram67_run0_eq : (box27970_12_gram66_left.bind (run row27970Orientation.signs 28 0x806464b364a380636372607276b173b170b1b78161b0321063b9a39596b471b495b394b384b164b153b143b180b140b1b781b451b03121b0)) = box27970_12_gram67_run0 := by decide +kernel

private theorem box27970_12_gram67_run : box27970_12_gram66_left.bind (run row27970Orientation.signs 28 0x806464b364a380636372607276b173b170b1b78161b0321063b9a39596b471b495b394b384b164b153b143b180b140b1b781b451b03121b0) = box27970_12_gram67_run0 :=
  box27970_12_gram67_run0_eq

def box27970_12_gram67 : Tree 12 := .close 28 0x806464b364a380636372607276b173b170b1b78161b0321063b9a39596b471b495b394b384b164b153b143b180b140b1b781b451b03121b0
private theorem box27970_12_gram67_checked : box27970_12_gram67.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram66_left = true :=
  Tree.checkToFrom_close_eq box27970_12_gram67_run (by decide +kernel)

private def box27970_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram66_right.bind (run row27970Orientation.signs 20 0xb0a6ba43a043607276b160b1b78161b0a395a09571b470b495b361b353b143b150b140b1b451b031))).map Grid.toRows)
private def box27970_12_gram68_run0 : Option (Grid 12) := box27970_12_gram68_run0Rows.map Grid.ofRows
private theorem box27970_12_gram68_run0_eq : (box27970_12_gram66_right.bind (run row27970Orientation.signs 20 0xb0a6ba43a043607276b160b1b78161b0a395a09571b470b495b361b353b143b150b140b1b451b031)) = box27970_12_gram68_run0 := by decide +kernel

private theorem box27970_12_gram68_run : box27970_12_gram66_right.bind (run row27970Orientation.signs 20 0xb0a6ba43a043607276b160b1b78161b0a395a09571b470b495b361b353b143b150b140b1b451b031) = box27970_12_gram68_run0 :=
  box27970_12_gram68_run0_eq

def box27970_12_gram68 : Tree 12 := .close 20 0xb0a6ba43a043607276b160b1b78161b0a395a09571b470b495b361b353b143b150b140b1b451b031
private theorem box27970_12_gram68_checked : box27970_12_gram68.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram66_right = true :=
  Tree.checkToFrom_close_eq box27970_12_gram68_run (by decide +kernel)

def box27970_12_gram66 : Tree 12 := .split 17 0x73b871b4b274b7818193a093903191b361b3b03163b991b896b498b394b3b04343b1 1 11 (59262220142455) box27970_12_gram67 box27970_12_gram68
private theorem box27970_12_gram66_checked : box27970_12_gram66.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram62_right = true :=
  Tree.checkToFrom_split_eq box27970_12_gram66_run box27970_12_gram66_left_eq box27970_12_gram66_right_eq box27970_12_gram67_checked box27970_12_gram68_checked

def box27970_12_gram62 : Tree 12 := .split 3 0x43b875b4b451 3 11 (-106214206428788) box27970_12_gram63 box27970_12_gram66
private theorem box27970_12_gram62_checked : box27970_12_gram62.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram54_right = true :=
  Tree.checkToFrom_split_eq box27970_12_gram62_run box27970_12_gram62_left_eq box27970_12_gram62_right_eq box27970_12_gram63_checked box27970_12_gram66_checked

def box27970_12_gram54 : Tree 12 := .split 1 0x98b3 1 11 (48370867256456) box27970_12_gram55 box27970_12_gram62
theorem box27970_12_gram54_checked : box27970_12_gram54.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram53_left = true :=
  Tree.checkToFrom_split_eq box27970_12_gram54_run box27970_12_gram54_left_eq box27970_12_gram54_right_eq box27970_12_gram55_checked box27970_12_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
