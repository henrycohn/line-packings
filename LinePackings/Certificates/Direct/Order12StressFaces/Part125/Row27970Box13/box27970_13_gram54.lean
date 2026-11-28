module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box13.Bounds

/-! # Gram checks for row 27970 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram53_left.bind (run row27970Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27970_13_gram54_run0 : Option (Grid 12) := box27970_13_gram54_run0Rows.map Grid.ofRows
private theorem box27970_13_gram54_run0_eq : (box27970_13_gram53_left.bind (run row27970Orientation.signs 1 0x98b3)) = box27970_13_gram54_run0 := by decide +kernel

private theorem box27970_13_gram54_run : box27970_13_gram53_left.bind (run row27970Orientation.signs 1 0x98b3) = box27970_13_gram54_run0 :=
  box27970_13_gram54_run0_eq

private def box27970_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram54_run0 0 0 1 11 (49213705954008) false).map Grid.toRows)
private def box27970_13_gram54_left : Option (Grid 12) := box27970_13_gram54_leftRows.map Grid.ofRows
private theorem box27970_13_gram54_left_eq : splitChild? row27970Orientation.signs box27970_13_gram54_run0 0 0 1 11 (49213705954008) false = box27970_13_gram54_left := by decide +kernel

private def box27970_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram54_run0 0 0 1 11 (49213705954008) true).map Grid.toRows)
private def box27970_13_gram54_right : Option (Grid 12) := box27970_13_gram54_rightRows.map Grid.ofRows
private theorem box27970_13_gram54_right_eq : splitChild? row27970Orientation.signs box27970_13_gram54_run0 0 0 1 11 (49213705954008) true = box27970_13_gram54_right := by decide +kernel

private def box27970_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram54_left.bind (run row27970Orientation.signs 4 0xb09191b391b8b451))).map Grid.toRows)
private def box27970_13_gram55_run0 : Option (Grid 12) := box27970_13_gram55_run0Rows.map Grid.ofRows
private theorem box27970_13_gram55_run0_eq : (box27970_13_gram54_left.bind (run row27970Orientation.signs 4 0xb09191b391b8b451)) = box27970_13_gram55_run0 := by decide +kernel

private theorem box27970_13_gram55_run : box27970_13_gram54_left.bind (run row27970Orientation.signs 4 0xb09191b391b8b451) = box27970_13_gram55_run0 :=
  box27970_13_gram55_run0_eq

private def box27970_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram55_run0 0 0 3 11 (-106991283110624) false).map Grid.toRows)
private def box27970_13_gram55_left : Option (Grid 12) := box27970_13_gram55_leftRows.map Grid.ofRows
private theorem box27970_13_gram55_left_eq : splitChild? row27970Orientation.signs box27970_13_gram55_run0 0 0 3 11 (-106991283110624) false = box27970_13_gram55_left := by decide +kernel

private def box27970_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram55_run0 0 0 3 11 (-106991283110624) true).map Grid.toRows)
private def box27970_13_gram55_right : Option (Grid 12) := box27970_13_gram55_rightRows.map Grid.ofRows
private theorem box27970_13_gram55_right_eq : splitChild? row27970Orientation.signs box27970_13_gram55_run0 0 0 3 11 (-106991283110624) true = box27970_13_gram55_right := by decide +kernel

private def box27970_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram55_left.bind (run row27970Orientation.signs 32 0x63b996a565b3b28121b063b996a565b3b28121b063b996a571b465b3b781b28121b063b996a571b465b3b781b28121b063b996a571b465b3b781b281827163b996a565b38193439163b998b391b3b031))).map Grid.toRows)
private def box27970_13_gram56_run0 : Option (Grid 12) := box27970_13_gram56_run0Rows.map Grid.ofRows
private theorem box27970_13_gram56_run0_eq : (box27970_13_gram55_left.bind (run row27970Orientation.signs 32 0x63b996a565b3b28121b063b996a565b3b28121b063b996a571b465b3b781b28121b063b996a571b465b3b781b28121b063b996a571b465b3b781b281827163b996a565b38193439163b998b391b3b031)) = box27970_13_gram56_run0 := by decide +kernel

private def box27970_13_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram56_run0.bind (run row27970Orientation.signs 8 0x63b996a565b3b28121b063b996a565b3))).map Grid.toRows)
private def box27970_13_gram56_run32 : Option (Grid 12) := box27970_13_gram56_run32Rows.map Grid.ofRows
private theorem box27970_13_gram56_run32_eq : (box27970_13_gram56_run0.bind (run row27970Orientation.signs 8 0x63b996a565b3b28121b063b996a565b3)) = box27970_13_gram56_run32 := by decide +kernel

private theorem box27970_13_gram56_run : box27970_13_gram55_left.bind (run row27970Orientation.signs 40 0x63b996a565b3b28121b063b996a565b3b28121b063b996a571b465b3b781b28121b063b996a571b465b3b781b28121b063b996a571b465b3b781b281827163b996a565b38193439163b998b391b3b031) = box27970_13_gram56_run32 :=
  run_from_eq row27970Orientation.signs 32 8 0x63b996a565b3b28121b063b996a565b3b28121b063b996a571b465b3b781b28121b063b996a571b465b3b781b28121b063b996a571b465b3b781b281827163b996a565b38193439163b998b391b3b031 box27970_13_gram56_run0_eq (box27970_13_gram56_run32_eq)

private def box27970_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram56_run32 0 0 1 11 (38447999028168) false).map Grid.toRows)
private def box27970_13_gram56_left : Option (Grid 12) := box27970_13_gram56_leftRows.map Grid.ofRows
private theorem box27970_13_gram56_left_eq : splitChild? row27970Orientation.signs box27970_13_gram56_run32 0 0 1 11 (38447999028168) false = box27970_13_gram56_left := by decide +kernel

private def box27970_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram56_run32 0 0 1 11 (38447999028168) true).map Grid.toRows)
private def box27970_13_gram56_right : Option (Grid 12) := box27970_13_gram56_rightRows.map Grid.ofRows
private theorem box27970_13_gram56_right_eq : splitChild? row27970Orientation.signs box27970_13_gram56_run32 0 0 1 11 (38447999028168) true = box27970_13_gram56_right := by decide +kernel

private def box27970_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram56_left.bind (run row27970Orientation.signs 32 0x316061306320321063b932b960b992b661b3968392836372607276b173b170b1b781b2818271903161b021b0b210321063b996b471b491b361b3b781b281b451b031))).map Grid.toRows)
private def box27970_13_gram57_run0 : Option (Grid 12) := box27970_13_gram57_run0Rows.map Grid.ofRows
private theorem box27970_13_gram57_run0_eq : (box27970_13_gram56_left.bind (run row27970Orientation.signs 32 0x316061306320321063b932b960b992b661b3968392836372607276b173b170b1b781b2818271903161b021b0b210321063b996b471b491b361b3b781b281b451b031)) = box27970_13_gram57_run0 := by decide +kernel

private def box27970_13_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram57_run0.bind (run row27970Orientation.signs 1 0x3160))).map Grid.toRows)
private def box27970_13_gram57_run32 : Option (Grid 12) := box27970_13_gram57_run32Rows.map Grid.ofRows
private theorem box27970_13_gram57_run32_eq : (box27970_13_gram57_run0.bind (run row27970Orientation.signs 1 0x3160)) = box27970_13_gram57_run32 := by decide +kernel

private theorem box27970_13_gram57_run : box27970_13_gram56_left.bind (run row27970Orientation.signs 33 0x316061306320321063b932b960b992b661b3968392836372607276b173b170b1b781b2818271903161b021b0b210321063b996b471b491b361b3b781b281b451b031) = box27970_13_gram57_run32 :=
  run_from_eq row27970Orientation.signs 32 1 0x316061306320321063b932b960b992b661b3968392836372607276b173b170b1b781b2818271903161b021b0b210321063b996b471b491b361b3b781b281b451b031 box27970_13_gram57_run0_eq (box27970_13_gram57_run32_eq)

def box27970_13_gram57 : Tree 12 := .close 33 0x316061306320321063b932b960b992b661b3968392836372607276b173b170b1b781b2818271903161b021b0b210321063b996b471b491b361b3b781b281b451b031
private theorem box27970_13_gram57_checked : box27970_13_gram57.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram56_left = true :=
  Tree.checkToFrom_close_eq box27970_13_gram57_run (by decide +kernel)

private def box27970_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram56_right.bind (run row27970Orientation.signs 23 0x60836372607276b173b170b1b78161b0321063b973b8609896b471b494b361b3908343b180b1b781b451b03121b0))).map Grid.toRows)
private def box27970_13_gram58_run0 : Option (Grid 12) := box27970_13_gram58_run0Rows.map Grid.ofRows
private theorem box27970_13_gram58_run0_eq : (box27970_13_gram56_right.bind (run row27970Orientation.signs 23 0x60836372607276b173b170b1b78161b0321063b973b8609896b471b494b361b3908343b180b1b781b451b03121b0)) = box27970_13_gram58_run0 := by decide +kernel

private theorem box27970_13_gram58_run : box27970_13_gram56_right.bind (run row27970Orientation.signs 23 0x60836372607276b173b170b1b78161b0321063b973b8609896b471b494b361b3908343b180b1b781b451b03121b0) = box27970_13_gram58_run0 :=
  box27970_13_gram58_run0_eq

def box27970_13_gram58 : Tree 12 := .close 23 0x60836372607276b173b170b1b78161b0321063b973b8609896b471b494b361b3908343b180b1b781b451b03121b0
private theorem box27970_13_gram58_checked : box27970_13_gram58.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram56_right = true :=
  Tree.checkToFrom_close_eq box27970_13_gram58_run (by decide +kernel)

def box27970_13_gram56 : Tree 12 := .split 40 0x63b996a565b3b28121b063b996a565b3b28121b063b996a571b465b3b781b28121b063b996a571b465b3b781b28121b063b996a571b465b3b781b281827163b996a565b38193439163b998b391b3b031 1 11 (38447999028168) box27970_13_gram57 box27970_13_gram58
private theorem box27970_13_gram56_checked : box27970_13_gram56.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram55_left = true :=
  Tree.checkToFrom_split_eq box27970_13_gram56_run box27970_13_gram56_left_eq box27970_13_gram56_right_eq box27970_13_gram57_checked box27970_13_gram58_checked

private def box27970_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram55_right.bind (run row27970Orientation.signs 8 0xb281827161b3819363b998b391b3b031))).map Grid.toRows)
private def box27970_13_gram59_run0 : Option (Grid 12) := box27970_13_gram59_run0Rows.map Grid.ofRows
private theorem box27970_13_gram59_run0_eq : (box27970_13_gram55_right.bind (run row27970Orientation.signs 8 0xb281827161b3819363b998b391b3b031)) = box27970_13_gram59_run0 := by decide +kernel

private theorem box27970_13_gram59_run : box27970_13_gram55_right.bind (run row27970Orientation.signs 8 0xb281827161b3819363b998b391b3b031) = box27970_13_gram59_run0 :=
  box27970_13_gram59_run0_eq

private def box27970_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram59_run0 0 0 1 11 (38447999028168) false).map Grid.toRows)
private def box27970_13_gram59_left : Option (Grid 12) := box27970_13_gram59_leftRows.map Grid.ofRows
private theorem box27970_13_gram59_left_eq : splitChild? row27970Orientation.signs box27970_13_gram59_run0 0 0 1 11 (38447999028168) false = box27970_13_gram59_left := by decide +kernel

private def box27970_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram59_run0 0 0 1 11 (38447999028168) true).map Grid.toRows)
private def box27970_13_gram59_right : Option (Grid 12) := box27970_13_gram59_rightRows.map Grid.ofRows
private theorem box27970_13_gram59_right_eq : splitChild? row27970Orientation.signs box27970_13_gram59_run0 0 0 1 11 (38447999028168) true = box27970_13_gram59_right := by decide +kernel

private def box27970_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram59_left.bind (run row27970Orientation.signs 32 0x7362763263b132b17681b261762161b02180321063b961b396836372607276b132b170b1b7817681b281827161b021b0b210321063b973b896b471b480b1b781b281b451b03121b0))).map Grid.toRows)
private def box27970_13_gram60_run0 : Option (Grid 12) := box27970_13_gram60_run0Rows.map Grid.ofRows
private theorem box27970_13_gram60_run0_eq : (box27970_13_gram59_left.bind (run row27970Orientation.signs 32 0x7362763263b132b17681b261762161b02180321063b961b396836372607276b132b170b1b7817681b281827161b021b0b210321063b973b896b471b480b1b781b281b451b03121b0)) = box27970_13_gram60_run0 := by decide +kernel

private def box27970_13_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram60_run0.bind (run row27970Orientation.signs 4 0x7362763263b132b1))).map Grid.toRows)
private def box27970_13_gram60_run32 : Option (Grid 12) := box27970_13_gram60_run32Rows.map Grid.ofRows
private theorem box27970_13_gram60_run32_eq : (box27970_13_gram60_run0.bind (run row27970Orientation.signs 4 0x7362763263b132b1)) = box27970_13_gram60_run32 := by decide +kernel

private theorem box27970_13_gram60_run : box27970_13_gram59_left.bind (run row27970Orientation.signs 36 0x7362763263b132b17681b261762161b02180321063b961b396836372607276b132b170b1b7817681b281827161b021b0b210321063b973b896b471b480b1b781b281b451b03121b0) = box27970_13_gram60_run32 :=
  run_from_eq row27970Orientation.signs 32 4 0x7362763263b132b17681b261762161b02180321063b961b396836372607276b132b170b1b7817681b281827161b021b0b210321063b973b896b471b480b1b781b281b451b03121b0 box27970_13_gram60_run0_eq (box27970_13_gram60_run32_eq)

def box27970_13_gram60 : Tree 12 := .close 36 0x7362763263b132b17681b261762161b02180321063b961b396836372607276b132b170b1b7817681b281827161b021b0b210321063b973b896b471b480b1b781b281b451b03121b0
private theorem box27970_13_gram60_checked : box27970_13_gram60.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram59_left = true :=
  Tree.checkToFrom_close_eq box27970_13_gram60_run (by decide +kernel)

private def box27970_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram59_right.bind (run row27970Orientation.signs 32 0xa0b6b0a6ba63ba43a04360436372607276b170b1b781ba4161b0321063b973b861b8a395a09596b471b4a05495b394b364b353b143b150b140b1b781b451b03121b0))).map Grid.toRows)
private def box27970_13_gram61_run0 : Option (Grid 12) := box27970_13_gram61_run0Rows.map Grid.ofRows
private theorem box27970_13_gram61_run0_eq : (box27970_13_gram59_right.bind (run row27970Orientation.signs 32 0xa0b6b0a6ba63ba43a04360436372607276b170b1b781ba4161b0321063b973b861b8a395a09596b471b4a05495b394b364b353b143b150b140b1b781b451b03121b0)) = box27970_13_gram61_run0 := by decide +kernel

private def box27970_13_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram61_run0.bind (run row27970Orientation.signs 1 0xa0b6))).map Grid.toRows)
private def box27970_13_gram61_run32 : Option (Grid 12) := box27970_13_gram61_run32Rows.map Grid.ofRows
private theorem box27970_13_gram61_run32_eq : (box27970_13_gram61_run0.bind (run row27970Orientation.signs 1 0xa0b6)) = box27970_13_gram61_run32 := by decide +kernel

private theorem box27970_13_gram61_run : box27970_13_gram59_right.bind (run row27970Orientation.signs 33 0xa0b6b0a6ba63ba43a04360436372607276b170b1b781ba4161b0321063b973b861b8a395a09596b471b4a05495b394b364b353b143b150b140b1b781b451b03121b0) = box27970_13_gram61_run32 :=
  run_from_eq row27970Orientation.signs 32 1 0xa0b6b0a6ba63ba43a04360436372607276b170b1b781ba4161b0321063b973b861b8a395a09596b471b4a05495b394b364b353b143b150b140b1b781b451b03121b0 box27970_13_gram61_run0_eq (box27970_13_gram61_run32_eq)

def box27970_13_gram61 : Tree 12 := .close 33 0xa0b6b0a6ba63ba43a04360436372607276b170b1b781ba4161b0321063b973b861b8a395a09596b471b4a05495b394b364b353b143b150b140b1b781b451b03121b0
private theorem box27970_13_gram61_checked : box27970_13_gram61.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram59_right = true :=
  Tree.checkToFrom_close_eq box27970_13_gram61_run (by decide +kernel)

def box27970_13_gram59 : Tree 12 := .split 8 0xb281827161b3819363b998b391b3b031 1 11 (38447999028168) box27970_13_gram60 box27970_13_gram61
private theorem box27970_13_gram59_checked : box27970_13_gram59.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram55_right = true :=
  Tree.checkToFrom_split_eq box27970_13_gram59_run box27970_13_gram59_left_eq box27970_13_gram59_right_eq box27970_13_gram60_checked box27970_13_gram61_checked

def box27970_13_gram55 : Tree 12 := .split 4 0xb09191b391b8b451 3 11 (-106991283110624) box27970_13_gram56 box27970_13_gram59
private theorem box27970_13_gram55_checked : box27970_13_gram55.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram54_left = true :=
  Tree.checkToFrom_split_eq box27970_13_gram55_run box27970_13_gram55_left_eq box27970_13_gram55_right_eq box27970_13_gram56_checked box27970_13_gram59_checked

private def box27970_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram54_right.bind (run row27970Orientation.signs 5 0xb274b78143b8b451b031))).map Grid.toRows)
private def box27970_13_gram62_run0 : Option (Grid 12) := box27970_13_gram62_run0Rows.map Grid.ofRows
private theorem box27970_13_gram62_run0_eq : (box27970_13_gram54_right.bind (run row27970Orientation.signs 5 0xb274b78143b8b451b031)) = box27970_13_gram62_run0 := by decide +kernel

private theorem box27970_13_gram62_run : box27970_13_gram54_right.bind (run row27970Orientation.signs 5 0xb274b78143b8b451b031) = box27970_13_gram62_run0 :=
  box27970_13_gram62_run0_eq

private def box27970_13_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram62_run0 0 0 3 11 (-106991283110624) false).map Grid.toRows)
private def box27970_13_gram62_left : Option (Grid 12) := box27970_13_gram62_leftRows.map Grid.ofRows
private theorem box27970_13_gram62_left_eq : splitChild? row27970Orientation.signs box27970_13_gram62_run0 0 0 3 11 (-106991283110624) false = box27970_13_gram62_left := by decide +kernel

private def box27970_13_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram62_run0 0 0 3 11 (-106991283110624) true).map Grid.toRows)
private def box27970_13_gram62_right : Option (Grid 12) := box27970_13_gram62_rightRows.map Grid.ofRows
private theorem box27970_13_gram62_right_eq : splitChild? row27970Orientation.signs box27970_13_gram62_run0 0 0 3 11 (-106991283110624) true = box27970_13_gram62_right := by decide +kernel

private def box27970_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram62_left.bind (run row27970Orientation.signs 14 0x71b4b78171b4b781819391b361b3b04343b163b943b891b898b381b3))).map Grid.toRows)
private def box27970_13_gram63_run0 : Option (Grid 12) := box27970_13_gram63_run0Rows.map Grid.ofRows
private theorem box27970_13_gram63_run0_eq : (box27970_13_gram62_left.bind (run row27970Orientation.signs 14 0x71b4b78171b4b781819391b361b3b04343b163b943b891b898b381b3)) = box27970_13_gram63_run0 := by decide +kernel

private theorem box27970_13_gram63_run : box27970_13_gram62_left.bind (run row27970Orientation.signs 14 0x71b4b78171b4b781819391b361b3b04343b163b943b891b898b381b3) = box27970_13_gram63_run0 :=
  box27970_13_gram63_run0_eq

private def box27970_13_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram63_run0 0 0 1 11 (59979412879848) false).map Grid.toRows)
private def box27970_13_gram63_left : Option (Grid 12) := box27970_13_gram63_leftRows.map Grid.ofRows
private theorem box27970_13_gram63_left_eq : splitChild? row27970Orientation.signs box27970_13_gram63_run0 0 0 1 11 (59979412879848) false = box27970_13_gram63_left := by decide +kernel

private def box27970_13_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram63_run0 0 0 1 11 (59979412879848) true).map Grid.toRows)
private def box27970_13_gram63_right : Option (Grid 12) := box27970_13_gram63_rightRows.map Grid.ofRows
private theorem box27970_13_gram63_right_eq : splitChild? row27970Orientation.signs box27970_13_gram63_run0 0 0 1 11 (59979412879848) true = box27970_13_gram63_right := by decide +kernel

private def box27970_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram63_left.bind (run row27970Orientation.signs 22 0x706276b170b160b1b78161b071b461b38193607276b170b1b78163b996b471b461b494b391b3b781b451b031))).map Grid.toRows)
private def box27970_13_gram64_run0 : Option (Grid 12) := box27970_13_gram64_run0Rows.map Grid.ofRows
private theorem box27970_13_gram64_run0_eq : (box27970_13_gram63_left.bind (run row27970Orientation.signs 22 0x706276b170b160b1b78161b071b461b38193607276b170b1b78163b996b471b461b494b391b3b781b451b031)) = box27970_13_gram64_run0 := by decide +kernel

private theorem box27970_13_gram64_run : box27970_13_gram63_left.bind (run row27970Orientation.signs 22 0x706276b170b160b1b78161b071b461b38193607276b170b1b78163b996b471b461b494b391b3b781b451b031) = box27970_13_gram64_run0 :=
  box27970_13_gram64_run0_eq

def box27970_13_gram64 : Tree 12 := .close 22 0x706276b170b160b1b78161b071b461b38193607276b170b1b78163b996b471b461b494b391b3b781b451b031
private theorem box27970_13_gram64_checked : box27970_13_gram64.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram63_left = true :=
  Tree.checkToFrom_close_eq box27970_13_gram64_run (by decide +kernel)

private def box27970_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram63_right.bind (run row27970Orientation.signs 32 0x21b6618282b1b271827121b0b2a671b4ba74a25352b1a791b78152b021b03210a3b997b8b2a671b4a184a893a253ba43a14352b1b78121b03210a39571b461b4b27495b361b3527353b142b1b781534121b0327063b973b896b475b471b470b4b27494b391b384b143b142b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_13_gram65_run0 : Option (Grid 12) := box27970_13_gram65_run0Rows.map Grid.ofRows
private theorem box27970_13_gram65_run0_eq : (box27970_13_gram63_right.bind (run row27970Orientation.signs 32 0x21b6618282b1b271827121b0b2a671b4ba74a25352b1a791b78152b021b03210a3b997b8b2a671b4a184a893a253ba43a14352b1b78121b03210a39571b461b4b27495b361b3527353b142b1b781534121b0327063b973b896b475b471b470b4b27494b391b384b143b142b150b140b1b781b451b031)) = box27970_13_gram65_run0 := by decide +kernel

private def box27970_13_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram65_run0.bind (run row27970Orientation.signs 27 0x21b6618282b1b271827121b0b2a671b4ba74a25352b1a791b78152b021b03210a3b997b8b2a671b4a184a893a253ba43a14352b1b781))).map Grid.toRows)
private def box27970_13_gram65_run32 : Option (Grid 12) := box27970_13_gram65_run32Rows.map Grid.ofRows
private theorem box27970_13_gram65_run32_eq : (box27970_13_gram65_run0.bind (run row27970Orientation.signs 27 0x21b6618282b1b271827121b0b2a671b4ba74a25352b1a791b78152b021b03210a3b997b8b2a671b4a184a893a253ba43a14352b1b781)) = box27970_13_gram65_run32 := by decide +kernel

private theorem box27970_13_gram65_run : box27970_13_gram63_right.bind (run row27970Orientation.signs 59 0x21b6618282b1b271827121b0b2a671b4ba74a25352b1a791b78152b021b03210a3b997b8b2a671b4a184a893a253ba43a14352b1b78121b03210a39571b461b4b27495b361b3527353b142b1b781534121b0327063b973b896b475b471b470b4b27494b391b384b143b142b150b140b1b781b451b031) = box27970_13_gram65_run32 :=
  run_from_eq row27970Orientation.signs 32 27 0x21b6618282b1b271827121b0b2a671b4ba74a25352b1a791b78152b021b03210a3b997b8b2a671b4a184a893a253ba43a14352b1b78121b03210a39571b461b4b27495b361b3527353b142b1b781534121b0327063b973b896b475b471b470b4b27494b391b384b143b142b150b140b1b781b451b031 box27970_13_gram65_run0_eq (box27970_13_gram65_run32_eq)

def box27970_13_gram65 : Tree 12 := .close 59 0x21b6618282b1b271827121b0b2a671b4ba74a25352b1a791b78152b021b03210a3b997b8b2a671b4a184a893a253ba43a14352b1b78121b03210a39571b461b4b27495b361b3527353b142b1b781534121b0327063b973b896b475b471b470b4b27494b391b384b143b142b150b140b1b781b451b031
private theorem box27970_13_gram65_checked : box27970_13_gram65.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram63_right = true :=
  Tree.checkToFrom_close_eq box27970_13_gram65_run (by decide +kernel)

def box27970_13_gram63 : Tree 12 := .split 14 0x71b4b78171b4b781819391b361b3b04343b163b943b891b898b381b3 1 11 (59979412879848) box27970_13_gram64 box27970_13_gram65
private theorem box27970_13_gram63_checked : box27970_13_gram63.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram62_left = true :=
  Tree.checkToFrom_split_eq box27970_13_gram63_run box27970_13_gram63_left_eq box27970_13_gram63_right_eq box27970_13_gram64_checked box27970_13_gram65_checked

private def box27970_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram62_right.bind (run row27970Orientation.signs 16 0x71b4b78171b4b781819391b361b3b03163b991b896b498b394b381b3b04343b1))).map Grid.toRows)
private def box27970_13_gram66_run0 : Option (Grid 12) := box27970_13_gram66_run0Rows.map Grid.ofRows
private theorem box27970_13_gram66_run0_eq : (box27970_13_gram62_right.bind (run row27970Orientation.signs 16 0x71b4b78171b4b781819391b361b3b03163b991b896b498b394b381b3b04343b1)) = box27970_13_gram66_run0 := by decide +kernel

private theorem box27970_13_gram66_run : box27970_13_gram62_right.bind (run row27970Orientation.signs 16 0x71b4b78171b4b781819391b361b3b03163b991b896b498b394b381b3b04343b1) = box27970_13_gram66_run0 :=
  box27970_13_gram66_run0_eq

private def box27970_13_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram66_run0 0 0 1 11 (59979412879848) false).map Grid.toRows)
private def box27970_13_gram66_left : Option (Grid 12) := box27970_13_gram66_leftRows.map Grid.ofRows
private theorem box27970_13_gram66_left_eq : splitChild? row27970Orientation.signs box27970_13_gram66_run0 0 0 1 11 (59979412879848) false = box27970_13_gram66_left := by decide +kernel

private def box27970_13_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram66_run0 0 0 1 11 (59979412879848) true).map Grid.toRows)
private def box27970_13_gram66_right : Option (Grid 12) := box27970_13_gram66_rightRows.map Grid.ofRows
private theorem box27970_13_gram66_right_eq : splitChild? row27970Orientation.signs box27970_13_gram66_run0 0 0 1 11 (59979412879848) true = box27970_13_gram66_right := by decide +kernel

private def box27970_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram66_left.bind (run row27970Orientation.signs 26 0xb06464a360436372607276b173b170b1b78161b0321063b973b8a39596b471b495b394b364b353b143b140b1b781b451b03121b0))).map Grid.toRows)
private def box27970_13_gram67_run0 : Option (Grid 12) := box27970_13_gram67_run0Rows.map Grid.ofRows
private theorem box27970_13_gram67_run0_eq : (box27970_13_gram66_left.bind (run row27970Orientation.signs 26 0xb06464a360436372607276b173b170b1b78161b0321063b973b8a39596b471b495b394b364b353b143b140b1b781b451b03121b0)) = box27970_13_gram67_run0 := by decide +kernel

private theorem box27970_13_gram67_run : box27970_13_gram66_left.bind (run row27970Orientation.signs 26 0xb06464a360436372607276b173b170b1b78161b0321063b973b8a39596b471b495b394b364b353b143b140b1b781b451b03121b0) = box27970_13_gram67_run0 :=
  box27970_13_gram67_run0_eq

def box27970_13_gram67 : Tree 12 := .close 26 0xb06464a360436372607276b173b170b1b78161b0321063b973b8a39596b471b495b394b364b353b143b140b1b781b451b03121b0
private theorem box27970_13_gram67_checked : box27970_13_gram67.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram66_left = true :=
  Tree.checkToFrom_close_eq box27970_13_gram67_run (by decide +kernel)

private def box27970_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram66_right.bind (run row27970Orientation.signs 28 0x81628271826161b021b0b2a6a253ba43607276b160b1b78152b061b03210a39571b470b4b27495b361b353b150b140b1b781b451b03121b0))).map Grid.toRows)
private def box27970_13_gram68_run0 : Option (Grid 12) := box27970_13_gram68_run0Rows.map Grid.ofRows
private theorem box27970_13_gram68_run0_eq : (box27970_13_gram66_right.bind (run row27970Orientation.signs 28 0x81628271826161b021b0b2a6a253ba43607276b160b1b78152b061b03210a39571b470b4b27495b361b353b150b140b1b781b451b03121b0)) = box27970_13_gram68_run0 := by decide +kernel

private theorem box27970_13_gram68_run : box27970_13_gram66_right.bind (run row27970Orientation.signs 28 0x81628271826161b021b0b2a6a253ba43607276b160b1b78152b061b03210a39571b470b4b27495b361b353b150b140b1b781b451b03121b0) = box27970_13_gram68_run0 :=
  box27970_13_gram68_run0_eq

def box27970_13_gram68 : Tree 12 := .close 28 0x81628271826161b021b0b2a6a253ba43607276b160b1b78152b061b03210a39571b470b4b27495b361b353b150b140b1b781b451b03121b0
private theorem box27970_13_gram68_checked : box27970_13_gram68.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram66_right = true :=
  Tree.checkToFrom_close_eq box27970_13_gram68_run (by decide +kernel)

def box27970_13_gram66 : Tree 12 := .split 16 0x71b4b78171b4b781819391b361b3b03163b991b896b498b394b381b3b04343b1 1 11 (59979412879848) box27970_13_gram67 box27970_13_gram68
private theorem box27970_13_gram66_checked : box27970_13_gram66.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram62_right = true :=
  Tree.checkToFrom_split_eq box27970_13_gram66_run box27970_13_gram66_left_eq box27970_13_gram66_right_eq box27970_13_gram67_checked box27970_13_gram68_checked

def box27970_13_gram62 : Tree 12 := .split 5 0xb274b78143b8b451b031 3 11 (-106991283110624) box27970_13_gram63 box27970_13_gram66
private theorem box27970_13_gram62_checked : box27970_13_gram62.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram54_right = true :=
  Tree.checkToFrom_split_eq box27970_13_gram62_run box27970_13_gram62_left_eq box27970_13_gram62_right_eq box27970_13_gram63_checked box27970_13_gram66_checked

def box27970_13_gram54 : Tree 12 := .split 1 0x98b3 1 11 (49213705954008) box27970_13_gram55 box27970_13_gram62
theorem box27970_13_gram54_checked : box27970_13_gram54.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram53_left = true :=
  Tree.checkToFrom_split_eq box27970_13_gram54_run box27970_13_gram54_left_eq box27970_13_gram54_right_eq box27970_13_gram55_checked box27970_13_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
