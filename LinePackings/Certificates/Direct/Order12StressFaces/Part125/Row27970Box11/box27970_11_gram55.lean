module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box11.Bounds

/-! # Gram checks for row 27970 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27970_11_gram55_run : box27970_11_gram54_left.bind (run row27970Orientation.signs 0 0x0) = box27970_11_gram54_left :=
  run_from_zero row27970Orientation.signs 0 box27970_11_gram54_left

private def box27970_11_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram54_left 0 0 3 11 (-94017899261327) false).map Grid.toRows)
private def box27970_11_gram55_left : Option (Grid 12) := box27970_11_gram55_leftRows.map Grid.ofRows
private theorem box27970_11_gram55_left_eq : splitChild? row27970Orientation.signs box27970_11_gram54_left 0 0 3 11 (-94017899261327) false = box27970_11_gram55_left := by decide +kernel

private def box27970_11_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram54_left 0 0 3 11 (-94017899261327) true).map Grid.toRows)
private def box27970_11_gram55_right : Option (Grid 12) := box27970_11_gram55_rightRows.map Grid.ofRows
private theorem box27970_11_gram55_right_eq : splitChild? row27970Orientation.signs box27970_11_gram54_left 0 0 3 11 (-94017899261327) true = box27970_11_gram55_right := by decide +kernel

private def box27970_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram55_left.bind (run row27970Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27970_11_gram56_run0 : Option (Grid 12) := box27970_11_gram56_run0Rows.map Grid.ofRows
private theorem box27970_11_gram56_run0_eq : (box27970_11_gram55_left.bind (run row27970Orientation.signs 1 0x98b3)) = box27970_11_gram56_run0 := by decide +kernel

private theorem box27970_11_gram56_run : box27970_11_gram55_left.bind (run row27970Orientation.signs 1 0x98b3) = box27970_11_gram56_run0 :=
  box27970_11_gram56_run0_eq

private def box27970_11_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram56_run0 0 0 1 11 (47528003576964) false).map Grid.toRows)
private def box27970_11_gram56_left : Option (Grid 12) := box27970_11_gram56_leftRows.map Grid.ofRows
private theorem box27970_11_gram56_left_eq : splitChild? row27970Orientation.signs box27970_11_gram56_run0 0 0 1 11 (47528003576964) false = box27970_11_gram56_left := by decide +kernel

private def box27970_11_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram56_run0 0 0 1 11 (47528003576964) true).map Grid.toRows)
private def box27970_11_gram56_right : Option (Grid 12) := box27970_11_gram56_rightRows.map Grid.ofRows
private theorem box27970_11_gram56_right_eq : splitChild? row27970Orientation.signs box27970_11_gram56_run0 0 0 1 11 (47528003576964) true = box27970_11_gram56_right := by decide +kernel

private def box27970_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram56_left.bind (run row27970Orientation.signs 5 0x437191b873b1b781b451))).map Grid.toRows)
private def box27970_11_gram57_run0 : Option (Grid 12) := box27970_11_gram57_run0Rows.map Grid.ofRows
private theorem box27970_11_gram57_run0_eq : (box27970_11_gram56_left.bind (run row27970Orientation.signs 5 0x437191b873b1b781b451)) = box27970_11_gram57_run0 := by decide +kernel

private theorem box27970_11_gram57_run : box27970_11_gram56_left.bind (run row27970Orientation.signs 5 0x437191b873b1b781b451) = box27970_11_gram57_run0 :=
  box27970_11_gram57_run0_eq

private def box27970_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram57_run0 0 0 3 11 (-105438220737365) false).map Grid.toRows)
private def box27970_11_gram57_left : Option (Grid 12) := box27970_11_gram57_leftRows.map Grid.ofRows
private theorem box27970_11_gram57_left_eq : splitChild? row27970Orientation.signs box27970_11_gram57_run0 0 0 3 11 (-105438220737365) false = box27970_11_gram57_left := by decide +kernel

private def box27970_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram57_run0 0 0 3 11 (-105438220737365) true).map Grid.toRows)
private def box27970_11_gram57_right : Option (Grid 12) := box27970_11_gram57_rightRows.map Grid.ofRows
private theorem box27970_11_gram57_right_eq : splitChild? row27970Orientation.signs box27970_11_gram57_run0 0 0 3 11 (-105438220737365) true = box27970_11_gram57_right := by decide +kernel

private def box27970_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram57_left.bind (run row27970Orientation.signs 32 0x71b461b38193b781b28121b063b973b891b896a571b465b3b781b281827121b063b996a571b465b38193b781b27121b063b991b896a58193b27198b391b3b031))).map Grid.toRows)
private def box27970_11_gram58_run0 : Option (Grid 12) := box27970_11_gram58_run0Rows.map Grid.ofRows
private theorem box27970_11_gram58_run0_eq : (box27970_11_gram57_left.bind (run row27970Orientation.signs 32 0x71b461b38193b781b28121b063b973b891b896a571b465b3b781b281827121b063b996a571b465b38193b781b27121b063b991b896a58193b27198b391b3b031)) = box27970_11_gram58_run0 := by decide +kernel

private theorem box27970_11_gram58_run : box27970_11_gram57_left.bind (run row27970Orientation.signs 32 0x71b461b38193b781b28121b063b973b891b896a571b465b3b781b281827121b063b996a571b465b38193b781b27121b063b991b896a58193b27198b391b3b031) = box27970_11_gram58_run0 :=
  box27970_11_gram58_run0_eq

private def box27970_11_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram58_run0 0 0 1 11 (36511986991031) false).map Grid.toRows)
private def box27970_11_gram58_left : Option (Grid 12) := box27970_11_gram58_leftRows.map Grid.ofRows
private theorem box27970_11_gram58_left_eq : splitChild? row27970Orientation.signs box27970_11_gram58_run0 0 0 1 11 (36511986991031) false = box27970_11_gram58_left := by decide +kernel

private def box27970_11_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram58_run0 0 0 1 11 (36511986991031) true).map Grid.toRows)
private def box27970_11_gram58_right : Option (Grid 12) := box27970_11_gram58_rightRows.map Grid.ofRows
private theorem box27970_11_gram58_right_eq : splitChild? row27970Orientation.signs box27970_11_gram58_run0 0 0 1 11 (36511986991031) true = box27970_11_gram58_right := by decide +kernel

private def box27970_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram58_left.bind (run row27970Orientation.signs 31 0x60836372607286b132b170b1b7817681b271b261762161b021b0b210321063b971b496836372607276b180b170b1b781b281b451b03161b021b0b2103210))).map Grid.toRows)
private def box27970_11_gram59_run0 : Option (Grid 12) := box27970_11_gram59_run0Rows.map Grid.ofRows
private theorem box27970_11_gram59_run0_eq : (box27970_11_gram58_left.bind (run row27970Orientation.signs 31 0x60836372607286b132b170b1b7817681b271b261762161b021b0b210321063b971b496836372607276b180b170b1b781b281b451b03161b021b0b2103210)) = box27970_11_gram59_run0 := by decide +kernel

private theorem box27970_11_gram59_run : box27970_11_gram58_left.bind (run row27970Orientation.signs 31 0x60836372607286b132b170b1b7817681b271b261762161b021b0b210321063b971b496836372607276b180b170b1b781b281b451b03161b021b0b2103210) = box27970_11_gram59_run0 :=
  box27970_11_gram59_run0_eq

def box27970_11_gram59 : Tree 12 := .close 31 0x60836372607286b132b170b1b7817681b271b261762161b021b0b210321063b971b496836372607276b180b170b1b781b281b451b03161b021b0b2103210
private theorem box27970_11_gram59_checked : box27970_11_gram59.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram58_left = true :=
  Tree.checkToFrom_close_eq box27970_11_gram59_run (by decide +kernel)

private def box27970_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram58_right.bind (run row27970Orientation.signs 25 0x60436372607276b170b1b781768161b0321063b9609896b471b494b364b3607276b143b180b170b140b1b451b03161b021b0))).map Grid.toRows)
private def box27970_11_gram60_run0 : Option (Grid 12) := box27970_11_gram60_run0Rows.map Grid.ofRows
private theorem box27970_11_gram60_run0_eq : (box27970_11_gram58_right.bind (run row27970Orientation.signs 25 0x60436372607276b170b1b781768161b0321063b9609896b471b494b364b3607276b143b180b170b140b1b451b03161b021b0)) = box27970_11_gram60_run0 := by decide +kernel

private theorem box27970_11_gram60_run : box27970_11_gram58_right.bind (run row27970Orientation.signs 25 0x60436372607276b170b1b781768161b0321063b9609896b471b494b364b3607276b143b180b170b140b1b451b03161b021b0) = box27970_11_gram60_run0 :=
  box27970_11_gram60_run0_eq

def box27970_11_gram60 : Tree 12 := .close 25 0x60436372607276b170b1b781768161b0321063b9609896b471b494b364b3607276b143b180b170b140b1b451b03161b021b0
private theorem box27970_11_gram60_checked : box27970_11_gram60.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram58_right = true :=
  Tree.checkToFrom_close_eq box27970_11_gram60_run (by decide +kernel)

def box27970_11_gram58 : Tree 12 := .split 32 0x71b461b38193b781b28121b063b973b891b896a571b465b3b781b281827121b063b996a571b465b38193b781b27121b063b991b896a58193b27198b391b3b031 1 11 (36511986991031) box27970_11_gram59 box27970_11_gram60
private theorem box27970_11_gram58_checked : box27970_11_gram58.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram57_left = true :=
  Tree.checkToFrom_split_eq box27970_11_gram58_run box27970_11_gram58_left_eq box27970_11_gram58_right_eq box27970_11_gram59_checked box27970_11_gram60_checked

private def box27970_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram57_right.bind (run row27970Orientation.signs 12 0xb281827121b0b21071b4b78161b8819363b998b391b3b031))).map Grid.toRows)
private def box27970_11_gram61_run0 : Option (Grid 12) := box27970_11_gram61_run0Rows.map Grid.ofRows
private theorem box27970_11_gram61_run0_eq : (box27970_11_gram57_right.bind (run row27970Orientation.signs 12 0xb281827121b0b21071b4b78161b8819363b998b391b3b031)) = box27970_11_gram61_run0 := by decide +kernel

private theorem box27970_11_gram61_run : box27970_11_gram57_right.bind (run row27970Orientation.signs 12 0xb281827121b0b21071b4b78161b8819363b998b391b3b031) = box27970_11_gram61_run0 :=
  box27970_11_gram61_run0_eq

private def box27970_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram61_run0 0 0 1 11 (36511986991031) false).map Grid.toRows)
private def box27970_11_gram61_left : Option (Grid 12) := box27970_11_gram61_leftRows.map Grid.ofRows
private theorem box27970_11_gram61_left_eq : splitChild? row27970Orientation.signs box27970_11_gram61_run0 0 0 1 11 (36511986991031) false = box27970_11_gram61_left := by decide +kernel

private def box27970_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram61_run0 0 0 1 11 (36511986991031) true).map Grid.toRows)
private def box27970_11_gram61_right : Option (Grid 12) := box27970_11_gram61_rightRows.map Grid.ofRows
private theorem box27970_11_gram61_right_eq : splitChild? row27970Orientation.signs box27970_11_gram61_run0 0 0 1 11 (36511986991031) true = box27970_11_gram61_right := by decide +kernel

private def box27970_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram61_left.bind (run row27970Orientation.signs 32 0x603263b1326160312180634061306320321063b932b664b361b3968360436372607276b132b170b1b7817681b281827161b021b0b210321063b973b896b471b494b364b3607276b143b180b170b140b1b781b281b451b03161b021b0))).map Grid.toRows)
private def box27970_11_gram62_run0 : Option (Grid 12) := box27970_11_gram62_run0Rows.map Grid.ofRows
private theorem box27970_11_gram62_run0_eq : (box27970_11_gram61_left.bind (run row27970Orientation.signs 32 0x603263b1326160312180634061306320321063b932b664b361b3968360436372607276b132b170b1b7817681b281827161b021b0b210321063b973b896b471b494b364b3607276b143b180b170b140b1b781b281b451b03161b021b0)) = box27970_11_gram62_run0 := by decide +kernel

private def box27970_11_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram62_run0.bind (run row27970Orientation.signs 14 0x603263b1326160312180634061306320321063b932b664b361b39683))).map Grid.toRows)
private def box27970_11_gram62_run32 : Option (Grid 12) := box27970_11_gram62_run32Rows.map Grid.ofRows
private theorem box27970_11_gram62_run32_eq : (box27970_11_gram62_run0.bind (run row27970Orientation.signs 14 0x603263b1326160312180634061306320321063b932b664b361b39683)) = box27970_11_gram62_run32 := by decide +kernel

private theorem box27970_11_gram62_run : box27970_11_gram61_left.bind (run row27970Orientation.signs 46 0x603263b1326160312180634061306320321063b932b664b361b3968360436372607276b132b170b1b7817681b281827161b021b0b210321063b973b896b471b494b364b3607276b143b180b170b140b1b781b281b451b03161b021b0) = box27970_11_gram62_run32 :=
  run_from_eq row27970Orientation.signs 32 14 0x603263b1326160312180634061306320321063b932b664b361b3968360436372607276b132b170b1b7817681b281827161b021b0b210321063b973b896b471b494b364b3607276b143b180b170b140b1b781b281b451b03161b021b0 box27970_11_gram62_run0_eq (box27970_11_gram62_run32_eq)

def box27970_11_gram62 : Tree 12 := .close 46 0x603263b1326160312180634061306320321063b932b664b361b3968360436372607276b132b170b1b7817681b281827161b021b0b210321063b973b896b471b494b364b3607276b143b180b170b140b1b781b281b451b03161b021b0
private theorem box27970_11_gram62_checked : box27970_11_gram62.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram61_left = true :=
  Tree.checkToFrom_close_eq box27970_11_gram62_run (by decide +kernel)

private def box27970_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram61_right.bind (run row27970Orientation.signs 32 0x806464b364a380636372607276b132b170b1b7817681b261405161b021b0321063b973b861b8a39596b471b495b394b364b3607284b153b143b180b170b150b1b7817681b451b03161b021b0))).map Grid.toRows)
private def box27970_11_gram63_run0 : Option (Grid 12) := box27970_11_gram63_run0Rows.map Grid.ofRows
private theorem box27970_11_gram63_run0_eq : (box27970_11_gram61_right.bind (run row27970Orientation.signs 32 0x806464b364a380636372607276b132b170b1b7817681b261405161b021b0321063b973b861b8a39596b471b495b394b364b3607284b153b143b180b170b150b1b7817681b451b03161b021b0)) = box27970_11_gram63_run0 := by decide +kernel

private def box27970_11_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram63_run0.bind (run row27970Orientation.signs 6 0x806464b364a3806363726072))).map Grid.toRows)
private def box27970_11_gram63_run32 : Option (Grid 12) := box27970_11_gram63_run32Rows.map Grid.ofRows
private theorem box27970_11_gram63_run32_eq : (box27970_11_gram63_run0.bind (run row27970Orientation.signs 6 0x806464b364a3806363726072)) = box27970_11_gram63_run32 := by decide +kernel

private theorem box27970_11_gram63_run : box27970_11_gram61_right.bind (run row27970Orientation.signs 38 0x806464b364a380636372607276b132b170b1b7817681b261405161b021b0321063b973b861b8a39596b471b495b394b364b3607284b153b143b180b170b150b1b7817681b451b03161b021b0) = box27970_11_gram63_run32 :=
  run_from_eq row27970Orientation.signs 32 6 0x806464b364a380636372607276b132b170b1b7817681b261405161b021b0321063b973b861b8a39596b471b495b394b364b3607284b153b143b180b170b150b1b7817681b451b03161b021b0 box27970_11_gram63_run0_eq (box27970_11_gram63_run32_eq)

def box27970_11_gram63 : Tree 12 := .close 38 0x806464b364a380636372607276b132b170b1b7817681b261405161b021b0321063b973b861b8a39596b471b495b394b364b3607284b153b143b180b170b150b1b7817681b451b03161b021b0
private theorem box27970_11_gram63_checked : box27970_11_gram63.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram61_right = true :=
  Tree.checkToFrom_close_eq box27970_11_gram63_run (by decide +kernel)

def box27970_11_gram61 : Tree 12 := .split 12 0xb281827121b0b21071b4b78161b8819363b998b391b3b031 1 11 (36511986991031) box27970_11_gram62 box27970_11_gram63
private theorem box27970_11_gram61_checked : box27970_11_gram61.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram57_right = true :=
  Tree.checkToFrom_split_eq box27970_11_gram61_run box27970_11_gram61_left_eq box27970_11_gram61_right_eq box27970_11_gram62_checked box27970_11_gram63_checked

def box27970_11_gram57 : Tree 12 := .split 5 0x437191b873b1b781b451 3 11 (-105438220737365) box27970_11_gram58 box27970_11_gram61
private theorem box27970_11_gram57_checked : box27970_11_gram57.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram56_left = true :=
  Tree.checkToFrom_split_eq box27970_11_gram57_run box27970_11_gram57_left_eq box27970_11_gram57_right_eq box27970_11_gram58_checked box27970_11_gram61_checked

private def box27970_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram56_right.bind (run row27970Orientation.signs 4 0xb04343b143b8b451))).map Grid.toRows)
private def box27970_11_gram64_run0 : Option (Grid 12) := box27970_11_gram64_run0Rows.map Grid.ofRows
private theorem box27970_11_gram64_run0_eq : (box27970_11_gram56_right.bind (run row27970Orientation.signs 4 0xb04343b143b8b451)) = box27970_11_gram64_run0 := by decide +kernel

private theorem box27970_11_gram64_run : box27970_11_gram56_right.bind (run row27970Orientation.signs 4 0xb04343b143b8b451) = box27970_11_gram64_run0 :=
  box27970_11_gram64_run0_eq

private def box27970_11_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram64_run0 0 0 3 11 (-105438220737365) false).map Grid.toRows)
private def box27970_11_gram64_left : Option (Grid 12) := box27970_11_gram64_leftRows.map Grid.ofRows
private theorem box27970_11_gram64_left_eq : splitChild? row27970Orientation.signs box27970_11_gram64_run0 0 0 3 11 (-105438220737365) false = box27970_11_gram64_left := by decide +kernel

private def box27970_11_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram64_run0 0 0 3 11 (-105438220737365) true).map Grid.toRows)
private def box27970_11_gram64_right : Option (Grid 12) := box27970_11_gram64_rightRows.map Grid.ofRows
private theorem box27970_11_gram64_right_eq : splitChild? row27970Orientation.signs box27970_11_gram64_run0 0 0 3 11 (-105438220737365) true = box27970_11_gram64_right := by decide +kernel

private def box27970_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram64_left.bind (run row27970Orientation.signs 20 0x71b4b78171b4b78171b4b78171b4b781819361b464b391b361b363b991b896b498b394b381b343b1))).map Grid.toRows)
private def box27970_11_gram65_run0 : Option (Grid 12) := box27970_11_gram65_run0Rows.map Grid.ofRows
private theorem box27970_11_gram65_run0_eq : (box27970_11_gram64_left.bind (run row27970Orientation.signs 20 0x71b4b78171b4b78171b4b78171b4b781819361b464b391b361b363b991b896b498b394b381b343b1)) = box27970_11_gram65_run0 := by decide +kernel

private theorem box27970_11_gram65_run : box27970_11_gram64_left.bind (run row27970Orientation.signs 20 0x71b4b78171b4b78171b4b78171b4b781819361b464b391b361b363b991b896b498b394b381b343b1) = box27970_11_gram65_run0 :=
  box27970_11_gram65_run0_eq

private def box27970_11_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram65_run0 0 0 1 11 (58544020162897) false).map Grid.toRows)
private def box27970_11_gram65_left : Option (Grid 12) := box27970_11_gram65_leftRows.map Grid.ofRows
private theorem box27970_11_gram65_left_eq : splitChild? row27970Orientation.signs box27970_11_gram65_run0 0 0 1 11 (58544020162897) false = box27970_11_gram65_left := by decide +kernel

private def box27970_11_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram65_run0 0 0 1 11 (58544020162897) true).map Grid.toRows)
private def box27970_11_gram65_right : Option (Grid 12) := box27970_11_gram65_rightRows.map Grid.ofRows
private theorem box27970_11_gram65_right_eq : splitChild? row27970Orientation.signs box27970_11_gram65_run0 0 0 1 11 (58544020162897) true = box27970_11_gram65_right := by decide +kernel

private def box27970_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram65_left.bind (run row27970Orientation.signs 13 0x706276b170b160b1b78161b071b4607276b170b1b781b451b031))).map Grid.toRows)
private def box27970_11_gram66_run0 : Option (Grid 12) := box27970_11_gram66_run0Rows.map Grid.ofRows
private theorem box27970_11_gram66_run0_eq : (box27970_11_gram65_left.bind (run row27970Orientation.signs 13 0x706276b170b160b1b78161b071b4607276b170b1b781b451b031)) = box27970_11_gram66_run0 := by decide +kernel

private theorem box27970_11_gram66_run : box27970_11_gram65_left.bind (run row27970Orientation.signs 13 0x706276b170b160b1b78161b071b4607276b170b1b781b451b031) = box27970_11_gram66_run0 :=
  box27970_11_gram66_run0_eq

def box27970_11_gram66 : Tree 12 := .close 13 0x706276b170b160b1b78161b071b4607276b170b1b781b451b031
private theorem box27970_11_gram66_checked : box27970_11_gram66.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram65_left = true :=
  Tree.checkToFrom_close_eq box27970_11_gram66_run (by decide +kernel)

private def box27970_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram65_right.bind (run row27970Orientation.signs 22 0x40636372607276b161b0327063b973b896b471b470b494b364b361b3607276b143b170b140b1b781b451b031))).map Grid.toRows)
private def box27970_11_gram67_run0 : Option (Grid 12) := box27970_11_gram67_run0Rows.map Grid.ofRows
private theorem box27970_11_gram67_run0_eq : (box27970_11_gram65_right.bind (run row27970Orientation.signs 22 0x40636372607276b161b0327063b973b896b471b470b494b364b361b3607276b143b170b140b1b781b451b031)) = box27970_11_gram67_run0 := by decide +kernel

private theorem box27970_11_gram67_run : box27970_11_gram65_right.bind (run row27970Orientation.signs 22 0x40636372607276b161b0327063b973b896b471b470b494b364b361b3607276b143b170b140b1b781b451b031) = box27970_11_gram67_run0 :=
  box27970_11_gram67_run0_eq

def box27970_11_gram67 : Tree 12 := .close 22 0x40636372607276b161b0327063b973b896b471b470b494b364b361b3607276b143b170b140b1b781b451b031
private theorem box27970_11_gram67_checked : box27970_11_gram67.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram65_right = true :=
  Tree.checkToFrom_close_eq box27970_11_gram67_run (by decide +kernel)

def box27970_11_gram65 : Tree 12 := .split 20 0x71b4b78171b4b78171b4b78171b4b781819361b464b391b361b363b991b896b498b394b381b343b1 1 11 (58544020162897) box27970_11_gram66 box27970_11_gram67
private theorem box27970_11_gram65_checked : box27970_11_gram65.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram64_left = true :=
  Tree.checkToFrom_split_eq box27970_11_gram65_run box27970_11_gram65_left_eq box27970_11_gram65_right_eq box27970_11_gram66_checked box27970_11_gram67_checked

private def box27970_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram64_right.bind (run row27970Orientation.signs 25 0x71b4b274b781428771b4b781827121b071b4b274b781819360b1903161b464b391b361b384b163b991b896b498b394b3b031))).map Grid.toRows)
private def box27970_11_gram68_run0 : Option (Grid 12) := box27970_11_gram68_run0Rows.map Grid.ofRows
private theorem box27970_11_gram68_run0_eq : (box27970_11_gram64_right.bind (run row27970Orientation.signs 25 0x71b4b274b781428771b4b781827121b071b4b274b781819360b1903161b464b391b361b384b163b991b896b498b394b3b031)) = box27970_11_gram68_run0 := by decide +kernel

private theorem box27970_11_gram68_run : box27970_11_gram64_right.bind (run row27970Orientation.signs 25 0x71b4b274b781428771b4b781827121b071b4b274b781819360b1903161b464b391b361b384b163b991b896b498b394b3b031) = box27970_11_gram68_run0 :=
  box27970_11_gram68_run0_eq

private def box27970_11_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram68_run0 0 0 1 11 (58544020162897) false).map Grid.toRows)
private def box27970_11_gram68_left : Option (Grid 12) := box27970_11_gram68_leftRows.map Grid.ofRows
private theorem box27970_11_gram68_left_eq : splitChild? row27970Orientation.signs box27970_11_gram68_run0 0 0 1 11 (58544020162897) false = box27970_11_gram68_left := by decide +kernel

private def box27970_11_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram68_run0 0 0 1 11 (58544020162897) true).map Grid.toRows)
private def box27970_11_gram68_right : Option (Grid 12) := box27970_11_gram68_rightRows.map Grid.ofRows
private theorem box27970_11_gram68_right_eq : splitChild? row27970Orientation.signs box27970_11_gram68_run0 0 0 1 11 (58544020162897) true = box27970_11_gram68_right := by decide +kernel

private def box27970_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram68_left.bind (run row27970Orientation.signs 17 0x40a9a0b6a095a05494b3ba43607276b143b170b160b150b140b1b781b451b03161b0))).map Grid.toRows)
private def box27970_11_gram69_run0 : Option (Grid 12) := box27970_11_gram69_run0Rows.map Grid.ofRows
private theorem box27970_11_gram69_run0_eq : (box27970_11_gram68_left.bind (run row27970Orientation.signs 17 0x40a9a0b6a095a05494b3ba43607276b143b170b160b150b140b1b781b451b03161b0)) = box27970_11_gram69_run0 := by decide +kernel

private theorem box27970_11_gram69_run : box27970_11_gram68_left.bind (run row27970Orientation.signs 17 0x40a9a0b6a095a05494b3ba43607276b143b170b160b150b140b1b781b451b03161b0) = box27970_11_gram69_run0 :=
  box27970_11_gram69_run0_eq

def box27970_11_gram69 : Tree 12 := .close 17 0x40a9a0b6a095a05494b3ba43607276b143b170b160b150b140b1b781b451b03161b0
private theorem box27970_11_gram69_checked : box27970_11_gram69.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram68_left = true :=
  Tree.checkToFrom_close_eq box27970_11_gram69_run (by decide +kernel)

private def box27970_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram68_right.bind (run row27970Orientation.signs 29 0x1063618263726172607276818271762161b021b0321063b973b896b471b470b4b27494b361b3607276b143b170b160b140b1b781b451b03121b0))).map Grid.toRows)
private def box27970_11_gram70_run0 : Option (Grid 12) := box27970_11_gram70_run0Rows.map Grid.ofRows
private theorem box27970_11_gram70_run0_eq : (box27970_11_gram68_right.bind (run row27970Orientation.signs 29 0x1063618263726172607276818271762161b021b0321063b973b896b471b470b4b27494b361b3607276b143b170b160b140b1b781b451b03121b0)) = box27970_11_gram70_run0 := by decide +kernel

private theorem box27970_11_gram70_run : box27970_11_gram68_right.bind (run row27970Orientation.signs 29 0x1063618263726172607276818271762161b021b0321063b973b896b471b470b4b27494b361b3607276b143b170b160b140b1b781b451b03121b0) = box27970_11_gram70_run0 :=
  box27970_11_gram70_run0_eq

def box27970_11_gram70 : Tree 12 := .close 29 0x1063618263726172607276818271762161b021b0321063b973b896b471b470b4b27494b361b3607276b143b170b160b140b1b781b451b03121b0
private theorem box27970_11_gram70_checked : box27970_11_gram70.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram68_right = true :=
  Tree.checkToFrom_close_eq box27970_11_gram70_run (by decide +kernel)

def box27970_11_gram68 : Tree 12 := .split 25 0x71b4b274b781428771b4b781827121b071b4b274b781819360b1903161b464b391b361b384b163b991b896b498b394b3b031 1 11 (58544020162897) box27970_11_gram69 box27970_11_gram70
private theorem box27970_11_gram68_checked : box27970_11_gram68.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram64_right = true :=
  Tree.checkToFrom_split_eq box27970_11_gram68_run box27970_11_gram68_left_eq box27970_11_gram68_right_eq box27970_11_gram69_checked box27970_11_gram70_checked

def box27970_11_gram64 : Tree 12 := .split 4 0xb04343b143b8b451 3 11 (-105438220737365) box27970_11_gram65 box27970_11_gram68
private theorem box27970_11_gram64_checked : box27970_11_gram64.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram56_right = true :=
  Tree.checkToFrom_split_eq box27970_11_gram64_run box27970_11_gram64_left_eq box27970_11_gram64_right_eq box27970_11_gram65_checked box27970_11_gram68_checked

def box27970_11_gram56 : Tree 12 := .split 1 0x98b3 1 11 (47528003576964) box27970_11_gram57 box27970_11_gram64
private theorem box27970_11_gram56_checked : box27970_11_gram56.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram55_left = true :=
  Tree.checkToFrom_split_eq box27970_11_gram56_run box27970_11_gram56_left_eq box27970_11_gram56_right_eq box27970_11_gram57_checked box27970_11_gram64_checked

private def box27970_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram55_right.bind (run row27970Orientation.signs 2 0x98b3b093))).map Grid.toRows)
private def box27970_11_gram71_run0 : Option (Grid 12) := box27970_11_gram71_run0Rows.map Grid.ofRows
private theorem box27970_11_gram71_run0_eq : (box27970_11_gram55_right.bind (run row27970Orientation.signs 2 0x98b3b093)) = box27970_11_gram71_run0 := by decide +kernel

private theorem box27970_11_gram71_run : box27970_11_gram55_right.bind (run row27970Orientation.signs 2 0x98b3b093) = box27970_11_gram71_run0 :=
  box27970_11_gram71_run0_eq

private def box27970_11_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram71_run0 0 0 1 11 (47528003576964) false).map Grid.toRows)
private def box27970_11_gram71_left : Option (Grid 12) := box27970_11_gram71_leftRows.map Grid.ofRows
private theorem box27970_11_gram71_left_eq : splitChild? row27970Orientation.signs box27970_11_gram71_run0 0 0 1 11 (47528003576964) false = box27970_11_gram71_left := by decide +kernel

private def box27970_11_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram71_run0 0 0 1 11 (47528003576964) true).map Grid.toRows)
private def box27970_11_gram71_right : Option (Grid 12) := box27970_11_gram71_rightRows.map Grid.ofRows
private theorem box27970_11_gram71_right_eq : splitChild? row27970Orientation.signs box27970_11_gram71_run0 0 0 1 11 (47528003576964) true = box27970_11_gram71_right := by decide +kernel

private def box27970_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram71_left.bind (run row27970Orientation.signs 18 0x71b4b45343b1b781b27171b4b45343b1b78121b0819391b3437191b873b1b781b451b031))).map Grid.toRows)
private def box27970_11_gram72_run0 : Option (Grid 12) := box27970_11_gram72_run0Rows.map Grid.ofRows
private theorem box27970_11_gram72_run0_eq : (box27970_11_gram71_left.bind (run row27970Orientation.signs 18 0x71b4b45343b1b781b27171b4b45343b1b78121b0819391b3437191b873b1b781b451b031)) = box27970_11_gram72_run0 := by decide +kernel

private theorem box27970_11_gram72_run : box27970_11_gram71_left.bind (run row27970Orientation.signs 18 0x71b4b45343b1b781b27171b4b45343b1b78121b0819391b3437191b873b1b781b451b031) = box27970_11_gram72_run0 :=
  box27970_11_gram72_run0_eq

private def box27970_11_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram72_run0 0 0 3 11 (-82597577785289) false).map Grid.toRows)
private def box27970_11_gram72_left : Option (Grid 12) := box27970_11_gram72_leftRows.map Grid.ofRows
private theorem box27970_11_gram72_left_eq : splitChild? row27970Orientation.signs box27970_11_gram72_run0 0 0 3 11 (-82597577785289) false = box27970_11_gram72_left := by decide +kernel

private def box27970_11_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram72_run0 0 0 3 11 (-82597577785289) true).map Grid.toRows)
private def box27970_11_gram72_right : Option (Grid 12) := box27970_11_gram72_rightRows.map Grid.ofRows
private theorem box27970_11_gram72_right_eq : splitChild? row27970Orientation.signs box27970_11_gram72_run0 0 0 3 11 (-82597577785289) true = box27970_11_gram72_right := by decide +kernel

private def box27970_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram72_left.bind (run row27970Orientation.signs 32 0x81628271213032b661b3637276b132b17681b26161b0b210321063b961b396836372607276b132b17681b26161b02180321063b971b461b396836372607276b132b170b1b7817681b271827161b02180b210321063b971b496836372607276b132b170b1b7817681b271827161b02180321063b971b460727681827161b02180607270b1b7817681827161b0218071b4607270b1b78176818271218096b471b494b3b45343b1b781827171b480b1b78121b0b21061b871b48193b453b781b27161b021b0b21073b898b391b381b3b031))).map Grid.toRows)
private def box27970_11_gram73_run0 : Option (Grid 12) := box27970_11_gram73_run0Rows.map Grid.ofRows
private theorem box27970_11_gram73_run0_eq : (box27970_11_gram72_left.bind (run row27970Orientation.signs 32 0x81628271213032b661b3637276b132b17681b26161b0b210321063b961b396836372607276b132b17681b26161b02180321063b971b461b396836372607276b132b170b1b7817681b271827161b02180b210321063b971b496836372607276b132b170b1b7817681b271827161b02180321063b971b460727681827161b02180607270b1b7817681827161b0218071b4607270b1b78176818271218096b471b494b3b45343b1b781827171b480b1b78121b0b21061b871b48193b453b781b27161b021b0b21073b898b391b381b3b031)) = box27970_11_gram73_run0 := by decide +kernel

private def box27970_11_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram73_run0.bind (run row27970Orientation.signs 32 0x81628271213032b661b3637276b132b17681b26161b0b210321063b961b396836372607276b132b17681b26161b02180321063b971b461b396836372607276b132b170b1b7817681b271827161b02180b210321063b971b496836372607276b132b170b1b7817681b271827161b02180321063b971b460727681827161b02180607270b1b7817681827161b0218071b4))).map Grid.toRows)
private def box27970_11_gram73_run32 : Option (Grid 12) := box27970_11_gram73_run32Rows.map Grid.ofRows
private theorem box27970_11_gram73_run32_eq : (box27970_11_gram73_run0.bind (run row27970Orientation.signs 32 0x81628271213032b661b3637276b132b17681b26161b0b210321063b961b396836372607276b132b17681b26161b02180321063b971b461b396836372607276b132b170b1b7817681b271827161b02180b210321063b971b496836372607276b132b170b1b7817681b271827161b02180321063b971b460727681827161b02180607270b1b7817681827161b0218071b4)) = box27970_11_gram73_run32 := by decide +kernel

private def box27970_11_gram73_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram73_run32.bind (run row27970Orientation.signs 32 0x81628271213032b661b3637276b132b17681b26161b0b210321063b961b396836372607276b132b17681b26161b02180321063b971b461b396836372607276b132b170b1b7817681b271827161b02180))).map Grid.toRows)
private def box27970_11_gram73_run64 : Option (Grid 12) := box27970_11_gram73_run64Rows.map Grid.ofRows
private theorem box27970_11_gram73_run64_eq : (box27970_11_gram73_run32.bind (run row27970Orientation.signs 32 0x81628271213032b661b3637276b132b17681b26161b0b210321063b961b396836372607276b132b17681b26161b02180321063b971b461b396836372607276b132b170b1b7817681b271827161b02180)) = box27970_11_gram73_run64 := by decide +kernel

private def box27970_11_gram73_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram73_run64.bind (run row27970Orientation.signs 8 0x81628271213032b661b3637276b132b1))).map Grid.toRows)
private def box27970_11_gram73_run96 : Option (Grid 12) := box27970_11_gram73_run96Rows.map Grid.ofRows
private theorem box27970_11_gram73_run96_eq : (box27970_11_gram73_run64.bind (run row27970Orientation.signs 8 0x81628271213032b661b3637276b132b1)) = box27970_11_gram73_run96 := by decide +kernel

private theorem box27970_11_gram73_run : box27970_11_gram72_left.bind (run row27970Orientation.signs 104 0x81628271213032b661b3637276b132b17681b26161b0b210321063b961b396836372607276b132b17681b26161b02180321063b971b461b396836372607276b132b170b1b7817681b271827161b02180b210321063b971b496836372607276b132b170b1b7817681b271827161b02180321063b971b460727681827161b02180607270b1b7817681827161b0218071b4607270b1b78176818271218096b471b494b3b45343b1b781827171b480b1b78121b0b21061b871b48193b453b781b27161b021b0b21073b898b391b381b3b031) = box27970_11_gram73_run96 :=
  run_from_eq row27970Orientation.signs 32 72 0x81628271213032b661b3637276b132b17681b26161b0b210321063b961b396836372607276b132b17681b26161b02180321063b971b461b396836372607276b132b170b1b7817681b271827161b02180b210321063b971b496836372607276b132b170b1b7817681b271827161b02180321063b971b460727681827161b02180607270b1b7817681827161b0218071b4607270b1b78176818271218096b471b494b3b45343b1b781827171b480b1b78121b0b21061b871b48193b453b781b27161b021b0b21073b898b391b381b3b031 box27970_11_gram73_run0_eq (run_from_eq row27970Orientation.signs 32 40 0x81628271213032b661b3637276b132b17681b26161b0b210321063b961b396836372607276b132b17681b26161b02180321063b971b461b396836372607276b132b170b1b7817681b271827161b02180b210321063b971b496836372607276b132b170b1b7817681b271827161b02180321063b971b460727681827161b02180607270b1b7817681827161b0218071b4 box27970_11_gram73_run32_eq (run_from_eq row27970Orientation.signs 32 8 0x81628271213032b661b3637276b132b17681b26161b0b210321063b961b396836372607276b132b17681b26161b02180321063b971b461b396836372607276b132b170b1b7817681b271827161b02180 box27970_11_gram73_run64_eq (box27970_11_gram73_run96_eq)))

def box27970_11_gram73 : Tree 12 := .close 104 0x81628271213032b661b3637276b132b17681b26161b0b210321063b961b396836372607276b132b17681b26161b02180321063b971b461b396836372607276b132b170b1b7817681b271827161b02180b210321063b971b496836372607276b132b170b1b7817681b271827161b02180321063b971b460727681827161b02180607270b1b7817681827161b0218071b4607270b1b78176818271218096b471b494b3b45343b1b781827171b480b1b78121b0b21061b871b48193b453b781b27161b021b0b21073b898b391b381b3b031
private theorem box27970_11_gram73_checked : box27970_11_gram73.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram72_left = true :=
  Tree.checkToFrom_close_eq box27970_11_gram73_run (by decide +kernel)

private def box27970_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram72_right.bind (run row27970Orientation.signs 32 0x73626352763265b163b132b176818671b261b2317621732152902130321063b952a9a2b692b632b661b3968392836182637276b132b176818271b26152b02130b210321063b961b39683637276b173b132b17681b26161b02130b210321071b460b232b1b781b2612130b210321071b432b1b781b2712130b210321071b432b1b781b2712180b21071b4b7818271218071b4b45343b180b1b781827121b0b21071b461b38193b45343b1b781b271903161b021b0b21063b871b491b381b3ba53b45343b150b1b781b271b03121b0b210))).map Grid.toRows)
private def box27970_11_gram74_run0 : Option (Grid 12) := box27970_11_gram74_run0Rows.map Grid.ofRows
private theorem box27970_11_gram74_run0_eq : (box27970_11_gram72_right.bind (run row27970Orientation.signs 32 0x73626352763265b163b132b176818671b261b2317621732152902130321063b952a9a2b692b632b661b3968392836182637276b132b176818271b26152b02130b210321063b961b39683637276b173b132b17681b26161b02130b210321071b460b232b1b781b2612130b210321071b432b1b781b2712130b210321071b432b1b781b2712180b21071b4b7818271218071b4b45343b180b1b781827121b0b21071b461b38193b45343b1b781b271903161b021b0b21063b871b491b381b3ba53b45343b150b1b781b271b03121b0b210)) = box27970_11_gram74_run0 := by decide +kernel

private def box27970_11_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram74_run0.bind (run row27970Orientation.signs 32 0x73626352763265b163b132b176818671b261b2317621732152902130321063b952a9a2b692b632b661b3968392836182637276b132b176818271b26152b02130b210321063b961b39683637276b173b132b17681b26161b02130b210321071b460b232b1b781b2612130b210321071b432b1b781b2712130b210321071b432b1b781b2712180b21071b4b78182712180))).map Grid.toRows)
private def box27970_11_gram74_run32 : Option (Grid 12) := box27970_11_gram74_run32Rows.map Grid.ofRows
private theorem box27970_11_gram74_run32_eq : (box27970_11_gram74_run0.bind (run row27970Orientation.signs 32 0x73626352763265b163b132b176818671b261b2317621732152902130321063b952a9a2b692b632b661b3968392836182637276b132b176818271b26152b02130b210321063b961b39683637276b173b132b17681b26161b02130b210321071b460b232b1b781b2612130b210321071b432b1b781b2712130b210321071b432b1b781b2712180b21071b4b78182712180)) = box27970_11_gram74_run32 := by decide +kernel

private def box27970_11_gram74_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram74_run32.bind (run row27970Orientation.signs 32 0x73626352763265b163b132b176818671b261b2317621732152902130321063b952a9a2b692b632b661b3968392836182637276b132b176818271b26152b02130b210321063b961b39683637276b173b1))).map Grid.toRows)
private def box27970_11_gram74_run64 : Option (Grid 12) := box27970_11_gram74_run64Rows.map Grid.ofRows
private theorem box27970_11_gram74_run64_eq : (box27970_11_gram74_run32.bind (run row27970Orientation.signs 32 0x73626352763265b163b132b176818671b261b2317621732152902130321063b952a9a2b692b632b661b3968392836182637276b132b176818271b26152b02130b210321063b961b39683637276b173b1)) = box27970_11_gram74_run64 := by decide +kernel

private def box27970_11_gram74_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram74_run64.bind (run row27970Orientation.signs 8 0x73626352763265b163b132b176818671))).map Grid.toRows)
private def box27970_11_gram74_run96 : Option (Grid 12) := box27970_11_gram74_run96Rows.map Grid.ofRows
private theorem box27970_11_gram74_run96_eq : (box27970_11_gram74_run64.bind (run row27970Orientation.signs 8 0x73626352763265b163b132b176818671)) = box27970_11_gram74_run96 := by decide +kernel

private theorem box27970_11_gram74_run : box27970_11_gram72_right.bind (run row27970Orientation.signs 104 0x73626352763265b163b132b176818671b261b2317621732152902130321063b952a9a2b692b632b661b3968392836182637276b132b176818271b26152b02130b210321063b961b39683637276b173b132b17681b26161b02130b210321071b460b232b1b781b2612130b210321071b432b1b781b2712130b210321071b432b1b781b2712180b21071b4b7818271218071b4b45343b180b1b781827121b0b21071b461b38193b45343b1b781b271903161b021b0b21063b871b491b381b3ba53b45343b150b1b781b271b03121b0b210) = box27970_11_gram74_run96 :=
  run_from_eq row27970Orientation.signs 32 72 0x73626352763265b163b132b176818671b261b2317621732152902130321063b952a9a2b692b632b661b3968392836182637276b132b176818271b26152b02130b210321063b961b39683637276b173b132b17681b26161b02130b210321071b460b232b1b781b2612130b210321071b432b1b781b2712130b210321071b432b1b781b2712180b21071b4b7818271218071b4b45343b180b1b781827121b0b21071b461b38193b45343b1b781b271903161b021b0b21063b871b491b381b3ba53b45343b150b1b781b271b03121b0b210 box27970_11_gram74_run0_eq (run_from_eq row27970Orientation.signs 32 40 0x73626352763265b163b132b176818671b261b2317621732152902130321063b952a9a2b692b632b661b3968392836182637276b132b176818271b26152b02130b210321063b961b39683637276b173b132b17681b26161b02130b210321071b460b232b1b781b2612130b210321071b432b1b781b2712130b210321071b432b1b781b2712180b21071b4b78182712180 box27970_11_gram74_run32_eq (run_from_eq row27970Orientation.signs 32 8 0x73626352763265b163b132b176818671b261b2317621732152902130321063b952a9a2b692b632b661b3968392836182637276b132b176818271b26152b02130b210321063b961b39683637276b173b1 box27970_11_gram74_run64_eq (box27970_11_gram74_run96_eq)))

def box27970_11_gram74 : Tree 12 := .close 104 0x73626352763265b163b132b176818671b261b2317621732152902130321063b952a9a2b692b632b661b3968392836182637276b132b176818271b26152b02130b210321063b961b39683637276b173b132b17681b26161b02130b210321071b460b232b1b781b2612130b210321071b432b1b781b2712130b210321071b432b1b781b2712180b21071b4b7818271218071b4b45343b180b1b781827121b0b21071b461b38193b45343b1b781b271903161b021b0b21063b871b491b381b3ba53b45343b150b1b781b271b03121b0b210
private theorem box27970_11_gram74_checked : box27970_11_gram74.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram72_right = true :=
  Tree.checkToFrom_close_eq box27970_11_gram74_run (by decide +kernel)

def box27970_11_gram72 : Tree 12 := .split 18 0x71b4b45343b1b781b27171b4b45343b1b78121b0819391b3437191b873b1b781b451b031 3 11 (-82597577785289) box27970_11_gram73 box27970_11_gram74
private theorem box27970_11_gram72_checked : box27970_11_gram72.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram71_left = true :=
  Tree.checkToFrom_split_eq box27970_11_gram72_run box27970_11_gram72_left_eq box27970_11_gram72_right_eq box27970_11_gram73_checked box27970_11_gram74_checked

private def box27970_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram71_right.bind (run row27970Orientation.signs 7 0xb21091b875b4b274b781b451b031))).map Grid.toRows)
private def box27970_11_gram75_run0 : Option (Grid 12) := box27970_11_gram75_run0Rows.map Grid.ofRows
private theorem box27970_11_gram75_run0_eq : (box27970_11_gram71_right.bind (run row27970Orientation.signs 7 0xb21091b875b4b274b781b451b031)) = box27970_11_gram75_run0 := by decide +kernel

private theorem box27970_11_gram75_run : box27970_11_gram71_right.bind (run row27970Orientation.signs 7 0xb21091b875b4b274b781b451b031) = box27970_11_gram75_run0 :=
  box27970_11_gram75_run0_eq

private def box27970_11_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram75_run0 0 0 3 11 (-82597577785289) false).map Grid.toRows)
private def box27970_11_gram75_left : Option (Grid 12) := box27970_11_gram75_leftRows.map Grid.ofRows
private theorem box27970_11_gram75_left_eq : splitChild? row27970Orientation.signs box27970_11_gram75_run0 0 0 3 11 (-82597577785289) false = box27970_11_gram75_left := by decide +kernel

private def box27970_11_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram75_run0 0 0 3 11 (-82597577785289) true).map Grid.toRows)
private def box27970_11_gram75_right : Option (Grid 12) := box27970_11_gram75_rightRows.map Grid.ofRows
private theorem box27970_11_gram75_right_eq : splitChild? row27970Orientation.signs box27970_11_gram75_run0 0 0 3 11 (-82597577785289) true = box27970_11_gram75_right := by decide +kernel

private def box27970_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram75_left.bind (run row27970Orientation.signs 32 0x81628271826161b02130321032b992b6b2a69283a25360b232b1b281827121b0529092b6b2a6a25332b1b281827152b021b03210b2a671b49283a253ba4332b1b781b281827152b021b03210a3b9b2a6a253ba43b271527121b03210a3b9b2a671b4a253ba4375b1b781527121b03210a3b9b2a671b4a253ba4375b1b781527121b0a3b9b2a671b4a253ba4375b1b7815271a3b971b4ba4375b1b781a3b971b4ba43b7813210a3b961b871b48193ba43b78121b05210a39596b498b395b394b391b381b353b143b150b1b031))).map Grid.toRows)
private def box27970_11_gram76_run0 : Option (Grid 12) := box27970_11_gram76_run0Rows.map Grid.ofRows
private theorem box27970_11_gram76_run0_eq : (box27970_11_gram75_left.bind (run row27970Orientation.signs 32 0x81628271826161b02130321032b992b6b2a69283a25360b232b1b281827121b0529092b6b2a6a25332b1b281827152b021b03210b2a671b49283a253ba4332b1b781b281827152b021b03210a3b9b2a6a253ba43b271527121b03210a3b9b2a671b4a253ba4375b1b781527121b03210a3b9b2a671b4a253ba4375b1b781527121b0a3b9b2a671b4a253ba4375b1b7815271a3b971b4ba4375b1b781a3b971b4ba43b7813210a3b961b871b48193ba43b78121b05210a39596b498b395b394b391b381b353b143b150b1b031)) = box27970_11_gram76_run0 := by decide +kernel

private def box27970_11_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram76_run0.bind (run row27970Orientation.signs 32 0x81628271826161b02130321032b992b6b2a69283a25360b232b1b281827121b0529092b6b2a6a25332b1b281827152b021b03210b2a671b49283a253ba4332b1b781b281827152b021b03210a3b9b2a6a253ba43b271527121b03210a3b9b2a671b4a253ba4375b1b781527121b03210a3b9b2a671b4a253ba4375b1b781527121b0a3b9b2a671b4a253ba43))).map Grid.toRows)
private def box27970_11_gram76_run32 : Option (Grid 12) := box27970_11_gram76_run32Rows.map Grid.ofRows
private theorem box27970_11_gram76_run32_eq : (box27970_11_gram76_run0.bind (run row27970Orientation.signs 32 0x81628271826161b02130321032b992b6b2a69283a25360b232b1b281827121b0529092b6b2a6a25332b1b281827152b021b03210b2a671b49283a253ba4332b1b781b281827152b021b03210a3b9b2a6a253ba43b271527121b03210a3b9b2a671b4a253ba4375b1b781527121b03210a3b9b2a671b4a253ba4375b1b781527121b0a3b9b2a671b4a253ba43)) = box27970_11_gram76_run32 := by decide +kernel

private def box27970_11_gram76_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram76_run32.bind (run row27970Orientation.signs 32 0x81628271826161b02130321032b992b6b2a69283a25360b232b1b281827121b0529092b6b2a6a25332b1b281827152b021b03210b2a671b49283a253ba4332b1b781b281827152b021b03210))).map Grid.toRows)
private def box27970_11_gram76_run64 : Option (Grid 12) := box27970_11_gram76_run64Rows.map Grid.ofRows
private theorem box27970_11_gram76_run64_eq : (box27970_11_gram76_run32.bind (run row27970Orientation.signs 32 0x81628271826161b02130321032b992b6b2a69283a25360b232b1b281827121b0529092b6b2a6a25332b1b281827152b021b03210b2a671b49283a253ba4332b1b781b281827152b021b03210)) = box27970_11_gram76_run64 := by decide +kernel

private def box27970_11_gram76_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram76_run64.bind (run row27970Orientation.signs 6 0x81628271826161b021303210))).map Grid.toRows)
private def box27970_11_gram76_run96 : Option (Grid 12) := box27970_11_gram76_run96Rows.map Grid.ofRows
private theorem box27970_11_gram76_run96_eq : (box27970_11_gram76_run64.bind (run row27970Orientation.signs 6 0x81628271826161b021303210)) = box27970_11_gram76_run96 := by decide +kernel

private theorem box27970_11_gram76_run : box27970_11_gram75_left.bind (run row27970Orientation.signs 102 0x81628271826161b02130321032b992b6b2a69283a25360b232b1b281827121b0529092b6b2a6a25332b1b281827152b021b03210b2a671b49283a253ba4332b1b781b281827152b021b03210a3b9b2a6a253ba43b271527121b03210a3b9b2a671b4a253ba4375b1b781527121b03210a3b9b2a671b4a253ba4375b1b781527121b0a3b9b2a671b4a253ba4375b1b7815271a3b971b4ba4375b1b781a3b971b4ba43b7813210a3b961b871b48193ba43b78121b05210a39596b498b395b394b391b381b353b143b150b1b031) = box27970_11_gram76_run96 :=
  run_from_eq row27970Orientation.signs 32 70 0x81628271826161b02130321032b992b6b2a69283a25360b232b1b281827121b0529092b6b2a6a25332b1b281827152b021b03210b2a671b49283a253ba4332b1b781b281827152b021b03210a3b9b2a6a253ba43b271527121b03210a3b9b2a671b4a253ba4375b1b781527121b03210a3b9b2a671b4a253ba4375b1b781527121b0a3b9b2a671b4a253ba4375b1b7815271a3b971b4ba4375b1b781a3b971b4ba43b7813210a3b961b871b48193ba43b78121b05210a39596b498b395b394b391b381b353b143b150b1b031 box27970_11_gram76_run0_eq (run_from_eq row27970Orientation.signs 32 38 0x81628271826161b02130321032b992b6b2a69283a25360b232b1b281827121b0529092b6b2a6a25332b1b281827152b021b03210b2a671b49283a253ba4332b1b781b281827152b021b03210a3b9b2a6a253ba43b271527121b03210a3b9b2a671b4a253ba4375b1b781527121b03210a3b9b2a671b4a253ba4375b1b781527121b0a3b9b2a671b4a253ba43 box27970_11_gram76_run32_eq (run_from_eq row27970Orientation.signs 32 6 0x81628271826161b02130321032b992b6b2a69283a25360b232b1b281827121b0529092b6b2a6a25332b1b281827152b021b03210b2a671b49283a253ba4332b1b781b281827152b021b03210 box27970_11_gram76_run64_eq (box27970_11_gram76_run96_eq)))

def box27970_11_gram76 : Tree 12 := .close 102 0x81628271826161b02130321032b992b6b2a69283a25360b232b1b281827121b0529092b6b2a6a25332b1b281827152b021b03210b2a671b49283a253ba4332b1b781b281827152b021b03210a3b9b2a6a253ba43b271527121b03210a3b9b2a671b4a253ba4375b1b781527121b03210a3b9b2a671b4a253ba4375b1b781527121b0a3b9b2a671b4a253ba4375b1b7815271a3b971b4ba4375b1b781a3b971b4ba43b7813210a3b961b871b48193ba43b78121b05210a39596b498b395b394b391b381b353b143b150b1b031
private theorem box27970_11_gram76_checked : box27970_11_gram76.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram75_left = true :=
  Tree.checkToFrom_close_eq box27970_11_gram76_run (by decide +kernel)

private def box27970_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram75_right.bind (run row27970Orientation.signs 26 0x71b475b1b7818271218071b4b781827171b4b78171b4b78161b8819392838271903121b0b210a39595b391b381b380b353b1b031))).map Grid.toRows)
private def box27970_11_gram77_run0 : Option (Grid 12) := box27970_11_gram77_run0Rows.map Grid.ofRows
private theorem box27970_11_gram77_run0_eq : (box27970_11_gram75_right.bind (run row27970Orientation.signs 26 0x71b475b1b7818271218071b4b781827171b4b78171b4b78161b8819392838271903121b0b210a39595b391b381b380b353b1b031)) = box27970_11_gram77_run0 := by decide +kernel

private theorem box27970_11_gram77_run : box27970_11_gram75_right.bind (run row27970Orientation.signs 26 0x71b475b1b7818271218071b4b781827171b4b78171b4b78161b8819392838271903121b0b210a39595b391b381b380b353b1b031) = box27970_11_gram77_run0 :=
  box27970_11_gram77_run0_eq

private def box27970_11_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram77_run0 0 0 1 11 (58544020162897) false).map Grid.toRows)
private def box27970_11_gram77_left : Option (Grid 12) := box27970_11_gram77_leftRows.map Grid.ofRows
private theorem box27970_11_gram77_left_eq : splitChild? row27970Orientation.signs box27970_11_gram77_run0 0 0 1 11 (58544020162897) false = box27970_11_gram77_left := by decide +kernel

private def box27970_11_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram77_run0 0 0 1 11 (58544020162897) true).map Grid.toRows)
private def box27970_11_gram77_right : Option (Grid 12) := box27970_11_gram77_rightRows.map Grid.ofRows
private theorem box27970_11_gram77_right_eq : splitChild? row27970Orientation.signs box27970_11_gram77_run0 0 0 1 11 (58544020162897) true = box27970_11_gram77_right := by decide +kernel

private def box27970_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram77_left.bind (run row27970Orientation.signs 30 0xa53252b1b26161b021b05290b210a2b692b6b2a6a39596b495b394b3a253ba4353b143b152b132b150b15271b261b4519231b03161b02180b2103210))).map Grid.toRows)
private def box27970_11_gram78_run0 : Option (Grid 12) := box27970_11_gram78_run0Rows.map Grid.ofRows
private theorem box27970_11_gram78_run0_eq : (box27970_11_gram77_left.bind (run row27970Orientation.signs 30 0xa53252b1b26161b021b05290b210a2b692b6b2a6a39596b495b394b3a253ba4353b143b152b132b150b15271b261b4519231b03161b02180b2103210)) = box27970_11_gram78_run0 := by decide +kernel

private theorem box27970_11_gram78_run : box27970_11_gram77_left.bind (run row27970Orientation.signs 30 0xa53252b1b26161b021b05290b210a2b692b6b2a6a39596b495b394b3a253ba4353b143b152b132b150b15271b261b4519231b03161b02180b2103210) = box27970_11_gram78_run0 :=
  box27970_11_gram78_run0_eq

def box27970_11_gram78 : Tree 12 := .close 30 0xa53252b1b26161b021b05290b210a2b692b6b2a6a39596b495b394b3a253ba4353b143b152b132b150b15271b261b4519231b03161b02180b2103210
private theorem box27970_11_gram78_checked : box27970_11_gram78.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram77_left = true :=
  Tree.checkToFrom_close_eq box27970_11_gram78_run (by decide +kernel)

private def box27970_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram77_right.bind (run row27970Orientation.signs 26 0xa53252b1b26161b021b0529061b8a2b692b6a39596b4b274527495b394b3ba4375b153b143b142b150b1b781b4519231b0313210))).map Grid.toRows)
private def box27970_11_gram79_run0 : Option (Grid 12) := box27970_11_gram79_run0Rows.map Grid.ofRows
private theorem box27970_11_gram79_run0_eq : (box27970_11_gram77_right.bind (run row27970Orientation.signs 26 0xa53252b1b26161b021b0529061b8a2b692b6a39596b4b274527495b394b3ba4375b153b143b142b150b1b781b4519231b0313210)) = box27970_11_gram79_run0 := by decide +kernel

private theorem box27970_11_gram79_run : box27970_11_gram77_right.bind (run row27970Orientation.signs 26 0xa53252b1b26161b021b0529061b8a2b692b6a39596b4b274527495b394b3ba4375b153b143b142b150b1b781b4519231b0313210) = box27970_11_gram79_run0 :=
  box27970_11_gram79_run0_eq

def box27970_11_gram79 : Tree 12 := .close 26 0xa53252b1b26161b021b0529061b8a2b692b6a39596b4b274527495b394b3ba4375b153b143b142b150b1b781b4519231b0313210
private theorem box27970_11_gram79_checked : box27970_11_gram79.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram77_right = true :=
  Tree.checkToFrom_close_eq box27970_11_gram79_run (by decide +kernel)

def box27970_11_gram77 : Tree 12 := .split 26 0x71b475b1b7818271218071b4b781827171b4b78171b4b78161b8819392838271903121b0b210a39595b391b381b380b353b1b031 1 11 (58544020162897) box27970_11_gram78 box27970_11_gram79
private theorem box27970_11_gram77_checked : box27970_11_gram77.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram75_right = true :=
  Tree.checkToFrom_split_eq box27970_11_gram77_run box27970_11_gram77_left_eq box27970_11_gram77_right_eq box27970_11_gram78_checked box27970_11_gram79_checked

def box27970_11_gram75 : Tree 12 := .split 7 0xb21091b875b4b274b781b451b031 3 11 (-82597577785289) box27970_11_gram76 box27970_11_gram77
private theorem box27970_11_gram75_checked : box27970_11_gram75.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram71_right = true :=
  Tree.checkToFrom_split_eq box27970_11_gram75_run box27970_11_gram75_left_eq box27970_11_gram75_right_eq box27970_11_gram76_checked box27970_11_gram77_checked

def box27970_11_gram71 : Tree 12 := .split 2 0x98b3b093 1 11 (47528003576964) box27970_11_gram72 box27970_11_gram75
private theorem box27970_11_gram71_checked : box27970_11_gram71.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram55_right = true :=
  Tree.checkToFrom_split_eq box27970_11_gram71_run box27970_11_gram71_left_eq box27970_11_gram71_right_eq box27970_11_gram72_checked box27970_11_gram75_checked

def box27970_11_gram55 : Tree 12 := .split 0 0x0 3 11 (-94017899261327) box27970_11_gram56 box27970_11_gram71
theorem box27970_11_gram55_checked : box27970_11_gram55.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram54_left = true :=
  Tree.checkToFrom_split_eq box27970_11_gram55_run box27970_11_gram55_left_eq box27970_11_gram55_right_eq box27970_11_gram56_checked box27970_11_gram71_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
