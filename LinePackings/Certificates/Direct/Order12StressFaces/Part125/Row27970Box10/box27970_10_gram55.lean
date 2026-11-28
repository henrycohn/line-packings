module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box10.Bounds

/-! # Gram checks for row 27970 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27970_10_gram55_run : box27970_10_gram54_left.bind (run row27970Orientation.signs 0 0x0) = box27970_10_gram54_left :=
  run_from_zero row27970Orientation.signs 0 box27970_10_gram54_left

private def box27970_10_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram54_left 0 0 3 11 (-93197953583197) false).map Grid.toRows)
private def box27970_10_gram55_left : Option (Grid 12) := box27970_10_gram55_leftRows.map Grid.ofRows
private theorem box27970_10_gram55_left_eq : splitChild? row27970Orientation.signs box27970_10_gram54_left 0 0 3 11 (-93197953583197) false = box27970_10_gram55_left := by decide +kernel

private def box27970_10_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram54_left 0 0 3 11 (-93197953583197) true).map Grid.toRows)
private def box27970_10_gram55_right : Option (Grid 12) := box27970_10_gram55_rightRows.map Grid.ofRows
private theorem box27970_10_gram55_right_eq : splitChild? row27970Orientation.signs box27970_10_gram54_left 0 0 3 11 (-93197953583197) true = box27970_10_gram55_right := by decide +kernel

private def box27970_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram55_left.bind (run row27970Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27970_10_gram56_run0 : Option (Grid 12) := box27970_10_gram56_run0Rows.map Grid.ofRows
private theorem box27970_10_gram56_run0_eq : (box27970_10_gram55_left.bind (run row27970Orientation.signs 1 0x98b3)) = box27970_10_gram56_run0 := by decide +kernel

private theorem box27970_10_gram56_run : box27970_10_gram55_left.bind (run row27970Orientation.signs 1 0x98b3) = box27970_10_gram56_run0 :=
  box27970_10_gram56_run0_eq

private def box27970_10_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram56_run0 0 0 1 11 (46685152228993) false).map Grid.toRows)
private def box27970_10_gram56_left : Option (Grid 12) := box27970_10_gram56_leftRows.map Grid.ofRows
private theorem box27970_10_gram56_left_eq : splitChild? row27970Orientation.signs box27970_10_gram56_run0 0 0 1 11 (46685152228993) false = box27970_10_gram56_left := by decide +kernel

private def box27970_10_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram56_run0 0 0 1 11 (46685152228993) true).map Grid.toRows)
private def box27970_10_gram56_right : Option (Grid 12) := box27970_10_gram56_rightRows.map Grid.ofRows
private theorem box27970_10_gram56_right_eq : splitChild? row27970Orientation.signs box27970_10_gram56_run0 0 0 1 11 (46685152228993) true = box27970_10_gram56_right := by decide +kernel

private def box27970_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram56_left.bind (run row27970Orientation.signs 10 0x438184b1b781819361b891b3b21091b8b451b031))).map Grid.toRows)
private def box27970_10_gram57_run0 : Option (Grid 12) := box27970_10_gram57_run0Rows.map Grid.ofRows
private theorem box27970_10_gram57_run0_eq : (box27970_10_gram56_left.bind (run row27970Orientation.signs 10 0x438184b1b781819361b891b3b21091b8b451b031)) = box27970_10_gram57_run0 := by decide +kernel

private theorem box27970_10_gram57_run : box27970_10_gram56_left.bind (run row27970Orientation.signs 10 0x438184b1b781819361b891b3b21091b8b451b031) = box27970_10_gram57_run0 :=
  box27970_10_gram57_run0_eq

private def box27970_10_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram57_run0 0 0 3 11 (-104663326036355) false).map Grid.toRows)
private def box27970_10_gram57_left : Option (Grid 12) := box27970_10_gram57_leftRows.map Grid.ofRows
private theorem box27970_10_gram57_left_eq : splitChild? row27970Orientation.signs box27970_10_gram57_run0 0 0 3 11 (-104663326036355) false = box27970_10_gram57_left := by decide +kernel

private def box27970_10_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram57_run0 0 0 3 11 (-104663326036355) true).map Grid.toRows)
private def box27970_10_gram57_right : Option (Grid 12) := box27970_10_gram57_rightRows.map Grid.ofRows
private theorem box27970_10_gram57_right_eq : splitChild? row27970Orientation.signs box27970_10_gram57_run0 0 0 3 11 (-104663326036355) true = box27970_10_gram57_right := by decide +kernel

private def box27970_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram57_left.bind (run row27970Orientation.signs 32 0x31606130631063b961b39683608363726072768161b0321063b961b396836372607276b170b1b781768161b02180321063b973b871b461b3607280b170b1b781968176818271803161b021b063b971b48193607270b1b78196817681b28121b091b88193b27161b021b098b391b3b031))).map Grid.toRows)
private def box27970_10_gram58_run0 : Option (Grid 12) := box27970_10_gram58_run0Rows.map Grid.ofRows
private theorem box27970_10_gram58_run0_eq : (box27970_10_gram57_left.bind (run row27970Orientation.signs 32 0x31606130631063b961b39683608363726072768161b0321063b961b396836372607276b170b1b781768161b02180321063b973b871b461b3607280b170b1b781968176818271803161b021b063b971b48193607270b1b78196817681b28121b091b88193b27161b021b098b391b3b031)) = box27970_10_gram58_run0 := by decide +kernel

private def box27970_10_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram58_run0.bind (run row27970Orientation.signs 24 0x31606130631063b961b39683608363726072768161b0321063b961b396836372607276b170b1b781768161b021803210))).map Grid.toRows)
private def box27970_10_gram58_run32 : Option (Grid 12) := box27970_10_gram58_run32Rows.map Grid.ofRows
private theorem box27970_10_gram58_run32_eq : (box27970_10_gram58_run0.bind (run row27970Orientation.signs 24 0x31606130631063b961b39683608363726072768161b0321063b961b396836372607276b170b1b781768161b021803210)) = box27970_10_gram58_run32 := by decide +kernel

private theorem box27970_10_gram58_run : box27970_10_gram57_left.bind (run row27970Orientation.signs 56 0x31606130631063b961b39683608363726072768161b0321063b961b396836372607276b170b1b781768161b02180321063b973b871b461b3607280b170b1b781968176818271803161b021b063b971b48193607270b1b78196817681b28121b091b88193b27161b021b098b391b3b031) = box27970_10_gram58_run32 :=
  run_from_eq row27970Orientation.signs 32 24 0x31606130631063b961b39683608363726072768161b0321063b961b396836372607276b170b1b781768161b02180321063b973b871b461b3607280b170b1b781968176818271803161b021b063b971b48193607270b1b78196817681b28121b091b88193b27161b021b098b391b3b031 box27970_10_gram58_run0_eq (box27970_10_gram58_run32_eq)

def box27970_10_gram58 : Tree 12 := .close 56 0x31606130631063b961b39683608363726072768161b0321063b961b396836372607276b170b1b781768161b02180321063b973b871b461b3607280b170b1b781968176818271803161b021b063b971b48193607270b1b78196817681b28121b091b88193b27161b021b098b391b3b031
private theorem box27970_10_gram58_checked : box27970_10_gram58.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram57_left = true :=
  Tree.checkToFrom_close_eq box27970_10_gram58_run (by decide +kernel)

private def box27970_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram57_right.bind (run row27970Orientation.signs 32 0x63727362763232b17681b26176212180321063b961b3968380636372607276b176816081827161b0218063b961b396836372607276b170b1b7817681827161b02180321063b971b496836372607276b170b1b7817681827161b021b0321063b973b871b4b453607243b180b170b1b78196817681b281803121b0b21061b871b48193b781b27161b021b0b21071b498b391b3b45343b1b031))).map Grid.toRows)
private def box27970_10_gram59_run0 : Option (Grid 12) := box27970_10_gram59_run0Rows.map Grid.ofRows
private theorem box27970_10_gram59_run0_eq : (box27970_10_gram57_right.bind (run row27970Orientation.signs 32 0x63727362763232b17681b26176212180321063b961b3968380636372607276b176816081827161b0218063b961b396836372607276b170b1b7817681827161b02180321063b971b496836372607276b170b1b7817681827161b021b0321063b973b871b4b453607243b180b170b1b78196817681b281803121b0b21061b871b48193b781b27161b021b0b21071b498b391b3b45343b1b031)) = box27970_10_gram59_run0 := by decide +kernel

private def box27970_10_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram59_run0.bind (run row27970Orientation.signs 32 0x63727362763232b17681b26176212180321063b961b3968380636372607276b176816081827161b0218063b961b396836372607276b170b1b7817681827161b02180321063b971b496836372607276b170b1b78176818271))).map Grid.toRows)
private def box27970_10_gram59_run32 : Option (Grid 12) := box27970_10_gram59_run32Rows.map Grid.ofRows
private theorem box27970_10_gram59_run32_eq : (box27970_10_gram59_run0.bind (run row27970Orientation.signs 32 0x63727362763232b17681b26176212180321063b961b3968380636372607276b176816081827161b0218063b961b396836372607276b170b1b7817681827161b02180321063b971b496836372607276b170b1b78176818271)) = box27970_10_gram59_run32 := by decide +kernel

private def box27970_10_gram59_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram59_run32.bind (run row27970Orientation.signs 12 0x63727362763232b17681b26176212180321063b961b39683))).map Grid.toRows)
private def box27970_10_gram59_run64 : Option (Grid 12) := box27970_10_gram59_run64Rows.map Grid.ofRows
private theorem box27970_10_gram59_run64_eq : (box27970_10_gram59_run32.bind (run row27970Orientation.signs 12 0x63727362763232b17681b26176212180321063b961b39683)) = box27970_10_gram59_run64 := by decide +kernel

private theorem box27970_10_gram59_run : box27970_10_gram57_right.bind (run row27970Orientation.signs 76 0x63727362763232b17681b26176212180321063b961b3968380636372607276b176816081827161b0218063b961b396836372607276b170b1b7817681827161b02180321063b971b496836372607276b170b1b7817681827161b021b0321063b973b871b4b453607243b180b170b1b78196817681b281803121b0b21061b871b48193b781b27161b021b0b21071b498b391b3b45343b1b031) = box27970_10_gram59_run64 :=
  run_from_eq row27970Orientation.signs 32 44 0x63727362763232b17681b26176212180321063b961b3968380636372607276b176816081827161b0218063b961b396836372607276b170b1b7817681827161b02180321063b971b496836372607276b170b1b7817681827161b021b0321063b973b871b4b453607243b180b170b1b78196817681b281803121b0b21061b871b48193b781b27161b021b0b21071b498b391b3b45343b1b031 box27970_10_gram59_run0_eq (run_from_eq row27970Orientation.signs 32 12 0x63727362763232b17681b26176212180321063b961b3968380636372607276b176816081827161b0218063b961b396836372607276b170b1b7817681827161b02180321063b971b496836372607276b170b1b78176818271 box27970_10_gram59_run32_eq (box27970_10_gram59_run64_eq))

def box27970_10_gram59 : Tree 12 := .close 76 0x63727362763232b17681b26176212180321063b961b3968380636372607276b176816081827161b0218063b961b396836372607276b170b1b7817681827161b02180321063b971b496836372607276b170b1b7817681827161b021b0321063b973b871b4b453607243b180b170b1b78196817681b281803121b0b21061b871b48193b781b27161b021b0b21071b498b391b3b45343b1b031
private theorem box27970_10_gram59_checked : box27970_10_gram59.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram57_right = true :=
  Tree.checkToFrom_close_eq box27970_10_gram59_run (by decide +kernel)

def box27970_10_gram57 : Tree 12 := .split 10 0x438184b1b781819361b891b3b21091b8b451b031 3 11 (-104663326036355) box27970_10_gram58 box27970_10_gram59
private theorem box27970_10_gram57_checked : box27970_10_gram57.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram56_left = true :=
  Tree.checkToFrom_split_eq box27970_10_gram57_run box27970_10_gram57_left_eq box27970_10_gram57_right_eq box27970_10_gram58_checked box27970_10_gram59_checked

private def box27970_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram56_right.bind (run row27970Orientation.signs 8 0x40b1b04343b143b891b881b3b451b031))).map Grid.toRows)
private def box27970_10_gram60_run0 : Option (Grid 12) := box27970_10_gram60_run0Rows.map Grid.ofRows
private theorem box27970_10_gram60_run0_eq : (box27970_10_gram56_right.bind (run row27970Orientation.signs 8 0x40b1b04343b143b891b881b3b451b031)) = box27970_10_gram60_run0 := by decide +kernel

private theorem box27970_10_gram60_run : box27970_10_gram56_right.bind (run row27970Orientation.signs 8 0x40b1b04343b143b891b881b3b451b031) = box27970_10_gram60_run0 :=
  box27970_10_gram60_run0_eq

private def box27970_10_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram60_run0 0 0 3 11 (-104663326036355) false).map Grid.toRows)
private def box27970_10_gram60_left : Option (Grid 12) := box27970_10_gram60_leftRows.map Grid.ofRows
private theorem box27970_10_gram60_left_eq : splitChild? row27970Orientation.signs box27970_10_gram60_run0 0 0 3 11 (-104663326036355) false = box27970_10_gram60_left := by decide +kernel

private def box27970_10_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram60_run0 0 0 3 11 (-104663326036355) true).map Grid.toRows)
private def box27970_10_gram60_right : Option (Grid 12) := box27970_10_gram60_rightRows.map Grid.ofRows
private theorem box27970_10_gram60_right_eq : splitChild? row27970Orientation.signs box27970_10_gram60_run0 0 0 3 11 (-104663326036355) true = box27970_10_gram60_right := by decide +kernel

private def box27970_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram60_left.bind (run row27970Orientation.signs 15 0x71b4b78171b4b78171b4b781819391b361b363b991b896b461b498b394b3))).map Grid.toRows)
private def box27970_10_gram61_run0 : Option (Grid 12) := box27970_10_gram61_run0Rows.map Grid.ofRows
private theorem box27970_10_gram61_run0_eq : (box27970_10_gram60_left.bind (run row27970Orientation.signs 15 0x71b4b78171b4b78171b4b781819391b361b363b991b896b461b498b394b3)) = box27970_10_gram61_run0 := by decide +kernel

private theorem box27970_10_gram61_run : box27970_10_gram60_left.bind (run row27970Orientation.signs 15 0x71b4b78171b4b78171b4b781819391b361b363b991b896b461b498b394b3) = box27970_10_gram61_run0 :=
  box27970_10_gram61_run0_eq

private def box27970_10_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram61_run0 0 0 1 11 (57824868911364) false).map Grid.toRows)
private def box27970_10_gram61_left : Option (Grid 12) := box27970_10_gram61_leftRows.map Grid.ofRows
private theorem box27970_10_gram61_left_eq : splitChild? row27970Orientation.signs box27970_10_gram61_run0 0 0 1 11 (57824868911364) false = box27970_10_gram61_left := by decide +kernel

private def box27970_10_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram61_run0 0 0 1 11 (57824868911364) true).map Grid.toRows)
private def box27970_10_gram61_right : Option (Grid 12) := box27970_10_gram61_rightRows.map Grid.ofRows
private theorem box27970_10_gram61_right_eq : splitChild? row27970Orientation.signs box27970_10_gram61_run0 0 0 1 11 (57824868911364) true = box27970_10_gram61_right := by decide +kernel

private def box27970_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram61_left.bind (run row27970Orientation.signs 19 0x40a9a0b6a09595b394b39083ba43607276b153b143b180b170b160b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_10_gram62_run0 : Option (Grid 12) := box27970_10_gram62_run0Rows.map Grid.ofRows
private theorem box27970_10_gram62_run0_eq : (box27970_10_gram61_left.bind (run row27970Orientation.signs 19 0x40a9a0b6a09595b394b39083ba43607276b153b143b180b170b160b150b140b1b781b451b031)) = box27970_10_gram62_run0 := by decide +kernel

private theorem box27970_10_gram62_run : box27970_10_gram61_left.bind (run row27970Orientation.signs 19 0x40a9a0b6a09595b394b39083ba43607276b153b143b180b170b160b150b140b1b781b451b031) = box27970_10_gram62_run0 :=
  box27970_10_gram62_run0_eq

def box27970_10_gram62 : Tree 12 := .close 19 0x40a9a0b6a09595b394b39083ba43607276b153b143b180b170b160b150b140b1b781b451b031
private theorem box27970_10_gram62_checked : box27970_10_gram62.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram61_left = true :=
  Tree.checkToFrom_close_eq box27970_10_gram62_run (by decide +kernel)

private def box27970_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram61_right.bind (run row27970Orientation.signs 18 0x40a9a0b6a09595b394b39083ba43607276b153b143b180b170b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_10_gram63_run0 : Option (Grid 12) := box27970_10_gram63_run0Rows.map Grid.ofRows
private theorem box27970_10_gram63_run0_eq : (box27970_10_gram61_right.bind (run row27970Orientation.signs 18 0x40a9a0b6a09595b394b39083ba43607276b153b143b180b170b150b140b1b781b451b031)) = box27970_10_gram63_run0 := by decide +kernel

private theorem box27970_10_gram63_run : box27970_10_gram61_right.bind (run row27970Orientation.signs 18 0x40a9a0b6a09595b394b39083ba43607276b153b143b180b170b150b140b1b781b451b031) = box27970_10_gram63_run0 :=
  box27970_10_gram63_run0_eq

def box27970_10_gram63 : Tree 12 := .close 18 0x40a9a0b6a09595b394b39083ba43607276b153b143b180b170b150b140b1b781b451b031
private theorem box27970_10_gram63_checked : box27970_10_gram63.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram61_right = true :=
  Tree.checkToFrom_close_eq box27970_10_gram63_run (by decide +kernel)

def box27970_10_gram61 : Tree 12 := .split 15 0x71b4b78171b4b78171b4b781819391b361b363b991b896b461b498b394b3 1 11 (57824868911364) box27970_10_gram62 box27970_10_gram63
private theorem box27970_10_gram61_checked : box27970_10_gram61.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram60_left = true :=
  Tree.checkToFrom_split_eq box27970_10_gram61_run box27970_10_gram61_left_eq box27970_10_gram61_right_eq box27970_10_gram62_checked box27970_10_gram63_checked

private def box27970_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram60_right.bind (run row27970Orientation.signs 32 0x70627681613063b960a9a0b696836372607270b1b781768161b071b4607276b170b1b78161b073b871b4a04360b1b7813210a09571b461b3ba938193a093ba43b781903161b021b063b9a39596b498b395b394b391b381b353b143b1b031))).map Grid.toRows)
private def box27970_10_gram64_run0 : Option (Grid 12) := box27970_10_gram64_run0Rows.map Grid.ofRows
private theorem box27970_10_gram64_run0_eq : (box27970_10_gram60_right.bind (run row27970Orientation.signs 32 0x70627681613063b960a9a0b696836372607270b1b781768161b071b4607276b170b1b78161b073b871b4a04360b1b7813210a09571b461b3ba938193a093ba43b781903161b021b063b9a39596b498b395b394b391b381b353b143b1b031)) = box27970_10_gram64_run0 := by decide +kernel

private def box27970_10_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram64_run0.bind (run row27970Orientation.signs 15 0x70627681613063b960a9a0b696836372607270b1b781768161b071b46072))).map Grid.toRows)
private def box27970_10_gram64_run32 : Option (Grid 12) := box27970_10_gram64_run32Rows.map Grid.ofRows
private theorem box27970_10_gram64_run32_eq : (box27970_10_gram64_run0.bind (run row27970Orientation.signs 15 0x70627681613063b960a9a0b696836372607270b1b781768161b071b46072)) = box27970_10_gram64_run32 := by decide +kernel

private theorem box27970_10_gram64_run : box27970_10_gram60_right.bind (run row27970Orientation.signs 47 0x70627681613063b960a9a0b696836372607270b1b781768161b071b4607276b170b1b78161b073b871b4a04360b1b7813210a09571b461b3ba938193a093ba43b781903161b021b063b9a39596b498b395b394b391b381b353b143b1b031) = box27970_10_gram64_run32 :=
  run_from_eq row27970Orientation.signs 32 15 0x70627681613063b960a9a0b696836372607270b1b781768161b071b4607276b170b1b78161b073b871b4a04360b1b7813210a09571b461b3ba938193a093ba43b781903161b021b063b9a39596b498b395b394b391b381b353b143b1b031 box27970_10_gram64_run0_eq (box27970_10_gram64_run32_eq)

def box27970_10_gram64 : Tree 12 := .close 47 0x70627681613063b960a9a0b696836372607270b1b781768161b071b4607276b170b1b78161b073b871b4a04360b1b7813210a09571b461b3ba938193a093ba43b781903161b021b063b9a39596b498b395b394b391b381b353b143b1b031
private theorem box27970_10_gram64_checked : box27970_10_gram64.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram60_right = true :=
  Tree.checkToFrom_close_eq box27970_10_gram64_run (by decide +kernel)

def box27970_10_gram60 : Tree 12 := .split 8 0x40b1b04343b143b891b881b3b451b031 3 11 (-104663326036355) box27970_10_gram61 box27970_10_gram64
private theorem box27970_10_gram60_checked : box27970_10_gram60.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram56_right = true :=
  Tree.checkToFrom_split_eq box27970_10_gram60_run box27970_10_gram60_left_eq box27970_10_gram60_right_eq box27970_10_gram61_checked box27970_10_gram64_checked

def box27970_10_gram56 : Tree 12 := .split 1 0x98b3 1 11 (46685152228993) box27970_10_gram57 box27970_10_gram60
private theorem box27970_10_gram56_checked : box27970_10_gram56.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram55_left = true :=
  Tree.checkToFrom_split_eq box27970_10_gram56_run box27970_10_gram56_left_eq box27970_10_gram56_right_eq box27970_10_gram57_checked box27970_10_gram60_checked

private def box27970_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram55_right.bind (run row27970Orientation.signs 2 0x98b3b093))).map Grid.toRows)
private def box27970_10_gram65_run0 : Option (Grid 12) := box27970_10_gram65_run0Rows.map Grid.ofRows
private theorem box27970_10_gram65_run0_eq : (box27970_10_gram55_right.bind (run row27970Orientation.signs 2 0x98b3b093)) = box27970_10_gram65_run0 := by decide +kernel

private theorem box27970_10_gram65_run : box27970_10_gram55_right.bind (run row27970Orientation.signs 2 0x98b3b093) = box27970_10_gram65_run0 :=
  box27970_10_gram65_run0_eq

private def box27970_10_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram65_run0 0 0 1 11 (46685152228993) false).map Grid.toRows)
private def box27970_10_gram65_left : Option (Grid 12) := box27970_10_gram65_leftRows.map Grid.ofRows
private theorem box27970_10_gram65_left_eq : splitChild? row27970Orientation.signs box27970_10_gram65_run0 0 0 1 11 (46685152228993) false = box27970_10_gram65_left := by decide +kernel

private def box27970_10_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram65_run0 0 0 1 11 (46685152228993) true).map Grid.toRows)
private def box27970_10_gram65_right : Option (Grid 12) := box27970_10_gram65_rightRows.map Grid.ofRows
private theorem box27970_10_gram65_right_eq : splitChild? row27970Orientation.signs box27970_10_gram65_run0 0 0 1 11 (46685152228993) true = box27970_10_gram65_right := by decide +kernel

private def box27970_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram65_left.bind (run row27970Orientation.signs 17 0x71b4b781b27121b0b21071b4b453b781819343b191b3437191b873b1b781b451b031))).map Grid.toRows)
private def box27970_10_gram66_run0 : Option (Grid 12) := box27970_10_gram66_run0Rows.map Grid.ofRows
private theorem box27970_10_gram66_run0_eq : (box27970_10_gram65_left.bind (run row27970Orientation.signs 17 0x71b4b781b27121b0b21071b4b453b781819343b191b3437191b873b1b781b451b031)) = box27970_10_gram66_run0 := by decide +kernel

private theorem box27970_10_gram66_run : box27970_10_gram65_left.bind (run row27970Orientation.signs 17 0x71b4b781b27121b0b21071b4b453b781819343b191b3437191b873b1b781b451b031) = box27970_10_gram66_run0 :=
  box27970_10_gram66_run0_eq

private def box27970_10_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram66_run0 0 0 3 11 (-81732581130039) false).map Grid.toRows)
private def box27970_10_gram66_left : Option (Grid 12) := box27970_10_gram66_leftRows.map Grid.ofRows
private theorem box27970_10_gram66_left_eq : splitChild? row27970Orientation.signs box27970_10_gram66_run0 0 0 3 11 (-81732581130039) false = box27970_10_gram66_left := by decide +kernel

private def box27970_10_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram66_run0 0 0 3 11 (-81732581130039) true).map Grid.toRows)
private def box27970_10_gram66_right : Option (Grid 12) := box27970_10_gram66_rightRows.map Grid.ofRows
private theorem box27970_10_gram66_right_eq : splitChild? row27970Orientation.signs box27970_10_gram66_run0 0 0 3 11 (-81732581130039) true = box27970_10_gram66_right := by decide +kernel

private def box27970_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram66_left.bind (run row27970Orientation.signs 32 0x32b6b263637232b17681b2617621321063b961b396836182637261722180b210321063b971b49683637276b132b1b7817681b271827161b02180321063b971b4607270b1b7817681827161b0218096b471b494b3b453607243b180b170b1b7817681827121b0b21061b871b48193b45343b1b781b27161b021b073b871b498b391b381b3b453b271b03121b0b210))).map Grid.toRows)
private def box27970_10_gram67_run0 : Option (Grid 12) := box27970_10_gram67_run0Rows.map Grid.ofRows
private theorem box27970_10_gram67_run0_eq : (box27970_10_gram66_left.bind (run row27970Orientation.signs 32 0x32b6b263637232b17681b2617621321063b961b396836182637261722180b210321063b971b49683637276b132b1b7817681b271827161b02180321063b971b4607270b1b7817681827161b0218096b471b494b3b453607243b180b170b1b7817681827121b0b21061b871b48193b45343b1b781b27161b021b073b871b498b391b381b3b453b271b03121b0b210)) = box27970_10_gram67_run0 := by decide +kernel

private def box27970_10_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram67_run0.bind (run row27970Orientation.signs 32 0x32b6b263637232b17681b2617621321063b961b396836182637261722180b210321063b971b49683637276b132b1b7817681b271827161b02180321063b971b4607270b1b7817681827161b02180))).map Grid.toRows)
private def box27970_10_gram67_run32 : Option (Grid 12) := box27970_10_gram67_run32Rows.map Grid.ofRows
private theorem box27970_10_gram67_run32_eq : (box27970_10_gram67_run0.bind (run row27970Orientation.signs 32 0x32b6b263637232b17681b2617621321063b961b396836182637261722180b210321063b971b49683637276b132b1b7817681b271827161b02180321063b971b4607270b1b7817681827161b02180)) = box27970_10_gram67_run32 := by decide +kernel

private def box27970_10_gram67_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram67_run32.bind (run row27970Orientation.signs 7 0x32b6b263637232b17681b2617621))).map Grid.toRows)
private def box27970_10_gram67_run64 : Option (Grid 12) := box27970_10_gram67_run64Rows.map Grid.ofRows
private theorem box27970_10_gram67_run64_eq : (box27970_10_gram67_run32.bind (run row27970Orientation.signs 7 0x32b6b263637232b17681b2617621)) = box27970_10_gram67_run64 := by decide +kernel

private theorem box27970_10_gram67_run : box27970_10_gram66_left.bind (run row27970Orientation.signs 71 0x32b6b263637232b17681b2617621321063b961b396836182637261722180b210321063b971b49683637276b132b1b7817681b271827161b02180321063b971b4607270b1b7817681827161b0218096b471b494b3b453607243b180b170b1b7817681827121b0b21061b871b48193b45343b1b781b27161b021b073b871b498b391b381b3b453b271b03121b0b210) = box27970_10_gram67_run64 :=
  run_from_eq row27970Orientation.signs 32 39 0x32b6b263637232b17681b2617621321063b961b396836182637261722180b210321063b971b49683637276b132b1b7817681b271827161b02180321063b971b4607270b1b7817681827161b0218096b471b494b3b453607243b180b170b1b7817681827121b0b21061b871b48193b45343b1b781b27161b021b073b871b498b391b381b3b453b271b03121b0b210 box27970_10_gram67_run0_eq (run_from_eq row27970Orientation.signs 32 7 0x32b6b263637232b17681b2617621321063b961b396836182637261722180b210321063b971b49683637276b132b1b7817681b271827161b02180321063b971b4607270b1b7817681827161b02180 box27970_10_gram67_run32_eq (box27970_10_gram67_run64_eq))

def box27970_10_gram67 : Tree 12 := .close 71 0x32b6b263637232b17681b2617621321063b961b396836182637261722180b210321063b971b49683637276b132b1b7817681b271827161b02180321063b971b4607270b1b7817681827161b0218096b471b494b3b453607243b180b170b1b7817681827121b0b21061b871b48193b45343b1b781b27161b021b073b871b498b391b381b3b453b271b03121b0b210
private theorem box27970_10_gram67_checked : box27970_10_gram67.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram66_left = true :=
  Tree.checkToFrom_close_eq box27970_10_gram67_run (by decide +kernel)

private def box27970_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram66_right.bind (run row27970Orientation.signs 32 0x216361826372736263b132b17681b26176212130321063b932b6968361826372617232b176818271b2612130b210321071b461b3637276b173b132b1b7817681b26161b02180b210321071b46072b781768170818271218071b480b1b78182712130321071b461b38193b45343b132b1b781b27161b021b0b21063b871b491b381b3b45353b143b1b781b271b03121b0b210))).map Grid.toRows)
private def box27970_10_gram68_run0 : Option (Grid 12) := box27970_10_gram68_run0Rows.map Grid.ofRows
private theorem box27970_10_gram68_run0_eq : (box27970_10_gram66_right.bind (run row27970Orientation.signs 32 0x216361826372736263b132b17681b26176212130321063b932b6968361826372617232b176818271b2612130b210321071b461b3637276b173b132b1b7817681b26161b02180b210321071b46072b781768170818271218071b480b1b78182712130321071b461b38193b45343b132b1b781b27161b021b0b21063b871b491b381b3b45353b143b1b781b271b03121b0b210)) = box27970_10_gram68_run0 := by decide +kernel

private def box27970_10_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram68_run0.bind (run row27970Orientation.signs 32 0x216361826372736263b132b17681b26176212130321063b932b6968361826372617232b176818271b2612130b210321071b461b3637276b173b132b1b7817681b26161b02180b210321071b46072b7817681))).map Grid.toRows)
private def box27970_10_gram68_run32 : Option (Grid 12) := box27970_10_gram68_run32Rows.map Grid.ofRows
private theorem box27970_10_gram68_run32_eq : (box27970_10_gram68_run0.bind (run row27970Orientation.signs 32 0x216361826372736263b132b17681b26176212130321063b932b6968361826372617232b176818271b2612130b210321071b461b3637276b173b132b1b7817681b26161b02180b210321071b46072b7817681)) = box27970_10_gram68_run32 := by decide +kernel

private def box27970_10_gram68_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram68_run32.bind (run row27970Orientation.signs 9 0x216361826372736263b132b17681b2617621))).map Grid.toRows)
private def box27970_10_gram68_run64 : Option (Grid 12) := box27970_10_gram68_run64Rows.map Grid.ofRows
private theorem box27970_10_gram68_run64_eq : (box27970_10_gram68_run32.bind (run row27970Orientation.signs 9 0x216361826372736263b132b17681b2617621)) = box27970_10_gram68_run64 := by decide +kernel

private theorem box27970_10_gram68_run : box27970_10_gram66_right.bind (run row27970Orientation.signs 73 0x216361826372736263b132b17681b26176212130321063b932b6968361826372617232b176818271b2612130b210321071b461b3637276b173b132b1b7817681b26161b02180b210321071b46072b781768170818271218071b480b1b78182712130321071b461b38193b45343b132b1b781b27161b021b0b21063b871b491b381b3b45353b143b1b781b271b03121b0b210) = box27970_10_gram68_run64 :=
  run_from_eq row27970Orientation.signs 32 41 0x216361826372736263b132b17681b26176212130321063b932b6968361826372617232b176818271b2612130b210321071b461b3637276b173b132b1b7817681b26161b02180b210321071b46072b781768170818271218071b480b1b78182712130321071b461b38193b45343b132b1b781b27161b021b0b21063b871b491b381b3b45353b143b1b781b271b03121b0b210 box27970_10_gram68_run0_eq (run_from_eq row27970Orientation.signs 32 9 0x216361826372736263b132b17681b26176212130321063b932b6968361826372617232b176818271b2612130b210321071b461b3637276b173b132b1b7817681b26161b02180b210321071b46072b7817681 box27970_10_gram68_run32_eq (box27970_10_gram68_run64_eq))

def box27970_10_gram68 : Tree 12 := .close 73 0x216361826372736263b132b17681b26176212130321063b932b6968361826372617232b176818271b2612130b210321071b461b3637276b173b132b1b7817681b26161b02180b210321071b46072b781768170818271218071b480b1b78182712130321071b461b38193b45343b132b1b781b27161b021b0b21063b871b491b381b3b45353b143b1b781b271b03121b0b210
private theorem box27970_10_gram68_checked : box27970_10_gram68.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram66_right = true :=
  Tree.checkToFrom_close_eq box27970_10_gram68_run (by decide +kernel)

def box27970_10_gram66 : Tree 12 := .split 17 0x71b4b781b27121b0b21071b4b453b781819343b191b3437191b873b1b781b451b031 3 11 (-81732581130039) box27970_10_gram67 box27970_10_gram68
private theorem box27970_10_gram66_checked : box27970_10_gram66.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram65_left = true :=
  Tree.checkToFrom_split_eq box27970_10_gram66_run box27970_10_gram66_left_eq box27970_10_gram66_right_eq box27970_10_gram67_checked box27970_10_gram68_checked

private def box27970_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram65_right.bind (run row27970Orientation.signs 13 0x82b18193321091b321b0b21091b875b4b27481b3b781b451b031))).map Grid.toRows)
private def box27970_10_gram69_run0 : Option (Grid 12) := box27970_10_gram69_run0Rows.map Grid.ofRows
private theorem box27970_10_gram69_run0_eq : (box27970_10_gram65_right.bind (run row27970Orientation.signs 13 0x82b18193321091b321b0b21091b875b4b27481b3b781b451b031)) = box27970_10_gram69_run0 := by decide +kernel

private theorem box27970_10_gram69_run : box27970_10_gram65_right.bind (run row27970Orientation.signs 13 0x82b18193321091b321b0b21091b875b4b27481b3b781b451b031) = box27970_10_gram69_run0 :=
  box27970_10_gram69_run0_eq

private def box27970_10_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram69_run0 0 0 3 11 (-81732581130039) false).map Grid.toRows)
private def box27970_10_gram69_left : Option (Grid 12) := box27970_10_gram69_leftRows.map Grid.ofRows
private theorem box27970_10_gram69_left_eq : splitChild? row27970Orientation.signs box27970_10_gram69_run0 0 0 3 11 (-81732581130039) false = box27970_10_gram69_left := by decide +kernel

private def box27970_10_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram69_run0 0 0 3 11 (-81732581130039) true).map Grid.toRows)
private def box27970_10_gram69_right : Option (Grid 12) := box27970_10_gram69_rightRows.map Grid.ofRows
private theorem box27970_10_gram69_right_eq : splitChild? row27970Orientation.signs box27970_10_gram69_run0 0 0 3 11 (-81732581130039) true = box27970_10_gram69_right := by decide +kernel

private def box27970_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram69_left.bind (run row27970Orientation.signs 32 0x8162827161b02130321032b992b6b2a696839283a2536372607276b132b17681b281827152b061b021b03210a3b9b2a671b4a253ba43607270b1b7817681527161b021b0a3b973b8b2a671b4a253ba4375b1b78152713210a3b961b871b48193ba43b78121b0521063b9a39596b498b395b391b381b375b153b143b150b1b781b031))).map Grid.toRows)
private def box27970_10_gram70_run0 : Option (Grid 12) := box27970_10_gram70_run0Rows.map Grid.ofRows
private theorem box27970_10_gram70_run0_eq : (box27970_10_gram69_left.bind (run row27970Orientation.signs 32 0x8162827161b02130321032b992b6b2a696839283a2536372607276b132b17681b281827152b061b021b03210a3b9b2a671b4a253ba43607270b1b7817681527161b021b0a3b973b8b2a671b4a253ba4375b1b78152713210a3b961b871b48193ba43b78121b0521063b9a39596b498b395b391b381b375b153b143b150b1b781b031)) = box27970_10_gram70_run0 := by decide +kernel

private def box27970_10_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram70_run0.bind (run row27970Orientation.signs 32 0x8162827161b02130321032b992b6b2a696839283a2536372607276b132b17681b281827152b061b021b03210a3b9b2a671b4a253ba43607270b1b7817681527161b0))).map Grid.toRows)
private def box27970_10_gram70_run32 : Option (Grid 12) := box27970_10_gram70_run32Rows.map Grid.ofRows
private theorem box27970_10_gram70_run32_eq : (box27970_10_gram70_run0.bind (run row27970Orientation.signs 32 0x8162827161b02130321032b992b6b2a696839283a2536372607276b132b17681b281827152b061b021b03210a3b9b2a671b4a253ba43607270b1b7817681527161b0)) = box27970_10_gram70_run32 := by decide +kernel

private def box27970_10_gram70_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram70_run32.bind (run row27970Orientation.signs 1 0x8162))).map Grid.toRows)
private def box27970_10_gram70_run64 : Option (Grid 12) := box27970_10_gram70_run64Rows.map Grid.ofRows
private theorem box27970_10_gram70_run64_eq : (box27970_10_gram70_run32.bind (run row27970Orientation.signs 1 0x8162)) = box27970_10_gram70_run64 := by decide +kernel

private theorem box27970_10_gram70_run : box27970_10_gram69_left.bind (run row27970Orientation.signs 65 0x8162827161b02130321032b992b6b2a696839283a2536372607276b132b17681b281827152b061b021b03210a3b9b2a671b4a253ba43607270b1b7817681527161b021b0a3b973b8b2a671b4a253ba4375b1b78152713210a3b961b871b48193ba43b78121b0521063b9a39596b498b395b391b381b375b153b143b150b1b781b031) = box27970_10_gram70_run64 :=
  run_from_eq row27970Orientation.signs 32 33 0x8162827161b02130321032b992b6b2a696839283a2536372607276b132b17681b281827152b061b021b03210a3b9b2a671b4a253ba43607270b1b7817681527161b021b0a3b973b8b2a671b4a253ba4375b1b78152713210a3b961b871b48193ba43b78121b0521063b9a39596b498b395b391b381b375b153b143b150b1b781b031 box27970_10_gram70_run0_eq (run_from_eq row27970Orientation.signs 32 1 0x8162827161b02130321032b992b6b2a696839283a2536372607276b132b17681b281827152b061b021b03210a3b9b2a671b4a253ba43607270b1b7817681527161b0 box27970_10_gram70_run32_eq (box27970_10_gram70_run64_eq))

def box27970_10_gram70 : Tree 12 := .close 65 0x8162827161b02130321032b992b6b2a696839283a2536372607276b132b17681b281827152b061b021b03210a3b9b2a671b4a253ba43607270b1b7817681527161b021b0a3b973b8b2a671b4a253ba4375b1b78152713210a3b961b871b48193ba43b78121b0521063b9a39596b498b395b391b381b375b153b143b150b1b781b031
private theorem box27970_10_gram70_checked : box27970_10_gram70.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram69_left = true :=
  Tree.checkToFrom_close_eq box27970_10_gram70_run (by decide +kernel)

private def box27970_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram69_right.bind (run row27970Orientation.signs 32 0x21b552b321b352a3b263a352635232b152903210a3b992b6b2a665b352a39683a253ba43637276b132b176815271923121b03210a3b973b8a2b6b2a671b4a253ba4375b1b781527121b03210a3b9b2a671b4a253ba4375b165b1b781527161b021b03210a3b971b4b274ba4375b142b1b78121b0a3b961b871b48193ba43b7819031b210521063b8a39591b381b3928353b143b150b18271b031))).map Grid.toRows)
private def box27970_10_gram71_run0 : Option (Grid 12) := box27970_10_gram71_run0Rows.map Grid.ofRows
private theorem box27970_10_gram71_run0_eq : (box27970_10_gram69_right.bind (run row27970Orientation.signs 32 0x21b552b321b352a3b263a352635232b152903210a3b992b6b2a665b352a39683a253ba43637276b132b176815271923121b03210a3b973b8a2b6b2a671b4a253ba4375b1b781527121b03210a3b9b2a671b4a253ba4375b165b1b781527161b021b03210a3b971b4b274ba4375b142b1b78121b0a3b961b871b48193ba43b7819031b210521063b8a39591b381b3928353b143b150b18271b031)) = box27970_10_gram71_run0 := by decide +kernel

private def box27970_10_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram71_run0.bind (run row27970Orientation.signs 32 0x21b552b321b352a3b263a352635232b152903210a3b992b6b2a665b352a39683a253ba43637276b132b176815271923121b03210a3b973b8a2b6b2a671b4a253ba4375b1b781527121b03210a3b9b2a671b4a253ba4375b165b1))).map Grid.toRows)
private def box27970_10_gram71_run32 : Option (Grid 12) := box27970_10_gram71_run32Rows.map Grid.ofRows
private theorem box27970_10_gram71_run32_eq : (box27970_10_gram71_run0.bind (run row27970Orientation.signs 32 0x21b552b321b352a3b263a352635232b152903210a3b992b6b2a665b352a39683a253ba43637276b132b176815271923121b03210a3b973b8a2b6b2a671b4a253ba4375b1b781527121b03210a3b9b2a671b4a253ba4375b165b1)) = box27970_10_gram71_run32 := by decide +kernel

private def box27970_10_gram71_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram71_run32.bind (run row27970Orientation.signs 13 0x21b552b321b352a3b263a352635232b152903210a3b992b6b2a6))).map Grid.toRows)
private def box27970_10_gram71_run64 : Option (Grid 12) := box27970_10_gram71_run64Rows.map Grid.ofRows
private theorem box27970_10_gram71_run64_eq : (box27970_10_gram71_run32.bind (run row27970Orientation.signs 13 0x21b552b321b352a3b263a352635232b152903210a3b992b6b2a6)) = box27970_10_gram71_run64 := by decide +kernel

private theorem box27970_10_gram71_run : box27970_10_gram69_right.bind (run row27970Orientation.signs 77 0x21b552b321b352a3b263a352635232b152903210a3b992b6b2a665b352a39683a253ba43637276b132b176815271923121b03210a3b973b8a2b6b2a671b4a253ba4375b1b781527121b03210a3b9b2a671b4a253ba4375b165b1b781527161b021b03210a3b971b4b274ba4375b142b1b78121b0a3b961b871b48193ba43b7819031b210521063b8a39591b381b3928353b143b150b18271b031) = box27970_10_gram71_run64 :=
  run_from_eq row27970Orientation.signs 32 45 0x21b552b321b352a3b263a352635232b152903210a3b992b6b2a665b352a39683a253ba43637276b132b176815271923121b03210a3b973b8a2b6b2a671b4a253ba4375b1b781527121b03210a3b9b2a671b4a253ba4375b165b1b781527161b021b03210a3b971b4b274ba4375b142b1b78121b0a3b961b871b48193ba43b7819031b210521063b8a39591b381b3928353b143b150b18271b031 box27970_10_gram71_run0_eq (run_from_eq row27970Orientation.signs 32 13 0x21b552b321b352a3b263a352635232b152903210a3b992b6b2a665b352a39683a253ba43637276b132b176815271923121b03210a3b973b8a2b6b2a671b4a253ba4375b1b781527121b03210a3b9b2a671b4a253ba4375b165b1 box27970_10_gram71_run32_eq (box27970_10_gram71_run64_eq))

def box27970_10_gram71 : Tree 12 := .close 77 0x21b552b321b352a3b263a352635232b152903210a3b992b6b2a665b352a39683a253ba43637276b132b176815271923121b03210a3b973b8a2b6b2a671b4a253ba4375b1b781527121b03210a3b9b2a671b4a253ba4375b165b1b781527161b021b03210a3b971b4b274ba4375b142b1b78121b0a3b961b871b48193ba43b7819031b210521063b8a39591b381b3928353b143b150b18271b031
private theorem box27970_10_gram71_checked : box27970_10_gram71.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram69_right = true :=
  Tree.checkToFrom_close_eq box27970_10_gram71_run (by decide +kernel)

def box27970_10_gram69 : Tree 12 := .split 13 0x82b18193321091b321b0b21091b875b4b27481b3b781b451b031 3 11 (-81732581130039) box27970_10_gram70 box27970_10_gram71
private theorem box27970_10_gram69_checked : box27970_10_gram69.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram65_right = true :=
  Tree.checkToFrom_split_eq box27970_10_gram69_run box27970_10_gram69_left_eq box27970_10_gram69_right_eq box27970_10_gram70_checked box27970_10_gram71_checked

def box27970_10_gram65 : Tree 12 := .split 2 0x98b3b093 1 11 (46685152228993) box27970_10_gram66 box27970_10_gram69
private theorem box27970_10_gram65_checked : box27970_10_gram65.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram55_right = true :=
  Tree.checkToFrom_split_eq box27970_10_gram65_run box27970_10_gram65_left_eq box27970_10_gram65_right_eq box27970_10_gram66_checked box27970_10_gram69_checked

def box27970_10_gram55 : Tree 12 := .split 0 0x0 3 11 (-93197953583197) box27970_10_gram56 box27970_10_gram65
theorem box27970_10_gram55_checked : box27970_10_gram55.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram54_left = true :=
  Tree.checkToFrom_split_eq box27970_10_gram55_run box27970_10_gram55_left_eq box27970_10_gram55_right_eq box27970_10_gram56_checked box27970_10_gram65_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
