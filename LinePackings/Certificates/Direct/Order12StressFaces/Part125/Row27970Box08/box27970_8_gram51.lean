module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box08.Bounds

/-! # Gram checks for row 27970 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram50_left.bind (run row27970Orientation.signs 1 0xb781))).map Grid.toRows)
private def box27970_8_gram51_run0 : Option (Grid 12) := box27970_8_gram51_run0Rows.map Grid.ofRows
private theorem box27970_8_gram51_run0_eq : (box27970_8_gram50_left.bind (run row27970Orientation.signs 1 0xb781)) = box27970_8_gram51_run0 := by decide +kernel

private theorem box27970_8_gram51_run : box27970_8_gram50_left.bind (run row27970Orientation.signs 1 0xb781) = box27970_8_gram51_run0 :=
  box27970_8_gram51_run0_eq

private def box27970_8_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram51_run0 0 0 3 11 (-91561698861648) false).map Grid.toRows)
private def box27970_8_gram51_left : Option (Grid 12) := box27970_8_gram51_leftRows.map Grid.ofRows
private theorem box27970_8_gram51_left_eq : splitChild? row27970Orientation.signs box27970_8_gram51_run0 0 0 3 11 (-91561698861648) false = box27970_8_gram51_left := by decide +kernel

private def box27970_8_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram51_run0 0 0 3 11 (-91561698861648) true).map Grid.toRows)
private def box27970_8_gram51_right : Option (Grid 12) := box27970_8_gram51_rightRows.map Grid.ofRows
private theorem box27970_8_gram51_right_eq : splitChild? row27970Orientation.signs box27970_8_gram51_run0 0 0 3 11 (-91561698861648) true = box27970_8_gram51_right := by decide +kernel

private def box27970_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram51_left.bind (run row27970Orientation.signs 2 0x73b898b3))).map Grid.toRows)
private def box27970_8_gram52_run0 : Option (Grid 12) := box27970_8_gram52_run0Rows.map Grid.ofRows
private theorem box27970_8_gram52_run0_eq : (box27970_8_gram51_left.bind (run row27970Orientation.signs 2 0x73b898b3)) = box27970_8_gram52_run0 := by decide +kernel

private theorem box27970_8_gram52_run : box27970_8_gram51_left.bind (run row27970Orientation.signs 2 0x73b898b3) = box27970_8_gram52_run0 :=
  box27970_8_gram52_run0_eq

private def box27970_8_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram52_run0 0 0 1 11 (44999628002056) false).map Grid.toRows)
private def box27970_8_gram52_left : Option (Grid 12) := box27970_8_gram52_leftRows.map Grid.ofRows
private theorem box27970_8_gram52_left_eq : splitChild? row27970Orientation.signs box27970_8_gram52_run0 0 0 1 11 (44999628002056) false = box27970_8_gram52_left := by decide +kernel

private def box27970_8_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram52_run0 0 0 1 11 (44999628002056) true).map Grid.toRows)
private def box27970_8_gram52_right : Option (Grid 12) := box27970_8_gram52_rightRows.map Grid.ofRows
private theorem box27970_8_gram52_right_eq : splitChild? row27970Orientation.signs box27970_8_gram52_run0 0 0 1 11 (44999628002056) true = box27970_8_gram52_right := by decide +kernel

private def box27970_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram52_left.bind (run row27970Orientation.signs 8 0x438184b1b78161b8819391b391b8b451))).map Grid.toRows)
private def box27970_8_gram53_run0 : Option (Grid 12) := box27970_8_gram53_run0Rows.map Grid.ofRows
private theorem box27970_8_gram53_run0_eq : (box27970_8_gram52_left.bind (run row27970Orientation.signs 8 0x438184b1b78161b8819391b391b8b451)) = box27970_8_gram53_run0 := by decide +kernel

private theorem box27970_8_gram53_run : box27970_8_gram52_left.bind (run row27970Orientation.signs 8 0x438184b1b78161b8819391b391b8b451) = box27970_8_gram53_run0 :=
  box27970_8_gram53_run0_eq

private def box27970_8_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram53_run0 0 0 3 11 (-103116809605574) false).map Grid.toRows)
private def box27970_8_gram53_left : Option (Grid 12) := box27970_8_gram53_leftRows.map Grid.ofRows
private theorem box27970_8_gram53_left_eq : splitChild? row27970Orientation.signs box27970_8_gram53_run0 0 0 3 11 (-103116809605574) false = box27970_8_gram53_left := by decide +kernel

private def box27970_8_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram53_run0 0 0 3 11 (-103116809605574) true).map Grid.toRows)
private def box27970_8_gram53_right : Option (Grid 12) := box27970_8_gram53_rightRows.map Grid.ofRows
private theorem box27970_8_gram53_right_eq : splitChild? row27970Orientation.signs box27970_8_gram53_run0 0 0 3 11 (-103116809605574) true = box27970_8_gram53_right := by decide +kernel

private def box27970_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram53_left.bind (run row27970Orientation.signs 32 0x1063607263b17681613063b971b461b36372607276b170b1b78196817681608161b0321063b973b871b461b3607280b170b1b7819681768121b063b98193968161b098b391b3b031))).map Grid.toRows)
private def box27970_8_gram54_run0 : Option (Grid 12) := box27970_8_gram54_run0Rows.map Grid.ofRows
private theorem box27970_8_gram54_run0_eq : (box27970_8_gram53_left.bind (run row27970Orientation.signs 32 0x1063607263b17681613063b971b461b36372607276b170b1b78196817681608161b0321063b973b871b461b3607280b170b1b7819681768121b063b98193968161b098b391b3b031)) = box27970_8_gram54_run0 := by decide +kernel

private def box27970_8_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram54_run0.bind (run row27970Orientation.signs 4 0x1063607263b17681))).map Grid.toRows)
private def box27970_8_gram54_run32 : Option (Grid 12) := box27970_8_gram54_run32Rows.map Grid.ofRows
private theorem box27970_8_gram54_run32_eq : (box27970_8_gram54_run0.bind (run row27970Orientation.signs 4 0x1063607263b17681)) = box27970_8_gram54_run32 := by decide +kernel

private theorem box27970_8_gram54_run : box27970_8_gram53_left.bind (run row27970Orientation.signs 36 0x1063607263b17681613063b971b461b36372607276b170b1b78196817681608161b0321063b973b871b461b3607280b170b1b7819681768121b063b98193968161b098b391b3b031) = box27970_8_gram54_run32 :=
  run_from_eq row27970Orientation.signs 32 4 0x1063607263b17681613063b971b461b36372607276b170b1b78196817681608161b0321063b973b871b461b3607280b170b1b7819681768121b063b98193968161b098b391b3b031 box27970_8_gram54_run0_eq (box27970_8_gram54_run32_eq)

def box27970_8_gram54 : Tree 12 := .close 36 0x1063607263b17681613063b971b461b36372607276b170b1b78196817681608161b0321063b973b871b461b3607280b170b1b7819681768121b063b98193968161b098b391b3b031
private theorem box27970_8_gram54_checked : box27970_8_gram54.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram53_left = true :=
  Tree.checkToFrom_close_eq box27970_8_gram54_run (by decide +kernel)

private def box27970_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram53_right.bind (run row27970Orientation.signs 32 0x603232616031328021806130631063b961b3968380636043607286b163b170b1b7817681827161b0218063b971b464b39683b4536372607270b1b78176818271803161b021b0b210321063b961b896b471b494b38193607276b173b143b170b1b7817681b27161b021b0b21071b498b391b3b45343b180b1b031))).map Grid.toRows)
private def box27970_8_gram55_run0 : Option (Grid 12) := box27970_8_gram55_run0Rows.map Grid.ofRows
private theorem box27970_8_gram55_run0_eq : (box27970_8_gram53_right.bind (run row27970Orientation.signs 32 0x603232616031328021806130631063b961b3968380636043607286b163b170b1b7817681827161b0218063b971b464b39683b4536372607270b1b78176818271803161b021b0b210321063b961b896b471b494b38193607276b173b143b170b1b7817681b27161b021b0b21071b498b391b3b45343b180b1b031)) = box27970_8_gram55_run0 := by decide +kernel

private def box27970_8_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram55_run0.bind (run row27970Orientation.signs 29 0x603232616031328021806130631063b961b3968380636043607286b163b170b1b7817681827161b0218063b971b464b39683b4536372607270b1))).map Grid.toRows)
private def box27970_8_gram55_run32 : Option (Grid 12) := box27970_8_gram55_run32Rows.map Grid.ofRows
private theorem box27970_8_gram55_run32_eq : (box27970_8_gram55_run0.bind (run row27970Orientation.signs 29 0x603232616031328021806130631063b961b3968380636043607286b163b170b1b7817681827161b0218063b971b464b39683b4536372607270b1)) = box27970_8_gram55_run32 := by decide +kernel

private theorem box27970_8_gram55_run : box27970_8_gram53_right.bind (run row27970Orientation.signs 61 0x603232616031328021806130631063b961b3968380636043607286b163b170b1b7817681827161b0218063b971b464b39683b4536372607270b1b78176818271803161b021b0b210321063b961b896b471b494b38193607276b173b143b170b1b7817681b27161b021b0b21071b498b391b3b45343b180b1b031) = box27970_8_gram55_run32 :=
  run_from_eq row27970Orientation.signs 32 29 0x603232616031328021806130631063b961b3968380636043607286b163b170b1b7817681827161b0218063b971b464b39683b4536372607270b1b78176818271803161b021b0b210321063b961b896b471b494b38193607276b173b143b170b1b7817681b27161b021b0b21071b498b391b3b45343b180b1b031 box27970_8_gram55_run0_eq (box27970_8_gram55_run32_eq)

def box27970_8_gram55 : Tree 12 := .close 61 0x603232616031328021806130631063b961b3968380636043607286b163b170b1b7817681827161b0218063b971b464b39683b4536372607270b1b78176818271803161b021b0b210321063b961b896b471b494b38193607276b173b143b170b1b7817681b27161b021b0b21071b498b391b3b45343b180b1b031
private theorem box27970_8_gram55_checked : box27970_8_gram55.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram53_right = true :=
  Tree.checkToFrom_close_eq box27970_8_gram55_run (by decide +kernel)

def box27970_8_gram53 : Tree 12 := .split 8 0x438184b1b78161b8819391b391b8b451 3 11 (-103116809605574) box27970_8_gram54 box27970_8_gram55
private theorem box27970_8_gram53_checked : box27970_8_gram53.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram52_left = true :=
  Tree.checkToFrom_split_eq box27970_8_gram53_run box27970_8_gram53_left_eq box27970_8_gram53_right_eq box27970_8_gram54_checked box27970_8_gram55_checked

private def box27970_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram52_right.bind (run row27970Orientation.signs 9 0xb04343b173b843b891b8b27481b3b781b451))).map Grid.toRows)
private def box27970_8_gram56_run0 : Option (Grid 12) := box27970_8_gram56_run0Rows.map Grid.ofRows
private theorem box27970_8_gram56_run0_eq : (box27970_8_gram52_right.bind (run row27970Orientation.signs 9 0xb04343b173b843b891b8b27481b3b781b451)) = box27970_8_gram56_run0 := by decide +kernel

private theorem box27970_8_gram56_run : box27970_8_gram52_right.bind (run row27970Orientation.signs 9 0xb04343b173b843b891b8b27481b3b781b451) = box27970_8_gram56_run0 :=
  box27970_8_gram56_run0_eq

private def box27970_8_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram56_run0 0 0 3 11 (-103116809605574) false).map Grid.toRows)
private def box27970_8_gram56_left : Option (Grid 12) := box27970_8_gram56_leftRows.map Grid.ofRows
private theorem box27970_8_gram56_left_eq : splitChild? row27970Orientation.signs box27970_8_gram56_run0 0 0 3 11 (-103116809605574) false = box27970_8_gram56_left := by decide +kernel

private def box27970_8_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram56_run0 0 0 3 11 (-103116809605574) true).map Grid.toRows)
private def box27970_8_gram56_right : Option (Grid 12) := box27970_8_gram56_rightRows.map Grid.ofRows
private theorem box27970_8_gram56_right_eq : splitChild? row27970Orientation.signs box27970_8_gram56_run0 0 0 3 11 (-103116809605574) true = box27970_8_gram56_right := by decide +kernel

private def box27970_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram56_left.bind (run row27970Orientation.signs 32 0xa0b6a043607260b1768161b0ba40a3b9a0b6ba93ba43a043607276b170b1b781a3b971b4ba4360b1b781a3b9a09571b461b464b361b38193a093ba43b7819031a3b963b996b498b394b391b381b3ba4343b150b140b1b031))).map Grid.toRows)
private def box27970_8_gram57_run0 : Option (Grid 12) := box27970_8_gram57_run0Rows.map Grid.ofRows
private theorem box27970_8_gram57_run0_eq : (box27970_8_gram56_left.bind (run row27970Orientation.signs 32 0xa0b6a043607260b1768161b0ba40a3b9a0b6ba93ba43a043607276b170b1b781a3b971b4ba4360b1b781a3b9a09571b461b464b361b38193a093ba43b7819031a3b963b996b498b394b391b381b3ba4343b150b140b1b031)) = box27970_8_gram57_run0 := by decide +kernel

private def box27970_8_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram57_run0.bind (run row27970Orientation.signs 12 0xa0b6a043607260b1768161b0ba40a3b9a0b6ba93ba43a043))).map Grid.toRows)
private def box27970_8_gram57_run32 : Option (Grid 12) := box27970_8_gram57_run32Rows.map Grid.ofRows
private theorem box27970_8_gram57_run32_eq : (box27970_8_gram57_run0.bind (run row27970Orientation.signs 12 0xa0b6a043607260b1768161b0ba40a3b9a0b6ba93ba43a043)) = box27970_8_gram57_run32 := by decide +kernel

private theorem box27970_8_gram57_run : box27970_8_gram56_left.bind (run row27970Orientation.signs 44 0xa0b6a043607260b1768161b0ba40a3b9a0b6ba93ba43a043607276b170b1b781a3b971b4ba4360b1b781a3b9a09571b461b464b361b38193a093ba43b7819031a3b963b996b498b394b391b381b3ba4343b150b140b1b031) = box27970_8_gram57_run32 :=
  run_from_eq row27970Orientation.signs 32 12 0xa0b6a043607260b1768161b0ba40a3b9a0b6ba93ba43a043607276b170b1b781a3b971b4ba4360b1b781a3b9a09571b461b464b361b38193a093ba43b7819031a3b963b996b498b394b391b381b3ba4343b150b140b1b031 box27970_8_gram57_run0_eq (box27970_8_gram57_run32_eq)

def box27970_8_gram57 : Tree 12 := .close 44 0xa0b6a043607260b1768161b0ba40a3b9a0b6ba93ba43a043607276b170b1b781a3b971b4ba4360b1b781a3b9a09571b461b464b361b38193a093ba43b7819031a3b963b996b498b394b391b381b3ba4343b150b140b1b031
private theorem box27970_8_gram57_checked : box27970_8_gram57.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram56_left = true :=
  Tree.checkToFrom_close_eq box27970_8_gram57_run (by decide +kernel)

private def box27970_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram56_right.bind (run row27970Orientation.signs 32 0xb06464b364a36372607276b170b1768161b0a3b963b973b471b49683ba436372607276b173b170b160b1b781768161b03210a3b971b464b361b38193ba43b78121b063b9a39596b498b395b394b391b381b353b143b1b031))).map Grid.toRows)
private def box27970_8_gram58_run0 : Option (Grid 12) := box27970_8_gram58_run0Rows.map Grid.ofRows
private theorem box27970_8_gram58_run0_eq : (box27970_8_gram56_right.bind (run row27970Orientation.signs 32 0xb06464b364a36372607276b170b1768161b0a3b963b973b471b49683ba436372607276b173b170b160b1b781768161b03210a3b971b464b361b38193ba43b78121b063b9a39596b498b395b394b391b381b353b143b1b031)) = box27970_8_gram58_run0 := by decide +kernel

private def box27970_8_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram58_run0.bind (run row27970Orientation.signs 12 0xb06464b364a36372607276b170b1768161b0a3b963b973b4))).map Grid.toRows)
private def box27970_8_gram58_run32 : Option (Grid 12) := box27970_8_gram58_run32Rows.map Grid.ofRows
private theorem box27970_8_gram58_run32_eq : (box27970_8_gram58_run0.bind (run row27970Orientation.signs 12 0xb06464b364a36372607276b170b1768161b0a3b963b973b4)) = box27970_8_gram58_run32 := by decide +kernel

private theorem box27970_8_gram58_run : box27970_8_gram56_right.bind (run row27970Orientation.signs 44 0xb06464b364a36372607276b170b1768161b0a3b963b973b471b49683ba436372607276b173b170b160b1b781768161b03210a3b971b464b361b38193ba43b78121b063b9a39596b498b395b394b391b381b353b143b1b031) = box27970_8_gram58_run32 :=
  run_from_eq row27970Orientation.signs 32 12 0xb06464b364a36372607276b170b1768161b0a3b963b973b471b49683ba436372607276b173b170b160b1b781768161b03210a3b971b464b361b38193ba43b78121b063b9a39596b498b395b394b391b381b353b143b1b031 box27970_8_gram58_run0_eq (box27970_8_gram58_run32_eq)

def box27970_8_gram58 : Tree 12 := .close 44 0xb06464b364a36372607276b170b1768161b0a3b963b973b471b49683ba436372607276b173b170b160b1b781768161b03210a3b971b464b361b38193ba43b78121b063b9a39596b498b395b394b391b381b353b143b1b031
private theorem box27970_8_gram58_checked : box27970_8_gram58.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram56_right = true :=
  Tree.checkToFrom_close_eq box27970_8_gram58_run (by decide +kernel)

def box27970_8_gram56 : Tree 12 := .split 9 0xb04343b173b843b891b8b27481b3b781b451 3 11 (-103116809605574) box27970_8_gram57 box27970_8_gram58
private theorem box27970_8_gram56_checked : box27970_8_gram56.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram52_right = true :=
  Tree.checkToFrom_split_eq box27970_8_gram56_run box27970_8_gram56_left_eq box27970_8_gram56_right_eq box27970_8_gram57_checked box27970_8_gram58_checked

def box27970_8_gram52 : Tree 12 := .split 2 0x73b898b3 1 11 (44999628002056) box27970_8_gram53 box27970_8_gram56
private theorem box27970_8_gram52_checked : box27970_8_gram52.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram51_left = true :=
  Tree.checkToFrom_split_eq box27970_8_gram52_run box27970_8_gram52_left_eq box27970_8_gram52_right_eq box27970_8_gram53_checked box27970_8_gram56_checked

private def box27970_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram51_right.bind (run row27970Orientation.signs 6 0x437163b891b898b3b09373b1))).map Grid.toRows)
private def box27970_8_gram59_run0 : Option (Grid 12) := box27970_8_gram59_run0Rows.map Grid.ofRows
private theorem box27970_8_gram59_run0_eq : (box27970_8_gram51_right.bind (run row27970Orientation.signs 6 0x437163b891b898b3b09373b1)) = box27970_8_gram59_run0 := by decide +kernel

private theorem box27970_8_gram59_run : box27970_8_gram51_right.bind (run row27970Orientation.signs 6 0x437163b891b898b3b09373b1) = box27970_8_gram59_run0 :=
  box27970_8_gram59_run0_eq

private def box27970_8_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram59_run0 0 0 1 11 (44999628002056) false).map Grid.toRows)
private def box27970_8_gram59_left : Option (Grid 12) := box27970_8_gram59_leftRows.map Grid.ofRows
private theorem box27970_8_gram59_left_eq : splitChild? row27970Orientation.signs box27970_8_gram59_run0 0 0 1 11 (44999628002056) false = box27970_8_gram59_left := by decide +kernel

private def box27970_8_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram59_run0 0 0 1 11 (44999628002056) true).map Grid.toRows)
private def box27970_8_gram59_right : Option (Grid 12) := box27970_8_gram59_rightRows.map Grid.ofRows
private theorem box27970_8_gram59_right_eq : splitChild? row27970Orientation.signs box27970_8_gram59_run0 0 0 1 11 (44999628002056) true = box27970_8_gram59_right := by decide +kernel

private def box27970_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram59_left.bind (run row27970Orientation.signs 23 0x71b4b781b27121b071b4b781b27171b4b78171b48193b45343b1ba4121b0b21091b3b45391b843b1b781b451b031))).map Grid.toRows)
private def box27970_8_gram60_run0 : Option (Grid 12) := box27970_8_gram60_run0Rows.map Grid.ofRows
private theorem box27970_8_gram60_run0_eq : (box27970_8_gram59_left.bind (run row27970Orientation.signs 23 0x71b4b781b27121b071b4b781b27171b4b78171b48193b45343b1ba4121b0b21091b3b45391b843b1b781b451b031)) = box27970_8_gram60_run0 := by decide +kernel

private theorem box27970_8_gram60_run : box27970_8_gram59_left.bind (run row27970Orientation.signs 23 0x71b4b781b27121b071b4b781b27171b4b78171b48193b45343b1ba4121b0b21091b3b45391b843b1b781b451b031) = box27970_8_gram60_run0 :=
  box27970_8_gram60_run0_eq

private def box27970_8_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram60_run0 0 0 3 11 (-80006588117722) false).map Grid.toRows)
private def box27970_8_gram60_left : Option (Grid 12) := box27970_8_gram60_leftRows.map Grid.ofRows
private theorem box27970_8_gram60_left_eq : splitChild? row27970Orientation.signs box27970_8_gram60_run0 0 0 3 11 (-80006588117722) false = box27970_8_gram60_left := by decide +kernel

private def box27970_8_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram60_run0 0 0 3 11 (-80006588117722) true).map Grid.toRows)
private def box27970_8_gram60_right : Option (Grid 12) := box27970_8_gram60_rightRows.map Grid.ofRows
private theorem box27970_8_gram60_right_eq : splitChild? row27970Orientation.signs box27970_8_gram60_run0 0 0 3 11 (-80006588117722) true = box27970_8_gram60_right := by decide +kernel

private def box27970_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram60_left.bind (run row27970Orientation.signs 32 0xb263637232b17681b271b26176212180321063b971b461b396836182637276b132b1b7817681b27182712180321063b971b496836372617276b132b180b1b7817681b271827161b02180b210321071b48193b453607243b180b170b1b7817681827161b021b0b21073b871b498b391b381b361b3b453b781b271b03121b0b210))).map Grid.toRows)
private def box27970_8_gram61_run0 : Option (Grid 12) := box27970_8_gram61_run0Rows.map Grid.ofRows
private theorem box27970_8_gram61_run0_eq : (box27970_8_gram60_left.bind (run row27970Orientation.signs 32 0xb263637232b17681b271b26176212180321063b971b461b396836182637276b132b1b7817681b27182712180321063b971b496836372617276b132b180b1b7817681b271827161b02180b210321071b48193b453607243b180b170b1b7817681827161b021b0b21073b871b498b391b381b361b3b453b781b271b03121b0b210)) = box27970_8_gram61_run0 := by decide +kernel

private def box27970_8_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram61_run0.bind (run row27970Orientation.signs 32 0xb263637232b17681b271b26176212180321063b971b461b396836182637276b132b1b7817681b27182712180321063b971b496836372617276b132b180b1b781))).map Grid.toRows)
private def box27970_8_gram61_run32 : Option (Grid 12) := box27970_8_gram61_run32Rows.map Grid.ofRows
private theorem box27970_8_gram61_run32_eq : (box27970_8_gram61_run0.bind (run row27970Orientation.signs 32 0xb263637232b17681b271b26176212180321063b971b461b396836182637276b132b1b7817681b27182712180321063b971b496836372617276b132b180b1b781)) = box27970_8_gram61_run32 := by decide +kernel

private theorem box27970_8_gram61_run : box27970_8_gram60_left.bind (run row27970Orientation.signs 64 0xb263637232b17681b271b26176212180321063b971b461b396836182637276b132b1b7817681b27182712180321063b971b496836372617276b132b180b1b7817681b271827161b02180b210321071b48193b453607243b180b170b1b7817681827161b021b0b21073b871b498b391b381b361b3b453b781b271b03121b0b210) = box27970_8_gram61_run32 :=
  run_from_eq row27970Orientation.signs 32 32 0xb263637232b17681b271b26176212180321063b971b461b396836182637276b132b1b7817681b27182712180321063b971b496836372617276b132b180b1b7817681b271827161b02180b210321071b48193b453607243b180b170b1b7817681827161b021b0b21073b871b498b391b381b361b3b453b781b271b03121b0b210 box27970_8_gram61_run0_eq (box27970_8_gram61_run32_eq)

def box27970_8_gram61 : Tree 12 := .close 64 0xb263637232b17681b271b26176212180321063b971b461b396836182637276b132b1b7817681b27182712180321063b971b496836372617276b132b180b1b7817681b271827161b02180b210321071b48193b453607243b180b170b1b7817681827161b021b0b21073b871b498b391b381b361b3b453b781b271b03121b0b210
private theorem box27970_8_gram61_checked : box27970_8_gram61.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram60_left = true :=
  Tree.checkToFrom_close_eq box27970_8_gram61_run (by decide +kernel)

private def box27970_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram60_right.bind (run row27970Orientation.signs 32 0xa08680a2a082608260727681a2817081827161802180a82060a8a2b6a0b671b4b453ba43a043607243b180b1b78176817081827161b02180b210a8b971b461b38193ba43b781a0818271ba4121b0b210a8b9a19571b4a05498b391b381b380b3ba53b45353b143b150b1b781b271b03121b0b210))).map Grid.toRows)
private def box27970_8_gram62_run0 : Option (Grid 12) := box27970_8_gram62_run0Rows.map Grid.ofRows
private theorem box27970_8_gram62_run0_eq : (box27970_8_gram60_right.bind (run row27970Orientation.signs 32 0xa08680a2a082608260727681a2817081827161802180a82060a8a2b6a0b671b4b453ba43a043607243b180b1b78176817081827161b02180b210a8b971b461b38193ba43b781a0818271ba4121b0b210a8b9a19571b4a05498b391b381b380b3ba53b45353b143b150b1b781b271b03121b0b210)) = box27970_8_gram62_run0 := by decide +kernel

private def box27970_8_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram62_run0.bind (run row27970Orientation.signs 26 0xa08680a2a082608260727681a2817081827161802180a82060a8a2b6a0b671b4b453ba43a043607243b180b1b781768170818271))).map Grid.toRows)
private def box27970_8_gram62_run32 : Option (Grid 12) := box27970_8_gram62_run32Rows.map Grid.ofRows
private theorem box27970_8_gram62_run32_eq : (box27970_8_gram62_run0.bind (run row27970Orientation.signs 26 0xa08680a2a082608260727681a2817081827161802180a82060a8a2b6a0b671b4b453ba43a043607243b180b1b781768170818271)) = box27970_8_gram62_run32 := by decide +kernel

private theorem box27970_8_gram62_run : box27970_8_gram60_right.bind (run row27970Orientation.signs 58 0xa08680a2a082608260727681a2817081827161802180a82060a8a2b6a0b671b4b453ba43a043607243b180b1b78176817081827161b02180b210a8b971b461b38193ba43b781a0818271ba4121b0b210a8b9a19571b4a05498b391b381b380b3ba53b45353b143b150b1b781b271b03121b0b210) = box27970_8_gram62_run32 :=
  run_from_eq row27970Orientation.signs 32 26 0xa08680a2a082608260727681a2817081827161802180a82060a8a2b6a0b671b4b453ba43a043607243b180b1b78176817081827161b02180b210a8b971b461b38193ba43b781a0818271ba4121b0b210a8b9a19571b4a05498b391b381b380b3ba53b45353b143b150b1b781b271b03121b0b210 box27970_8_gram62_run0_eq (box27970_8_gram62_run32_eq)

def box27970_8_gram62 : Tree 12 := .close 58 0xa08680a2a082608260727681a2817081827161802180a82060a8a2b6a0b671b4b453ba43a043607243b180b1b78176817081827161b02180b210a8b971b461b38193ba43b781a0818271ba4121b0b210a8b9a19571b4a05498b391b381b380b3ba53b45353b143b150b1b781b271b03121b0b210
private theorem box27970_8_gram62_checked : box27970_8_gram62.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram60_right = true :=
  Tree.checkToFrom_close_eq box27970_8_gram62_run (by decide +kernel)

def box27970_8_gram60 : Tree 12 := .split 23 0x71b4b781b27121b071b4b781b27171b4b78171b48193b45343b1ba4121b0b21091b3b45391b843b1b781b451b031 3 11 (-80006588117722) box27970_8_gram61 box27970_8_gram62
private theorem box27970_8_gram60_checked : box27970_8_gram60.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram59_left = true :=
  Tree.checkToFrom_split_eq box27970_8_gram60_run box27970_8_gram60_left_eq box27970_8_gram60_right_eq box27970_8_gram61_checked box27970_8_gram62_checked

private def box27970_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram59_right.bind (run row27970Orientation.signs 20 0x71b4b78171b4b78171b4b78171b4b7813210819321b0b210a39575b4b27491b353b1b781b451b031))).map Grid.toRows)
private def box27970_8_gram63_run0 : Option (Grid 12) := box27970_8_gram63_run0Rows.map Grid.ofRows
private theorem box27970_8_gram63_run0_eq : (box27970_8_gram59_right.bind (run row27970Orientation.signs 20 0x71b4b78171b4b78171b4b78171b4b7813210819321b0b210a39575b4b27491b353b1b781b451b031)) = box27970_8_gram63_run0 := by decide +kernel

private theorem box27970_8_gram63_run : box27970_8_gram59_right.bind (run row27970Orientation.signs 20 0x71b4b78171b4b78171b4b78171b4b7813210819321b0b210a39575b4b27491b353b1b781b451b031) = box27970_8_gram63_run0 :=
  box27970_8_gram63_run0_eq

private def box27970_8_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram63_run0 0 0 3 11 (-80006588117722) false).map Grid.toRows)
private def box27970_8_gram63_left : Option (Grid 12) := box27970_8_gram63_leftRows.map Grid.ofRows
private theorem box27970_8_gram63_left_eq : splitChild? row27970Orientation.signs box27970_8_gram63_run0 0 0 3 11 (-80006588117722) false = box27970_8_gram63_left := by decide +kernel

private def box27970_8_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram63_run0 0 0 3 11 (-80006588117722) true).map Grid.toRows)
private def box27970_8_gram63_right : Option (Grid 12) := box27970_8_gram63_rightRows.map Grid.ofRows
private theorem box27970_8_gram63_right_eq : splitChild? row27970Orientation.signs box27970_8_gram63_run0 0 0 3 11 (-80006588117722) true = box27970_8_gram63_right := by decide +kernel

private def box27970_8_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram63_left.bind (run row27970Orientation.signs 32 0x8162827161b02130321032b9b2a692a671b496839283a253ba436372607276b1b78176818271527161b021b03210a3b961b8a2b6b2a671b48193a253ba43607275b170b1b7817681527161b021b05210a3b973b861b871b498b391b381b3ba43504375b153b143b1b781b031))).map Grid.toRows)
private def box27970_8_gram64_run0 : Option (Grid 12) := box27970_8_gram64_run0Rows.map Grid.ofRows
private theorem box27970_8_gram64_run0_eq : (box27970_8_gram63_left.bind (run row27970Orientation.signs 32 0x8162827161b02130321032b9b2a692a671b496839283a253ba436372607276b1b78176818271527161b021b03210a3b961b8a2b6b2a671b48193a253ba43607275b170b1b7817681527161b021b05210a3b973b861b871b498b391b381b3ba43504375b153b143b1b781b031)) = box27970_8_gram64_run0 := by decide +kernel

private def box27970_8_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram64_run0.bind (run row27970Orientation.signs 22 0x8162827161b02130321032b9b2a692a671b496839283a253ba436372607276b1b78176818271527161b021b0))).map Grid.toRows)
private def box27970_8_gram64_run32 : Option (Grid 12) := box27970_8_gram64_run32Rows.map Grid.ofRows
private theorem box27970_8_gram64_run32_eq : (box27970_8_gram64_run0.bind (run row27970Orientation.signs 22 0x8162827161b02130321032b9b2a692a671b496839283a253ba436372607276b1b78176818271527161b021b0)) = box27970_8_gram64_run32 := by decide +kernel

private theorem box27970_8_gram64_run : box27970_8_gram63_left.bind (run row27970Orientation.signs 54 0x8162827161b02130321032b9b2a692a671b496839283a253ba436372607276b1b78176818271527161b021b03210a3b961b8a2b6b2a671b48193a253ba43607275b170b1b7817681527161b021b05210a3b973b861b871b498b391b381b3ba43504375b153b143b1b781b031) = box27970_8_gram64_run32 :=
  run_from_eq row27970Orientation.signs 32 22 0x8162827161b02130321032b9b2a692a671b496839283a253ba436372607276b1b78176818271527161b021b03210a3b961b8a2b6b2a671b48193a253ba43607275b170b1b7817681527161b021b05210a3b973b861b871b498b391b381b3ba43504375b153b143b1b781b031 box27970_8_gram64_run0_eq (box27970_8_gram64_run32_eq)

def box27970_8_gram64 : Tree 12 := .close 54 0x8162827161b02130321032b9b2a692a671b496839283a253ba436372607276b1b78176818271527161b021b03210a3b961b8a2b6b2a671b48193a253ba43607275b170b1b7817681527161b021b05210a3b973b861b871b498b391b381b3ba43504375b153b143b1b781b031
private theorem box27970_8_gram64_checked : box27970_8_gram64.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram63_left = true :=
  Tree.checkToFrom_close_eq box27970_8_gram64_run (by decide +kernel)

private def box27970_8_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram63_right.bind (run row27970Orientation.signs 24 0xa25452a342a3a25342b132b152b03210a3b9a2b6b2a6a253ba43527121b0b2105210a3b9ba4375b153b143b150b1b031))).map Grid.toRows)
private def box27970_8_gram65_run0 : Option (Grid 12) := box27970_8_gram65_run0Rows.map Grid.ofRows
private theorem box27970_8_gram65_run0_eq : (box27970_8_gram63_right.bind (run row27970Orientation.signs 24 0xa25452a342a3a25342b132b152b03210a3b9a2b6b2a6a253ba43527121b0b2105210a3b9ba4375b153b143b150b1b031)) = box27970_8_gram65_run0 := by decide +kernel

private theorem box27970_8_gram65_run : box27970_8_gram63_right.bind (run row27970Orientation.signs 24 0xa25452a342a3a25342b132b152b03210a3b9a2b6b2a6a253ba43527121b0b2105210a3b9ba4375b153b143b150b1b031) = box27970_8_gram65_run0 :=
  box27970_8_gram65_run0_eq

def box27970_8_gram65 : Tree 12 := .close 24 0xa25452a342a3a25342b132b152b03210a3b9a2b6b2a6a253ba43527121b0b2105210a3b9ba4375b153b143b150b1b031
private theorem box27970_8_gram65_checked : box27970_8_gram65.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram63_right = true :=
  Tree.checkToFrom_close_eq box27970_8_gram65_run (by decide +kernel)

def box27970_8_gram63 : Tree 12 := .split 20 0x71b4b78171b4b78171b4b78171b4b7813210819321b0b210a39575b4b27491b353b1b781b451b031 3 11 (-80006588117722) box27970_8_gram64 box27970_8_gram65
private theorem box27970_8_gram63_checked : box27970_8_gram63.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram59_right = true :=
  Tree.checkToFrom_split_eq box27970_8_gram63_run box27970_8_gram63_left_eq box27970_8_gram63_right_eq box27970_8_gram64_checked box27970_8_gram65_checked

def box27970_8_gram59 : Tree 12 := .split 6 0x437163b891b898b3b09373b1 1 11 (44999628002056) box27970_8_gram60 box27970_8_gram63
private theorem box27970_8_gram59_checked : box27970_8_gram59.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram51_right = true :=
  Tree.checkToFrom_split_eq box27970_8_gram59_run box27970_8_gram59_left_eq box27970_8_gram59_right_eq box27970_8_gram60_checked box27970_8_gram63_checked

def box27970_8_gram51 : Tree 12 := .split 1 0xb781 3 11 (-91561698861648) box27970_8_gram52 box27970_8_gram59
theorem box27970_8_gram51_checked : box27970_8_gram51.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram50_left = true :=
  Tree.checkToFrom_split_eq box27970_8_gram51_run box27970_8_gram51_left_eq box27970_8_gram51_right_eq box27970_8_gram52_checked box27970_8_gram59_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
