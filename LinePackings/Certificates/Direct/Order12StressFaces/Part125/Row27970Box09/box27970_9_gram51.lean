module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box09.Bounds

/-! # Gram checks for row 27970 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27970_9_gram51_run : box27970_9_gram50_left.bind (run row27970Orientation.signs 0 0x0) = box27970_9_gram50_left :=
  run_from_zero row27970Orientation.signs 0 box27970_9_gram50_left

private def box27970_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram50_left 0 0 3 11 (-92379220116637) false).map Grid.toRows)
private def box27970_9_gram51_left : Option (Grid 12) := box27970_9_gram51_leftRows.map Grid.ofRows
private theorem box27970_9_gram51_left_eq : splitChild? row27970Orientation.signs box27970_9_gram50_left 0 0 3 11 (-92379220116637) false = box27970_9_gram51_left := by decide +kernel

private def box27970_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram50_left 0 0 3 11 (-92379220116637) true).map Grid.toRows)
private def box27970_9_gram51_right : Option (Grid 12) := box27970_9_gram51_rightRows.map Grid.ofRows
private theorem box27970_9_gram51_right_eq : splitChild? row27970Orientation.signs box27970_9_gram50_left 0 0 3 11 (-92379220116637) true = box27970_9_gram51_right := by decide +kernel

private def box27970_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram51_left.bind (run row27970Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27970_9_gram52_run0 : Option (Grid 12) := box27970_9_gram52_run0Rows.map Grid.ofRows
private theorem box27970_9_gram52_run0_eq : (box27970_9_gram51_left.bind (run row27970Orientation.signs 1 0x98b3)) = box27970_9_gram52_run0 := by decide +kernel

private theorem box27970_9_gram52_run : box27970_9_gram51_left.bind (run row27970Orientation.signs 1 0x98b3) = box27970_9_gram52_run0 :=
  box27970_9_gram52_run0_eq

private def box27970_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram52_run0 0 0 1 11 (45842348950986) false).map Grid.toRows)
private def box27970_9_gram52_left : Option (Grid 12) := box27970_9_gram52_leftRows.map Grid.ofRows
private theorem box27970_9_gram52_left_eq : splitChild? row27970Orientation.signs box27970_9_gram52_run0 0 0 1 11 (45842348950986) false = box27970_9_gram52_left := by decide +kernel

private def box27970_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram52_run0 0 0 1 11 (45842348950986) true).map Grid.toRows)
private def box27970_9_gram52_right : Option (Grid 12) := box27970_9_gram52_rightRows.map Grid.ofRows
private theorem box27970_9_gram52_right_eq : splitChild? row27970Orientation.signs box27970_9_gram52_run0 0 0 1 11 (45842348950986) true = box27970_9_gram52_right := by decide +kernel

private def box27970_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram52_left.bind (run row27970Orientation.signs 7 0x438184b1b781819391b391b8b451))).map Grid.toRows)
private def box27970_9_gram53_run0 : Option (Grid 12) := box27970_9_gram53_run0Rows.map Grid.ofRows
private theorem box27970_9_gram53_run0_eq : (box27970_9_gram52_left.bind (run row27970Orientation.signs 7 0x438184b1b781819391b391b8b451)) = box27970_9_gram53_run0 := by decide +kernel

private theorem box27970_9_gram53_run : box27970_9_gram52_left.bind (run row27970Orientation.signs 7 0x438184b1b781819391b391b8b451) = box27970_9_gram53_run0 :=
  box27970_9_gram53_run0_eq

private def box27970_9_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram53_run0 0 0 3 11 (-103889522325758) false).map Grid.toRows)
private def box27970_9_gram53_left : Option (Grid 12) := box27970_9_gram53_leftRows.map Grid.ofRows
private theorem box27970_9_gram53_left_eq : splitChild? row27970Orientation.signs box27970_9_gram53_run0 0 0 3 11 (-103889522325758) false = box27970_9_gram53_left := by decide +kernel

private def box27970_9_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram53_run0 0 0 3 11 (-103889522325758) true).map Grid.toRows)
private def box27970_9_gram53_right : Option (Grid 12) := box27970_9_gram53_rightRows.map Grid.ofRows
private theorem box27970_9_gram53_right_eq : splitChild? row27970Orientation.signs box27970_9_gram53_run0 0 0 3 11 (-103889522325758) true = box27970_9_gram53_right := by decide +kernel

private def box27970_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram53_left.bind (run row27970Orientation.signs 32 0x108661b360838063607286b163b1768161b063b971b461b396836372607276b170b1b781768161b0321063b973b871b4607270b1b78196817681803121b061b38193b27161b063b998b391b3b031))).map Grid.toRows)
private def box27970_9_gram54_run0 : Option (Grid 12) := box27970_9_gram54_run0Rows.map Grid.ofRows
private theorem box27970_9_gram54_run0_eq : (box27970_9_gram53_left.bind (run row27970Orientation.signs 32 0x108661b360838063607286b163b1768161b063b971b461b396836372607276b170b1b781768161b0321063b973b871b4607270b1b78196817681803121b061b38193b27161b063b998b391b3b031)) = box27970_9_gram54_run0 := by decide +kernel

private def box27970_9_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram54_run0.bind (run row27970Orientation.signs 7 0x108661b360838063607286b163b1))).map Grid.toRows)
private def box27970_9_gram54_run32 : Option (Grid 12) := box27970_9_gram54_run32Rows.map Grid.ofRows
private theorem box27970_9_gram54_run32_eq : (box27970_9_gram54_run0.bind (run row27970Orientation.signs 7 0x108661b360838063607286b163b1)) = box27970_9_gram54_run32 := by decide +kernel

private theorem box27970_9_gram54_run : box27970_9_gram53_left.bind (run row27970Orientation.signs 39 0x108661b360838063607286b163b1768161b063b971b461b396836372607276b170b1b781768161b0321063b973b871b4607270b1b78196817681803121b061b38193b27161b063b998b391b3b031) = box27970_9_gram54_run32 :=
  run_from_eq row27970Orientation.signs 32 7 0x108661b360838063607286b163b1768161b063b971b461b396836372607276b170b1b781768161b0321063b973b871b4607270b1b78196817681803121b061b38193b27161b063b998b391b3b031 box27970_9_gram54_run0_eq (box27970_9_gram54_run32_eq)

def box27970_9_gram54 : Tree 12 := .close 39 0x108661b360838063607286b163b1768161b063b971b461b396836372607276b170b1b781768161b0321063b973b871b4607270b1b78196817681803121b061b38193b27161b063b998b391b3b031
private theorem box27970_9_gram54_checked : box27970_9_gram54.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram53_left = true :=
  Tree.checkToFrom_close_eq box27970_9_gram54_run (by decide +kernel)

private def box27970_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram53_right.bind (run row27970Orientation.signs 32 0x6032326160313280618021806310321063b961b396838063607286b163b170b1b78176816081827161b0218063b971b496836372607276b170b1b7817681827161b02180321063b973b871b4b453607243b180b170b1b781968176818271803161b021b061b871b48193b781b27121b0b21071b498b391b3b45343b1b031))).map Grid.toRows)
private def box27970_9_gram55_run0 : Option (Grid 12) := box27970_9_gram55_run0Rows.map Grid.ofRows
private theorem box27970_9_gram55_run0_eq : (box27970_9_gram53_right.bind (run row27970Orientation.signs 32 0x6032326160313280618021806310321063b961b396838063607286b163b170b1b78176816081827161b0218063b971b496836372607276b170b1b7817681827161b02180321063b973b871b4b453607243b180b170b1b781968176818271803161b021b061b871b48193b781b27121b0b21071b498b391b3b45343b1b031)) = box27970_9_gram55_run0 := by decide +kernel

private def box27970_9_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram55_run0.bind (run row27970Orientation.signs 31 0x6032326160313280618021806310321063b961b396838063607286b163b170b1b78176816081827161b0218063b971b496836372607276b170b1b7817681))).map Grid.toRows)
private def box27970_9_gram55_run32 : Option (Grid 12) := box27970_9_gram55_run32Rows.map Grid.ofRows
private theorem box27970_9_gram55_run32_eq : (box27970_9_gram55_run0.bind (run row27970Orientation.signs 31 0x6032326160313280618021806310321063b961b396838063607286b163b170b1b78176816081827161b0218063b971b496836372607276b170b1b7817681)) = box27970_9_gram55_run32 := by decide +kernel

private theorem box27970_9_gram55_run : box27970_9_gram53_right.bind (run row27970Orientation.signs 63 0x6032326160313280618021806310321063b961b396838063607286b163b170b1b78176816081827161b0218063b971b496836372607276b170b1b7817681827161b02180321063b973b871b4b453607243b180b170b1b781968176818271803161b021b061b871b48193b781b27121b0b21071b498b391b3b45343b1b031) = box27970_9_gram55_run32 :=
  run_from_eq row27970Orientation.signs 32 31 0x6032326160313280618021806310321063b961b396838063607286b163b170b1b78176816081827161b0218063b971b496836372607276b170b1b7817681827161b02180321063b973b871b4b453607243b180b170b1b781968176818271803161b021b061b871b48193b781b27121b0b21071b498b391b3b45343b1b031 box27970_9_gram55_run0_eq (box27970_9_gram55_run32_eq)

def box27970_9_gram55 : Tree 12 := .close 63 0x6032326160313280618021806310321063b961b396838063607286b163b170b1b78176816081827161b0218063b971b496836372607276b170b1b7817681827161b02180321063b973b871b4b453607243b180b170b1b781968176818271803161b021b061b871b48193b781b27121b0b21071b498b391b3b45343b1b031
private theorem box27970_9_gram55_checked : box27970_9_gram55.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram53_right = true :=
  Tree.checkToFrom_close_eq box27970_9_gram55_run (by decide +kernel)

def box27970_9_gram53 : Tree 12 := .split 7 0x438184b1b781819391b391b8b451 3 11 (-103889522325758) box27970_9_gram54 box27970_9_gram55
private theorem box27970_9_gram53_checked : box27970_9_gram53.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram52_left = true :=
  Tree.checkToFrom_split_eq box27970_9_gram53_run box27970_9_gram53_left_eq box27970_9_gram53_right_eq box27970_9_gram54_checked box27970_9_gram55_checked

private def box27970_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram52_right.bind (run row27970Orientation.signs 10 0x40b1b031b04343b143b891b8b27481b3b781b451))).map Grid.toRows)
private def box27970_9_gram56_run0 : Option (Grid 12) := box27970_9_gram56_run0Rows.map Grid.ofRows
private theorem box27970_9_gram56_run0_eq : (box27970_9_gram52_right.bind (run row27970Orientation.signs 10 0x40b1b031b04343b143b891b8b27481b3b781b451)) = box27970_9_gram56_run0 := by decide +kernel

private theorem box27970_9_gram56_run : box27970_9_gram52_right.bind (run row27970Orientation.signs 10 0x40b1b031b04343b143b891b8b27481b3b781b451) = box27970_9_gram56_run0 :=
  box27970_9_gram56_run0_eq

private def box27970_9_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram56_run0 0 0 3 11 (-103889522325758) false).map Grid.toRows)
private def box27970_9_gram56_left : Option (Grid 12) := box27970_9_gram56_leftRows.map Grid.ofRows
private theorem box27970_9_gram56_left_eq : splitChild? row27970Orientation.signs box27970_9_gram56_run0 0 0 3 11 (-103889522325758) false = box27970_9_gram56_left := by decide +kernel

private def box27970_9_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram56_run0 0 0 3 11 (-103889522325758) true).map Grid.toRows)
private def box27970_9_gram56_right : Option (Grid 12) := box27970_9_gram56_rightRows.map Grid.ofRows
private theorem box27970_9_gram56_right_eq : splitChild? row27970Orientation.signs box27970_9_gram56_run0 0 0 3 11 (-103889522325758) true = box27970_9_gram56_right := by decide +kernel

private def box27970_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram56_left.bind (run row27970Orientation.signs 32 0x70627681603161b06372607276b170b1b78161b073b871b4607276b170b1b78171b4b781321071b461b464b361b38193b78121b063b996b498b394b391b381b343b1b031))).map Grid.toRows)
private def box27970_9_gram57_run0 : Option (Grid 12) := box27970_9_gram57_run0Rows.map Grid.ofRows
private theorem box27970_9_gram57_run0_eq : (box27970_9_gram56_left.bind (run row27970Orientation.signs 32 0x70627681603161b06372607276b170b1b78161b073b871b4607276b170b1b78171b4b781321071b461b464b361b38193b78121b063b996b498b394b391b381b343b1b031)) = box27970_9_gram57_run0 := by decide +kernel

private def box27970_9_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram57_run0.bind (run row27970Orientation.signs 2 0x70627681))).map Grid.toRows)
private def box27970_9_gram57_run32 : Option (Grid 12) := box27970_9_gram57_run32Rows.map Grid.ofRows
private theorem box27970_9_gram57_run32_eq : (box27970_9_gram57_run0.bind (run row27970Orientation.signs 2 0x70627681)) = box27970_9_gram57_run32 := by decide +kernel

private theorem box27970_9_gram57_run : box27970_9_gram56_left.bind (run row27970Orientation.signs 34 0x70627681603161b06372607276b170b1b78161b073b871b4607276b170b1b78171b4b781321071b461b464b361b38193b78121b063b996b498b394b391b381b343b1b031) = box27970_9_gram57_run32 :=
  run_from_eq row27970Orientation.signs 32 2 0x70627681603161b06372607276b170b1b78161b073b871b4607276b170b1b78171b4b781321071b461b464b361b38193b78121b063b996b498b394b391b381b343b1b031 box27970_9_gram57_run0_eq (box27970_9_gram57_run32_eq)

def box27970_9_gram57 : Tree 12 := .close 34 0x70627681603161b06372607276b170b1b78161b073b871b4607276b170b1b78171b4b781321071b461b464b361b38193b78121b063b996b498b394b391b381b343b1b031
private theorem box27970_9_gram57_checked : box27970_9_gram57.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram56_left = true :=
  Tree.checkToFrom_close_eq box27970_9_gram57_run (by decide +kernel)

private def box27970_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram56_right.bind (run row27970Orientation.signs 32 0xba60ba4060a940a9a0b6ba939683a0436372607270b160b1b781768161b0a3b973b871b4ba43607276b170b1b7813210a3b9a09571b461b38193a093ba43b781903161b021b063b9a39596b498b395b394b391b381b353b143b1b031))).map Grid.toRows)
private def box27970_9_gram58_run0 : Option (Grid 12) := box27970_9_gram58_run0Rows.map Grid.ofRows
private theorem box27970_9_gram58_run0_eq : (box27970_9_gram56_right.bind (run row27970Orientation.signs 32 0xba60ba4060a940a9a0b6ba939683a0436372607270b160b1b781768161b0a3b973b871b4ba43607276b170b1b7813210a3b9a09571b461b38193a093ba43b781903161b021b063b9a39596b498b395b394b391b381b353b143b1b031)) = box27970_9_gram58_run0 := by decide +kernel

private def box27970_9_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram58_run0.bind (run row27970Orientation.signs 14 0xba60ba4060a940a9a0b6ba939683a0436372607270b160b1b7817681))).map Grid.toRows)
private def box27970_9_gram58_run32 : Option (Grid 12) := box27970_9_gram58_run32Rows.map Grid.ofRows
private theorem box27970_9_gram58_run32_eq : (box27970_9_gram58_run0.bind (run row27970Orientation.signs 14 0xba60ba4060a940a9a0b6ba939683a0436372607270b160b1b7817681)) = box27970_9_gram58_run32 := by decide +kernel

private theorem box27970_9_gram58_run : box27970_9_gram56_right.bind (run row27970Orientation.signs 46 0xba60ba4060a940a9a0b6ba939683a0436372607270b160b1b781768161b0a3b973b871b4ba43607276b170b1b7813210a3b9a09571b461b38193a093ba43b781903161b021b063b9a39596b498b395b394b391b381b353b143b1b031) = box27970_9_gram58_run32 :=
  run_from_eq row27970Orientation.signs 32 14 0xba60ba4060a940a9a0b6ba939683a0436372607270b160b1b781768161b0a3b973b871b4ba43607276b170b1b7813210a3b9a09571b461b38193a093ba43b781903161b021b063b9a39596b498b395b394b391b381b353b143b1b031 box27970_9_gram58_run0_eq (box27970_9_gram58_run32_eq)

def box27970_9_gram58 : Tree 12 := .close 46 0xba60ba4060a940a9a0b6ba939683a0436372607270b160b1b781768161b0a3b973b871b4ba43607276b170b1b7813210a3b9a09571b461b38193a093ba43b781903161b021b063b9a39596b498b395b394b391b381b353b143b1b031
private theorem box27970_9_gram58_checked : box27970_9_gram58.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram56_right = true :=
  Tree.checkToFrom_close_eq box27970_9_gram58_run (by decide +kernel)

def box27970_9_gram56 : Tree 12 := .split 10 0x40b1b031b04343b143b891b8b27481b3b781b451 3 11 (-103889522325758) box27970_9_gram57 box27970_9_gram58
private theorem box27970_9_gram56_checked : box27970_9_gram56.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram52_right = true :=
  Tree.checkToFrom_split_eq box27970_9_gram56_run box27970_9_gram56_left_eq box27970_9_gram56_right_eq box27970_9_gram57_checked box27970_9_gram58_checked

def box27970_9_gram52 : Tree 12 := .split 1 0x98b3 1 11 (45842348950986) box27970_9_gram53 box27970_9_gram56
private theorem box27970_9_gram52_checked : box27970_9_gram52.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram51_left = true :=
  Tree.checkToFrom_split_eq box27970_9_gram52_run box27970_9_gram52_left_eq box27970_9_gram52_right_eq box27970_9_gram53_checked box27970_9_gram56_checked

private def box27970_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram51_right.bind (run row27970Orientation.signs 3 0x63b898b3b093))).map Grid.toRows)
private def box27970_9_gram59_run0 : Option (Grid 12) := box27970_9_gram59_run0Rows.map Grid.ofRows
private theorem box27970_9_gram59_run0_eq : (box27970_9_gram51_right.bind (run row27970Orientation.signs 3 0x63b898b3b093)) = box27970_9_gram59_run0 := by decide +kernel

private theorem box27970_9_gram59_run : box27970_9_gram51_right.bind (run row27970Orientation.signs 3 0x63b898b3b093) = box27970_9_gram59_run0 :=
  box27970_9_gram59_run0_eq

private def box27970_9_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram59_run0 0 0 1 11 (45842348950986) false).map Grid.toRows)
private def box27970_9_gram59_left : Option (Grid 12) := box27970_9_gram59_leftRows.map Grid.ofRows
private theorem box27970_9_gram59_left_eq : splitChild? row27970Orientation.signs box27970_9_gram59_run0 0 0 1 11 (45842348950986) false = box27970_9_gram59_left := by decide +kernel

private def box27970_9_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram59_run0 0 0 1 11 (45842348950986) true).map Grid.toRows)
private def box27970_9_gram59_right : Option (Grid 12) := box27970_9_gram59_rightRows.map Grid.ofRows
private theorem box27970_9_gram59_right_eq : splitChild? row27970Orientation.signs box27970_9_gram59_run0 0 0 1 11 (45842348950986) true = box27970_9_gram59_right := by decide +kernel

private def box27970_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram59_left.bind (run row27970Orientation.signs 25 0x71b4b45343b1b781b27121b0b21071b4b781b27121b0b21071b48193b45343b1b78191b391b843b781b373b1b781b451b031))).map Grid.toRows)
private def box27970_9_gram60_run0 : Option (Grid 12) := box27970_9_gram60_run0Rows.map Grid.ofRows
private theorem box27970_9_gram60_run0_eq : (box27970_9_gram59_left.bind (run row27970Orientation.signs 25 0x71b4b45343b1b781b27121b0b21071b4b781b27121b0b21071b48193b45343b1b78191b391b843b781b373b1b781b451b031)) = box27970_9_gram60_run0 := by decide +kernel

private theorem box27970_9_gram60_run : box27970_9_gram59_left.bind (run row27970Orientation.signs 25 0x71b4b45343b1b781b27121b0b21071b4b781b27121b0b21071b48193b45343b1b78191b391b843b781b373b1b781b451b031) = box27970_9_gram60_run0 :=
  box27970_9_gram60_run0_eq

private def box27970_9_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram60_run0 0 0 3 11 (-80868917907517) false).map Grid.toRows)
private def box27970_9_gram60_left : Option (Grid 12) := box27970_9_gram60_leftRows.map Grid.ofRows
private theorem box27970_9_gram60_left_eq : splitChild? row27970Orientation.signs box27970_9_gram60_run0 0 0 3 11 (-80868917907517) false = box27970_9_gram60_left := by decide +kernel

private def box27970_9_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram60_run0 0 0 3 11 (-80868917907517) true).map Grid.toRows)
private def box27970_9_gram60_right : Option (Grid 12) := box27970_9_gram60_rightRows.map Grid.ofRows
private theorem box27970_9_gram60_right_eq : splitChild? row27970Orientation.signs box27970_9_gram60_run0 0 0 3 11 (-80868917907517) true = box27970_9_gram60_right := by decide +kernel

private def box27970_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram60_left.bind (run row27970Orientation.signs 32 0x307273627062763273b163b132b17681b2616031762121806320321063b932b671b461b39683806360436182607286b163b170b1b7817681b27182712180b21063b971b464b3968361826372617276b132b1b7817681b271827161b02180b210321071b4607280b170b1b78176818271218061b871b48193b45343b180b1b781827161b021b0b21073b871b498b391b381b3b453b781b271b03121b0b210))).map Grid.toRows)
private def box27970_9_gram61_run0 : Option (Grid 12) := box27970_9_gram61_run0Rows.map Grid.ofRows
private theorem box27970_9_gram61_run0_eq : (box27970_9_gram60_left.bind (run row27970Orientation.signs 32 0x307273627062763273b163b132b17681b2616031762121806320321063b932b671b461b39683806360436182607286b163b170b1b7817681b27182712180b21063b971b464b3968361826372617276b132b1b7817681b271827161b02180b210321071b4607280b170b1b78176818271218061b871b48193b45343b180b1b781827161b021b0b21073b871b498b391b381b3b453b781b271b03121b0b210)) = box27970_9_gram61_run0 := by decide +kernel

private def box27970_9_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram61_run0.bind (run row27970Orientation.signs 32 0x307273627062763273b163b132b17681b2616031762121806320321063b932b671b461b39683806360436182607286b163b170b1b7817681b27182712180b21063b971b464b3968361826372617276b132b1b7817681b271827161b02180))).map Grid.toRows)
private def box27970_9_gram61_run32 : Option (Grid 12) := box27970_9_gram61_run32Rows.map Grid.ofRows
private theorem box27970_9_gram61_run32_eq : (box27970_9_gram61_run0.bind (run row27970Orientation.signs 32 0x307273627062763273b163b132b17681b2616031762121806320321063b932b671b461b39683806360436182607286b163b170b1b7817681b27182712180b21063b971b464b3968361826372617276b132b1b7817681b271827161b02180)) = box27970_9_gram61_run32 := by decide +kernel

private def box27970_9_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram61_run32.bind (run row27970Orientation.signs 15 0x307273627062763273b163b132b17681b2616031762121806320321063b9))).map Grid.toRows)
private def box27970_9_gram61_run64 : Option (Grid 12) := box27970_9_gram61_run64Rows.map Grid.ofRows
private theorem box27970_9_gram61_run64_eq : (box27970_9_gram61_run32.bind (run row27970Orientation.signs 15 0x307273627062763273b163b132b17681b2616031762121806320321063b9)) = box27970_9_gram61_run64 := by decide +kernel

private theorem box27970_9_gram61_run : box27970_9_gram60_left.bind (run row27970Orientation.signs 79 0x307273627062763273b163b132b17681b2616031762121806320321063b932b671b461b39683806360436182607286b163b170b1b7817681b27182712180b21063b971b464b3968361826372617276b132b1b7817681b271827161b02180b210321071b4607280b170b1b78176818271218061b871b48193b45343b180b1b781827161b021b0b21073b871b498b391b381b3b453b781b271b03121b0b210) = box27970_9_gram61_run64 :=
  run_from_eq row27970Orientation.signs 32 47 0x307273627062763273b163b132b17681b2616031762121806320321063b932b671b461b39683806360436182607286b163b170b1b7817681b27182712180b21063b971b464b3968361826372617276b132b1b7817681b271827161b02180b210321071b4607280b170b1b78176818271218061b871b48193b45343b180b1b781827161b021b0b21073b871b498b391b381b3b453b781b271b03121b0b210 box27970_9_gram61_run0_eq (run_from_eq row27970Orientation.signs 32 15 0x307273627062763273b163b132b17681b2616031762121806320321063b932b671b461b39683806360436182607286b163b170b1b7817681b27182712180b21063b971b464b3968361826372617276b132b1b7817681b271827161b02180 box27970_9_gram61_run32_eq (box27970_9_gram61_run64_eq))

def box27970_9_gram61 : Tree 12 := .close 79 0x307273627062763273b163b132b17681b2616031762121806320321063b932b671b461b39683806360436182607286b163b170b1b7817681b27182712180b21063b971b464b3968361826372617276b132b1b7817681b271827161b02180b210321071b4607280b170b1b78176818271218061b871b48193b45343b180b1b781827161b021b0b21073b871b498b391b381b3b453b781b271b03121b0b210
private theorem box27970_9_gram61_checked : box27970_9_gram61.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram60_left = true :=
  Tree.checkToFrom_close_eq box27970_9_gram61_run (by decide +kernel)

private def box27970_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram60_right.bind (run row27970Orientation.signs 32 0x96a596b365b39683637232b17681b26176212180b21032106182617276b173b1b7817681827161b0218071b4607280b1b781768170818271218071b461b38193b45343b1b781827161b021b0b21063b871b491b381b380b3b453b781b271b03121b0b210))).map Grid.toRows)
private def box27970_9_gram62_run0 : Option (Grid 12) := box27970_9_gram62_run0Rows.map Grid.ofRows
private theorem box27970_9_gram62_run0_eq : (box27970_9_gram60_right.bind (run row27970Orientation.signs 32 0x96a596b365b39683637232b17681b26176212180b21032106182617276b173b1b7817681827161b0218071b4607280b1b781768170818271218071b461b38193b45343b1b781827161b021b0b21063b871b491b381b380b3b453b781b271b03121b0b210)) = box27970_9_gram62_run0 := by decide +kernel

private def box27970_9_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram62_run0.bind (run row27970Orientation.signs 18 0x96a596b365b39683637232b17681b26176212180b21032106182617276b173b1b7817681))).map Grid.toRows)
private def box27970_9_gram62_run32 : Option (Grid 12) := box27970_9_gram62_run32Rows.map Grid.ofRows
private theorem box27970_9_gram62_run32_eq : (box27970_9_gram62_run0.bind (run row27970Orientation.signs 18 0x96a596b365b39683637232b17681b26176212180b21032106182617276b173b1b7817681)) = box27970_9_gram62_run32 := by decide +kernel

private theorem box27970_9_gram62_run : box27970_9_gram60_right.bind (run row27970Orientation.signs 50 0x96a596b365b39683637232b17681b26176212180b21032106182617276b173b1b7817681827161b0218071b4607280b1b781768170818271218071b461b38193b45343b1b781827161b021b0b21063b871b491b381b380b3b453b781b271b03121b0b210) = box27970_9_gram62_run32 :=
  run_from_eq row27970Orientation.signs 32 18 0x96a596b365b39683637232b17681b26176212180b21032106182617276b173b1b7817681827161b0218071b4607280b1b781768170818271218071b461b38193b45343b1b781827161b021b0b21063b871b491b381b380b3b453b781b271b03121b0b210 box27970_9_gram62_run0_eq (box27970_9_gram62_run32_eq)

def box27970_9_gram62 : Tree 12 := .close 50 0x96a596b365b39683637232b17681b26176212180b21032106182617276b173b1b7817681827161b0218071b4607280b1b781768170818271218071b461b38193b45343b1b781827161b021b0b21063b871b491b381b380b3b453b781b271b03121b0b210
private theorem box27970_9_gram62_checked : box27970_9_gram62.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram60_right = true :=
  Tree.checkToFrom_close_eq box27970_9_gram62_run (by decide +kernel)

def box27970_9_gram60 : Tree 12 := .split 25 0x71b4b45343b1b781b27121b0b21071b4b781b27121b0b21071b48193b45343b1b78191b391b843b781b373b1b781b451b031 3 11 (-80868917907517) box27970_9_gram61 box27970_9_gram62
private theorem box27970_9_gram60_checked : box27970_9_gram60.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram59_left = true :=
  Tree.checkToFrom_split_eq box27970_9_gram60_run box27970_9_gram60_left_eq box27970_9_gram60_right_eq box27970_9_gram61_checked box27970_9_gram62_checked

private def box27970_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram59_right.bind (run row27970Orientation.signs 19 0x71b4b78171b4b78171b4b781819391b321b0b21091b8a39575b4b27481b353b1b781b451b031))).map Grid.toRows)
private def box27970_9_gram63_run0 : Option (Grid 12) := box27970_9_gram63_run0Rows.map Grid.ofRows
private theorem box27970_9_gram63_run0_eq : (box27970_9_gram59_right.bind (run row27970Orientation.signs 19 0x71b4b78171b4b78171b4b781819391b321b0b21091b8a39575b4b27481b353b1b781b451b031)) = box27970_9_gram63_run0 := by decide +kernel

private theorem box27970_9_gram63_run : box27970_9_gram59_right.bind (run row27970Orientation.signs 19 0x71b4b78171b4b78171b4b781819391b321b0b21091b8a39575b4b27481b353b1b781b451b031) = box27970_9_gram63_run0 :=
  box27970_9_gram63_run0_eq

private def box27970_9_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram63_run0 0 0 3 11 (-80868917907517) false).map Grid.toRows)
private def box27970_9_gram63_left : Option (Grid 12) := box27970_9_gram63_leftRows.map Grid.ofRows
private theorem box27970_9_gram63_left_eq : splitChild? row27970Orientation.signs box27970_9_gram63_run0 0 0 3 11 (-80868917907517) false = box27970_9_gram63_left := by decide +kernel

private def box27970_9_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram63_run0 0 0 3 11 (-80868917907517) true).map Grid.toRows)
private def box27970_9_gram63_right : Option (Grid 12) := box27970_9_gram63_rightRows.map Grid.ofRows
private theorem box27970_9_gram63_right_eq : splitChild? row27970Orientation.signs box27970_9_gram63_run0 0 0 3 11 (-80868917907517) true = box27970_9_gram63_right := by decide +kernel

private def box27970_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram63_left.bind (run row27970Orientation.signs 32 0x32a0a230a3203210a3b932b9a2b692b6a0b6b2a6ba9396839283a253ba43a0436372607276b132b170b1b7817681b2818271527161b021b0a3b973b8b2a671b4a253ba43607275b170b160b1b781768152713210a3b961b8a09571b48193a093ba4375b1b78161b021b05210a39571b498b395b391b381b353b143b150b140b1b781b031))).map Grid.toRows)
private def box27970_9_gram64_run0 : Option (Grid 12) := box27970_9_gram64_run0Rows.map Grid.ofRows
private theorem box27970_9_gram64_run0_eq : (box27970_9_gram63_left.bind (run row27970Orientation.signs 32 0x32a0a230a3203210a3b932b9a2b692b6a0b6b2a6ba9396839283a253ba43a0436372607276b132b170b1b7817681b2818271527161b021b0a3b973b8b2a671b4a253ba43607275b170b160b1b781768152713210a3b961b8a09571b48193a093ba4375b1b78161b021b05210a39571b498b395b391b381b353b143b150b140b1b781b031)) = box27970_9_gram64_run0 := by decide +kernel

private def box27970_9_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram64_run0.bind (run row27970Orientation.signs 32 0x32a0a230a3203210a3b932b9a2b692b6a0b6b2a6ba9396839283a253ba43a0436372607276b132b170b1b7817681b2818271527161b021b0a3b973b8b2a671b4a253ba43))).map Grid.toRows)
private def box27970_9_gram64_run32 : Option (Grid 12) := box27970_9_gram64_run32Rows.map Grid.ofRows
private theorem box27970_9_gram64_run32_eq : (box27970_9_gram64_run0.bind (run row27970Orientation.signs 32 0x32a0a230a3203210a3b932b9a2b692b6a0b6b2a6ba9396839283a253ba43a0436372607276b132b170b1b7817681b2818271527161b021b0a3b973b8b2a671b4a253ba43)) = box27970_9_gram64_run32 := by decide +kernel

private def box27970_9_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram64_run32.bind (run row27970Orientation.signs 2 0x32a0a230))).map Grid.toRows)
private def box27970_9_gram64_run64 : Option (Grid 12) := box27970_9_gram64_run64Rows.map Grid.ofRows
private theorem box27970_9_gram64_run64_eq : (box27970_9_gram64_run32.bind (run row27970Orientation.signs 2 0x32a0a230)) = box27970_9_gram64_run64 := by decide +kernel

private theorem box27970_9_gram64_run : box27970_9_gram63_left.bind (run row27970Orientation.signs 66 0x32a0a230a3203210a3b932b9a2b692b6a0b6b2a6ba9396839283a253ba43a0436372607276b132b170b1b7817681b2818271527161b021b0a3b973b8b2a671b4a253ba43607275b170b160b1b781768152713210a3b961b8a09571b48193a093ba4375b1b78161b021b05210a39571b498b395b391b381b353b143b150b140b1b781b031) = box27970_9_gram64_run64 :=
  run_from_eq row27970Orientation.signs 32 34 0x32a0a230a3203210a3b932b9a2b692b6a0b6b2a6ba9396839283a253ba43a0436372607276b132b170b1b7817681b2818271527161b021b0a3b973b8b2a671b4a253ba43607275b170b160b1b781768152713210a3b961b8a09571b48193a093ba4375b1b78161b021b05210a39571b498b395b391b381b353b143b150b140b1b781b031 box27970_9_gram64_run0_eq (run_from_eq row27970Orientation.signs 32 2 0x32a0a230a3203210a3b932b9a2b692b6a0b6b2a6ba9396839283a253ba43a0436372607276b132b170b1b7817681b2818271527161b021b0a3b973b8b2a671b4a253ba43 box27970_9_gram64_run32_eq (box27970_9_gram64_run64_eq))

def box27970_9_gram64 : Tree 12 := .close 66 0x32a0a230a3203210a3b932b9a2b692b6a0b6b2a6ba9396839283a253ba43a0436372607276b132b170b1b7817681b2818271527161b021b0a3b973b8b2a671b4a253ba43607275b170b160b1b781768152713210a3b961b8a09571b48193a093ba4375b1b78161b021b05210a39571b498b395b391b381b353b143b150b140b1b781b031
private theorem box27970_9_gram64_checked : box27970_9_gram64.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram63_left = true :=
  Tree.checkToFrom_close_eq box27970_9_gram64_run (by decide +kernel)

private def box27970_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram63_right.bind (run row27970Orientation.signs 32 0x321021b532a452a342a3a25342b1b251425152b021b0a3b9a2b6b2a632a552a3a253ba4352712180b2103210a3b9a2b671b48193ba4375b1b781827121b0b2105210a3b971b491b381b380b3ba4353b143b150b1b781b031))).map Grid.toRows)
private def box27970_9_gram65_run0 : Option (Grid 12) := box27970_9_gram65_run0Rows.map Grid.ofRows
private theorem box27970_9_gram65_run0_eq : (box27970_9_gram63_right.bind (run row27970Orientation.signs 32 0x321021b532a452a342a3a25342b1b251425152b021b0a3b9a2b6b2a632a552a3a253ba4352712180b2103210a3b9a2b671b48193ba4375b1b781827121b0b2105210a3b971b491b381b380b3ba4353b143b150b1b781b031)) = box27970_9_gram65_run0 := by decide +kernel

private def box27970_9_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram65_run0.bind (run row27970Orientation.signs 12 0x321021b532a452a342a3a25342b1b251425152b021b0a3b9))).map Grid.toRows)
private def box27970_9_gram65_run32 : Option (Grid 12) := box27970_9_gram65_run32Rows.map Grid.ofRows
private theorem box27970_9_gram65_run32_eq : (box27970_9_gram65_run0.bind (run row27970Orientation.signs 12 0x321021b532a452a342a3a25342b1b251425152b021b0a3b9)) = box27970_9_gram65_run32 := by decide +kernel

private theorem box27970_9_gram65_run : box27970_9_gram63_right.bind (run row27970Orientation.signs 44 0x321021b532a452a342a3a25342b1b251425152b021b0a3b9a2b6b2a632a552a3a253ba4352712180b2103210a3b9a2b671b48193ba4375b1b781827121b0b2105210a3b971b491b381b380b3ba4353b143b150b1b781b031) = box27970_9_gram65_run32 :=
  run_from_eq row27970Orientation.signs 32 12 0x321021b532a452a342a3a25342b1b251425152b021b0a3b9a2b6b2a632a552a3a253ba4352712180b2103210a3b9a2b671b48193ba4375b1b781827121b0b2105210a3b971b491b381b380b3ba4353b143b150b1b781b031 box27970_9_gram65_run0_eq (box27970_9_gram65_run32_eq)

def box27970_9_gram65 : Tree 12 := .close 44 0x321021b532a452a342a3a25342b1b251425152b021b0a3b9a2b6b2a632a552a3a253ba4352712180b2103210a3b9a2b671b48193ba4375b1b781827121b0b2105210a3b971b491b381b380b3ba4353b143b150b1b781b031
private theorem box27970_9_gram65_checked : box27970_9_gram65.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram63_right = true :=
  Tree.checkToFrom_close_eq box27970_9_gram65_run (by decide +kernel)

def box27970_9_gram63 : Tree 12 := .split 19 0x71b4b78171b4b78171b4b781819391b321b0b21091b8a39575b4b27481b353b1b781b451b031 3 11 (-80868917907517) box27970_9_gram64 box27970_9_gram65
private theorem box27970_9_gram63_checked : box27970_9_gram63.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram59_right = true :=
  Tree.checkToFrom_split_eq box27970_9_gram63_run box27970_9_gram63_left_eq box27970_9_gram63_right_eq box27970_9_gram64_checked box27970_9_gram65_checked

def box27970_9_gram59 : Tree 12 := .split 3 0x63b898b3b093 1 11 (45842348950986) box27970_9_gram60 box27970_9_gram63
private theorem box27970_9_gram59_checked : box27970_9_gram59.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram51_right = true :=
  Tree.checkToFrom_split_eq box27970_9_gram59_run box27970_9_gram59_left_eq box27970_9_gram59_right_eq box27970_9_gram60_checked box27970_9_gram63_checked

def box27970_9_gram51 : Tree 12 := .split 0 0x0 3 11 (-92379220116637) box27970_9_gram52 box27970_9_gram59
theorem box27970_9_gram51_checked : box27970_9_gram51.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram50_left = true :=
  Tree.checkToFrom_split_eq box27970_9_gram51_run box27970_9_gram51_left_eq box27970_9_gram51_right_eq box27970_9_gram52_checked box27970_9_gram59_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
