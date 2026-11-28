module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box14.Bounds

/-! # Gram checks for row 27970 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram49_left.bind (run row27970Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27970_14_gram50_run0 : Option (Grid 12) := box27970_14_gram50_run0Rows.map Grid.ofRows
private theorem box27970_14_gram50_run0_eq : (box27970_14_gram49_left.bind (run row27970Orientation.signs 1 0x98b3)) = box27970_14_gram50_run0 := by decide +kernel

private theorem box27970_14_gram50_run : box27970_14_gram49_left.bind (run row27970Orientation.signs 1 0x98b3) = box27970_14_gram50_run0 :=
  box27970_14_gram50_run0_eq

private def box27970_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram50_run0 0 0 1 11 (50056480677171) false).map Grid.toRows)
private def box27970_14_gram50_left : Option (Grid 12) := box27970_14_gram50_leftRows.map Grid.ofRows
private theorem box27970_14_gram50_left_eq : splitChild? row27970Orientation.signs box27970_14_gram50_run0 0 0 1 11 (50056480677171) false = box27970_14_gram50_left := by decide +kernel

private def box27970_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram50_run0 0 0 1 11 (50056480677171) true).map Grid.toRows)
private def box27970_14_gram50_right : Option (Grid 12) := box27970_14_gram50_rightRows.map Grid.ofRows
private theorem box27970_14_gram50_right_eq : splitChild? row27970Orientation.signs box27970_14_gram50_run0 0 0 1 11 (50056480677171) true = box27970_14_gram50_right := by decide +kernel

private def box27970_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram50_left.bind (run row27970Orientation.signs 5 0x43818193b09191b391b8))).map Grid.toRows)
private def box27970_14_gram51_run0 : Option (Grid 12) := box27970_14_gram51_run0Rows.map Grid.ofRows
private theorem box27970_14_gram51_run0_eq : (box27970_14_gram50_left.bind (run row27970Orientation.signs 5 0x43818193b09191b391b8)) = box27970_14_gram51_run0 := by decide +kernel

private theorem box27970_14_gram51_run : box27970_14_gram50_left.bind (run row27970Orientation.signs 5 0x43818193b09191b391b8) = box27970_14_gram51_run0 :=
  box27970_14_gram51_run0_eq

private def box27970_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram51_run0 0 0 3 11 (-107769450782871) false).map Grid.toRows)
private def box27970_14_gram51_left : Option (Grid 12) := box27970_14_gram51_leftRows.map Grid.ofRows
private theorem box27970_14_gram51_left_eq : splitChild? row27970Orientation.signs box27970_14_gram51_run0 0 0 3 11 (-107769450782871) false = box27970_14_gram51_left := by decide +kernel

private def box27970_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram51_run0 0 0 3 11 (-107769450782871) true).map Grid.toRows)
private def box27970_14_gram51_right : Option (Grid 12) := box27970_14_gram51_rightRows.map Grid.ofRows
private theorem box27970_14_gram51_right_eq : splitChild? row27970Orientation.signs box27970_14_gram51_run0 0 0 3 11 (-107769450782871) true = box27970_14_gram51_right := by decide +kernel

private def box27970_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram51_left.bind (run row27970Orientation.signs 12 0xb28121b063b996a565b3b281827163b9819398b391b3b031))).map Grid.toRows)
private def box27970_14_gram52_run0 : Option (Grid 12) := box27970_14_gram52_run0Rows.map Grid.ofRows
private theorem box27970_14_gram52_run0_eq : (box27970_14_gram51_left.bind (run row27970Orientation.signs 12 0xb28121b063b996a565b3b281827163b9819398b391b3b031)) = box27970_14_gram52_run0 := by decide +kernel

private theorem box27970_14_gram52_run : box27970_14_gram51_left.bind (run row27970Orientation.signs 12 0xb28121b063b996a565b3b281827163b9819398b391b3b031) = box27970_14_gram52_run0 :=
  box27970_14_gram52_run0_eq

private def box27970_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram52_run0 0 0 1 11 (39417421467940) false).map Grid.toRows)
private def box27970_14_gram52_left : Option (Grid 12) := box27970_14_gram52_leftRows.map Grid.ofRows
private theorem box27970_14_gram52_left_eq : splitChild? row27970Orientation.signs box27970_14_gram52_run0 0 0 1 11 (39417421467940) false = box27970_14_gram52_left := by decide +kernel

private def box27970_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram52_run0 0 0 1 11 (39417421467940) true).map Grid.toRows)
private def box27970_14_gram52_right : Option (Grid 12) := box27970_14_gram52_rightRows.map Grid.ofRows
private theorem box27970_14_gram52_right_eq : splitChild? row27970Orientation.signs box27970_14_gram52_run0 0 0 1 11 (39417421467940) true = box27970_14_gram52_right := by decide +kernel

private def box27970_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram52_left.bind (run row27970Orientation.signs 32 0x763276b1b78173613261762161b021b0b260321063b960b971b461b3819396836372607276b173b170b1b781903121b0b210321063b973b896b471b461b491b361b3b781b281b451b031))).map Grid.toRows)
private def box27970_14_gram53_run0 : Option (Grid 12) := box27970_14_gram53_run0Rows.map Grid.ofRows
private theorem box27970_14_gram53_run0_eq : (box27970_14_gram52_left.bind (run row27970Orientation.signs 32 0x763276b1b78173613261762161b021b0b260321063b960b971b461b3819396836372607276b173b170b1b781903121b0b210321063b973b896b471b461b491b361b3b781b281b451b031)) = box27970_14_gram53_run0 := by decide +kernel

private def box27970_14_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram53_run0.bind (run row27970Orientation.signs 5 0x763276b1b78173613261))).map Grid.toRows)
private def box27970_14_gram53_run32 : Option (Grid 12) := box27970_14_gram53_run32Rows.map Grid.ofRows
private theorem box27970_14_gram53_run32_eq : (box27970_14_gram53_run0.bind (run row27970Orientation.signs 5 0x763276b1b78173613261)) = box27970_14_gram53_run32 := by decide +kernel

private theorem box27970_14_gram53_run : box27970_14_gram52_left.bind (run row27970Orientation.signs 37 0x763276b1b78173613261762161b021b0b260321063b960b971b461b3819396836372607276b173b170b1b781903121b0b210321063b973b896b471b461b491b361b3b781b281b451b031) = box27970_14_gram53_run32 :=
  run_from_eq row27970Orientation.signs 32 5 0x763276b1b78173613261762161b021b0b260321063b960b971b461b3819396836372607276b173b170b1b781903121b0b210321063b973b896b471b461b491b361b3b781b281b451b031 box27970_14_gram53_run0_eq (box27970_14_gram53_run32_eq)

def box27970_14_gram53 : Tree 12 := .close 37 0x763276b1b78173613261762161b021b0b260321063b960b971b461b3819396836372607276b173b170b1b781903121b0b210321063b973b896b471b461b491b361b3b781b281b451b031
private theorem box27970_14_gram53_checked : box27970_14_gram53.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram52_left = true :=
  Tree.checkToFrom_close_eq box27970_14_gram53_run (by decide +kernel)

private def box27970_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram52_right.bind (run row27970Orientation.signs 26 0x809696839083608380636372607276b173b170b1b781321063b973b896b471b461b494b364b361b343b180b1b781b451b03121b0))).map Grid.toRows)
private def box27970_14_gram54_run0 : Option (Grid 12) := box27970_14_gram54_run0Rows.map Grid.ofRows
private theorem box27970_14_gram54_run0_eq : (box27970_14_gram52_right.bind (run row27970Orientation.signs 26 0x809696839083608380636372607276b173b170b1b781321063b973b896b471b461b494b364b361b343b180b1b781b451b03121b0)) = box27970_14_gram54_run0 := by decide +kernel

private theorem box27970_14_gram54_run : box27970_14_gram52_right.bind (run row27970Orientation.signs 26 0x809696839083608380636372607276b173b170b1b781321063b973b896b471b461b494b364b361b343b180b1b781b451b03121b0) = box27970_14_gram54_run0 :=
  box27970_14_gram54_run0_eq

def box27970_14_gram54 : Tree 12 := .close 26 0x809696839083608380636372607276b173b170b1b781321063b973b896b471b461b494b364b361b343b180b1b781b451b03121b0
private theorem box27970_14_gram54_checked : box27970_14_gram54.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram52_right = true :=
  Tree.checkToFrom_close_eq box27970_14_gram54_run (by decide +kernel)

def box27970_14_gram52 : Tree 12 := .split 12 0xb28121b063b996a565b3b281827163b9819398b391b3b031 1 11 (39417421467940) box27970_14_gram53 box27970_14_gram54
private theorem box27970_14_gram52_checked : box27970_14_gram52.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram51_left = true :=
  Tree.checkToFrom_split_eq box27970_14_gram52_run box27970_14_gram52_left_eq box27970_14_gram52_right_eq box27970_14_gram53_checked box27970_14_gram54_checked

private def box27970_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram51_right.bind (run row27970Orientation.signs 9 0xb281827121b061b3819363b998b391b3b031))).map Grid.toRows)
private def box27970_14_gram55_run0 : Option (Grid 12) := box27970_14_gram55_run0Rows.map Grid.ofRows
private theorem box27970_14_gram55_run0_eq : (box27970_14_gram51_right.bind (run row27970Orientation.signs 9 0xb281827121b061b3819363b998b391b3b031)) = box27970_14_gram55_run0 := by decide +kernel

private theorem box27970_14_gram55_run : box27970_14_gram51_right.bind (run row27970Orientation.signs 9 0xb281827121b061b3819363b998b391b3b031) = box27970_14_gram55_run0 :=
  box27970_14_gram55_run0_eq

private def box27970_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram55_run0 0 0 1 11 (39417421467940) false).map Grid.toRows)
private def box27970_14_gram55_left : Option (Grid 12) := box27970_14_gram55_leftRows.map Grid.ofRows
private theorem box27970_14_gram55_left_eq : splitChild? row27970Orientation.signs box27970_14_gram55_run0 0 0 1 11 (39417421467940) false = box27970_14_gram55_left := by decide +kernel

private def box27970_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram55_run0 0 0 1 11 (39417421467940) true).map Grid.toRows)
private def box27970_14_gram55_right : Option (Grid 12) := box27970_14_gram55_rightRows.map Grid.ofRows
private theorem box27970_14_gram55_right_eq : splitChild? row27970Orientation.signs box27970_14_gram55_run0 0 0 1 11 (39417421467940) true = box27970_14_gram55_right := by decide +kernel

private def box27970_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram55_left.bind (run row27970Orientation.signs 32 0x7362763273b163b132b17681b261762161b02180b210321063b971b461b3819396836372607276b173b132b170b1b781b281827161b021b0b210321063b973b896b471b494b391b343b180b1b781b281b451b03121b0))).map Grid.toRows)
private def box27970_14_gram56_run0 : Option (Grid 12) := box27970_14_gram56_run0Rows.map Grid.ofRows
private theorem box27970_14_gram56_run0_eq : (box27970_14_gram55_left.bind (run row27970Orientation.signs 32 0x7362763273b163b132b17681b261762161b02180b210321063b971b461b3819396836372607276b173b132b170b1b781b281827161b021b0b210321063b973b896b471b494b391b343b180b1b781b281b451b03121b0)) = box27970_14_gram56_run0 := by decide +kernel

private def box27970_14_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram56_run0.bind (run row27970Orientation.signs 11 0x7362763273b163b132b17681b261762161b02180b210))).map Grid.toRows)
private def box27970_14_gram56_run32 : Option (Grid 12) := box27970_14_gram56_run32Rows.map Grid.ofRows
private theorem box27970_14_gram56_run32_eq : (box27970_14_gram56_run0.bind (run row27970Orientation.signs 11 0x7362763273b163b132b17681b261762161b02180b210)) = box27970_14_gram56_run32 := by decide +kernel

private theorem box27970_14_gram56_run : box27970_14_gram55_left.bind (run row27970Orientation.signs 43 0x7362763273b163b132b17681b261762161b02180b210321063b971b461b3819396836372607276b173b132b170b1b781b281827161b021b0b210321063b973b896b471b494b391b343b180b1b781b281b451b03121b0) = box27970_14_gram56_run32 :=
  run_from_eq row27970Orientation.signs 32 11 0x7362763273b163b132b17681b261762161b02180b210321063b971b461b3819396836372607276b173b132b170b1b781b281827161b021b0b210321063b973b896b471b494b391b343b180b1b781b281b451b03121b0 box27970_14_gram56_run0_eq (box27970_14_gram56_run32_eq)

def box27970_14_gram56 : Tree 12 := .close 43 0x7362763273b163b132b17681b261762161b02180b210321063b971b461b3819396836372607276b173b132b170b1b781b281827161b021b0b210321063b973b896b471b494b391b343b180b1b781b281b451b03121b0
private theorem box27970_14_gram56_checked : box27970_14_gram56.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram55_left = true :=
  Tree.checkToFrom_close_eq box27970_14_gram56_run (by decide +kernel)

private def box27970_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram55_right.bind (run row27970Orientation.signs 24 0x40a9a0b6ba43607276b170b1b781ba41903161b061b8a395a09571b4a05495b394b353b143b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_14_gram57_run0 : Option (Grid 12) := box27970_14_gram57_run0Rows.map Grid.ofRows
private theorem box27970_14_gram57_run0_eq : (box27970_14_gram55_right.bind (run row27970Orientation.signs 24 0x40a9a0b6ba43607276b170b1b781ba41903161b061b8a395a09571b4a05495b394b353b143b150b140b1b781b451b031)) = box27970_14_gram57_run0 := by decide +kernel

private theorem box27970_14_gram57_run : box27970_14_gram55_right.bind (run row27970Orientation.signs 24 0x40a9a0b6ba43607276b170b1b781ba41903161b061b8a395a09571b4a05495b394b353b143b150b140b1b781b451b031) = box27970_14_gram57_run0 :=
  box27970_14_gram57_run0_eq

def box27970_14_gram57 : Tree 12 := .close 24 0x40a9a0b6ba43607276b170b1b781ba41903161b061b8a395a09571b4a05495b394b353b143b150b140b1b781b451b031
private theorem box27970_14_gram57_checked : box27970_14_gram57.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram55_right = true :=
  Tree.checkToFrom_close_eq box27970_14_gram57_run (by decide +kernel)

def box27970_14_gram55 : Tree 12 := .split 9 0xb281827121b061b3819363b998b391b3b031 1 11 (39417421467940) box27970_14_gram56 box27970_14_gram57
private theorem box27970_14_gram55_checked : box27970_14_gram55.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram51_right = true :=
  Tree.checkToFrom_split_eq box27970_14_gram55_run box27970_14_gram55_left_eq box27970_14_gram55_right_eq box27970_14_gram56_checked box27970_14_gram57_checked

def box27970_14_gram51 : Tree 12 := .split 5 0x43818193b09191b391b8 3 11 (-107769450782871) box27970_14_gram52 box27970_14_gram55
private theorem box27970_14_gram51_checked : box27970_14_gram51.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram50_left = true :=
  Tree.checkToFrom_split_eq box27970_14_gram51_run box27970_14_gram51_left_eq box27970_14_gram51_right_eq box27970_14_gram52_checked box27970_14_gram55_checked

private def box27970_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram50_right.bind (run row27970Orientation.signs 5 0xb274b78143b8b451b031))).map Grid.toRows)
private def box27970_14_gram58_run0 : Option (Grid 12) := box27970_14_gram58_run0Rows.map Grid.ofRows
private theorem box27970_14_gram58_run0_eq : (box27970_14_gram50_right.bind (run row27970Orientation.signs 5 0xb274b78143b8b451b031)) = box27970_14_gram58_run0 := by decide +kernel

private theorem box27970_14_gram58_run : box27970_14_gram50_right.bind (run row27970Orientation.signs 5 0xb274b78143b8b451b031) = box27970_14_gram58_run0 :=
  box27970_14_gram58_run0_eq

private def box27970_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram58_run0 0 0 3 11 (-107769450782871) false).map Grid.toRows)
private def box27970_14_gram58_left : Option (Grid 12) := box27970_14_gram58_leftRows.map Grid.ofRows
private theorem box27970_14_gram58_left_eq : splitChild? row27970Orientation.signs box27970_14_gram58_run0 0 0 3 11 (-107769450782871) false = box27970_14_gram58_left := by decide +kernel

private def box27970_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram58_run0 0 0 3 11 (-107769450782871) true).map Grid.toRows)
private def box27970_14_gram58_right : Option (Grid 12) := box27970_14_gram58_rightRows.map Grid.ofRows
private theorem box27970_14_gram58_right_eq : splitChild? row27970Orientation.signs box27970_14_gram58_run0 0 0 3 11 (-107769450782871) true = box27970_14_gram58_right := by decide +kernel

private def box27970_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram58_left.bind (run row27970Orientation.signs 6 0xb04343b143b891b898b381b3))).map Grid.toRows)
private def box27970_14_gram59_run0 : Option (Grid 12) := box27970_14_gram59_run0Rows.map Grid.ofRows
private theorem box27970_14_gram59_run0_eq : (box27970_14_gram58_left.bind (run row27970Orientation.signs 6 0xb04343b143b891b898b381b3)) = box27970_14_gram59_run0 := by decide +kernel

private theorem box27970_14_gram59_run : box27970_14_gram58_left.bind (run row27970Orientation.signs 6 0xb04343b143b891b898b381b3) = box27970_14_gram59_run0 :=
  box27970_14_gram59_run0_eq

private def box27970_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram59_run0 0 0 1 11 (60695539886401) false).map Grid.toRows)
private def box27970_14_gram59_left : Option (Grid 12) := box27970_14_gram59_leftRows.map Grid.ofRows
private theorem box27970_14_gram59_left_eq : splitChild? row27970Orientation.signs box27970_14_gram59_run0 0 0 1 11 (60695539886401) false = box27970_14_gram59_left := by decide +kernel

private def box27970_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram59_run0 0 0 1 11 (60695539886401) true).map Grid.toRows)
private def box27970_14_gram59_right : Option (Grid 12) := box27970_14_gram59_rightRows.map Grid.ofRows
private theorem box27970_14_gram59_right_eq : splitChild? row27970Orientation.signs box27970_14_gram59_run0 0 0 1 11 (60695539886401) true = box27970_14_gram59_right := by decide +kernel

private def box27970_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram59_left.bind (run row27970Orientation.signs 24 0x706276b170b160b1b78161b071b4607276b170b1b78171b461b461b38193b78163b996b494b391b381b343b1b451b031))).map Grid.toRows)
private def box27970_14_gram60_run0 : Option (Grid 12) := box27970_14_gram60_run0Rows.map Grid.ofRows
private theorem box27970_14_gram60_run0_eq : (box27970_14_gram59_left.bind (run row27970Orientation.signs 24 0x706276b170b160b1b78161b071b4607276b170b1b78171b461b461b38193b78163b996b494b391b381b343b1b451b031)) = box27970_14_gram60_run0 := by decide +kernel

private theorem box27970_14_gram60_run : box27970_14_gram59_left.bind (run row27970Orientation.signs 24 0x706276b170b160b1b78161b071b4607276b170b1b78171b461b461b38193b78163b996b494b391b381b343b1b451b031) = box27970_14_gram60_run0 :=
  box27970_14_gram60_run0_eq

def box27970_14_gram60 : Tree 12 := .close 24 0x706276b170b160b1b78161b071b4607276b170b1b78171b461b461b38193b78163b996b494b391b381b343b1b451b031
private theorem box27970_14_gram60_checked : box27970_14_gram60.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram59_left = true :=
  Tree.checkToFrom_close_eq box27970_14_gram60_run (by decide +kernel)

private def box27970_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram59_right.bind (run row27970Orientation.signs 32 0x42a9a2b692b6b2a6a25352b142b1b2819281827121b094a0ba90ba40a3b9b2a6a253a062ba40321071b4a25360b2a06252b1b78121b052903210b2a692a671b452749283a253b781827152b042b021b03210b2a671b4a253b78152b021b03210b2a6a25394b021b0321060b9b2a690835273ba53a253a053ba4352b180b121b0321073b8a39575b480b4b27495b381939683527353b1b781534142b021b063b973b875b463b471b4b27491b381b3a09384b143b142b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_14_gram61_run0 : Option (Grid 12) := box27970_14_gram61_run0Rows.map Grid.ofRows
private theorem box27970_14_gram61_run0_eq : (box27970_14_gram59_right.bind (run row27970Orientation.signs 32 0x42a9a2b692b6b2a6a25352b142b1b2819281827121b094a0ba90ba40a3b9b2a6a253a062ba40321071b4a25360b2a06252b1b78121b052903210b2a692a671b452749283a253b781827152b042b021b03210b2a671b4a253b78152b021b03210b2a6a25394b021b0321060b9b2a690835273ba53a253a053ba4352b180b121b0321073b8a39575b480b4b27495b381939683527353b1b781534142b021b063b973b875b463b471b4b27491b381b3a09384b143b142b150b140b1b781b451b031)) = box27970_14_gram61_run0 := by decide +kernel

private def box27970_14_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram61_run0.bind (run row27970Orientation.signs 32 0x42a9a2b692b6b2a6a25352b142b1b2819281827121b094a0ba90ba40a3b9b2a6a253a062ba40321071b4a25360b2a06252b1b78121b052903210b2a692a671b452749283a253b781827152b042b021b03210b2a671b4a253b78152b021b03210b2a6a25394b021b0321060b9b2a690835273ba53a253a053ba4352b180b121b0))).map Grid.toRows)
private def box27970_14_gram61_run32 : Option (Grid 12) := box27970_14_gram61_run32Rows.map Grid.ofRows
private theorem box27970_14_gram61_run32_eq : (box27970_14_gram61_run0.bind (run row27970Orientation.signs 32 0x42a9a2b692b6b2a6a25352b142b1b2819281827121b094a0ba90ba40a3b9b2a6a253a062ba40321071b4a25360b2a06252b1b78121b052903210b2a692a671b452749283a253b781827152b042b021b03210b2a671b4a253b78152b021b03210b2a6a25394b021b0321060b9b2a690835273ba53a253a053ba4352b180b121b0)) = box27970_14_gram61_run32 := by decide +kernel

private def box27970_14_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram61_run32.bind (run row27970Orientation.signs 32 0x42a9a2b692b6b2a6a25352b142b1b2819281827121b094a0ba90ba40a3b9b2a6a253a062ba40321071b4a25360b2a06252b1b78121b052903210b2a692a671b4))).map Grid.toRows)
private def box27970_14_gram61_run64 : Option (Grid 12) := box27970_14_gram61_run64Rows.map Grid.ofRows
private theorem box27970_14_gram61_run64_eq : (box27970_14_gram61_run32.bind (run row27970Orientation.signs 32 0x42a9a2b692b6b2a6a25352b142b1b2819281827121b094a0ba90ba40a3b9b2a6a253a062ba40321071b4a25360b2a06252b1b78121b052903210b2a692a671b4)) = box27970_14_gram61_run64 := by decide +kernel

private theorem box27970_14_gram61_run : box27970_14_gram59_right.bind (run row27970Orientation.signs 96 0x42a9a2b692b6b2a6a25352b142b1b2819281827121b094a0ba90ba40a3b9b2a6a253a062ba40321071b4a25360b2a06252b1b78121b052903210b2a692a671b452749283a253b781827152b042b021b03210b2a671b4a253b78152b021b03210b2a6a25394b021b0321060b9b2a690835273ba53a253a053ba4352b180b121b0321073b8a39575b480b4b27495b381939683527353b1b781534142b021b063b973b875b463b471b4b27491b381b3a09384b143b142b150b140b1b781b451b031) = box27970_14_gram61_run64 :=
  run_from_eq row27970Orientation.signs 32 64 0x42a9a2b692b6b2a6a25352b142b1b2819281827121b094a0ba90ba40a3b9b2a6a253a062ba40321071b4a25360b2a06252b1b78121b052903210b2a692a671b452749283a253b781827152b042b021b03210b2a671b4a253b78152b021b03210b2a6a25394b021b0321060b9b2a690835273ba53a253a053ba4352b180b121b0321073b8a39575b480b4b27495b381939683527353b1b781534142b021b063b973b875b463b471b4b27491b381b3a09384b143b142b150b140b1b781b451b031 box27970_14_gram61_run0_eq (run_from_eq row27970Orientation.signs 32 32 0x42a9a2b692b6b2a6a25352b142b1b2819281827121b094a0ba90ba40a3b9b2a6a253a062ba40321071b4a25360b2a06252b1b78121b052903210b2a692a671b452749283a253b781827152b042b021b03210b2a671b4a253b78152b021b03210b2a6a25394b021b0321060b9b2a690835273ba53a253a053ba4352b180b121b0 box27970_14_gram61_run32_eq (box27970_14_gram61_run64_eq))

def box27970_14_gram61 : Tree 12 := .close 96 0x42a9a2b692b6b2a6a25352b142b1b2819281827121b094a0ba90ba40a3b9b2a6a253a062ba40321071b4a25360b2a06252b1b78121b052903210b2a692a671b452749283a253b781827152b042b021b03210b2a671b4a253b78152b021b03210b2a6a25394b021b0321060b9b2a690835273ba53a253a053ba4352b180b121b0321073b8a39575b480b4b27495b381939683527353b1b781534142b021b063b973b875b463b471b4b27491b381b3a09384b143b142b150b140b1b781b451b031
private theorem box27970_14_gram61_checked : box27970_14_gram61.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram59_right = true :=
  Tree.checkToFrom_close_eq box27970_14_gram61_run (by decide +kernel)

def box27970_14_gram59 : Tree 12 := .split 6 0xb04343b143b891b898b381b3 1 11 (60695539886401) box27970_14_gram60 box27970_14_gram61
private theorem box27970_14_gram59_checked : box27970_14_gram59.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram58_left = true :=
  Tree.checkToFrom_split_eq box27970_14_gram59_run box27970_14_gram59_left_eq box27970_14_gram59_right_eq box27970_14_gram60_checked box27970_14_gram61_checked

private def box27970_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram58_right.bind (run row27970Orientation.signs 24 0x71b4b78171b4b78171b4b78171b4b78171b4b7813210819321b091b361b3b03163b991b896b498b394b381b3b04343b1))).map Grid.toRows)
private def box27970_14_gram62_run0 : Option (Grid 12) := box27970_14_gram62_run0Rows.map Grid.ofRows
private theorem box27970_14_gram62_run0_eq : (box27970_14_gram58_right.bind (run row27970Orientation.signs 24 0x71b4b78171b4b78171b4b78171b4b78171b4b7813210819321b091b361b3b03163b991b896b498b394b381b3b04343b1)) = box27970_14_gram62_run0 := by decide +kernel

private theorem box27970_14_gram62_run : box27970_14_gram58_right.bind (run row27970Orientation.signs 24 0x71b4b78171b4b78171b4b78171b4b78171b4b7813210819321b091b361b3b03163b991b896b498b394b381b3b04343b1) = box27970_14_gram62_run0 :=
  box27970_14_gram62_run0_eq

private def box27970_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram62_run0 0 0 1 11 (60695539886401) false).map Grid.toRows)
private def box27970_14_gram62_left : Option (Grid 12) := box27970_14_gram62_leftRows.map Grid.ofRows
private theorem box27970_14_gram62_left_eq : splitChild? row27970Orientation.signs box27970_14_gram62_run0 0 0 1 11 (60695539886401) false = box27970_14_gram62_left := by decide +kernel

private def box27970_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram62_run0 0 0 1 11 (60695539886401) true).map Grid.toRows)
private def box27970_14_gram62_right : Option (Grid 12) := box27970_14_gram62_rightRows.map Grid.ofRows
private theorem box27970_14_gram62_right_eq : splitChild? row27970Orientation.signs box27970_14_gram62_run0 0 0 1 11 (60695539886401) true = box27970_14_gram62_right := by decide +kernel

private def box27970_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram62_left.bind (run row27970Orientation.signs 24 0x40a9a0b6b0a6ba43a043607276b170b160b1b781903161b0a395a09571b4a05495b353b143b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_14_gram63_run0 : Option (Grid 12) := box27970_14_gram63_run0Rows.map Grid.ofRows
private theorem box27970_14_gram63_run0_eq : (box27970_14_gram62_left.bind (run row27970Orientation.signs 24 0x40a9a0b6b0a6ba43a043607276b170b160b1b781903161b0a395a09571b4a05495b353b143b150b140b1b781b451b031)) = box27970_14_gram63_run0 := by decide +kernel

private theorem box27970_14_gram63_run : box27970_14_gram62_left.bind (run row27970Orientation.signs 24 0x40a9a0b6b0a6ba43a043607276b170b160b1b781903161b0a395a09571b4a05495b353b143b150b140b1b781b451b031) = box27970_14_gram63_run0 :=
  box27970_14_gram63_run0_eq

def box27970_14_gram63 : Tree 12 := .close 24 0x40a9a0b6b0a6ba43a043607276b170b160b1b781903161b0a395a09571b4a05495b353b143b150b140b1b781b451b031
private theorem box27970_14_gram63_checked : box27970_14_gram63.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram62_left = true :=
  Tree.checkToFrom_close_eq box27970_14_gram63_run (by decide +kernel)

private def box27970_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram62_right.bind (run row27970Orientation.signs 32 0xb0a6ba43a04360b2a06260b1b281a281827121b0a8b9a3b9b2a671b461b48193a253ba43b781527121b0a395a09575b471b4a194b274a05495b394b391b361b353b143b152b142b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_14_gram64_run0 : Option (Grid 12) := box27970_14_gram64_run0Rows.map Grid.ofRows
private theorem box27970_14_gram64_run0_eq : (box27970_14_gram62_right.bind (run row27970Orientation.signs 32 0xb0a6ba43a04360b2a06260b1b281a281827121b0a8b9a3b9b2a671b461b48193a253ba43b781527121b0a395a09575b471b4a194b274a05495b394b391b361b353b143b152b142b150b140b1b781b451b031)) = box27970_14_gram64_run0 := by decide +kernel

private def box27970_14_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram64_run0.bind (run row27970Orientation.signs 9 0xb0a6ba43a04360b2a06260b1b281a2818271))).map Grid.toRows)
private def box27970_14_gram64_run32 : Option (Grid 12) := box27970_14_gram64_run32Rows.map Grid.ofRows
private theorem box27970_14_gram64_run32_eq : (box27970_14_gram64_run0.bind (run row27970Orientation.signs 9 0xb0a6ba43a04360b2a06260b1b281a2818271)) = box27970_14_gram64_run32 := by decide +kernel

private theorem box27970_14_gram64_run : box27970_14_gram62_right.bind (run row27970Orientation.signs 41 0xb0a6ba43a04360b2a06260b1b281a281827121b0a8b9a3b9b2a671b461b48193a253ba43b781527121b0a395a09575b471b4a194b274a05495b394b391b361b353b143b152b142b150b140b1b781b451b031) = box27970_14_gram64_run32 :=
  run_from_eq row27970Orientation.signs 32 9 0xb0a6ba43a04360b2a06260b1b281a281827121b0a8b9a3b9b2a671b461b48193a253ba43b781527121b0a395a09575b471b4a194b274a05495b394b391b361b353b143b152b142b150b140b1b781b451b031 box27970_14_gram64_run0_eq (box27970_14_gram64_run32_eq)

def box27970_14_gram64 : Tree 12 := .close 41 0xb0a6ba43a04360b2a06260b1b281a281827121b0a8b9a3b9b2a671b461b48193a253ba43b781527121b0a395a09575b471b4a194b274a05495b394b391b361b353b143b152b142b150b140b1b781b451b031
private theorem box27970_14_gram64_checked : box27970_14_gram64.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram62_right = true :=
  Tree.checkToFrom_close_eq box27970_14_gram64_run (by decide +kernel)

def box27970_14_gram62 : Tree 12 := .split 24 0x71b4b78171b4b78171b4b78171b4b78171b4b7813210819321b091b361b3b03163b991b896b498b394b381b3b04343b1 1 11 (60695539886401) box27970_14_gram63 box27970_14_gram64
private theorem box27970_14_gram62_checked : box27970_14_gram62.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram58_right = true :=
  Tree.checkToFrom_split_eq box27970_14_gram62_run box27970_14_gram62_left_eq box27970_14_gram62_right_eq box27970_14_gram63_checked box27970_14_gram64_checked

def box27970_14_gram58 : Tree 12 := .split 5 0xb274b78143b8b451b031 3 11 (-107769450782871) box27970_14_gram59 box27970_14_gram62
private theorem box27970_14_gram58_checked : box27970_14_gram58.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram50_right = true :=
  Tree.checkToFrom_split_eq box27970_14_gram58_run box27970_14_gram58_left_eq box27970_14_gram58_right_eq box27970_14_gram59_checked box27970_14_gram62_checked

def box27970_14_gram50 : Tree 12 := .split 1 0x98b3 1 11 (50056480677171) box27970_14_gram51 box27970_14_gram58
theorem box27970_14_gram50_checked : box27970_14_gram50.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram49_left = true :=
  Tree.checkToFrom_split_eq box27970_14_gram50_run box27970_14_gram50_left_eq box27970_14_gram50_right_eq box27970_14_gram51_checked box27970_14_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
