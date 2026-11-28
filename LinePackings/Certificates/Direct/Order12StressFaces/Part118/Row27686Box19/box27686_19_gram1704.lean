module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram1704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1664_right.bind (run row27686Orientation.signs 15 0x3210827321303210213032102130a2739273a37143713271873175317031))).map Grid.toRows)
private def box27686_19_gram1704_run0 : Option (Grid 12) := box27686_19_gram1704_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1704_run0_eq : (box27686_19_gram1664_right.bind (run row27686Orientation.signs 15 0x3210827321303210213032102130a2739273a37143713271873175317031)) = box27686_19_gram1704_run0 := by decide +kernel

private theorem box27686_19_gram1704_run : box27686_19_gram1664_right.bind (run row27686Orientation.signs 15 0x3210827321303210213032102130a2739273a37143713271873175317031) = box27686_19_gram1704_run0 :=
  box27686_19_gram1704_run0_eq

private def box27686_19_gram1704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1704_run0 0 0 1 10 (92719166090920) false).map Grid.toRows)
private def box27686_19_gram1704_left : Option (Grid 12) := box27686_19_gram1704_leftRows.map Grid.ofRows
private theorem box27686_19_gram1704_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1704_run0 0 0 1 10 (92719166090920) false = box27686_19_gram1704_left := by decide +kernel

private def box27686_19_gram1704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1704_run0 0 0 1 10 (92719166090920) true).map Grid.toRows)
private def box27686_19_gram1704_right : Option (Grid 12) := box27686_19_gram1704_rightRows.map Grid.ofRows
private theorem box27686_19_gram1704_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1704_run0 0 0 1 10 (92719166090920) true = box27686_19_gram1704_right := by decide +kernel

private def box27686_19_gram1705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1704_left.bind (run row27686Orientation.signs 12 0x9741973191747183817387a19731917497837183817387a1))).map Grid.toRows)
private def box27686_19_gram1705_run0 : Option (Grid 12) := box27686_19_gram1705_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1705_run0_eq : (box27686_19_gram1704_left.bind (run row27686Orientation.signs 12 0x9741973191747183817387a19731917497837183817387a1)) = box27686_19_gram1705_run0 := by decide +kernel

private theorem box27686_19_gram1705_run : box27686_19_gram1704_left.bind (run row27686Orientation.signs 12 0x9741973191747183817387a19731917497837183817387a1) = box27686_19_gram1705_run0 :=
  box27686_19_gram1705_run0_eq

def box27686_19_gram1705 : Tree 12 := .close 12 0x9741973191747183817387a19731917497837183817387a1
private theorem box27686_19_gram1705_checked : box27686_19_gram1705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1704_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1705_run (by decide +kernel)

private def box27686_19_gram1706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1704_right.bind (run row27686Orientation.signs 12 0xa98098308073914387a1a051504387a275a154a182a1a271))).map Grid.toRows)
private def box27686_19_gram1706_run0 : Option (Grid 12) := box27686_19_gram1706_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1706_run0_eq : (box27686_19_gram1704_right.bind (run row27686Orientation.signs 12 0xa98098308073914387a1a051504387a275a154a182a1a271)) = box27686_19_gram1706_run0 := by decide +kernel

private theorem box27686_19_gram1706_run : box27686_19_gram1704_right.bind (run row27686Orientation.signs 12 0xa98098308073914387a1a051504387a275a154a182a1a271) = box27686_19_gram1706_run0 :=
  box27686_19_gram1706_run0_eq

private def box27686_19_gram1706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1706_run0 0 0 1 7 (-38837544570680) false).map Grid.toRows)
private def box27686_19_gram1706_left : Option (Grid 12) := box27686_19_gram1706_leftRows.map Grid.ofRows
private theorem box27686_19_gram1706_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1706_run0 0 0 1 7 (-38837544570680) false = box27686_19_gram1706_left := by decide +kernel

private def box27686_19_gram1706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1706_run0 0 0 1 7 (-38837544570680) true).map Grid.toRows)
private def box27686_19_gram1706_right : Option (Grid 12) := box27686_19_gram1706_rightRows.map Grid.ofRows
private theorem box27686_19_gram1706_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1706_run0 0 0 1 7 (-38837544570680) true = box27686_19_gram1706_right := by decide +kernel

private def box27686_19_gram1707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1706_left.bind (run row27686Orientation.signs 5 0x81a771a5a17587317531))).map Grid.toRows)
private def box27686_19_gram1707_run0 : Option (Grid 12) := box27686_19_gram1707_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1707_run0_eq : (box27686_19_gram1706_left.bind (run row27686Orientation.signs 5 0x81a771a5a17587317531)) = box27686_19_gram1707_run0 := by decide +kernel

private theorem box27686_19_gram1707_run : box27686_19_gram1706_left.bind (run row27686Orientation.signs 5 0x81a771a5a17587317531) = box27686_19_gram1707_run0 :=
  box27686_19_gram1707_run0_eq

def box27686_19_gram1707 : Tree 12 := .close 5 0x81a771a5a17587317531
private theorem box27686_19_gram1707_checked : box27686_19_gram1707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1706_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1707_run (by decide +kernel)

private def box27686_19_gram1708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1706_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759871867176216175762176929672615252719741954197315431923192a0a980213032a7a07380739143904376a2a37275a1a971a3714371a271705197317031))).map Grid.toRows)
private def box27686_19_gram1708_run0 : Option (Grid 12) := box27686_19_gram1708_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1708_run0_eq : (box27686_19_gram1706_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759871867176216175762176929672615252719741954197315431923192a0a980213032a7a07380739143904376a2a37275a1a971a3714371a271705197317031)) = box27686_19_gram1708_run0 := by decide +kernel

private def box27686_19_gram1708_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1708_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69675))).map Grid.toRows)
private def box27686_19_gram1708_run32 : Option (Grid 12) := box27686_19_gram1708_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1708_run32_eq : (box27686_19_gram1708_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69675)) = box27686_19_gram1708_run32 := by decide +kernel

private theorem box27686_19_gram1708_run : box27686_19_gram1706_right.bind (run row27686Orientation.signs 36 0x86b996b898b696759871867176216175762176929672615252719741954197315431923192a0a980213032a7a07380739143904376a2a37275a1a971a3714371a271705197317031) = box27686_19_gram1708_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x86b996b898b696759871867176216175762176929672615252719741954197315431923192a0a980213032a7a07380739143904376a2a37275a1a971a3714371a271705197317031 box27686_19_gram1708_run0_eq (box27686_19_gram1708_run32_eq)

def box27686_19_gram1708 : Tree 12 := .close 36 0x86b996b898b696759871867176216175762176929672615252719741954197315431923192a0a980213032a7a07380739143904376a2a37275a1a971a3714371a271705197317031
private theorem box27686_19_gram1708_checked : box27686_19_gram1708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1706_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1708_run (by decide +kernel)

def box27686_19_gram1706 : Tree 12 := .split 12 0xa98098308073914387a1a051504387a275a154a182a1a271 1 7 (-38837544570680) box27686_19_gram1707 box27686_19_gram1708
private theorem box27686_19_gram1706_checked : box27686_19_gram1706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1704_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1706_run box27686_19_gram1706_left_eq box27686_19_gram1706_right_eq box27686_19_gram1707_checked box27686_19_gram1708_checked

def box27686_19_gram1704 : Tree 12 := .split 15 0x3210827321303210213032102130a2739273a37143713271873175317031 1 10 (92719166090920) box27686_19_gram1705 box27686_19_gram1706
theorem box27686_19_gram1704_checked : box27686_19_gram1704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1664_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1704_run box27686_19_gram1704_left_eq box27686_19_gram1704_right_eq box27686_19_gram1705_checked box27686_19_gram1706_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
