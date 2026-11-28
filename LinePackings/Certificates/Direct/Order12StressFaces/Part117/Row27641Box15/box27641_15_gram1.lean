module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box15.Bounds

/-! # Gram checks for row 27641 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27641_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram0_left.bind (run row27641Orientation.signs 10 0x86b9b8a99654a841a6b975a954a9a9b5a395a195))).map Grid.toRows)
private def box27641_15_gram1_run0 : Option (Grid 12) := box27641_15_gram1_run0Rows.map Grid.ofRows
private theorem box27641_15_gram1_run0_eq : (box27641_15_gram0_left.bind (run row27641Orientation.signs 10 0x86b9b8a99654a841a6b975a954a9a9b5a395a195)) = box27641_15_gram1_run0 := by decide +kernel

private theorem box27641_15_gram1_run : box27641_15_gram0_left.bind (run row27641Orientation.signs 10 0x86b9b8a99654a841a6b975a954a9a9b5a395a195) = box27641_15_gram1_run0 :=
  box27641_15_gram1_run0_eq

private def box27641_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram1_run0 0 0 1 9 (94943742341968) false).map Grid.toRows)
private def box27641_15_gram1_left : Option (Grid 12) := box27641_15_gram1_leftRows.map Grid.ofRows
private theorem box27641_15_gram1_left_eq : splitChild? row27641Orientation.signs box27641_15_gram1_run0 0 0 1 9 (94943742341968) false = box27641_15_gram1_left := by decide +kernel

private def box27641_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram1_run0 0 0 1 9 (94943742341968) true).map Grid.toRows)
private def box27641_15_gram1_right : Option (Grid 12) := box27641_15_gram1_rightRows.map Grid.ofRows
private theorem box27641_15_gram1_right_eq : splitChild? row27641Orientation.signs box27641_15_gram1_run0 0 0 1 9 (94943742341968) true = box27641_15_gram1_right := by decide +kernel

private def box27641_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram1_left.bind (run row27641Orientation.signs 17 0x73a9739897a8a89797a8a89797a8a897a8418193a34197a871a5a195918484934391))).map Grid.toRows)
private def box27641_15_gram2_run0 : Option (Grid 12) := box27641_15_gram2_run0Rows.map Grid.ofRows
private theorem box27641_15_gram2_run0_eq : (box27641_15_gram1_left.bind (run row27641Orientation.signs 17 0x73a9739897a8a89797a8a89797a8a897a8418193a34197a871a5a195918484934391)) = box27641_15_gram2_run0 := by decide +kernel

private theorem box27641_15_gram2_run : box27641_15_gram1_left.bind (run row27641Orientation.signs 17 0x73a9739897a8a89797a8a89797a8a897a8418193a34197a871a5a195918484934391) = box27641_15_gram2_run0 :=
  box27641_15_gram2_run0_eq

private def box27641_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram2_run0 0 0 5 9 (-127496583804042) false).map Grid.toRows)
private def box27641_15_gram2_left : Option (Grid 12) := box27641_15_gram2_leftRows.map Grid.ofRows
private theorem box27641_15_gram2_left_eq : splitChild? row27641Orientation.signs box27641_15_gram2_run0 0 0 5 9 (-127496583804042) false = box27641_15_gram2_left := by decide +kernel

private def box27641_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram2_run0 0 0 5 9 (-127496583804042) true).map Grid.toRows)
private def box27641_15_gram2_right : Option (Grid 12) := box27641_15_gram2_rightRows.map Grid.ofRows
private theorem box27641_15_gram2_right_eq : splitChild? row27641Orientation.signs box27641_15_gram2_run0 0 0 5 9 (-127496583804042) true = box27641_15_gram2_right := by decide +kernel

private def box27641_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram2_left.bind (run row27641Orientation.signs 1 0xa9b5))).map Grid.toRows)
private def box27641_15_gram3_run0 : Option (Grid 12) := box27641_15_gram3_run0Rows.map Grid.ofRows
private theorem box27641_15_gram3_run0_eq : (box27641_15_gram2_left.bind (run row27641Orientation.signs 1 0xa9b5)) = box27641_15_gram3_run0 := by decide +kernel

private theorem box27641_15_gram3_run : box27641_15_gram2_left.bind (run row27641Orientation.signs 1 0xa9b5) = box27641_15_gram3_run0 :=
  box27641_15_gram3_run0_eq

def box27641_15_gram3 : Tree 12 := .close 1 0xa9b5
private theorem box27641_15_gram3_checked : box27641_15_gram3.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box27641_15_gram3_run (by decide +kernel)

private def box27641_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram2_right.bind (run row27641Orientation.signs 2 0xb3a9ba95))).map Grid.toRows)
private def box27641_15_gram4_run0 : Option (Grid 12) := box27641_15_gram4_run0Rows.map Grid.ofRows
private theorem box27641_15_gram4_run0_eq : (box27641_15_gram2_right.bind (run row27641Orientation.signs 2 0xb3a9ba95)) = box27641_15_gram4_run0 := by decide +kernel

private theorem box27641_15_gram4_run : box27641_15_gram2_right.bind (run row27641Orientation.signs 2 0xb3a9ba95) = box27641_15_gram4_run0 :=
  box27641_15_gram4_run0_eq

private def box27641_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram4_run0 0 0 1 9 (77265201571579) false).map Grid.toRows)
private def box27641_15_gram4_left : Option (Grid 12) := box27641_15_gram4_leftRows.map Grid.ofRows
private theorem box27641_15_gram4_left_eq : splitChild? row27641Orientation.signs box27641_15_gram4_run0 0 0 1 9 (77265201571579) false = box27641_15_gram4_left := by decide +kernel

private def box27641_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram4_run0 0 0 1 9 (77265201571579) true).map Grid.toRows)
private def box27641_15_gram4_right : Option (Grid 12) := box27641_15_gram4_rightRows.map Grid.ofRows
private theorem box27641_15_gram4_right_eq : splitChild? row27641Orientation.signs box27641_15_gram4_run0 0 0 1 9 (77265201571579) true = box27641_15_gram4_right := by decide +kernel

private def box27641_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram4_left.bind (run row27641Orientation.signs 19 0xa0877062a09180917681a841864171a961a486948194609491848493a6918691439196419041))).map Grid.toRows)
private def box27641_15_gram5_run0 : Option (Grid 12) := box27641_15_gram5_run0Rows.map Grid.ofRows
private theorem box27641_15_gram5_run0_eq : (box27641_15_gram4_left.bind (run row27641Orientation.signs 19 0xa0877062a09180917681a841864171a961a486948194609491848493a6918691439196419041)) = box27641_15_gram5_run0 := by decide +kernel

private theorem box27641_15_gram5_run : box27641_15_gram4_left.bind (run row27641Orientation.signs 19 0xa0877062a09180917681a841864171a961a486948194609491848493a6918691439196419041) = box27641_15_gram5_run0 :=
  box27641_15_gram5_run0_eq

def box27641_15_gram5 : Tree 12 := .close 19 0xa0877062a09180917681a841864171a961a486948194609491848493a6918691439196419041
private theorem box27641_15_gram5_checked : box27641_15_gram5.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box27641_15_gram5_run (by decide +kernel)

private def box27641_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram4_right.bind (run row27641Orientation.signs 32 0x9064607296817681867186417190762071a970a997a8a89761a46094a6b37062a6918491a09197817681a84196418641a341403171a9a19561a46394609481937193a69186918491439196419031))).map Grid.toRows)
private def box27641_15_gram6_run0 : Option (Grid 12) := box27641_15_gram6_run0Rows.map Grid.ofRows
private theorem box27641_15_gram6_run0_eq : (box27641_15_gram4_right.bind (run row27641Orientation.signs 32 0x9064607296817681867186417190762071a970a997a8a89761a46094a6b37062a6918491a09197817681a84196418641a341403171a9a19561a46394609481937193a69186918491439196419031)) = box27641_15_gram6_run0 := by decide +kernel

private def box27641_15_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram6_run0.bind (run row27641Orientation.signs 7 0x9064607296817681867186417190))).map Grid.toRows)
private def box27641_15_gram6_run32 : Option (Grid 12) := box27641_15_gram6_run32Rows.map Grid.ofRows
private theorem box27641_15_gram6_run32_eq : (box27641_15_gram6_run0.bind (run row27641Orientation.signs 7 0x9064607296817681867186417190)) = box27641_15_gram6_run32 := by decide +kernel

private theorem box27641_15_gram6_run : box27641_15_gram4_right.bind (run row27641Orientation.signs 39 0x9064607296817681867186417190762071a970a997a8a89761a46094a6b37062a6918491a09197817681a84196418641a341403171a9a19561a46394609481937193a69186918491439196419031) = box27641_15_gram6_run32 :=
  run_from_eq row27641Orientation.signs 32 7 0x9064607296817681867186417190762071a970a997a8a89761a46094a6b37062a6918491a09197817681a84196418641a341403171a9a19561a46394609481937193a69186918491439196419031 box27641_15_gram6_run0_eq (box27641_15_gram6_run32_eq)

def box27641_15_gram6 : Tree 12 := .close 39 0x9064607296817681867186417190762071a970a997a8a89761a46094a6b37062a6918491a09197817681a84196418641a341403171a9a19561a46394609481937193a69186918491439196419031
private theorem box27641_15_gram6_checked : box27641_15_gram6.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box27641_15_gram6_run (by decide +kernel)

def box27641_15_gram4 : Tree 12 := .split 2 0xb3a9ba95 1 9 (77265201571579) box27641_15_gram5 box27641_15_gram6
private theorem box27641_15_gram4_checked : box27641_15_gram4.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box27641_15_gram4_run box27641_15_gram4_left_eq box27641_15_gram4_right_eq box27641_15_gram5_checked box27641_15_gram6_checked

def box27641_15_gram2 : Tree 12 := .split 17 0x73a9739897a8a89797a8a89797a8a897a8418193a34197a871a5a195918484934391 5 9 (-127496583804042) box27641_15_gram3 box27641_15_gram4
private theorem box27641_15_gram2_checked : box27641_15_gram2.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box27641_15_gram2_run box27641_15_gram2_left_eq box27641_15_gram2_right_eq box27641_15_gram3_checked box27641_15_gram4_checked

private def box27641_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram1_right.bind (run row27641Orientation.signs 1 0xa195))).map Grid.toRows)
private def box27641_15_gram7_run0 : Option (Grid 12) := box27641_15_gram7_run0Rows.map Grid.ofRows
private theorem box27641_15_gram7_run0_eq : (box27641_15_gram1_right.bind (run row27641Orientation.signs 1 0xa195)) = box27641_15_gram7_run0 := by decide +kernel

private theorem box27641_15_gram7_run : box27641_15_gram1_right.bind (run row27641Orientation.signs 1 0xa195) = box27641_15_gram7_run0 :=
  box27641_15_gram7_run0_eq

def box27641_15_gram7 : Tree 12 := .close 1 0xa195
private theorem box27641_15_gram7_checked : box27641_15_gram7.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box27641_15_gram7_run (by decide +kernel)

def box27641_15_gram1 : Tree 12 := .split 10 0x86b9b8a99654a841a6b975a954a9a9b5a395a195 1 9 (94943742341968) box27641_15_gram2 box27641_15_gram7
theorem box27641_15_gram1_checked : box27641_15_gram1.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27641_15_gram1_run box27641_15_gram1_left_eq box27641_15_gram1_right_eq box27641_15_gram2_checked box27641_15_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
