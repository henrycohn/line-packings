module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27517 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27517_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27517Pattern row27517Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box27517_2_start : Option (Grid 12) := box27517_2_startRows.map Grid.ofRows
private theorem box27517_2_start_eq : (some (angleStart row27517Pattern row27517Cuts (205265626766245, 205635062673177))) = box27517_2_start := by decide +kernel

private def box27517_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_2_start.bind (run row27517Orientation.signs 13 0x5083805150837598a497b397a987809543859853b4815481b061))).map Grid.toRows)
private def box27517_2_gram0_run0 : Option (Grid 12) := box27517_2_gram0_run0Rows.map Grid.ofRows
private theorem box27517_2_gram0_run0_eq : (box27517_2_start.bind (run row27517Orientation.signs 13 0x5083805150837598a497b397a987809543859853b4815481b061)) = box27517_2_gram0_run0 := by decide +kernel

private theorem box27517_2_gram0_run : box27517_2_start.bind (run row27517Orientation.signs 13 0x5083805150837598a497b397a987809543859853b4815481b061) = box27517_2_gram0_run0 :=
  box27517_2_gram0_run0_eq

private def box27517_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_2_gram0_run0 0 0 4 10 (107645141491840) false).map Grid.toRows)
private def box27517_2_gram0_left : Option (Grid 12) := box27517_2_gram0_leftRows.map Grid.ofRows
private theorem box27517_2_gram0_left_eq : splitChild? row27517Orientation.signs box27517_2_gram0_run0 0 0 4 10 (107645141491840) false = box27517_2_gram0_left := by decide +kernel

private def box27517_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_2_gram0_run0 0 0 4 10 (107645141491840) true).map Grid.toRows)
private def box27517_2_gram0_right : Option (Grid 12) := box27517_2_gram0_rightRows.map Grid.ofRows
private theorem box27517_2_gram0_right_eq : splitChild? row27517Orientation.signs box27517_2_gram0_run0 0 0 4 10 (107645141491840) true = box27517_2_gram0_right := by decide +kernel

private def box27517_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_2_gram0_left.bind (run row27517Orientation.signs 4 0xb097764242a742a6))).map Grid.toRows)
private def box27517_2_gram1_run0 : Option (Grid 12) := box27517_2_gram1_run0Rows.map Grid.ofRows
private theorem box27517_2_gram1_run0_eq : (box27517_2_gram0_left.bind (run row27517Orientation.signs 4 0xb097764242a742a6)) = box27517_2_gram1_run0 := by decide +kernel

private theorem box27517_2_gram1_run : box27517_2_gram0_left.bind (run row27517Orientation.signs 4 0xb097764242a742a6) = box27517_2_gram1_run0 :=
  box27517_2_gram1_run0_eq

private def box27517_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_2_gram1_run0 0 0 4 11 (-100612570364285) false).map Grid.toRows)
private def box27517_2_gram1_left : Option (Grid 12) := box27517_2_gram1_leftRows.map Grid.ofRows
private theorem box27517_2_gram1_left_eq : splitChild? row27517Orientation.signs box27517_2_gram1_run0 0 0 4 11 (-100612570364285) false = box27517_2_gram1_left := by decide +kernel

private def box27517_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_2_gram1_run0 0 0 4 11 (-100612570364285) true).map Grid.toRows)
private def box27517_2_gram1_right : Option (Grid 12) := box27517_2_gram1_rightRows.map Grid.ofRows
private theorem box27517_2_gram1_right_eq : splitChild? row27517Orientation.signs box27517_2_gram1_run0 0 0 4 11 (-100612570364285) true = box27517_2_gram1_right := by decide +kernel

private def box27517_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_2_gram1_left.bind (run row27517Orientation.signs 22 0x60a2a05450a4a06260949681864060949681867282a4918540314385a0845431403143b9a1b5a0b5b094b184))).map Grid.toRows)
private def box27517_2_gram2_run0 : Option (Grid 12) := box27517_2_gram2_run0Rows.map Grid.ofRows
private theorem box27517_2_gram2_run0_eq : (box27517_2_gram1_left.bind (run row27517Orientation.signs 22 0x60a2a05450a4a06260949681864060949681867282a4918540314385a0845431403143b9a1b5a0b5b094b184)) = box27517_2_gram2_run0 := by decide +kernel

private theorem box27517_2_gram2_run : box27517_2_gram1_left.bind (run row27517Orientation.signs 22 0x60a2a05450a4a06260949681864060949681867282a4918540314385a0845431403143b9a1b5a0b5b094b184) = box27517_2_gram2_run0 :=
  box27517_2_gram2_run0_eq

private def box27517_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_2_gram2_run0 0 0 4 10 (65480487211924) false).map Grid.toRows)
private def box27517_2_gram2_left : Option (Grid 12) := box27517_2_gram2_leftRows.map Grid.ofRows
private theorem box27517_2_gram2_left_eq : splitChild? row27517Orientation.signs box27517_2_gram2_run0 0 0 4 10 (65480487211924) false = box27517_2_gram2_left := by decide +kernel

private def box27517_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_2_gram2_run0 0 0 4 10 (65480487211924) true).map Grid.toRows)
private def box27517_2_gram2_right : Option (Grid 12) := box27517_2_gram2_rightRows.map Grid.ofRows
private theorem box27517_2_gram2_right_eq : splitChild? row27517Orientation.signs box27517_2_gram2_run0 0 0 4 10 (65480487211924) true = box27517_2_gram2_right := by decide +kernel

private def box27517_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_2_gram2_left.bind (run row27517Orientation.signs 2 0x42a742a6))).map Grid.toRows)
private def box27517_2_gram3_run0 : Option (Grid 12) := box27517_2_gram3_run0Rows.map Grid.ofRows
private theorem box27517_2_gram3_run0_eq : (box27517_2_gram2_left.bind (run row27517Orientation.signs 2 0x42a742a6)) = box27517_2_gram3_run0 := by decide +kernel

private theorem box27517_2_gram3_run : box27517_2_gram2_left.bind (run row27517Orientation.signs 2 0x42a742a6) = box27517_2_gram3_run0 :=
  box27517_2_gram3_run0_eq

def box27517_2_gram3 : Tree 12 := .close 2 0x42a742a6
private theorem box27517_2_gram3_checked : box27517_2_gram3.checkToFrom row27517Orientation.signs (fun _ => false) box27517_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box27517_2_gram3_run (by decide +kernel)

private def box27517_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_2_gram2_right.bind (run row27517Orientation.signs 10 0xa2612160612021a6a1b5b1a5a1b4609496a0a940))).map Grid.toRows)
private def box27517_2_gram4_run0 : Option (Grid 12) := box27517_2_gram4_run0Rows.map Grid.ofRows
private theorem box27517_2_gram4_run0_eq : (box27517_2_gram2_right.bind (run row27517Orientation.signs 10 0xa2612160612021a6a1b5b1a5a1b4609496a0a940)) = box27517_2_gram4_run0 := by decide +kernel

private theorem box27517_2_gram4_run : box27517_2_gram2_right.bind (run row27517Orientation.signs 10 0xa2612160612021a6a1b5b1a5a1b4609496a0a940) = box27517_2_gram4_run0 :=
  box27517_2_gram4_run0_eq

def box27517_2_gram4 : Tree 12 := .close 10 0xa2612160612021a6a1b5b1a5a1b4609496a0a940
private theorem box27517_2_gram4_checked : box27517_2_gram4.checkToFrom row27517Orientation.signs (fun _ => false) box27517_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box27517_2_gram4_run (by decide +kernel)

def box27517_2_gram2 : Tree 12 := .split 22 0x60a2a05450a4a06260949681864060949681867282a4918540314385a0845431403143b9a1b5a0b5b094b184 4 10 (65480487211924) box27517_2_gram3 box27517_2_gram4
private theorem box27517_2_gram2_checked : box27517_2_gram2.checkToFrom row27517Orientation.signs (fun _ => false) box27517_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box27517_2_gram2_run box27517_2_gram2_left_eq box27517_2_gram2_right_eq box27517_2_gram3_checked box27517_2_gram4_checked

private def box27517_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_2_gram1_right.bind (run row27517Orientation.signs 9 0xa1b5b1a5a184a470a062a0727062609496b4))).map Grid.toRows)
private def box27517_2_gram5_run0 : Option (Grid 12) := box27517_2_gram5_run0Rows.map Grid.ofRows
private theorem box27517_2_gram5_run0_eq : (box27517_2_gram1_right.bind (run row27517Orientation.signs 9 0xa1b5b1a5a184a470a062a0727062609496b4)) = box27517_2_gram5_run0 := by decide +kernel

private theorem box27517_2_gram5_run : box27517_2_gram1_right.bind (run row27517Orientation.signs 9 0xa1b5b1a5a184a470a062a0727062609496b4) = box27517_2_gram5_run0 :=
  box27517_2_gram5_run0_eq

private def box27517_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_2_gram5_run0 0 0 4 11 (-59258755146098) false).map Grid.toRows)
private def box27517_2_gram5_left : Option (Grid 12) := box27517_2_gram5_leftRows.map Grid.ofRows
private theorem box27517_2_gram5_left_eq : splitChild? row27517Orientation.signs box27517_2_gram5_run0 0 0 4 11 (-59258755146098) false = box27517_2_gram5_left := by decide +kernel

private def box27517_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_2_gram5_run0 0 0 4 11 (-59258755146098) true).map Grid.toRows)
private def box27517_2_gram5_right : Option (Grid 12) := box27517_2_gram5_rightRows.map Grid.ofRows
private theorem box27517_2_gram5_right_eq : splitChild? row27517Orientation.signs box27517_2_gram5_run0 0 0 4 11 (-59258755146098) true = box27517_2_gram5_right := by decide +kernel

private def box27517_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_2_gram5_left.bind (run row27517Orientation.signs 2 0xa1b5b1a5))).map Grid.toRows)
private def box27517_2_gram6_run0 : Option (Grid 12) := box27517_2_gram6_run0Rows.map Grid.ofRows
private theorem box27517_2_gram6_run0_eq : (box27517_2_gram5_left.bind (run row27517Orientation.signs 2 0xa1b5b1a5)) = box27517_2_gram6_run0 := by decide +kernel

private theorem box27517_2_gram6_run : box27517_2_gram5_left.bind (run row27517Orientation.signs 2 0xa1b5b1a5) = box27517_2_gram6_run0 :=
  box27517_2_gram6_run0_eq

private def box27517_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_2_gram6_run0 0 0 4 10 (68033003789025) false).map Grid.toRows)
private def box27517_2_gram6_left : Option (Grid 12) := box27517_2_gram6_leftRows.map Grid.ofRows
private theorem box27517_2_gram6_left_eq : splitChild? row27517Orientation.signs box27517_2_gram6_run0 0 0 4 10 (68033003789025) false = box27517_2_gram6_left := by decide +kernel

private def box27517_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_2_gram6_run0 0 0 4 10 (68033003789025) true).map Grid.toRows)
private def box27517_2_gram6_right : Option (Grid 12) := box27517_2_gram6_rightRows.map Grid.ofRows
private theorem box27517_2_gram6_right_eq : splitChild? row27517Orientation.signs box27517_2_gram6_run0 0 0 4 10 (68033003789025) true = box27517_2_gram6_right := by decide +kernel

private def box27517_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_2_gram6_left.bind (run row27517Orientation.signs 2 0x42a742a6))).map Grid.toRows)
private def box27517_2_gram7_run0 : Option (Grid 12) := box27517_2_gram7_run0Rows.map Grid.ofRows
private theorem box27517_2_gram7_run0_eq : (box27517_2_gram6_left.bind (run row27517Orientation.signs 2 0x42a742a6)) = box27517_2_gram7_run0 := by decide +kernel

private theorem box27517_2_gram7_run : box27517_2_gram6_left.bind (run row27517Orientation.signs 2 0x42a742a6) = box27517_2_gram7_run0 :=
  box27517_2_gram7_run0_eq

def box27517_2_gram7 : Tree 12 := .close 2 0x42a742a6
private theorem box27517_2_gram7_checked : box27517_2_gram7.checkToFrom row27517Orientation.signs (fun _ => false) box27517_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box27517_2_gram7_run (by decide +kernel)

private def box27517_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_2_gram6_right.bind (run row27517Orientation.signs 17 0x10a550a4a184a054a06260a140a1a4815481a0516120549884a721a6a1b5b1a5a184))).map Grid.toRows)
private def box27517_2_gram8_run0 : Option (Grid 12) := box27517_2_gram8_run0Rows.map Grid.ofRows
private theorem box27517_2_gram8_run0_eq : (box27517_2_gram6_right.bind (run row27517Orientation.signs 17 0x10a550a4a184a054a06260a140a1a4815481a0516120549884a721a6a1b5b1a5a184)) = box27517_2_gram8_run0 := by decide +kernel

private theorem box27517_2_gram8_run : box27517_2_gram6_right.bind (run row27517Orientation.signs 17 0x10a550a4a184a054a06260a140a1a4815481a0516120549884a721a6a1b5b1a5a184) = box27517_2_gram8_run0 :=
  box27517_2_gram8_run0_eq

def box27517_2_gram8 : Tree 12 := .close 17 0x10a550a4a184a054a06260a140a1a4815481a0516120549884a721a6a1b5b1a5a184
private theorem box27517_2_gram8_checked : box27517_2_gram8.checkToFrom row27517Orientation.signs (fun _ => false) box27517_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box27517_2_gram8_run (by decide +kernel)

def box27517_2_gram6 : Tree 12 := .split 2 0xa1b5b1a5 4 10 (68033003789025) box27517_2_gram7 box27517_2_gram8
private theorem box27517_2_gram6_checked : box27517_2_gram6.checkToFrom row27517Orientation.signs (fun _ => false) box27517_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box27517_2_gram6_run box27517_2_gram6_left_eq box27517_2_gram6_right_eq box27517_2_gram7_checked box27517_2_gram8_checked

private def box27517_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_2_gram5_right.bind (run row27517Orientation.signs 2 0xb49696b4))).map Grid.toRows)
private def box27517_2_gram9_run0 : Option (Grid 12) := box27517_2_gram9_run0Rows.map Grid.ofRows
private theorem box27517_2_gram9_run0_eq : (box27517_2_gram5_right.bind (run row27517Orientation.signs 2 0xb49696b4)) = box27517_2_gram9_run0 := by decide +kernel

private theorem box27517_2_gram9_run : box27517_2_gram5_right.bind (run row27517Orientation.signs 2 0xb49696b4) = box27517_2_gram9_run0 :=
  box27517_2_gram9_run0_eq

def box27517_2_gram9 : Tree 12 := .close 2 0xb49696b4
private theorem box27517_2_gram9_checked : box27517_2_gram9.checkToFrom row27517Orientation.signs (fun _ => false) box27517_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box27517_2_gram9_run (by decide +kernel)

def box27517_2_gram5 : Tree 12 := .split 9 0xa1b5b1a5a184a470a062a0727062609496b4 4 11 (-59258755146098) box27517_2_gram6 box27517_2_gram9
private theorem box27517_2_gram5_checked : box27517_2_gram5.checkToFrom row27517Orientation.signs (fun _ => false) box27517_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box27517_2_gram5_run box27517_2_gram5_left_eq box27517_2_gram5_right_eq box27517_2_gram6_checked box27517_2_gram9_checked

def box27517_2_gram1 : Tree 12 := .split 4 0xb097764242a742a6 4 11 (-100612570364285) box27517_2_gram2 box27517_2_gram5
private theorem box27517_2_gram1_checked : box27517_2_gram1.checkToFrom row27517Orientation.signs (fun _ => false) box27517_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27517_2_gram1_run box27517_2_gram1_left_eq box27517_2_gram1_right_eq box27517_2_gram2_checked box27517_2_gram5_checked

private def box27517_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_2_gram0_right.bind (run row27517Orientation.signs 32 0xa054a062a461a641612054a721a6a1b5b1a561946094a154a072706296815481a051403186407640759884a7a497a987a1b5b1a543954385918586a4609491849854a154548184a754a7a1b5b1a596a4a164))).map Grid.toRows)
private def box27517_2_gram10_run0 : Option (Grid 12) := box27517_2_gram10_run0Rows.map Grid.ofRows
private theorem box27517_2_gram10_run0_eq : (box27517_2_gram0_right.bind (run row27517Orientation.signs 32 0xa054a062a461a641612054a721a6a1b5b1a561946094a154a072706296815481a051403186407640759884a7a497a987a1b5b1a543954385918586a4609491849854a154548184a754a7a1b5b1a596a4a164)) = box27517_2_gram10_run0 := by decide +kernel

private def box27517_2_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_2_gram10_run0.bind (run row27517Orientation.signs 9 0xa054a062a461a641612054a721a6a1b5b1a5))).map Grid.toRows)
private def box27517_2_gram10_run32 : Option (Grid 12) := box27517_2_gram10_run32Rows.map Grid.ofRows
private theorem box27517_2_gram10_run32_eq : (box27517_2_gram10_run0.bind (run row27517Orientation.signs 9 0xa054a062a461a641612054a721a6a1b5b1a5)) = box27517_2_gram10_run32 := by decide +kernel

private theorem box27517_2_gram10_run : box27517_2_gram0_right.bind (run row27517Orientation.signs 41 0xa054a062a461a641612054a721a6a1b5b1a561946094a154a072706296815481a051403186407640759884a7a497a987a1b5b1a543954385918586a4609491849854a154548184a754a7a1b5b1a596a4a164) = box27517_2_gram10_run32 :=
  run_from_eq row27517Orientation.signs 32 9 0xa054a062a461a641612054a721a6a1b5b1a561946094a154a072706296815481a051403186407640759884a7a497a987a1b5b1a543954385918586a4609491849854a154548184a754a7a1b5b1a596a4a164 box27517_2_gram10_run0_eq (box27517_2_gram10_run32_eq)

def box27517_2_gram10 : Tree 12 := .close 41 0xa054a062a461a641612054a721a6a1b5b1a561946094a154a072706296815481a051403186407640759884a7a497a987a1b5b1a543954385918586a4609491849854a154548184a754a7a1b5b1a596a4a164
private theorem box27517_2_gram10_checked : box27517_2_gram10.checkToFrom row27517Orientation.signs (fun _ => false) box27517_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box27517_2_gram10_run (by decide +kernel)

def box27517_2_gram0 : Tree 12 := .split 13 0x5083805150837598a497b397a987809543859853b4815481b061 4 10 (107645141491840) box27517_2_gram1 box27517_2_gram10
private theorem box27517_2_gram0_checked : box27517_2_gram0.checkToFrom row27517Orientation.signs (fun _ => false) box27517_2_start = true :=
  Tree.checkToFrom_split_eq box27517_2_gram0_run box27517_2_gram0_left_eq box27517_2_gram0_right_eq box27517_2_gram1_checked box27517_2_gram10_checked

def box27517_2 : CoherenceTree 12 := .box box27517_2_gram0

theorem box27517_2_checked : box27517_2.withAngles row27517Pattern row27517Orientation.signs row27517Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27517Pattern) (s := row27517Orientation.signs) (cuts := row27517Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27517_2_gram0)
    box27517_2_start_eq box27517_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
