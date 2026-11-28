module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box04.Bounds

/-! # Gram checks for row 29512 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_4_gram1_run : box29512_4_gram0_left.bind (run row29512Orientation.signs 0 0x0) = box29512_4_gram0_left :=
  run_from_zero row29512Orientation.signs 0 box29512_4_gram0_left

private def box29512_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram0_left 0 0 0 8 (114066519206825) false).map Grid.toRows)
private def box29512_4_gram1_left : Option (Grid 12) := box29512_4_gram1_leftRows.map Grid.ofRows
private theorem box29512_4_gram1_left_eq : splitChild? row29512Orientation.signs box29512_4_gram0_left 0 0 0 8 (114066519206825) false = box29512_4_gram1_left := by decide +kernel

private def box29512_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram0_left 0 0 0 8 (114066519206825) true).map Grid.toRows)
private def box29512_4_gram1_right : Option (Grid 12) := box29512_4_gram1_rightRows.map Grid.ofRows
private theorem box29512_4_gram1_right_eq : splitChild? row29512Orientation.signs box29512_4_gram0_left 0 0 0 8 (114066519206825) true = box29512_4_gram1_right := by decide +kernel

private theorem box29512_4_gram2_run : box29512_4_gram1_left.bind (run row29512Orientation.signs 0 0x0) = box29512_4_gram1_left :=
  run_from_zero row29512Orientation.signs 0 box29512_4_gram1_left

private def box29512_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram1_left 0 0 4 8 (-158702531986861) false).map Grid.toRows)
private def box29512_4_gram2_left : Option (Grid 12) := box29512_4_gram2_leftRows.map Grid.ofRows
private theorem box29512_4_gram2_left_eq : splitChild? row29512Orientation.signs box29512_4_gram1_left 0 0 4 8 (-158702531986861) false = box29512_4_gram2_left := by decide +kernel

private def box29512_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram1_left 0 0 4 8 (-158702531986861) true).map Grid.toRows)
private def box29512_4_gram2_right : Option (Grid 12) := box29512_4_gram2_rightRows.map Grid.ofRows
private theorem box29512_4_gram2_right_eq : splitChild? row29512Orientation.signs box29512_4_gram1_left 0 0 4 8 (-158702531986861) true = box29512_4_gram2_right := by decide +kernel

private def box29512_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram2_left.bind (run row29512Orientation.signs 14 0x80a4a083a0538053504154a0541054a885a35083834085a380438340))).map Grid.toRows)
private def box29512_4_gram3_run0 : Option (Grid 12) := box29512_4_gram3_run0Rows.map Grid.ofRows
private theorem box29512_4_gram3_run0_eq : (box29512_4_gram2_left.bind (run row29512Orientation.signs 14 0x80a4a083a0538053504154a0541054a885a35083834085a380438340)) = box29512_4_gram3_run0 := by decide +kernel

private theorem box29512_4_gram3_run : box29512_4_gram2_left.bind (run row29512Orientation.signs 14 0x80a4a083a0538053504154a0541054a885a35083834085a380438340) = box29512_4_gram3_run0 :=
  box29512_4_gram3_run0_eq

def box29512_4_gram3 : Tree 12 := .close 14 0x80a4a083a0538053504154a0541054a885a35083834085a380438340
private theorem box29512_4_gram3_checked : box29512_4_gram3.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box29512_4_gram3_run (by decide +kernel)

private def box29512_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram2_right.bind (run row29512Orientation.signs 5 0x8470874087a4a740a084))).map Grid.toRows)
private def box29512_4_gram4_run0 : Option (Grid 12) := box29512_4_gram4_run0Rows.map Grid.ofRows
private theorem box29512_4_gram4_run0_eq : (box29512_4_gram2_right.bind (run row29512Orientation.signs 5 0x8470874087a4a740a084)) = box29512_4_gram4_run0 := by decide +kernel

private theorem box29512_4_gram4_run : box29512_4_gram2_right.bind (run row29512Orientation.signs 5 0x8470874087a4a740a084) = box29512_4_gram4_run0 :=
  box29512_4_gram4_run0_eq

def box29512_4_gram4 : Tree 12 := .close 5 0x8470874087a4a740a084
private theorem box29512_4_gram4_checked : box29512_4_gram4.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box29512_4_gram4_run (by decide +kernel)

def box29512_4_gram2 : Tree 12 := .split 0 0x0 4 8 (-158702531986861) box29512_4_gram3 box29512_4_gram4
private theorem box29512_4_gram2_checked : box29512_4_gram2.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box29512_4_gram2_run box29512_4_gram2_left_eq box29512_4_gram2_right_eq box29512_4_gram3_checked box29512_4_gram4_checked

private theorem box29512_4_gram5_run : box29512_4_gram1_right.bind (run row29512Orientation.signs 0 0x0) = box29512_4_gram1_right :=
  run_from_zero row29512Orientation.signs 0 box29512_4_gram1_right

private def box29512_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram1_right 0 0 4 8 (-158702531986861) false).map Grid.toRows)
private def box29512_4_gram5_left : Option (Grid 12) := box29512_4_gram5_leftRows.map Grid.ofRows
private theorem box29512_4_gram5_left_eq : splitChild? row29512Orientation.signs box29512_4_gram1_right 0 0 4 8 (-158702531986861) false = box29512_4_gram5_left := by decide +kernel

private def box29512_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram1_right 0 0 4 8 (-158702531986861) true).map Grid.toRows)
private def box29512_4_gram5_right : Option (Grid 12) := box29512_4_gram5_rightRows.map Grid.ofRows
private theorem box29512_4_gram5_right_eq : splitChild? row29512Orientation.signs box29512_4_gram1_right 0 0 4 8 (-158702531986861) true = box29512_4_gram5_right := by decide +kernel

private def box29512_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram5_left.bind (run row29512Orientation.signs 32 0x63b996b7b39763858374867287919781768196718761974073407140618581a4819485a39783948390837082a132803276818374a283a2538761618581a48194a17485a394835283618363858194a784837485a3639887a48374948387408340))).map Grid.toRows)
private def box29512_4_gram6_run0 : Option (Grid 12) := box29512_4_gram6_run0Rows.map Grid.ofRows
private theorem box29512_4_gram6_run0_eq : (box29512_4_gram5_left.bind (run row29512Orientation.signs 32 0x63b996b7b39763858374867287919781768196718761974073407140618581a4819485a39783948390837082a132803276818374a283a2538761618581a48194a17485a394835283618363858194a784837485a3639887a48374948387408340)) = box29512_4_gram6_run0 := by decide +kernel

private def box29512_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram6_run0.bind (run row29512Orientation.signs 16 0x63b996b7b39763858374867287919781768196718761974073407140618581a4))).map Grid.toRows)
private def box29512_4_gram6_run32 : Option (Grid 12) := box29512_4_gram6_run32Rows.map Grid.ofRows
private theorem box29512_4_gram6_run32_eq : (box29512_4_gram6_run0.bind (run row29512Orientation.signs 16 0x63b996b7b39763858374867287919781768196718761974073407140618581a4)) = box29512_4_gram6_run32 := by decide +kernel

private theorem box29512_4_gram6_run : box29512_4_gram5_left.bind (run row29512Orientation.signs 48 0x63b996b7b39763858374867287919781768196718761974073407140618581a4819485a39783948390837082a132803276818374a283a2538761618581a48194a17485a394835283618363858194a784837485a3639887a48374948387408340) = box29512_4_gram6_run32 :=
  run_from_eq row29512Orientation.signs 32 16 0x63b996b7b39763858374867287919781768196718761974073407140618581a4819485a39783948390837082a132803276818374a283a2538761618581a48194a17485a394835283618363858194a784837485a3639887a48374948387408340 box29512_4_gram6_run0_eq (box29512_4_gram6_run32_eq)

def box29512_4_gram6 : Tree 12 := .close 48 0x63b996b7b39763858374867287919781768196718761974073407140618581a4819485a39783948390837082a132803276818374a283a2538761618581a48194a17485a394835283618363858194a784837485a3639887a48374948387408340
private theorem box29512_4_gram6_checked : box29512_4_gram6.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box29512_4_gram6_run (by decide +kernel)

private theorem box29512_4_gram7_run : box29512_4_gram5_right.bind (run row29512Orientation.signs 0 0x0) = box29512_4_gram5_right :=
  run_from_zero row29512Orientation.signs 0 box29512_4_gram5_right

private def box29512_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram5_right 0 0 0 8 (159850790940001) false).map Grid.toRows)
private def box29512_4_gram7_left : Option (Grid 12) := box29512_4_gram7_leftRows.map Grid.ofRows
private theorem box29512_4_gram7_left_eq : splitChild? row29512Orientation.signs box29512_4_gram5_right 0 0 0 8 (159850790940001) false = box29512_4_gram7_left := by decide +kernel

private def box29512_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram5_right 0 0 0 8 (159850790940001) true).map Grid.toRows)
private def box29512_4_gram7_right : Option (Grid 12) := box29512_4_gram7_rightRows.map Grid.ofRows
private theorem box29512_4_gram7_right_eq : splitChild? row29512Orientation.signs box29512_4_gram5_right 0 0 0 8 (159850790940001) true = box29512_4_gram7_right := by decide +kernel

private theorem box29512_4_gram8_run : box29512_4_gram7_left.bind (run row29512Orientation.signs 0 0x0) = box29512_4_gram7_left :=
  run_from_zero row29512Orientation.signs 0 box29512_4_gram7_left

private def box29512_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram7_left 0 0 4 8 (-135236266643703) false).map Grid.toRows)
private def box29512_4_gram8_left : Option (Grid 12) := box29512_4_gram8_leftRows.map Grid.ofRows
private theorem box29512_4_gram8_left_eq : splitChild? row29512Orientation.signs box29512_4_gram7_left 0 0 4 8 (-135236266643703) false = box29512_4_gram8_left := by decide +kernel

private def box29512_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram7_left 0 0 4 8 (-135236266643703) true).map Grid.toRows)
private def box29512_4_gram8_right : Option (Grid 12) := box29512_4_gram8_rightRows.map Grid.ofRows
private theorem box29512_4_gram8_right_eq : splitChild? row29512Orientation.signs box29512_4_gram7_left 0 0 4 8 (-135236266643703) true = box29512_4_gram8_right := by decide +kernel

private def box29512_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram8_left.bind (run row29512Orientation.signs 11 0x81a4a1322130632085a3a2833280837487a485a4a284))).map Grid.toRows)
private def box29512_4_gram9_run0 : Option (Grid 12) := box29512_4_gram9_run0Rows.map Grid.ofRows
private theorem box29512_4_gram9_run0_eq : (box29512_4_gram8_left.bind (run row29512Orientation.signs 11 0x81a4a1322130632085a3a2833280837487a485a4a284)) = box29512_4_gram9_run0 := by decide +kernel

private theorem box29512_4_gram9_run : box29512_4_gram8_left.bind (run row29512Orientation.signs 11 0x81a4a1322130632085a3a2833280837487a485a4a284) = box29512_4_gram9_run0 :=
  box29512_4_gram9_run0_eq

private def box29512_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram9_run0 0 0 0 8 (136958655073413) false).map Grid.toRows)
private def box29512_4_gram9_left : Option (Grid 12) := box29512_4_gram9_leftRows.map Grid.ofRows
private theorem box29512_4_gram9_left_eq : splitChild? row29512Orientation.signs box29512_4_gram9_run0 0 0 0 8 (136958655073413) false = box29512_4_gram9_left := by decide +kernel

private def box29512_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram9_run0 0 0 0 8 (136958655073413) true).map Grid.toRows)
private def box29512_4_gram9_right : Option (Grid 12) := box29512_4_gram9_rightRows.map Grid.ofRows
private theorem box29512_4_gram9_right_eq : splitChild? row29512Orientation.signs box29512_4_gram9_run0 0 0 0 8 (136958655073413) true = box29512_4_gram9_right := by decide +kernel

private def box29512_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram9_left.bind (run row29512Orientation.signs 4 0x3081834181408130))).map Grid.toRows)
private def box29512_4_gram10_run0 : Option (Grid 12) := box29512_4_gram10_run0Rows.map Grid.ofRows
private theorem box29512_4_gram10_run0_eq : (box29512_4_gram9_left.bind (run row29512Orientation.signs 4 0x3081834181408130)) = box29512_4_gram10_run0 := by decide +kernel

private theorem box29512_4_gram10_run : box29512_4_gram9_left.bind (run row29512Orientation.signs 4 0x3081834181408130) = box29512_4_gram10_run0 :=
  box29512_4_gram10_run0_eq

def box29512_4_gram10 : Tree 12 := .close 4 0x3081834181408130
private theorem box29512_4_gram10_checked : box29512_4_gram10.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box29512_4_gram10_run (by decide +kernel)

private def box29512_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram9_right.bind (run row29512Orientation.signs 23 0x60747064604370826082647276816481638187616451618581a4a18485a342a3a283548142803280834081408130))).map Grid.toRows)
private def box29512_4_gram11_run0 : Option (Grid 12) := box29512_4_gram11_run0Rows.map Grid.ofRows
private theorem box29512_4_gram11_run0_eq : (box29512_4_gram9_right.bind (run row29512Orientation.signs 23 0x60747064604370826082647276816481638187616451618581a4a18485a342a3a283548142803280834081408130)) = box29512_4_gram11_run0 := by decide +kernel

private theorem box29512_4_gram11_run : box29512_4_gram9_right.bind (run row29512Orientation.signs 23 0x60747064604370826082647276816481638187616451618581a4a18485a342a3a283548142803280834081408130) = box29512_4_gram11_run0 :=
  box29512_4_gram11_run0_eq

def box29512_4_gram11 : Tree 12 := .close 23 0x60747064604370826082647276816481638187616451618581a4a18485a342a3a283548142803280834081408130
private theorem box29512_4_gram11_checked : box29512_4_gram11.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box29512_4_gram11_run (by decide +kernel)

def box29512_4_gram9 : Tree 12 := .split 11 0x81a4a1322130632085a3a2833280837487a485a4a284 0 8 (136958655073413) box29512_4_gram10 box29512_4_gram11
private theorem box29512_4_gram9_checked : box29512_4_gram9.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box29512_4_gram9_run box29512_4_gram9_left_eq box29512_4_gram9_right_eq box29512_4_gram10_checked box29512_4_gram11_checked

private def box29512_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram8_right.bind (run row29512Orientation.signs 1 0xa284))).map Grid.toRows)
private def box29512_4_gram12_run0 : Option (Grid 12) := box29512_4_gram12_run0Rows.map Grid.ofRows
private theorem box29512_4_gram12_run0_eq : (box29512_4_gram8_right.bind (run row29512Orientation.signs 1 0xa284)) = box29512_4_gram12_run0 := by decide +kernel

private theorem box29512_4_gram12_run : box29512_4_gram8_right.bind (run row29512Orientation.signs 1 0xa284) = box29512_4_gram12_run0 :=
  box29512_4_gram12_run0_eq

private def box29512_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram12_run0 0 0 0 8 (136958655073413) false).map Grid.toRows)
private def box29512_4_gram12_left : Option (Grid 12) := box29512_4_gram12_leftRows.map Grid.ofRows
private theorem box29512_4_gram12_left_eq : splitChild? row29512Orientation.signs box29512_4_gram12_run0 0 0 0 8 (136958655073413) false = box29512_4_gram12_left := by decide +kernel

private def box29512_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram12_run0 0 0 0 8 (136958655073413) true).map Grid.toRows)
private def box29512_4_gram12_right : Option (Grid 12) := box29512_4_gram12_rightRows.map Grid.ofRows
private theorem box29512_4_gram12_right_eq : splitChild? row29512Orientation.signs box29512_4_gram12_run0 0 0 0 8 (136958655073413) true = box29512_4_gram12_right := by decide +kernel

private def box29512_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram12_left.bind (run row29512Orientation.signs 7 0xa274a283a7804280328087408340))).map Grid.toRows)
private def box29512_4_gram13_run0 : Option (Grid 12) := box29512_4_gram13_run0Rows.map Grid.ofRows
private theorem box29512_4_gram13_run0_eq : (box29512_4_gram12_left.bind (run row29512Orientation.signs 7 0xa274a283a7804280328087408340)) = box29512_4_gram13_run0 := by decide +kernel

private theorem box29512_4_gram13_run : box29512_4_gram12_left.bind (run row29512Orientation.signs 7 0xa274a283a7804280328087408340) = box29512_4_gram13_run0 :=
  box29512_4_gram13_run0_eq

def box29512_4_gram13 : Tree 12 := .close 7 0xa274a283a7804280328087408340
private theorem box29512_4_gram13_checked : box29512_4_gram13.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box29512_4_gram13_run (by decide +kernel)

private def box29512_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram12_right.bind (run row29512Orientation.signs 6 0x84a0a087a784874087424280))).map Grid.toRows)
private def box29512_4_gram14_run0 : Option (Grid 12) := box29512_4_gram14_run0Rows.map Grid.ofRows
private theorem box29512_4_gram14_run0_eq : (box29512_4_gram12_right.bind (run row29512Orientation.signs 6 0x84a0a087a784874087424280)) = box29512_4_gram14_run0 := by decide +kernel

private theorem box29512_4_gram14_run : box29512_4_gram12_right.bind (run row29512Orientation.signs 6 0x84a0a087a784874087424280) = box29512_4_gram14_run0 :=
  box29512_4_gram14_run0_eq

def box29512_4_gram14 : Tree 12 := .close 6 0x84a0a087a784874087424280
private theorem box29512_4_gram14_checked : box29512_4_gram14.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box29512_4_gram14_run (by decide +kernel)

def box29512_4_gram12 : Tree 12 := .split 1 0xa284 0 8 (136958655073413) box29512_4_gram13 box29512_4_gram14
private theorem box29512_4_gram12_checked : box29512_4_gram12.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box29512_4_gram12_run box29512_4_gram12_left_eq box29512_4_gram12_right_eq box29512_4_gram13_checked box29512_4_gram14_checked

def box29512_4_gram8 : Tree 12 := .split 0 0x0 4 8 (-135236266643703) box29512_4_gram9 box29512_4_gram12
private theorem box29512_4_gram8_checked : box29512_4_gram8.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram7_left = true :=
  Tree.checkToFrom_split_eq box29512_4_gram8_run box29512_4_gram8_left_eq box29512_4_gram8_right_eq box29512_4_gram9_checked box29512_4_gram12_checked

private def box29512_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram7_right.bind (run row29512Orientation.signs 1 0x8320))).map Grid.toRows)
private def box29512_4_gram15_run0 : Option (Grid 12) := box29512_4_gram15_run0Rows.map Grid.ofRows
private theorem box29512_4_gram15_run0_eq : (box29512_4_gram7_right.bind (run row29512Orientation.signs 1 0x8320)) = box29512_4_gram15_run0 := by decide +kernel

private theorem box29512_4_gram15_run : box29512_4_gram7_right.bind (run row29512Orientation.signs 1 0x8320) = box29512_4_gram15_run0 :=
  box29512_4_gram15_run0_eq

private def box29512_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram15_run0 0 0 4 8 (-135236266643703) false).map Grid.toRows)
private def box29512_4_gram15_left : Option (Grid 12) := box29512_4_gram15_leftRows.map Grid.ofRows
private theorem box29512_4_gram15_left_eq : splitChild? row29512Orientation.signs box29512_4_gram15_run0 0 0 4 8 (-135236266643703) false = box29512_4_gram15_left := by decide +kernel

private def box29512_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram15_run0 0 0 4 8 (-135236266643703) true).map Grid.toRows)
private def box29512_4_gram15_right : Option (Grid 12) := box29512_4_gram15_rightRows.map Grid.ofRows
private theorem box29512_4_gram15_right_eq : splitChild? row29512Orientation.signs box29512_4_gram15_run0 0 0 4 8 (-135236266643703) true = box29512_4_gram15_right := by decide +kernel

private def box29512_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram15_left.bind (run row29512Orientation.signs 7 0x9740943085a4a284908483749480))).map Grid.toRows)
private def box29512_4_gram16_run0 : Option (Grid 12) := box29512_4_gram16_run0Rows.map Grid.ofRows
private theorem box29512_4_gram16_run0_eq : (box29512_4_gram15_left.bind (run row29512Orientation.signs 7 0x9740943085a4a284908483749480)) = box29512_4_gram16_run0 := by decide +kernel

private theorem box29512_4_gram16_run : box29512_4_gram15_left.bind (run row29512Orientation.signs 7 0x9740943085a4a284908483749480) = box29512_4_gram16_run0 :=
  box29512_4_gram16_run0_eq

private def box29512_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram16_run0 0 0 0 8 (182742926806589) false).map Grid.toRows)
private def box29512_4_gram16_left : Option (Grid 12) := box29512_4_gram16_leftRows.map Grid.ofRows
private theorem box29512_4_gram16_left_eq : splitChild? row29512Orientation.signs box29512_4_gram16_run0 0 0 0 8 (182742926806589) false = box29512_4_gram16_left := by decide +kernel

private def box29512_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram16_run0 0 0 0 8 (182742926806589) true).map Grid.toRows)
private def box29512_4_gram16_right : Option (Grid 12) := box29512_4_gram16_rightRows.map Grid.ofRows
private theorem box29512_4_gram16_right_eq : splitChild? row29512Orientation.signs box29512_4_gram16_run0 0 0 0 8 (182742926806589) true = box29512_4_gram16_right := by decide +kernel

private def box29512_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram16_left.bind (run row29512Orientation.signs 32 0x76b996b797b69671762197407140213096b7618585a3218390837082867261728791978176819481876132809740714081306185837485a370828791876197407340714081306185837485a3708287917681948187619740734071408130837470828791876197407340714081306185837485a3708287918761974081308374218387917681948187619740618581a4a1328130213085a3a283908332808340))).map Grid.toRows)
private def box29512_4_gram17_run0 : Option (Grid 12) := box29512_4_gram17_run0Rows.map Grid.ofRows
private theorem box29512_4_gram17_run0_eq : (box29512_4_gram16_left.bind (run row29512Orientation.signs 32 0x76b996b797b69671762197407140213096b7618585a3218390837082867261728791978176819481876132809740714081306185837485a370828791876197407340714081306185837485a3708287917681948187619740734071408130837470828791876197407340714081306185837485a3708287918761974081308374218387917681948187619740618581a4a1328130213085a3a283908332808340)) = box29512_4_gram17_run0 := by decide +kernel

private def box29512_4_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram17_run0.bind (run row29512Orientation.signs 32 0x76b996b797b69671762197407140213096b7618585a3218390837082867261728791978176819481876132809740714081306185837485a370828791876197407340714081306185837485a37082879176819481876197407340714081308374))).map Grid.toRows)
private def box29512_4_gram17_run32 : Option (Grid 12) := box29512_4_gram17_run32Rows.map Grid.ofRows
private theorem box29512_4_gram17_run32_eq : (box29512_4_gram17_run0.bind (run row29512Orientation.signs 32 0x76b996b797b69671762197407140213096b7618585a3218390837082867261728791978176819481876132809740714081306185837485a370828791876197407340714081306185837485a37082879176819481876197407340714081308374)) = box29512_4_gram17_run32 := by decide +kernel

private def box29512_4_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram17_run32.bind (run row29512Orientation.signs 16 0x76b996b797b69671762197407140213096b7618585a321839083708286726172))).map Grid.toRows)
private def box29512_4_gram17_run64 : Option (Grid 12) := box29512_4_gram17_run64Rows.map Grid.ofRows
private theorem box29512_4_gram17_run64_eq : (box29512_4_gram17_run32.bind (run row29512Orientation.signs 16 0x76b996b797b69671762197407140213096b7618585a321839083708286726172)) = box29512_4_gram17_run64 := by decide +kernel

private theorem box29512_4_gram17_run : box29512_4_gram16_left.bind (run row29512Orientation.signs 80 0x76b996b797b69671762197407140213096b7618585a3218390837082867261728791978176819481876132809740714081306185837485a370828791876197407340714081306185837485a3708287917681948187619740734071408130837470828791876197407340714081306185837485a3708287918761974081308374218387917681948187619740618581a4a1328130213085a3a283908332808340) = box29512_4_gram17_run64 :=
  run_from_eq row29512Orientation.signs 32 48 0x76b996b797b69671762197407140213096b7618585a3218390837082867261728791978176819481876132809740714081306185837485a370828791876197407340714081306185837485a3708287917681948187619740734071408130837470828791876197407340714081306185837485a3708287918761974081308374218387917681948187619740618581a4a1328130213085a3a283908332808340 box29512_4_gram17_run0_eq (run_from_eq row29512Orientation.signs 32 16 0x76b996b797b69671762197407140213096b7618585a3218390837082867261728791978176819481876132809740714081306185837485a370828791876197407340714081306185837485a37082879176819481876197407340714081308374 box29512_4_gram17_run32_eq (box29512_4_gram17_run64_eq))

def box29512_4_gram17 : Tree 12 := .close 80 0x76b996b797b69671762197407140213096b7618585a3218390837082867261728791978176819481876132809740714081306185837485a370828791876197407340714081306185837485a3708287917681948187619740734071408130837470828791876197407340714081306185837485a3708287918761974081308374218387917681948187619740618581a4a1328130213085a3a283908332808340
private theorem box29512_4_gram17_checked : box29512_4_gram17.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box29512_4_gram17_run (by decide +kernel)

private def box29512_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram16_right.bind (run row29512Orientation.signs 32 0x216552a3a283617253818571872171408130213032102165837485a352a3a28370826172756280328791538187615261762197408340734071408130213032106185216585a352a3a283708261727162803287915381876176218340813021303210618585a32183617280327681538181302130321061858194837485a32183803287913280974094309130813021309084837480328791328087408340814081308320))).map Grid.toRows)
private def box29512_4_gram18_run0 : Option (Grid 12) := box29512_4_gram18_run0Rows.map Grid.ofRows
private theorem box29512_4_gram18_run0_eq : (box29512_4_gram16_right.bind (run row29512Orientation.signs 32 0x216552a3a283617253818571872171408130213032102165837485a352a3a28370826172756280328791538187615261762197408340734071408130213032106185216585a352a3a283708261727162803287915381876176218340813021303210618585a32183617280327681538181302130321061858194837485a32183803287913280974094309130813021309084837480328791328087408340814081308320)) = box29512_4_gram18_run0 := by decide +kernel

private def box29512_4_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram18_run0.bind (run row29512Orientation.signs 32 0x216552a3a283617253818571872171408130213032102165837485a352a3a28370826172756280328791538187615261762197408340734071408130213032106185216585a352a3a2837082617271628032879153818761762183408130213032106185))).map Grid.toRows)
private def box29512_4_gram18_run32 : Option (Grid 12) := box29512_4_gram18_run32Rows.map Grid.ofRows
private theorem box29512_4_gram18_run32_eq : (box29512_4_gram18_run0.bind (run row29512Orientation.signs 32 0x216552a3a283617253818571872171408130213032102165837485a352a3a28370826172756280328791538187615261762197408340734071408130213032106185216585a352a3a2837082617271628032879153818761762183408130213032106185)) = box29512_4_gram18_run32 := by decide +kernel

private def box29512_4_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram18_run32.bind (run row29512Orientation.signs 18 0x216552a3a283617253818571872171408130213032102165837485a352a3a28370826172))).map Grid.toRows)
private def box29512_4_gram18_run64 : Option (Grid 12) := box29512_4_gram18_run64Rows.map Grid.ofRows
private theorem box29512_4_gram18_run64_eq : (box29512_4_gram18_run32.bind (run row29512Orientation.signs 18 0x216552a3a283617253818571872171408130213032102165837485a352a3a28370826172)) = box29512_4_gram18_run64 := by decide +kernel

private theorem box29512_4_gram18_run : box29512_4_gram16_right.bind (run row29512Orientation.signs 82 0x216552a3a283617253818571872171408130213032102165837485a352a3a28370826172756280328791538187615261762197408340734071408130213032106185216585a352a3a283708261727162803287915381876176218340813021303210618585a32183617280327681538181302130321061858194837485a32183803287913280974094309130813021309084837480328791328087408340814081308320) = box29512_4_gram18_run64 :=
  run_from_eq row29512Orientation.signs 32 50 0x216552a3a283617253818571872171408130213032102165837485a352a3a28370826172756280328791538187615261762197408340734071408130213032106185216585a352a3a283708261727162803287915381876176218340813021303210618585a32183617280327681538181302130321061858194837485a32183803287913280974094309130813021309084837480328791328087408340814081308320 box29512_4_gram18_run0_eq (run_from_eq row29512Orientation.signs 32 18 0x216552a3a283617253818571872171408130213032102165837485a352a3a28370826172756280328791538187615261762197408340734071408130213032106185216585a352a3a2837082617271628032879153818761762183408130213032106185 box29512_4_gram18_run32_eq (box29512_4_gram18_run64_eq))

def box29512_4_gram18 : Tree 12 := .close 82 0x216552a3a283617253818571872171408130213032102165837485a352a3a28370826172756280328791538187615261762197408340734071408130213032106185216585a352a3a283708261727162803287915381876176218340813021303210618585a32183617280327681538181302130321061858194837485a32183803287913280974094309130813021309084837480328791328087408340814081308320
private theorem box29512_4_gram18_checked : box29512_4_gram18.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box29512_4_gram18_run (by decide +kernel)

def box29512_4_gram16 : Tree 12 := .split 7 0x9740943085a4a284908483749480 0 8 (182742926806589) box29512_4_gram17 box29512_4_gram18
private theorem box29512_4_gram16_checked : box29512_4_gram16.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box29512_4_gram16_run box29512_4_gram16_left_eq box29512_4_gram16_right_eq box29512_4_gram17_checked box29512_4_gram18_checked

private def box29512_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram15_right.bind (run row29512Orientation.signs 2 0x85a48374))).map Grid.toRows)
private def box29512_4_gram19_run0 : Option (Grid 12) := box29512_4_gram19_run0Rows.map Grid.ofRows
private theorem box29512_4_gram19_run0_eq : (box29512_4_gram15_right.bind (run row29512Orientation.signs 2 0x85a48374)) = box29512_4_gram19_run0 := by decide +kernel

private theorem box29512_4_gram19_run : box29512_4_gram15_right.bind (run row29512Orientation.signs 2 0x85a48374) = box29512_4_gram19_run0 :=
  box29512_4_gram19_run0_eq

private def box29512_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram19_run0 0 0 0 8 (182742926806589) false).map Grid.toRows)
private def box29512_4_gram19_left : Option (Grid 12) := box29512_4_gram19_leftRows.map Grid.ofRows
private theorem box29512_4_gram19_left_eq : splitChild? row29512Orientation.signs box29512_4_gram19_run0 0 0 0 8 (182742926806589) false = box29512_4_gram19_left := by decide +kernel

private def box29512_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram19_run0 0 0 0 8 (182742926806589) true).map Grid.toRows)
private def box29512_4_gram19_right : Option (Grid 12) := box29512_4_gram19_rightRows.map Grid.ofRows
private theorem box29512_4_gram19_right_eq : splitChild? row29512Orientation.signs box29512_4_gram19_run0 0 0 0 8 (182742926806589) true = box29512_4_gram19_right := by decide +kernel

private def box29512_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram19_left.bind (run row29512Orientation.signs 32 0x5041547050a7a786758670828672756276818671876185615261a65161a57681a651618761a552a3a67276815041874087a485a375a3a283a740a340a140a68585a4a08454a1a03181a4a184a132a2832130a28442803280834081408130))).map Grid.toRows)
private def box29512_4_gram20_run0 : Option (Grid 12) := box29512_4_gram20_run0Rows.map Grid.ofRows
private theorem box29512_4_gram20_run0_eq : (box29512_4_gram19_left.bind (run row29512Orientation.signs 32 0x5041547050a7a786758670828672756276818671876185615261a65161a57681a651618761a552a3a67276815041874087a485a375a3a283a740a340a140a68585a4a08454a1a03181a4a184a132a2832130a28442803280834081408130)) = box29512_4_gram20_run0 := by decide +kernel

private def box29512_4_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram20_run0.bind (run row29512Orientation.signs 15 0x5041547050a7a786758670828672756276818671876185615261a65161a5))).map Grid.toRows)
private def box29512_4_gram20_run32 : Option (Grid 12) := box29512_4_gram20_run32Rows.map Grid.ofRows
private theorem box29512_4_gram20_run32_eq : (box29512_4_gram20_run0.bind (run row29512Orientation.signs 15 0x5041547050a7a786758670828672756276818671876185615261a65161a5)) = box29512_4_gram20_run32 := by decide +kernel

private theorem box29512_4_gram20_run : box29512_4_gram19_left.bind (run row29512Orientation.signs 47 0x5041547050a7a786758670828672756276818671876185615261a65161a57681a651618761a552a3a67276815041874087a485a375a3a283a740a340a140a68585a4a08454a1a03181a4a184a132a2832130a28442803280834081408130) = box29512_4_gram20_run32 :=
  run_from_eq row29512Orientation.signs 32 15 0x5041547050a7a786758670828672756276818671876185615261a65161a57681a651618761a552a3a67276815041874087a485a375a3a283a740a340a140a68585a4a08454a1a03181a4a184a132a2832130a28442803280834081408130 box29512_4_gram20_run0_eq (box29512_4_gram20_run32_eq)

def box29512_4_gram20 : Tree 12 := .close 47 0x5041547050a7a786758670828672756276818671876185615261a65161a57681a651618761a552a3a67276815041874087a485a375a3a283a740a340a140a68585a4a08454a1a03181a4a184a132a2832130a28442803280834081408130
private theorem box29512_4_gram20_checked : box29512_4_gram20.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram19_left = true :=
  Tree.checkToFrom_close_eq box29512_4_gram20_run (by decide +kernel)

private def box29512_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram19_right.bind (run row29512Orientation.signs 5 0xa2848130213032808320))).map Grid.toRows)
private def box29512_4_gram21_run0 : Option (Grid 12) := box29512_4_gram21_run0Rows.map Grid.ofRows
private theorem box29512_4_gram21_run0_eq : (box29512_4_gram19_right.bind (run row29512Orientation.signs 5 0xa2848130213032808320)) = box29512_4_gram21_run0 := by decide +kernel

private theorem box29512_4_gram21_run : box29512_4_gram19_right.bind (run row29512Orientation.signs 5 0xa2848130213032808320) = box29512_4_gram21_run0 :=
  box29512_4_gram21_run0_eq

private def box29512_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram21_run0 0 0 4 8 (-123503133972124) false).map Grid.toRows)
private def box29512_4_gram21_left : Option (Grid 12) := box29512_4_gram21_leftRows.map Grid.ofRows
private theorem box29512_4_gram21_left_eq : splitChild? row29512Orientation.signs box29512_4_gram21_run0 0 0 4 8 (-123503133972124) false = box29512_4_gram21_left := by decide +kernel

private def box29512_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram21_run0 0 0 4 8 (-123503133972124) true).map Grid.toRows)
private def box29512_4_gram21_right : Option (Grid 12) := box29512_4_gram21_rightRows.map Grid.ofRows
private theorem box29512_4_gram21_right_eq : splitChild? row29512Orientation.signs box29512_4_gram21_run0 0 0 4 8 (-123503133972124) true = box29512_4_gram21_right := by decide +kernel

private def box29512_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram21_left.bind (run row29512Orientation.signs 10 0x61858130632061a5a18485a3a132a28383408140))).map Grid.toRows)
private def box29512_4_gram22_run0 : Option (Grid 12) := box29512_4_gram22_run0Rows.map Grid.ofRows
private theorem box29512_4_gram22_run0_eq : (box29512_4_gram21_left.bind (run row29512Orientation.signs 10 0x61858130632061a5a18485a3a132a28383408140)) = box29512_4_gram22_run0 := by decide +kernel

private theorem box29512_4_gram22_run : box29512_4_gram21_left.bind (run row29512Orientation.signs 10 0x61858130632061a5a18485a3a132a28383408140) = box29512_4_gram22_run0 :=
  box29512_4_gram22_run0_eq

private def box29512_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram22_run0 0 0 0 8 (194188994739883) false).map Grid.toRows)
private def box29512_4_gram22_left : Option (Grid 12) := box29512_4_gram22_leftRows.map Grid.ofRows
private theorem box29512_4_gram22_left_eq : splitChild? row29512Orientation.signs box29512_4_gram22_run0 0 0 0 8 (194188994739883) false = box29512_4_gram22_left := by decide +kernel

private def box29512_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram22_run0 0 0 0 8 (194188994739883) true).map Grid.toRows)
private def box29512_4_gram22_right : Option (Grid 12) := box29512_4_gram22_rightRows.map Grid.ofRows
private theorem box29512_4_gram22_right_eq : splitChild? row29512Orientation.signs box29512_4_gram22_run0 0 0 0 8 (194188994739883) true = box29512_4_gram22_right := by decide +kernel

private def box29512_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram22_left.bind (run row29512Orientation.signs 22 0xa165a6848674648186718761872121306185a184618485a36472874264327681638153814280328083408140))).map Grid.toRows)
private def box29512_4_gram23_run0 : Option (Grid 12) := box29512_4_gram23_run0Rows.map Grid.ofRows
private theorem box29512_4_gram23_run0_eq : (box29512_4_gram22_left.bind (run row29512Orientation.signs 22 0xa165a6848674648186718761872121306185a184618485a36472874264327681638153814280328083408140)) = box29512_4_gram23_run0 := by decide +kernel

private theorem box29512_4_gram23_run : box29512_4_gram22_left.bind (run row29512Orientation.signs 22 0xa165a6848674648186718761872121306185a184618485a36472874264327681638153814280328083408140) = box29512_4_gram23_run0 :=
  box29512_4_gram23_run0_eq

def box29512_4_gram23 : Tree 12 := .close 22 0xa165a6848674648186718761872121306185a184618485a36472874264327681638153814280328083408140
private theorem box29512_4_gram23_checked : box29512_4_gram23.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box29512_4_gram23_run (by decide +kernel)

private def box29512_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram22_right.bind (run row29512Orientation.signs 22 0xa165a684a184867264726172768164814231872121303210618585a364832183638187408340814081308320))).map Grid.toRows)
private def box29512_4_gram24_run0 : Option (Grid 12) := box29512_4_gram24_run0Rows.map Grid.ofRows
private theorem box29512_4_gram24_run0_eq : (box29512_4_gram22_right.bind (run row29512Orientation.signs 22 0xa165a684a184867264726172768164814231872121303210618585a364832183638187408340814081308320)) = box29512_4_gram24_run0 := by decide +kernel

private theorem box29512_4_gram24_run : box29512_4_gram22_right.bind (run row29512Orientation.signs 22 0xa165a684a184867264726172768164814231872121303210618585a364832183638187408340814081308320) = box29512_4_gram24_run0 :=
  box29512_4_gram24_run0_eq

def box29512_4_gram24 : Tree 12 := .close 22 0xa165a684a184867264726172768164814231872121303210618585a364832183638187408340814081308320
private theorem box29512_4_gram24_checked : box29512_4_gram24.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box29512_4_gram24_run (by decide +kernel)

def box29512_4_gram22 : Tree 12 := .split 10 0x61858130632061a5a18485a3a132a28383408140 0 8 (194188994739883) box29512_4_gram23 box29512_4_gram24
private theorem box29512_4_gram22_checked : box29512_4_gram22.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram21_left = true :=
  Tree.checkToFrom_split_eq box29512_4_gram22_run box29512_4_gram22_left_eq box29512_4_gram22_right_eq box29512_4_gram23_checked box29512_4_gram24_checked

private def box29512_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram21_right.bind (run row29512Orientation.signs 16 0x64516187874061a5a68587a454a1a740a084a041a184a132a283a28442808140))).map Grid.toRows)
private def box29512_4_gram25_run0 : Option (Grid 12) := box29512_4_gram25_run0Rows.map Grid.ofRows
private theorem box29512_4_gram25_run0_eq : (box29512_4_gram21_right.bind (run row29512Orientation.signs 16 0x64516187874061a5a68587a454a1a740a084a041a184a132a283a28442808140)) = box29512_4_gram25_run0 := by decide +kernel

private theorem box29512_4_gram25_run : box29512_4_gram21_right.bind (run row29512Orientation.signs 16 0x64516187874061a5a68587a454a1a740a084a041a184a132a283a28442808140) = box29512_4_gram25_run0 :=
  box29512_4_gram25_run0_eq

private def box29512_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram25_run0 0 0 0 8 (194188994739883) false).map Grid.toRows)
private def box29512_4_gram25_left : Option (Grid 12) := box29512_4_gram25_leftRows.map Grid.ofRows
private theorem box29512_4_gram25_left_eq : splitChild? row29512Orientation.signs box29512_4_gram25_run0 0 0 0 8 (194188994739883) false = box29512_4_gram25_left := by decide +kernel

private def box29512_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram25_run0 0 0 0 8 (194188994739883) true).map Grid.toRows)
private def box29512_4_gram25_right : Option (Grid 12) := box29512_4_gram25_rightRows.map Grid.ofRows
private theorem box29512_4_gram25_right_eq : splitChild? row29512Orientation.signs box29512_4_gram25_run0 0 0 0 8 (194188994739883) true = box29512_4_gram25_right := by decide +kernel

private def box29512_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram25_left.bind (run row29512Orientation.signs 10 0x817661a5a684a184647276816481428087408140))).map Grid.toRows)
private def box29512_4_gram26_run0 : Option (Grid 12) := box29512_4_gram26_run0Rows.map Grid.ofRows
private theorem box29512_4_gram26_run0_eq : (box29512_4_gram25_left.bind (run row29512Orientation.signs 10 0x817661a5a684a184647276816481428087408140)) = box29512_4_gram26_run0 := by decide +kernel

private theorem box29512_4_gram26_run : box29512_4_gram25_left.bind (run row29512Orientation.signs 10 0x817661a5a684a184647276816481428087408140) = box29512_4_gram26_run0 :=
  box29512_4_gram26_run0_eq

def box29512_4_gram26 : Tree 12 := .close 10 0x817661a5a684a184647276816481428087408140
private theorem box29512_4_gram26_checked : box29512_4_gram26.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram25_left = true :=
  Tree.checkToFrom_close_eq box29512_4_gram26_run (by decide +kernel)

private def box29512_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram25_right.bind (run row29512Orientation.signs 29 0x817661a5a165a684867276816481876187217140648761a57082a67261728721a740a1402130a084a28321836472768132808740834081408320))).map Grid.toRows)
private def box29512_4_gram27_run0 : Option (Grid 12) := box29512_4_gram27_run0Rows.map Grid.ofRows
private theorem box29512_4_gram27_run0_eq : (box29512_4_gram25_right.bind (run row29512Orientation.signs 29 0x817661a5a165a684867276816481876187217140648761a57082a67261728721a740a1402130a084a28321836472768132808740834081408320)) = box29512_4_gram27_run0 := by decide +kernel

private theorem box29512_4_gram27_run : box29512_4_gram25_right.bind (run row29512Orientation.signs 29 0x817661a5a165a684867276816481876187217140648761a57082a67261728721a740a1402130a084a28321836472768132808740834081408320) = box29512_4_gram27_run0 :=
  box29512_4_gram27_run0_eq

def box29512_4_gram27 : Tree 12 := .close 29 0x817661a5a165a684867276816481876187217140648761a57082a67261728721a740a1402130a084a28321836472768132808740834081408320
private theorem box29512_4_gram27_checked : box29512_4_gram27.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram25_right = true :=
  Tree.checkToFrom_close_eq box29512_4_gram27_run (by decide +kernel)

def box29512_4_gram25 : Tree 12 := .split 16 0x64516187874061a5a68587a454a1a740a084a041a184a132a283a28442808140 0 8 (194188994739883) box29512_4_gram26 box29512_4_gram27
private theorem box29512_4_gram25_checked : box29512_4_gram25.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram21_right = true :=
  Tree.checkToFrom_split_eq box29512_4_gram25_run box29512_4_gram25_left_eq box29512_4_gram25_right_eq box29512_4_gram26_checked box29512_4_gram27_checked

def box29512_4_gram21 : Tree 12 := .split 5 0xa2848130213032808320 4 8 (-123503133972124) box29512_4_gram22 box29512_4_gram25
private theorem box29512_4_gram21_checked : box29512_4_gram21.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram19_right = true :=
  Tree.checkToFrom_split_eq box29512_4_gram21_run box29512_4_gram21_left_eq box29512_4_gram21_right_eq box29512_4_gram22_checked box29512_4_gram25_checked

def box29512_4_gram19 : Tree 12 := .split 2 0x85a48374 0 8 (182742926806589) box29512_4_gram20 box29512_4_gram21
private theorem box29512_4_gram19_checked : box29512_4_gram19.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram15_right = true :=
  Tree.checkToFrom_split_eq box29512_4_gram19_run box29512_4_gram19_left_eq box29512_4_gram19_right_eq box29512_4_gram20_checked box29512_4_gram21_checked

def box29512_4_gram15 : Tree 12 := .split 1 0x8320 4 8 (-135236266643703) box29512_4_gram16 box29512_4_gram19
private theorem box29512_4_gram15_checked : box29512_4_gram15.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box29512_4_gram15_run box29512_4_gram15_left_eq box29512_4_gram15_right_eq box29512_4_gram16_checked box29512_4_gram19_checked

def box29512_4_gram7 : Tree 12 := .split 0 0x0 0 8 (159850790940001) box29512_4_gram8 box29512_4_gram15
private theorem box29512_4_gram7_checked : box29512_4_gram7.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box29512_4_gram7_run box29512_4_gram7_left_eq box29512_4_gram7_right_eq box29512_4_gram8_checked box29512_4_gram15_checked

def box29512_4_gram5 : Tree 12 := .split 0 0x0 4 8 (-158702531986861) box29512_4_gram6 box29512_4_gram7
private theorem box29512_4_gram5_checked : box29512_4_gram5.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box29512_4_gram5_run box29512_4_gram5_left_eq box29512_4_gram5_right_eq box29512_4_gram6_checked box29512_4_gram7_checked

def box29512_4_gram1 : Tree 12 := .split 0 0x0 0 8 (114066519206825) box29512_4_gram2 box29512_4_gram5
theorem box29512_4_gram1_checked : box29512_4_gram1.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box29512_4_gram1_run box29512_4_gram1_left_eq box29512_4_gram1_right_eq box29512_4_gram2_checked box29512_4_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
