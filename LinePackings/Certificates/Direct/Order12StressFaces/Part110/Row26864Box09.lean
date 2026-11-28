module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26864 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26864_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26864Pattern row26864Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box26864_9_start : Option (Grid 12) := box26864_9_startRows.map Grid.ofRows
private theorem box26864_9_start_eq : (some (angleStart row26864Pattern row26864Cuts (207112806300908, 207482242207841))) = box26864_9_start := by decide +kernel

private def box26864_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_9_start.bind (run row26864Orientation.signs 7 0xa081823021303210904380438041))).map Grid.toRows)
private def box26864_9_gram0_run0 : Option (Grid 12) := box26864_9_gram0_run0Rows.map Grid.ofRows
private theorem box26864_9_gram0_run0_eq : (box26864_9_start.bind (run row26864Orientation.signs 7 0xa081823021303210904380438041)) = box26864_9_gram0_run0 := by decide +kernel

private theorem box26864_9_gram0_run : box26864_9_start.bind (run row26864Orientation.signs 7 0xa081823021303210904380438041) = box26864_9_gram0_run0 :=
  box26864_9_gram0_run0_eq

private def box26864_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_9_gram0_run0 0 0 1 7 (-42854048589579) false).map Grid.toRows)
private def box26864_9_gram0_left : Option (Grid 12) := box26864_9_gram0_leftRows.map Grid.ofRows
private theorem box26864_9_gram0_left_eq : splitChild? row26864Orientation.signs box26864_9_gram0_run0 0 0 1 7 (-42854048589579) false = box26864_9_gram0_left := by decide +kernel

private def box26864_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_9_gram0_run0 0 0 1 7 (-42854048589579) true).map Grid.toRows)
private def box26864_9_gram0_right : Option (Grid 12) := box26864_9_gram0_rightRows.map Grid.ofRows
private theorem box26864_9_gram0_right_eq : splitChild? row26864Orientation.signs box26864_9_gram0_run0 0 0 1 7 (-42854048589579) true = box26864_9_gram0_right := by decide +kernel

private def box26864_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_9_gram0_left.bind (run row26864Orientation.signs 2 0x87407081))).map Grid.toRows)
private def box26864_9_gram1_run0 : Option (Grid 12) := box26864_9_gram1_run0Rows.map Grid.ofRows
private theorem box26864_9_gram1_run0_eq : (box26864_9_gram0_left.bind (run row26864Orientation.signs 2 0x87407081)) = box26864_9_gram1_run0 := by decide +kernel

private theorem box26864_9_gram1_run : box26864_9_gram0_left.bind (run row26864Orientation.signs 2 0x87407081) = box26864_9_gram1_run0 :=
  box26864_9_gram1_run0_eq

private def box26864_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_9_gram1_run0 0 0 1 10 (103549509082579) false).map Grid.toRows)
private def box26864_9_gram1_left : Option (Grid 12) := box26864_9_gram1_leftRows.map Grid.ofRows
private theorem box26864_9_gram1_left_eq : splitChild? row26864Orientation.signs box26864_9_gram1_run0 0 0 1 10 (103549509082579) false = box26864_9_gram1_left := by decide +kernel

private def box26864_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_9_gram1_run0 0 0 1 10 (103549509082579) true).map Grid.toRows)
private def box26864_9_gram1_right : Option (Grid 12) := box26864_9_gram1_rightRows.map Grid.ofRows
private theorem box26864_9_gram1_right_eq : splitChild? row26864Orientation.signs box26864_9_gram1_run0 0 0 1 10 (103549509082579) true = box26864_9_gram1_right := by decide +kernel

private theorem box26864_9_gram2_run : box26864_9_gram1_left.bind (run row26864Orientation.signs 0 0x0) = box26864_9_gram1_left :=
  run_from_zero row26864Orientation.signs 0 box26864_9_gram1_left

private def box26864_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_9_gram1_left 0 0 1 7 (-104431861006130) false).map Grid.toRows)
private def box26864_9_gram2_left : Option (Grid 12) := box26864_9_gram2_leftRows.map Grid.ofRows
private theorem box26864_9_gram2_left_eq : splitChild? row26864Orientation.signs box26864_9_gram1_left 0 0 1 7 (-104431861006130) false = box26864_9_gram2_left := by decide +kernel

private def box26864_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_9_gram1_left 0 0 1 7 (-104431861006130) true).map Grid.toRows)
private def box26864_9_gram2_right : Option (Grid 12) := box26864_9_gram2_rightRows.map Grid.ofRows
private theorem box26864_9_gram2_right_eq : splitChild? row26864Orientation.signs box26864_9_gram1_left 0 0 1 7 (-104431861006130) true = box26864_9_gram2_right := by decide +kernel

private def box26864_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_9_gram2_left.bind (run row26864Orientation.signs 10 0x74a9a08282304210321071802180827090727081))).map Grid.toRows)
private def box26864_9_gram3_run0 : Option (Grid 12) := box26864_9_gram3_run0Rows.map Grid.ofRows
private theorem box26864_9_gram3_run0_eq : (box26864_9_gram2_left.bind (run row26864Orientation.signs 10 0x74a9a08282304210321071802180827090727081)) = box26864_9_gram3_run0 := by decide +kernel

private theorem box26864_9_gram3_run : box26864_9_gram2_left.bind (run row26864Orientation.signs 10 0x74a9a08282304210321071802180827090727081) = box26864_9_gram3_run0 :=
  box26864_9_gram3_run0_eq

private def box26864_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_9_gram3_run0 0 0 1 10 (63433457972246) false).map Grid.toRows)
private def box26864_9_gram3_left : Option (Grid 12) := box26864_9_gram3_leftRows.map Grid.ofRows
private theorem box26864_9_gram3_left_eq : splitChild? row26864Orientation.signs box26864_9_gram3_run0 0 0 1 10 (63433457972246) false = box26864_9_gram3_left := by decide +kernel

private def box26864_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_9_gram3_run0 0 0 1 10 (63433457972246) true).map Grid.toRows)
private def box26864_9_gram3_right : Option (Grid 12) := box26864_9_gram3_rightRows.map Grid.ofRows
private theorem box26864_9_gram3_right_eq : splitChild? row26864Orientation.signs box26864_9_gram3_run0 0 0 1 10 (63433457972246) true = box26864_9_gram3_right := by decide +kernel

private def box26864_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_9_gram3_left.bind (run row26864Orientation.signs 15 0x8097908770a4907487a074a0a480984074a990a798a4a97474a1a481a081))).map Grid.toRows)
private def box26864_9_gram4_run0 : Option (Grid 12) := box26864_9_gram4_run0Rows.map Grid.ofRows
private theorem box26864_9_gram4_run0_eq : (box26864_9_gram3_left.bind (run row26864Orientation.signs 15 0x8097908770a4907487a074a0a480984074a990a798a4a97474a1a481a081)) = box26864_9_gram4_run0 := by decide +kernel

private theorem box26864_9_gram4_run : box26864_9_gram3_left.bind (run row26864Orientation.signs 15 0x8097908770a4907487a074a0a480984074a990a798a4a97474a1a481a081) = box26864_9_gram4_run0 :=
  box26864_9_gram4_run0_eq

def box26864_9_gram4 : Tree 12 := .close 15 0x8097908770a4907487a074a0a480984074a990a798a4a97474a1a481a081
private theorem box26864_9_gram4_checked : box26864_9_gram4.checkToFrom row26864Orientation.signs (fun _ => false) box26864_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box26864_9_gram4_run (by decide +kernel)

private def box26864_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_9_gram3_right.bind (run row26864Orientation.signs 27 0x32404297329773819281423174803280218098709840734074a998a491a490a4a974734187a074a082a0a48074a9a97474a1a481a081))).map Grid.toRows)
private def box26864_9_gram5_run0 : Option (Grid 12) := box26864_9_gram5_run0Rows.map Grid.ofRows
private theorem box26864_9_gram5_run0_eq : (box26864_9_gram3_right.bind (run row26864Orientation.signs 27 0x32404297329773819281423174803280218098709840734074a998a491a490a4a974734187a074a082a0a48074a9a97474a1a481a081)) = box26864_9_gram5_run0 := by decide +kernel

private theorem box26864_9_gram5_run : box26864_9_gram3_right.bind (run row26864Orientation.signs 27 0x32404297329773819281423174803280218098709840734074a998a491a490a4a974734187a074a082a0a48074a9a97474a1a481a081) = box26864_9_gram5_run0 :=
  box26864_9_gram5_run0_eq

def box26864_9_gram5 : Tree 12 := .close 27 0x32404297329773819281423174803280218098709840734074a998a491a490a4a974734187a074a082a0a48074a9a97474a1a481a081
private theorem box26864_9_gram5_checked : box26864_9_gram5.checkToFrom row26864Orientation.signs (fun _ => false) box26864_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box26864_9_gram5_run (by decide +kernel)

def box26864_9_gram3 : Tree 12 := .split 10 0x74a9a08282304210321071802180827090727081 1 10 (63433457972246) box26864_9_gram4 box26864_9_gram5
private theorem box26864_9_gram3_checked : box26864_9_gram3.checkToFrom row26864Orientation.signs (fun _ => false) box26864_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box26864_9_gram3_run box26864_9_gram3_left_eq box26864_9_gram3_right_eq box26864_9_gram4_checked box26864_9_gram5_checked

private theorem box26864_9_gram6_run : box26864_9_gram2_right.bind (run row26864Orientation.signs 0 0x0) = box26864_9_gram2_right :=
  run_from_zero row26864Orientation.signs 0 box26864_9_gram2_right

private def box26864_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_9_gram2_right 0 0 1 10 (63433457972246) false).map Grid.toRows)
private def box26864_9_gram6_left : Option (Grid 12) := box26864_9_gram6_leftRows.map Grid.ofRows
private theorem box26864_9_gram6_left_eq : splitChild? row26864Orientation.signs box26864_9_gram2_right 0 0 1 10 (63433457972246) false = box26864_9_gram6_left := by decide +kernel

private def box26864_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_9_gram2_right 0 0 1 10 (63433457972246) true).map Grid.toRows)
private def box26864_9_gram6_right : Option (Grid 12) := box26864_9_gram6_rightRows.map Grid.ofRows
private theorem box26864_9_gram6_right_eq : splitChild? row26864Orientation.signs box26864_9_gram2_right 0 0 1 10 (63433457972246) true = box26864_9_gram6_right := by decide +kernel

private def box26864_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_9_gram6_left.bind (run row26864Orientation.signs 32 0x908790a4a0949072a97192a0a9809180984090a49174907292a1a97174a9a287a97491747480218082708230321074a9a9747081a4807480218074a987a182a1a081a051))).map Grid.toRows)
private def box26864_9_gram7_run0 : Option (Grid 12) := box26864_9_gram7_run0Rows.map Grid.ofRows
private theorem box26864_9_gram7_run0_eq : (box26864_9_gram6_left.bind (run row26864Orientation.signs 32 0x908790a4a0949072a97192a0a9809180984090a49174907292a1a97174a9a287a97491747480218082708230321074a9a9747081a4807480218074a987a182a1a081a051)) = box26864_9_gram7_run0 := by decide +kernel

private def box26864_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_9_gram7_run0.bind (run row26864Orientation.signs 2 0x908790a4))).map Grid.toRows)
private def box26864_9_gram7_run32 : Option (Grid 12) := box26864_9_gram7_run32Rows.map Grid.ofRows
private theorem box26864_9_gram7_run32_eq : (box26864_9_gram7_run0.bind (run row26864Orientation.signs 2 0x908790a4)) = box26864_9_gram7_run32 := by decide +kernel

private theorem box26864_9_gram7_run : box26864_9_gram6_left.bind (run row26864Orientation.signs 34 0x908790a4a0949072a97192a0a9809180984090a49174907292a1a97174a9a287a97491747480218082708230321074a9a9747081a4807480218074a987a182a1a081a051) = box26864_9_gram7_run32 :=
  run_from_eq row26864Orientation.signs 32 2 0x908790a4a0949072a97192a0a9809180984090a49174907292a1a97174a9a287a97491747480218082708230321074a9a9747081a4807480218074a987a182a1a081a051 box26864_9_gram7_run0_eq (box26864_9_gram7_run32_eq)

def box26864_9_gram7 : Tree 12 := .close 34 0x908790a4a0949072a97192a0a9809180984090a49174907292a1a97174a9a287a97491747480218082708230321074a9a9747081a4807480218074a987a182a1a081a051
private theorem box26864_9_gram7_checked : box26864_9_gram7.checkToFrom row26864Orientation.signs (fun _ => false) box26864_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box26864_9_gram7_run (by decide +kernel)

private def box26864_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_9_gram6_right.bind (run row26864Orientation.signs 15 0xa280218082304210321098a491a487a187a082a0a480218082a1a081a051))).map Grid.toRows)
private def box26864_9_gram8_run0 : Option (Grid 12) := box26864_9_gram8_run0Rows.map Grid.ofRows
private theorem box26864_9_gram8_run0_eq : (box26864_9_gram6_right.bind (run row26864Orientation.signs 15 0xa280218082304210321098a491a487a187a082a0a480218082a1a081a051)) = box26864_9_gram8_run0 := by decide +kernel

private theorem box26864_9_gram8_run : box26864_9_gram6_right.bind (run row26864Orientation.signs 15 0xa280218082304210321098a491a487a187a082a0a480218082a1a081a051) = box26864_9_gram8_run0 :=
  box26864_9_gram8_run0_eq

private def box26864_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_9_gram8_run0 0 0 1 7 (-73642954797855) false).map Grid.toRows)
private def box26864_9_gram8_left : Option (Grid 12) := box26864_9_gram8_leftRows.map Grid.ofRows
private theorem box26864_9_gram8_left_eq : splitChild? row26864Orientation.signs box26864_9_gram8_run0 0 0 1 7 (-73642954797855) false = box26864_9_gram8_left := by decide +kernel

private def box26864_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_9_gram8_run0 0 0 1 7 (-73642954797855) true).map Grid.toRows)
private def box26864_9_gram8_right : Option (Grid 12) := box26864_9_gram8_rightRows.map Grid.ofRows
private theorem box26864_9_gram8_right_eq : splitChild? row26864Orientation.signs box26864_9_gram8_run0 0 0 1 7 (-73642954797855) true = box26864_9_gram8_right := by decide +kernel

private def box26864_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_9_gram8_left.bind (run row26864Orientation.signs 16 0x742042977094907292a1a97190a4a9749174748142a074a987a17081a971a271))).map Grid.toRows)
private def box26864_9_gram9_run0 : Option (Grid 12) := box26864_9_gram9_run0Rows.map Grid.ofRows
private theorem box26864_9_gram9_run0_eq : (box26864_9_gram8_left.bind (run row26864Orientation.signs 16 0x742042977094907292a1a97190a4a9749174748142a074a987a17081a971a271)) = box26864_9_gram9_run0 := by decide +kernel

private theorem box26864_9_gram9_run : box26864_9_gram8_left.bind (run row26864Orientation.signs 16 0x742042977094907292a1a97190a4a9749174748142a074a987a17081a971a271) = box26864_9_gram9_run0 :=
  box26864_9_gram9_run0_eq

def box26864_9_gram9 : Tree 12 := .close 16 0x742042977094907292a1a97190a4a9749174748142a074a987a17081a971a271
private theorem box26864_9_gram9_checked : box26864_9_gram9.checkToFrom row26864Orientation.signs (fun _ => false) box26864_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box26864_9_gram9_run (by decide +kernel)

private def box26864_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_9_gram8_right.bind (run row26864Orientation.signs 32 0xa97292819871a271a28091802180a94098408240a497429790729281904182a042a0a9809180984091749072748192817081a2712180917487a174a174818271))).map Grid.toRows)
private def box26864_9_gram10_run0 : Option (Grid 12) := box26864_9_gram10_run0Rows.map Grid.ofRows
private theorem box26864_9_gram10_run0_eq : (box26864_9_gram8_right.bind (run row26864Orientation.signs 32 0xa97292819871a271a28091802180a94098408240a497429790729281904182a042a0a9809180984091749072748192817081a2712180917487a174a174818271)) = box26864_9_gram10_run0 := by decide +kernel

private theorem box26864_9_gram10_run : box26864_9_gram8_right.bind (run row26864Orientation.signs 32 0xa97292819871a271a28091802180a94098408240a497429790729281904182a042a0a9809180984091749072748192817081a2712180917487a174a174818271) = box26864_9_gram10_run0 :=
  box26864_9_gram10_run0_eq

def box26864_9_gram10 : Tree 12 := .close 32 0xa97292819871a271a28091802180a94098408240a497429790729281904182a042a0a9809180984091749072748192817081a2712180917487a174a174818271
private theorem box26864_9_gram10_checked : box26864_9_gram10.checkToFrom row26864Orientation.signs (fun _ => false) box26864_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box26864_9_gram10_run (by decide +kernel)

def box26864_9_gram8 : Tree 12 := .split 15 0xa280218082304210321098a491a487a187a082a0a480218082a1a081a051 1 7 (-73642954797855) box26864_9_gram9 box26864_9_gram10
private theorem box26864_9_gram8_checked : box26864_9_gram8.checkToFrom row26864Orientation.signs (fun _ => false) box26864_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box26864_9_gram8_run box26864_9_gram8_left_eq box26864_9_gram8_right_eq box26864_9_gram9_checked box26864_9_gram10_checked

def box26864_9_gram6 : Tree 12 := .split 0 0x0 1 10 (63433457972246) box26864_9_gram7 box26864_9_gram8
private theorem box26864_9_gram6_checked : box26864_9_gram6.checkToFrom row26864Orientation.signs (fun _ => false) box26864_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box26864_9_gram6_run box26864_9_gram6_left_eq box26864_9_gram6_right_eq box26864_9_gram7_checked box26864_9_gram8_checked

def box26864_9_gram2 : Tree 12 := .split 0 0x0 1 7 (-104431861006130) box26864_9_gram3 box26864_9_gram6
private theorem box26864_9_gram2_checked : box26864_9_gram2.checkToFrom row26864Orientation.signs (fun _ => false) box26864_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box26864_9_gram2_run box26864_9_gram2_left_eq box26864_9_gram2_right_eq box26864_9_gram3_checked box26864_9_gram6_checked

private def box26864_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_9_gram1_right.bind (run row26864Orientation.signs 10 0x40a550a4a05454a354a1a381a184a084a451a041))).map Grid.toRows)
private def box26864_9_gram11_run0 : Option (Grid 12) := box26864_9_gram11_run0Rows.map Grid.ofRows
private theorem box26864_9_gram11_run0_eq : (box26864_9_gram1_right.bind (run row26864Orientation.signs 10 0x40a550a4a05454a354a1a381a184a084a451a041)) = box26864_9_gram11_run0 := by decide +kernel

private theorem box26864_9_gram11_run : box26864_9_gram1_right.bind (run row26864Orientation.signs 10 0x40a550a4a05454a354a1a381a184a084a451a041) = box26864_9_gram11_run0 :=
  box26864_9_gram11_run0_eq

def box26864_9_gram11 : Tree 12 := .close 10 0x40a550a4a05454a354a1a381a184a084a451a041
private theorem box26864_9_gram11_checked : box26864_9_gram11.checkToFrom row26864Orientation.signs (fun _ => false) box26864_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box26864_9_gram11_run (by decide +kernel)

def box26864_9_gram1 : Tree 12 := .split 2 0x87407081 1 10 (103549509082579) box26864_9_gram2 box26864_9_gram11
private theorem box26864_9_gram1_checked : box26864_9_gram1.checkToFrom row26864Orientation.signs (fun _ => false) box26864_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box26864_9_gram1_run box26864_9_gram1_left_eq box26864_9_gram1_right_eq box26864_9_gram2_checked box26864_9_gram11_checked

private def box26864_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_9_gram0_right.bind (run row26864Orientation.signs 7 0x82a0a072708187407081421071a4))).map Grid.toRows)
private def box26864_9_gram12_run0 : Option (Grid 12) := box26864_9_gram12_run0Rows.map Grid.ofRows
private theorem box26864_9_gram12_run0_eq : (box26864_9_gram0_right.bind (run row26864Orientation.signs 7 0x82a0a072708187407081421071a4)) = box26864_9_gram12_run0 := by decide +kernel

private theorem box26864_9_gram12_run : box26864_9_gram0_right.bind (run row26864Orientation.signs 7 0x82a0a072708187407081421071a4) = box26864_9_gram12_run0 :=
  box26864_9_gram12_run0_eq

private def box26864_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_9_gram12_run0 0 0 1 7 (19005894793289) false).map Grid.toRows)
private def box26864_9_gram12_left : Option (Grid 12) := box26864_9_gram12_leftRows.map Grid.ofRows
private theorem box26864_9_gram12_left_eq : splitChild? row26864Orientation.signs box26864_9_gram12_run0 0 0 1 7 (19005894793289) false = box26864_9_gram12_left := by decide +kernel

private def box26864_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_9_gram12_run0 0 0 1 7 (19005894793289) true).map Grid.toRows)
private def box26864_9_gram12_right : Option (Grid 12) := box26864_9_gram12_rightRows.map Grid.ofRows
private theorem box26864_9_gram12_right_eq : splitChild? row26864Orientation.signs box26864_9_gram12_run0 0 0 1 7 (19005894793289) true = box26864_9_gram12_right := by decide +kernel

private def box26864_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_9_gram12_left.bind (run row26864Orientation.signs 8 0xa1808230321091747481218082303210))).map Grid.toRows)
private def box26864_9_gram13_run0 : Option (Grid 12) := box26864_9_gram13_run0Rows.map Grid.ofRows
private theorem box26864_9_gram13_run0_eq : (box26864_9_gram12_left.bind (run row26864Orientation.signs 8 0xa1808230321091747481218082303210)) = box26864_9_gram13_run0 := by decide +kernel

private theorem box26864_9_gram13_run : box26864_9_gram12_left.bind (run row26864Orientation.signs 8 0xa1808230321091747481218082303210) = box26864_9_gram13_run0 :=
  box26864_9_gram13_run0_eq

private def box26864_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_9_gram13_run0 0 0 1 10 (82823591798125) false).map Grid.toRows)
private def box26864_9_gram13_left : Option (Grid 12) := box26864_9_gram13_leftRows.map Grid.ofRows
private theorem box26864_9_gram13_left_eq : splitChild? row26864Orientation.signs box26864_9_gram13_run0 0 0 1 10 (82823591798125) false = box26864_9_gram13_left := by decide +kernel

private def box26864_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_9_gram13_run0 0 0 1 10 (82823591798125) true).map Grid.toRows)
private def box26864_9_gram13_right : Option (Grid 12) := box26864_9_gram13_rightRows.map Grid.ofRows
private theorem box26864_9_gram13_right_eq : splitChild? row26864Orientation.signs box26864_9_gram13_run0 0 0 1 10 (82823591798125) true = box26864_9_gram13_right := by decide +kernel

private def box26864_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_9_gram13_left.bind (run row26864Orientation.signs 12 0x82a0a271218082a0a271218098a482a0a480a28787a1a081))).map Grid.toRows)
private def box26864_9_gram14_run0 : Option (Grid 12) := box26864_9_gram14_run0Rows.map Grid.ofRows
private theorem box26864_9_gram14_run0_eq : (box26864_9_gram13_left.bind (run row26864Orientation.signs 12 0x82a0a271218082a0a271218098a482a0a480a28787a1a081)) = box26864_9_gram14_run0 := by decide +kernel

private theorem box26864_9_gram14_run : box26864_9_gram13_left.bind (run row26864Orientation.signs 12 0x82a0a271218082a0a271218098a482a0a480a28787a1a081) = box26864_9_gram14_run0 :=
  box26864_9_gram14_run0_eq

private def box26864_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_9_gram14_run0 0 0 1 7 (-11924076898145) false).map Grid.toRows)
private def box26864_9_gram14_left : Option (Grid 12) := box26864_9_gram14_leftRows.map Grid.ofRows
private theorem box26864_9_gram14_left_eq : splitChild? row26864Orientation.signs box26864_9_gram14_run0 0 0 1 7 (-11924076898145) false = box26864_9_gram14_left := by decide +kernel

private def box26864_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_9_gram14_run0 0 0 1 7 (-11924076898145) true).map Grid.toRows)
private def box26864_9_gram14_right : Option (Grid 12) := box26864_9_gram14_rightRows.map Grid.ofRows
private theorem box26864_9_gram14_right_eq : splitChild? row26864Orientation.signs box26864_9_gram14_run0 0 0 1 7 (-11924076898145) true = box26864_9_gram14_right := by decide +kernel

private def box26864_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_9_gram14_left.bind (run row26864Orientation.signs 21 0x742074a9a497429792a042a0a9809840907274819081708192a09840907287a192a17081a971a2712180))).map Grid.toRows)
private def box26864_9_gram15_run0 : Option (Grid 12) := box26864_9_gram15_run0Rows.map Grid.ofRows
private theorem box26864_9_gram15_run0_eq : (box26864_9_gram14_left.bind (run row26864Orientation.signs 21 0x742074a9a497429792a042a0a9809840907274819081708192a09840907287a192a17081a971a2712180)) = box26864_9_gram15_run0 := by decide +kernel

private theorem box26864_9_gram15_run : box26864_9_gram14_left.bind (run row26864Orientation.signs 21 0x742074a9a497429792a042a0a9809840907274819081708192a09840907287a192a17081a971a2712180) = box26864_9_gram15_run0 :=
  box26864_9_gram15_run0_eq

def box26864_9_gram15 : Tree 12 := .close 21 0x742074a9a497429792a042a0a9809840907274819081708192a09840907287a192a17081a971a2712180
private theorem box26864_9_gram15_checked : box26864_9_gram15.checkToFrom row26864Orientation.signs (fun _ => false) box26864_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box26864_9_gram15_run (by decide +kernel)

private def box26864_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_9_gram14_right.bind (run row26864Orientation.signs 32 0x20a8a29782b6b296b986b2938692b962927182719341a9803280218098409140b2a8a297b2968296b986ba5390729271984192a082a08690a9809840914091849072607292a19081a2719841a980918021809840a9749174907292a174817081a971a271903182a0a380a18021809174a07287a174817081a2718271))).map Grid.toRows)
private def box26864_9_gram16_run0 : Option (Grid 12) := box26864_9_gram16_run0Rows.map Grid.ofRows
private theorem box26864_9_gram16_run0_eq : (box26864_9_gram14_right.bind (run row26864Orientation.signs 32 0x20a8a29782b6b296b986b2938692b962927182719341a9803280218098409140b2a8a297b2968296b986ba5390729271984192a082a08690a9809840914091849072607292a19081a2719841a980918021809840a9749174907292a174817081a971a271903182a0a380a18021809174a07287a174817081a2718271)) = box26864_9_gram16_run0 := by decide +kernel

private def box26864_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_9_gram16_run0.bind (run row26864Orientation.signs 30 0x20a8a29782b6b296b986b2938692b962927182719341a9803280218098409140b2a8a297b2968296b986ba5390729271984192a082a08690a9809840))).map Grid.toRows)
private def box26864_9_gram16_run32 : Option (Grid 12) := box26864_9_gram16_run32Rows.map Grid.ofRows
private theorem box26864_9_gram16_run32_eq : (box26864_9_gram16_run0.bind (run row26864Orientation.signs 30 0x20a8a29782b6b296b986b2938692b962927182719341a9803280218098409140b2a8a297b2968296b986ba5390729271984192a082a08690a9809840)) = box26864_9_gram16_run32 := by decide +kernel

private theorem box26864_9_gram16_run : box26864_9_gram14_right.bind (run row26864Orientation.signs 62 0x20a8a29782b6b296b986b2938692b962927182719341a9803280218098409140b2a8a297b2968296b986ba5390729271984192a082a08690a9809840914091849072607292a19081a2719841a980918021809840a9749174907292a174817081a971a271903182a0a380a18021809174a07287a174817081a2718271) = box26864_9_gram16_run32 :=
  run_from_eq row26864Orientation.signs 32 30 0x20a8a29782b6b296b986b2938692b962927182719341a9803280218098409140b2a8a297b2968296b986ba5390729271984192a082a08690a9809840914091849072607292a19081a2719841a980918021809840a9749174907292a174817081a971a271903182a0a380a18021809174a07287a174817081a2718271 box26864_9_gram16_run0_eq (box26864_9_gram16_run32_eq)

def box26864_9_gram16 : Tree 12 := .close 62 0x20a8a29782b6b296b986b2938692b962927182719341a9803280218098409140b2a8a297b2968296b986ba5390729271984192a082a08690a9809840914091849072607292a19081a2719841a980918021809840a9749174907292a174817081a971a271903182a0a380a18021809174a07287a174817081a2718271
private theorem box26864_9_gram16_checked : box26864_9_gram16.checkToFrom row26864Orientation.signs (fun _ => false) box26864_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box26864_9_gram16_run (by decide +kernel)

def box26864_9_gram14 : Tree 12 := .split 12 0x82a0a271218082a0a271218098a482a0a480a28787a1a081 1 7 (-11924076898145) box26864_9_gram15 box26864_9_gram16
private theorem box26864_9_gram14_checked : box26864_9_gram14.checkToFrom row26864Orientation.signs (fun _ => false) box26864_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box26864_9_gram14_run box26864_9_gram14_left_eq box26864_9_gram14_right_eq box26864_9_gram15_checked box26864_9_gram16_checked

private def box26864_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_9_gram13_right.bind (run row26864Orientation.signs 31 0xb296b962b98192819180218098408230b2103210b084907282b1b481b281b08170818271b431923182a02180874082a7b1a591a470a287a1ba81a081a451))).map Grid.toRows)
private def box26864_9_gram17_run0 : Option (Grid 12) := box26864_9_gram17_run0Rows.map Grid.ofRows
private theorem box26864_9_gram17_run0_eq : (box26864_9_gram13_right.bind (run row26864Orientation.signs 31 0xb296b962b98192819180218098408230b2103210b084907282b1b481b281b08170818271b431923182a02180874082a7b1a591a470a287a1ba81a081a451)) = box26864_9_gram17_run0 := by decide +kernel

private theorem box26864_9_gram17_run : box26864_9_gram13_right.bind (run row26864Orientation.signs 31 0xb296b962b98192819180218098408230b2103210b084907282b1b481b281b08170818271b431923182a02180874082a7b1a591a470a287a1ba81a081a451) = box26864_9_gram17_run0 :=
  box26864_9_gram17_run0_eq

def box26864_9_gram17 : Tree 12 := .close 31 0xb296b962b98192819180218098408230b2103210b084907282b1b481b281b08170818271b431923182a02180874082a7b1a591a470a287a1ba81a081a451
private theorem box26864_9_gram17_checked : box26864_9_gram17.checkToFrom row26864Orientation.signs (fun _ => false) box26864_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box26864_9_gram17_run (by decide +kernel)

def box26864_9_gram13 : Tree 12 := .split 8 0xa1808230321091747481218082303210 1 10 (82823591798125) box26864_9_gram14 box26864_9_gram17
private theorem box26864_9_gram13_checked : box26864_9_gram13.checkToFrom row26864Orientation.signs (fun _ => false) box26864_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box26864_9_gram13_run box26864_9_gram13_left_eq box26864_9_gram13_right_eq box26864_9_gram14_checked box26864_9_gram17_checked

private def box26864_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_9_gram12_right.bind (run row26864Orientation.signs 32 0x82b6b296b2938692b962928198418690b280918021809840862082103210b0a821a7b2969174ba53907292a17481a27198419031a380a1807180218082a7a9749174a072607287a17481a2817081a971827187412180))).map Grid.toRows)
private def box26864_9_gram18_run0 : Option (Grid 12) := box26864_9_gram18_run0Rows.map Grid.ofRows
private theorem box26864_9_gram18_run0_eq : (box26864_9_gram12_right.bind (run row26864Orientation.signs 32 0x82b6b296b2938692b962928198418690b280918021809840862082103210b0a821a7b2969174ba53907292a17481a27198419031a380a1807180218082a7a9749174a072607287a17481a2817081a971827187412180)) = box26864_9_gram18_run0 := by decide +kernel

private def box26864_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_9_gram18_run0.bind (run row26864Orientation.signs 11 0x82b6b296b2938692b962928198418690b28091802180))).map Grid.toRows)
private def box26864_9_gram18_run32 : Option (Grid 12) := box26864_9_gram18_run32Rows.map Grid.ofRows
private theorem box26864_9_gram18_run32_eq : (box26864_9_gram18_run0.bind (run row26864Orientation.signs 11 0x82b6b296b2938692b962928198418690b28091802180)) = box26864_9_gram18_run32 := by decide +kernel

private theorem box26864_9_gram18_run : box26864_9_gram12_right.bind (run row26864Orientation.signs 43 0x82b6b296b2938692b962928198418690b280918021809840862082103210b0a821a7b2969174ba53907292a17481a27198419031a380a1807180218082a7a9749174a072607287a17481a2817081a971827187412180) = box26864_9_gram18_run32 :=
  run_from_eq row26864Orientation.signs 32 11 0x82b6b296b2938692b962928198418690b280918021809840862082103210b0a821a7b2969174ba53907292a17481a27198419031a380a1807180218082a7a9749174a072607287a17481a2817081a971827187412180 box26864_9_gram18_run0_eq (box26864_9_gram18_run32_eq)

def box26864_9_gram18 : Tree 12 := .close 43 0x82b6b296b2938692b962928198418690b280918021809840862082103210b0a821a7b2969174ba53907292a17481a27198419031a380a1807180218082a7a9749174a072607287a17481a2817081a971827187412180
private theorem box26864_9_gram18_checked : box26864_9_gram18.checkToFrom row26864Orientation.signs (fun _ => false) box26864_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box26864_9_gram18_run (by decide +kernel)

def box26864_9_gram12 : Tree 12 := .split 7 0x82a0a072708187407081421071a4 1 7 (19005894793289) box26864_9_gram13 box26864_9_gram18
private theorem box26864_9_gram12_checked : box26864_9_gram12.checkToFrom row26864Orientation.signs (fun _ => false) box26864_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box26864_9_gram12_run box26864_9_gram12_left_eq box26864_9_gram12_right_eq box26864_9_gram13_checked box26864_9_gram18_checked

def box26864_9_gram0 : Tree 12 := .split 7 0xa081823021303210904380438041 1 7 (-42854048589579) box26864_9_gram1 box26864_9_gram12
private theorem box26864_9_gram0_checked : box26864_9_gram0.checkToFrom row26864Orientation.signs (fun _ => false) box26864_9_start = true :=
  Tree.checkToFrom_split_eq box26864_9_gram0_run box26864_9_gram0_left_eq box26864_9_gram0_right_eq box26864_9_gram1_checked box26864_9_gram12_checked

def box26864_9 : CoherenceTree 12 := .box box26864_9_gram0

theorem box26864_9_checked : box26864_9.withAngles row26864Pattern row26864Orientation.signs row26864Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26864Pattern) (s := row26864Orientation.signs) (cuts := row26864Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box26864_9_gram0)
    box26864_9_start_eq box26864_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
