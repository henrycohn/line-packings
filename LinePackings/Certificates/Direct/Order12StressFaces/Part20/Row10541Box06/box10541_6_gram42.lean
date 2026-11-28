module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box06.Bounds

/-! # Gram checks for row 10541 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10541_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram0_right.bind (run row10541Orientation.signs 15 0x403143804310403143804310403143804310403143804310607340314380))).map Grid.toRows)
private def box10541_6_gram42_run0 : Option (Grid 12) := box10541_6_gram42_run0Rows.map Grid.ofRows
private theorem box10541_6_gram42_run0_eq : (box10541_6_gram0_right.bind (run row10541Orientation.signs 15 0x403143804310403143804310403143804310403143804310607340314380)) = box10541_6_gram42_run0 := by decide +kernel

private theorem box10541_6_gram42_run : box10541_6_gram0_right.bind (run row10541Orientation.signs 15 0x403143804310403143804310403143804310403143804310607340314380) = box10541_6_gram42_run0 :=
  box10541_6_gram42_run0_eq

private def box10541_6_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram42_run0 0 0 4 6 (-113219021286511) false).map Grid.toRows)
private def box10541_6_gram42_left : Option (Grid 12) := box10541_6_gram42_leftRows.map Grid.ofRows
private theorem box10541_6_gram42_left_eq : splitChild? row10541Orientation.signs box10541_6_gram42_run0 0 0 4 6 (-113219021286511) false = box10541_6_gram42_left := by decide +kernel

private def box10541_6_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram42_run0 0 0 4 6 (-113219021286511) true).map Grid.toRows)
private def box10541_6_gram42_right : Option (Grid 12) := box10541_6_gram42_rightRows.map Grid.ofRows
private theorem box10541_6_gram42_right_eq : splitChild? row10541Orientation.signs box10541_6_gram42_run0 0 0 4 6 (-113219021286511) true = box10541_6_gram42_right := by decide +kernel

private theorem box10541_6_gram43_run : box10541_6_gram42_left.bind (run row10541Orientation.signs 0 0x0) = box10541_6_gram42_left :=
  run_from_zero row10541Orientation.signs 0 box10541_6_gram42_left

private def box10541_6_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram42_left 0 0 3 4 (92782523551194) false).map Grid.toRows)
private def box10541_6_gram43_left : Option (Grid 12) := box10541_6_gram43_leftRows.map Grid.ofRows
private theorem box10541_6_gram43_left_eq : splitChild? row10541Orientation.signs box10541_6_gram42_left 0 0 3 4 (92782523551194) false = box10541_6_gram43_left := by decide +kernel

private def box10541_6_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram42_left 0 0 3 4 (92782523551194) true).map Grid.toRows)
private def box10541_6_gram43_right : Option (Grid 12) := box10541_6_gram43_rightRows.map Grid.ofRows
private theorem box10541_6_gram43_right_eq : splitChild? row10541Orientation.signs box10541_6_gram42_left 0 0 3 4 (92782523551194) true = box10541_6_gram43_right := by decide +kernel

private def box10541_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram43_left.bind (run row10541Orientation.signs 7 0x4031438040314380934190414031))).map Grid.toRows)
private def box10541_6_gram44_run0 : Option (Grid 12) := box10541_6_gram44_run0Rows.map Grid.ofRows
private theorem box10541_6_gram44_run0_eq : (box10541_6_gram43_left.bind (run row10541Orientation.signs 7 0x4031438040314380934190414031)) = box10541_6_gram44_run0 := by decide +kernel

private theorem box10541_6_gram44_run : box10541_6_gram43_left.bind (run row10541Orientation.signs 7 0x4031438040314380934190414031) = box10541_6_gram44_run0 :=
  box10541_6_gram44_run0_eq

private def box10541_6_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram44_run0 0 0 3 6 (159796477886776) false).map Grid.toRows)
private def box10541_6_gram44_left : Option (Grid 12) := box10541_6_gram44_leftRows.map Grid.ofRows
private theorem box10541_6_gram44_left_eq : splitChild? row10541Orientation.signs box10541_6_gram44_run0 0 0 3 6 (159796477886776) false = box10541_6_gram44_left := by decide +kernel

private def box10541_6_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram44_run0 0 0 3 6 (159796477886776) true).map Grid.toRows)
private def box10541_6_gram44_right : Option (Grid 12) := box10541_6_gram44_rightRows.map Grid.ofRows
private theorem box10541_6_gram44_right_eq : splitChild? row10541Orientation.signs box10541_6_gram44_run0 0 0 3 6 (159796477886776) true = box10541_6_gram44_right := by decide +kernel

private def box10541_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram44_left.bind (run row10541Orientation.signs 1 0x7430))).map Grid.toRows)
private def box10541_6_gram45_run0 : Option (Grid 12) := box10541_6_gram45_run0Rows.map Grid.ofRows
private theorem box10541_6_gram45_run0_eq : (box10541_6_gram44_left.bind (run row10541Orientation.signs 1 0x7430)) = box10541_6_gram45_run0 := by decide +kernel

private theorem box10541_6_gram45_run : box10541_6_gram44_left.bind (run row10541Orientation.signs 1 0x7430) = box10541_6_gram45_run0 :=
  box10541_6_gram45_run0_eq

private def box10541_6_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram45_run0 0 0 4 6 (-159796477886777) false).map Grid.toRows)
private def box10541_6_gram45_left : Option (Grid 12) := box10541_6_gram45_leftRows.map Grid.ofRows
private theorem box10541_6_gram45_left_eq : splitChild? row10541Orientation.signs box10541_6_gram45_run0 0 0 4 6 (-159796477886777) false = box10541_6_gram45_left := by decide +kernel

private def box10541_6_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram45_run0 0 0 4 6 (-159796477886777) true).map Grid.toRows)
private def box10541_6_gram45_right : Option (Grid 12) := box10541_6_gram45_rightRows.map Grid.ofRows
private theorem box10541_6_gram45_right_eq : splitChild? row10541Orientation.signs box10541_6_gram45_run0 0 0 4 6 (-159796477886777) true = box10541_6_gram45_right := by decide +kernel

private def box10541_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram45_left.bind (run row10541Orientation.signs 2 0xa964a694))).map Grid.toRows)
private def box10541_6_gram46_run0 : Option (Grid 12) := box10541_6_gram46_run0Rows.map Grid.ofRows
private theorem box10541_6_gram46_run0_eq : (box10541_6_gram45_left.bind (run row10541Orientation.signs 2 0xa964a694)) = box10541_6_gram46_run0 := by decide +kernel

private theorem box10541_6_gram46_run : box10541_6_gram45_left.bind (run row10541Orientation.signs 2 0xa964a694) = box10541_6_gram46_run0 :=
  box10541_6_gram46_run0_eq

private def box10541_6_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram46_run0 0 0 3 6 (136507749586643) false).map Grid.toRows)
private def box10541_6_gram46_left : Option (Grid 12) := box10541_6_gram46_leftRows.map Grid.ofRows
private theorem box10541_6_gram46_left_eq : splitChild? row10541Orientation.signs box10541_6_gram46_run0 0 0 3 6 (136507749586643) false = box10541_6_gram46_left := by decide +kernel

private def box10541_6_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram46_run0 0 0 3 6 (136507749586643) true).map Grid.toRows)
private def box10541_6_gram46_right : Option (Grid 12) := box10541_6_gram46_rightRows.map Grid.ofRows
private theorem box10541_6_gram46_right_eq : splitChild? row10541Orientation.signs box10541_6_gram46_run0 0 0 3 6 (136507749586643) true = box10541_6_gram46_right := by decide +kernel

private def box10541_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram46_left.bind (run row10541Orientation.signs 32 0x90629231903193109376908497647496972198a0213072633240429642639062603292713240213042967263426392713240213042964263927132402130726342633240429692712170a07372637063))).map Grid.toRows)
private def box10541_6_gram47_run0 : Option (Grid 12) := box10541_6_gram47_run0Rows.map Grid.ofRows
private theorem box10541_6_gram47_run0_eq : (box10541_6_gram46_left.bind (run row10541Orientation.signs 32 0x90629231903193109376908497647496972198a0213072633240429642639062603292713240213042967263426392713240213042964263927132402130726342633240429692712170a07372637063)) = box10541_6_gram47_run0 := by decide +kernel

private def box10541_6_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram47_run0.bind (run row10541Orientation.signs 8 0x90629231903193109376908497647496))).map Grid.toRows)
private def box10541_6_gram47_run32 : Option (Grid 12) := box10541_6_gram47_run32Rows.map Grid.ofRows
private theorem box10541_6_gram47_run32_eq : (box10541_6_gram47_run0.bind (run row10541Orientation.signs 8 0x90629231903193109376908497647496)) = box10541_6_gram47_run32 := by decide +kernel

private theorem box10541_6_gram47_run : box10541_6_gram46_left.bind (run row10541Orientation.signs 40 0x90629231903193109376908497647496972198a0213072633240429642639062603292713240213042967263426392713240213042964263927132402130726342633240429692712170a07372637063) = box10541_6_gram47_run32 :=
  run_from_eq row10541Orientation.signs 32 8 0x90629231903193109376908497647496972198a0213072633240429642639062603292713240213042967263426392713240213042964263927132402130726342633240429692712170a07372637063 box10541_6_gram47_run0_eq (box10541_6_gram47_run32_eq)

def box10541_6_gram47 : Tree 12 := .close 40 0x90629231903193109376908497647496972198a0213072633240429642639062603292713240213042967263426392713240213042964263927132402130726342633240429692712170a07372637063
private theorem box10541_6_gram47_checked : box10541_6_gram47.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram46_left = true :=
  Tree.checkToFrom_close_eq box10541_6_gram47_run (by decide +kernel)

private def box10541_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram46_right.bind (run row10541Orientation.signs 24 0x973097109310709693769084906260329271972198a021703240a0737263426332404296906292712170607372637063))).map Grid.toRows)
private def box10541_6_gram48_run0 : Option (Grid 12) := box10541_6_gram48_run0Rows.map Grid.ofRows
private theorem box10541_6_gram48_run0_eq : (box10541_6_gram46_right.bind (run row10541Orientation.signs 24 0x973097109310709693769084906260329271972198a021703240a0737263426332404296906292712170607372637063)) = box10541_6_gram48_run0 := by decide +kernel

private theorem box10541_6_gram48_run : box10541_6_gram46_right.bind (run row10541Orientation.signs 24 0x973097109310709693769084906260329271972198a021703240a0737263426332404296906292712170607372637063) = box10541_6_gram48_run0 :=
  box10541_6_gram48_run0_eq

def box10541_6_gram48 : Tree 12 := .close 24 0x973097109310709693769084906260329271972198a021703240a0737263426332404296906292712170607372637063
private theorem box10541_6_gram48_checked : box10541_6_gram48.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram46_right = true :=
  Tree.checkToFrom_close_eq box10541_6_gram48_run (by decide +kernel)

def box10541_6_gram46 : Tree 12 := .split 2 0xa964a694 3 6 (136507749586643) box10541_6_gram47 box10541_6_gram48
private theorem box10541_6_gram46_checked : box10541_6_gram46.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram45_left = true :=
  Tree.checkToFrom_split_eq box10541_6_gram46_run box10541_6_gram46_left_eq box10541_6_gram46_right_eq box10541_6_gram47_checked box10541_6_gram48_checked

private def box10541_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram45_right.bind (run row10541Orientation.signs 1 0x9764))).map Grid.toRows)
private def box10541_6_gram49_run0 : Option (Grid 12) := box10541_6_gram49_run0Rows.map Grid.ofRows
private theorem box10541_6_gram49_run0_eq : (box10541_6_gram45_right.bind (run row10541Orientation.signs 1 0x9764)) = box10541_6_gram49_run0 := by decide +kernel

private theorem box10541_6_gram49_run : box10541_6_gram45_right.bind (run row10541Orientation.signs 1 0x9764) = box10541_6_gram49_run0 :=
  box10541_6_gram49_run0_eq

private def box10541_6_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram49_run0 0 0 3 6 (136507749586643) false).map Grid.toRows)
private def box10541_6_gram49_left : Option (Grid 12) := box10541_6_gram49_leftRows.map Grid.ofRows
private theorem box10541_6_gram49_left_eq : splitChild? row10541Orientation.signs box10541_6_gram49_run0 0 0 3 6 (136507749586643) false = box10541_6_gram49_left := by decide +kernel

private def box10541_6_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram49_run0 0 0 3 6 (136507749586643) true).map Grid.toRows)
private def box10541_6_gram49_right : Option (Grid 12) := box10541_6_gram49_rightRows.map Grid.ofRows
private theorem box10541_6_gram49_right_eq : splitChild? row10541Orientation.signs box10541_6_gram49_run0 0 0 3 6 (136507749586643) true = box10541_6_gram49_right := by decide +kernel

private def box10541_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram49_left.bind (run row10541Orientation.signs 32 0x31909130931093629062927197647463726390313240213074204210429621969362927132402130429672634263927121703240421042969764726392712170326074306130726370636043))).map Grid.toRows)
private def box10541_6_gram50_run0 : Option (Grid 12) := box10541_6_gram50_run0Rows.map Grid.ofRows
private theorem box10541_6_gram50_run0_eq : (box10541_6_gram49_left.bind (run row10541Orientation.signs 32 0x31909130931093629062927197647463726390313240213074204210429621969362927132402130429672634263927121703240421042969764726392712170326074306130726370636043)) = box10541_6_gram50_run0 := by decide +kernel

private def box10541_6_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram50_run0.bind (run row10541Orientation.signs 6 0x319091309310936290629271))).map Grid.toRows)
private def box10541_6_gram50_run32 : Option (Grid 12) := box10541_6_gram50_run32Rows.map Grid.ofRows
private theorem box10541_6_gram50_run32_eq : (box10541_6_gram50_run0.bind (run row10541Orientation.signs 6 0x319091309310936290629271)) = box10541_6_gram50_run32 := by decide +kernel

private theorem box10541_6_gram50_run : box10541_6_gram49_left.bind (run row10541Orientation.signs 38 0x31909130931093629062927197647463726390313240213074204210429621969362927132402130429672634263927121703240421042969764726392712170326074306130726370636043) = box10541_6_gram50_run32 :=
  run_from_eq row10541Orientation.signs 32 6 0x31909130931093629062927197647463726390313240213074204210429621969362927132402130429672634263927121703240421042969764726392712170326074306130726370636043 box10541_6_gram50_run0_eq (box10541_6_gram50_run32_eq)

def box10541_6_gram50 : Tree 12 := .close 38 0x31909130931093629062927197647463726390313240213074204210429621969362927132402130429672634263927121703240421042969764726392712170326074306130726370636043
private theorem box10541_6_gram50_checked : box10541_6_gram50.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram49_left = true :=
  Tree.checkToFrom_close_eq box10541_6_gram50_run (by decide +kernel)

private def box10541_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram49_right.bind (run row10541Orientation.signs 21 0x319091309310937690626032927190719031972197647263936232407420421042969271217072637063))).map Grid.toRows)
private def box10541_6_gram51_run0 : Option (Grid 12) := box10541_6_gram51_run0Rows.map Grid.ofRows
private theorem box10541_6_gram51_run0_eq : (box10541_6_gram49_right.bind (run row10541Orientation.signs 21 0x319091309310937690626032927190719031972197647263936232407420421042969271217072637063)) = box10541_6_gram51_run0 := by decide +kernel

private theorem box10541_6_gram51_run : box10541_6_gram49_right.bind (run row10541Orientation.signs 21 0x319091309310937690626032927190719031972197647263936232407420421042969271217072637063) = box10541_6_gram51_run0 :=
  box10541_6_gram51_run0_eq

def box10541_6_gram51 : Tree 12 := .close 21 0x319091309310937690626032927190719031972197647263936232407420421042969271217072637063
private theorem box10541_6_gram51_checked : box10541_6_gram51.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram49_right = true :=
  Tree.checkToFrom_close_eq box10541_6_gram51_run (by decide +kernel)

def box10541_6_gram49 : Tree 12 := .split 1 0x9764 3 6 (136507749586643) box10541_6_gram50 box10541_6_gram51
private theorem box10541_6_gram49_checked : box10541_6_gram49.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram45_right = true :=
  Tree.checkToFrom_split_eq box10541_6_gram49_run box10541_6_gram49_left_eq box10541_6_gram49_right_eq box10541_6_gram50_checked box10541_6_gram51_checked

def box10541_6_gram45 : Tree 12 := .split 1 0x7430 4 6 (-159796477886777) box10541_6_gram46 box10541_6_gram49
private theorem box10541_6_gram45_checked : box10541_6_gram45.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram44_left = true :=
  Tree.checkToFrom_split_eq box10541_6_gram45_run box10541_6_gram45_left_eq box10541_6_gram45_right_eq box10541_6_gram46_checked box10541_6_gram49_checked

private def box10541_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram44_right.bind (run row10541Orientation.signs 5 0x32107430213032767063))).map Grid.toRows)
private def box10541_6_gram52_run0 : Option (Grid 12) := box10541_6_gram52_run0Rows.map Grid.ofRows
private theorem box10541_6_gram52_run0_eq : (box10541_6_gram44_right.bind (run row10541Orientation.signs 5 0x32107430213032767063)) = box10541_6_gram52_run0 := by decide +kernel

private theorem box10541_6_gram52_run : box10541_6_gram44_right.bind (run row10541Orientation.signs 5 0x32107430213032767063) = box10541_6_gram52_run0 :=
  box10541_6_gram52_run0_eq

private def box10541_6_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram52_run0 0 0 4 6 (-159796477886777) false).map Grid.toRows)
private def box10541_6_gram52_left : Option (Grid 12) := box10541_6_gram52_leftRows.map Grid.ofRows
private theorem box10541_6_gram52_left_eq : splitChild? row10541Orientation.signs box10541_6_gram52_run0 0 0 4 6 (-159796477886777) false = box10541_6_gram52_left := by decide +kernel

private def box10541_6_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram52_run0 0 0 4 6 (-159796477886777) true).map Grid.toRows)
private def box10541_6_gram52_right : Option (Grid 12) := box10541_6_gram52_rightRows.map Grid.ofRows
private theorem box10541_6_gram52_right_eq : splitChild? row10541Orientation.signs box10541_6_gram52_run0 0 0 4 6 (-159796477886777) true = box10541_6_gram52_right := by decide +kernel

private def box10541_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram52_left.bind (run row10541Orientation.signs 1 0x6194))).map Grid.toRows)
private def box10541_6_gram53_run0 : Option (Grid 12) := box10541_6_gram53_run0Rows.map Grid.ofRows
private theorem box10541_6_gram53_run0_eq : (box10541_6_gram52_left.bind (run row10541Orientation.signs 1 0x6194)) = box10541_6_gram53_run0 := by decide +kernel

private theorem box10541_6_gram53_run : box10541_6_gram52_left.bind (run row10541Orientation.signs 1 0x6194) = box10541_6_gram53_run0 :=
  box10541_6_gram53_run0_eq

private def box10541_6_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram53_run0 0 0 3 6 (183085206186909) false).map Grid.toRows)
private def box10541_6_gram53_left : Option (Grid 12) := box10541_6_gram53_leftRows.map Grid.ofRows
private theorem box10541_6_gram53_left_eq : splitChild? row10541Orientation.signs box10541_6_gram53_run0 0 0 3 6 (183085206186909) false = box10541_6_gram53_left := by decide +kernel

private def box10541_6_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram53_run0 0 0 3 6 (183085206186909) true).map Grid.toRows)
private def box10541_6_gram53_right : Option (Grid 12) := box10541_6_gram53_rightRows.map Grid.ofRows
private theorem box10541_6_gram53_right_eq : splitChild? row10541Orientation.signs box10541_6_gram53_run0 0 0 3 6 (183085206186909) true = box10541_6_gram53_right := by decide +kernel

private def box10541_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram53_left.bind (run row10541Orientation.signs 7 0x4087749697212170873072637063))).map Grid.toRows)
private def box10541_6_gram54_run0 : Option (Grid 12) := box10541_6_gram54_run0Rows.map Grid.ofRows
private theorem box10541_6_gram54_run0_eq : (box10541_6_gram53_left.bind (run row10541Orientation.signs 7 0x4087749697212170873072637063)) = box10541_6_gram54_run0 := by decide +kernel

private theorem box10541_6_gram54_run : box10541_6_gram53_left.bind (run row10541Orientation.signs 7 0x4087749697212170873072637063) = box10541_6_gram54_run0 :=
  box10541_6_gram54_run0_eq

def box10541_6_gram54 : Tree 12 := .close 7 0x4087749697212170873072637063
private theorem box10541_6_gram54_checked : box10541_6_gram54.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram53_left = true :=
  Tree.checkToFrom_close_eq box10541_6_gram54_run (by decide +kernel)

private def box10541_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram53_right.bind (run row10541Orientation.signs 7 0x9271926172606130213032766073))).map Grid.toRows)
private def box10541_6_gram55_run0 : Option (Grid 12) := box10541_6_gram55_run0Rows.map Grid.ofRows
private theorem box10541_6_gram55_run0_eq : (box10541_6_gram53_right.bind (run row10541Orientation.signs 7 0x9271926172606130213032766073)) = box10541_6_gram55_run0 := by decide +kernel

private theorem box10541_6_gram55_run : box10541_6_gram53_right.bind (run row10541Orientation.signs 7 0x9271926172606130213032766073) = box10541_6_gram55_run0 :=
  box10541_6_gram55_run0_eq

def box10541_6_gram55 : Tree 12 := .close 7 0x9271926172606130213032766073
private theorem box10541_6_gram55_checked : box10541_6_gram55.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram53_right = true :=
  Tree.checkToFrom_close_eq box10541_6_gram55_run (by decide +kernel)

def box10541_6_gram53 : Tree 12 := .split 1 0x6194 3 6 (183085206186909) box10541_6_gram54 box10541_6_gram55
private theorem box10541_6_gram53_checked : box10541_6_gram53.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram52_left = true :=
  Tree.checkToFrom_split_eq box10541_6_gram53_run box10541_6_gram53_left_eq box10541_6_gram53_right_eq box10541_6_gram54_checked box10541_6_gram55_checked

private def box10541_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram52_right.bind (run row10541Orientation.signs 1 0x9764))).map Grid.toRows)
private def box10541_6_gram56_run0 : Option (Grid 12) := box10541_6_gram56_run0Rows.map Grid.ofRows
private theorem box10541_6_gram56_run0_eq : (box10541_6_gram52_right.bind (run row10541Orientation.signs 1 0x9764)) = box10541_6_gram56_run0 := by decide +kernel

private theorem box10541_6_gram56_run : box10541_6_gram52_right.bind (run row10541Orientation.signs 1 0x9764) = box10541_6_gram56_run0 :=
  box10541_6_gram56_run0_eq

private def box10541_6_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram56_run0 0 0 3 6 (183085206186909) false).map Grid.toRows)
private def box10541_6_gram56_left : Option (Grid 12) := box10541_6_gram56_leftRows.map Grid.ofRows
private theorem box10541_6_gram56_left_eq : splitChild? row10541Orientation.signs box10541_6_gram56_run0 0 0 3 6 (183085206186909) false = box10541_6_gram56_left := by decide +kernel

private def box10541_6_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram56_run0 0 0 3 6 (183085206186909) true).map Grid.toRows)
private def box10541_6_gram56_right : Option (Grid 12) := box10541_6_gram56_rightRows.map Grid.ofRows
private theorem box10541_6_gram56_right_eq : splitChild? row10541Orientation.signs box10541_6_gram56_run0 0 0 3 6 (183085206186909) true = box10541_6_gram56_right := by decide +kernel

private def box10541_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram56_left.bind (run row10541Orientation.signs 17 0x91309310937691769764906292719071726197212170743061309084607372637063))).map Grid.toRows)
private def box10541_6_gram57_run0 : Option (Grid 12) := box10541_6_gram57_run0Rows.map Grid.ofRows
private theorem box10541_6_gram57_run0_eq : (box10541_6_gram56_left.bind (run row10541Orientation.signs 17 0x91309310937691769764906292719071726197212170743061309084607372637063)) = box10541_6_gram57_run0 := by decide +kernel

private theorem box10541_6_gram57_run : box10541_6_gram56_left.bind (run row10541Orientation.signs 17 0x91309310937691769764906292719071726197212170743061309084607372637063) = box10541_6_gram57_run0 :=
  box10541_6_gram57_run0_eq

def box10541_6_gram57 : Tree 12 := .close 17 0x91309310937691769764906292719071726197212170743061309084607372637063
private theorem box10541_6_gram57_checked : box10541_6_gram57.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram56_left = true :=
  Tree.checkToFrom_close_eq box10541_6_gram57_run (by decide +kernel)

private def box10541_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram56_right.bind (run row10541Orientation.signs 9 0x769197619721726061302130327660737063))).map Grid.toRows)
private def box10541_6_gram58_run0 : Option (Grid 12) := box10541_6_gram58_run0Rows.map Grid.ofRows
private theorem box10541_6_gram58_run0_eq : (box10541_6_gram56_right.bind (run row10541Orientation.signs 9 0x769197619721726061302130327660737063)) = box10541_6_gram58_run0 := by decide +kernel

private theorem box10541_6_gram58_run : box10541_6_gram56_right.bind (run row10541Orientation.signs 9 0x769197619721726061302130327660737063) = box10541_6_gram58_run0 :=
  box10541_6_gram58_run0_eq

def box10541_6_gram58 : Tree 12 := .close 9 0x769197619721726061302130327660737063
private theorem box10541_6_gram58_checked : box10541_6_gram58.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram56_right = true :=
  Tree.checkToFrom_close_eq box10541_6_gram58_run (by decide +kernel)

def box10541_6_gram56 : Tree 12 := .split 1 0x9764 3 6 (183085206186909) box10541_6_gram57 box10541_6_gram58
private theorem box10541_6_gram56_checked : box10541_6_gram56.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram52_right = true :=
  Tree.checkToFrom_split_eq box10541_6_gram56_run box10541_6_gram56_left_eq box10541_6_gram56_right_eq box10541_6_gram57_checked box10541_6_gram58_checked

def box10541_6_gram52 : Tree 12 := .split 5 0x32107430213032767063 4 6 (-159796477886777) box10541_6_gram53 box10541_6_gram56
private theorem box10541_6_gram52_checked : box10541_6_gram52.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram44_right = true :=
  Tree.checkToFrom_split_eq box10541_6_gram52_run box10541_6_gram52_left_eq box10541_6_gram52_right_eq box10541_6_gram53_checked box10541_6_gram56_checked

def box10541_6_gram44 : Tree 12 := .split 7 0x4031438040314380934190414031 3 6 (159796477886776) box10541_6_gram45 box10541_6_gram52
private theorem box10541_6_gram44_checked : box10541_6_gram44.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram43_left = true :=
  Tree.checkToFrom_split_eq box10541_6_gram44_run box10541_6_gram44_left_eq box10541_6_gram44_right_eq box10541_6_gram45_checked box10541_6_gram52_checked

private def box10541_6_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram43_right.bind (run row10541Orientation.signs 7 0x7083804340314310403143104031))).map Grid.toRows)
private def box10541_6_gram59_run0 : Option (Grid 12) := box10541_6_gram59_run0Rows.map Grid.ofRows
private theorem box10541_6_gram59_run0_eq : (box10541_6_gram43_right.bind (run row10541Orientation.signs 7 0x7083804340314310403143104031)) = box10541_6_gram59_run0 := by decide +kernel

private theorem box10541_6_gram59_run : box10541_6_gram43_right.bind (run row10541Orientation.signs 7 0x7083804340314310403143104031) = box10541_6_gram59_run0 :=
  box10541_6_gram59_run0_eq

private def box10541_6_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram59_run0 0 0 3 6 (159796477886776) false).map Grid.toRows)
private def box10541_6_gram59_left : Option (Grid 12) := box10541_6_gram59_leftRows.map Grid.ofRows
private theorem box10541_6_gram59_left_eq : splitChild? row10541Orientation.signs box10541_6_gram59_run0 0 0 3 6 (159796477886776) false = box10541_6_gram59_left := by decide +kernel

private def box10541_6_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram59_run0 0 0 3 6 (159796477886776) true).map Grid.toRows)
private def box10541_6_gram59_right : Option (Grid 12) := box10541_6_gram59_rightRows.map Grid.ofRows
private theorem box10541_6_gram59_right_eq : splitChild? row10541Orientation.signs box10541_6_gram59_run0 0 0 3 6 (159796477886776) true = box10541_6_gram59_right := by decide +kernel

private def box10541_6_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram59_left.bind (run row10541Orientation.signs 13 0x61306073743070838143a0438043431072637063904140314310))).map Grid.toRows)
private def box10541_6_gram60_run0 : Option (Grid 12) := box10541_6_gram60_run0Rows.map Grid.ofRows
private theorem box10541_6_gram60_run0_eq : (box10541_6_gram59_left.bind (run row10541Orientation.signs 13 0x61306073743070838143a0438043431072637063904140314310)) = box10541_6_gram60_run0 := by decide +kernel

private theorem box10541_6_gram60_run : box10541_6_gram59_left.bind (run row10541Orientation.signs 13 0x61306073743070838143a0438043431072637063904140314310) = box10541_6_gram60_run0 :=
  box10541_6_gram60_run0_eq

private def box10541_6_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram60_run0 0 0 4 6 (-159796477886777) false).map Grid.toRows)
private def box10541_6_gram60_left : Option (Grid 12) := box10541_6_gram60_leftRows.map Grid.ofRows
private theorem box10541_6_gram60_left_eq : splitChild? row10541Orientation.signs box10541_6_gram60_run0 0 0 4 6 (-159796477886777) false = box10541_6_gram60_left := by decide +kernel

private def box10541_6_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram60_run0 0 0 4 6 (-159796477886777) true).map Grid.toRows)
private def box10541_6_gram60_right : Option (Grid 12) := box10541_6_gram60_rightRows.map Grid.ofRows
private theorem box10541_6_gram60_right_eq : splitChild? row10541Orientation.signs box10541_6_gram60_run0 0 0 4 6 (-159796477886777) true = box10541_6_gram60_right := by decide +kernel

private def box10541_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram60_left.bind (run row10541Orientation.signs 10 0x97647430708387a3a3949384749698a4a964a643))).map Grid.toRows)
private def box10541_6_gram61_run0 : Option (Grid 12) := box10541_6_gram61_run0Rows.map Grid.ofRows
private theorem box10541_6_gram61_run0_eq : (box10541_6_gram60_left.bind (run row10541Orientation.signs 10 0x97647430708387a3a3949384749698a4a964a643)) = box10541_6_gram61_run0 := by decide +kernel

private theorem box10541_6_gram61_run : box10541_6_gram60_left.bind (run row10541Orientation.signs 10 0x97647430708387a3a3949384749698a4a964a643) = box10541_6_gram61_run0 :=
  box10541_6_gram61_run0_eq

private def box10541_6_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram61_run0 0 0 3 6 (136507749586643) false).map Grid.toRows)
private def box10541_6_gram61_left : Option (Grid 12) := box10541_6_gram61_leftRows.map Grid.ofRows
private theorem box10541_6_gram61_left_eq : splitChild? row10541Orientation.signs box10541_6_gram61_run0 0 0 3 6 (136507749586643) false = box10541_6_gram61_left := by decide +kernel

private def box10541_6_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram61_run0 0 0 3 6 (136507749586643) true).map Grid.toRows)
private def box10541_6_gram61_right : Option (Grid 12) := box10541_6_gram61_rightRows.map Grid.ofRows
private theorem box10541_6_gram61_right_eq : splitChild? row10541Orientation.signs box10541_6_gram61_run0 0 0 3 6 (136507749586643) true = box10541_6_gram61_right := by decide +kernel

private def box10541_6_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram61_left.bind (run row10541Orientation.signs 8 0x908498a0906292712170a07372637063))).map Grid.toRows)
private def box10541_6_gram62_run0 : Option (Grid 12) := box10541_6_gram62_run0Rows.map Grid.ofRows
private theorem box10541_6_gram62_run0_eq : (box10541_6_gram61_left.bind (run row10541Orientation.signs 8 0x908498a0906292712170a07372637063)) = box10541_6_gram62_run0 := by decide +kernel

private theorem box10541_6_gram62_run : box10541_6_gram61_left.bind (run row10541Orientation.signs 8 0x908498a0906292712170a07372637063) = box10541_6_gram62_run0 :=
  box10541_6_gram62_run0_eq

def box10541_6_gram62 : Tree 12 := .close 8 0x908498a0906292712170a07372637063
private theorem box10541_6_gram62_checked : box10541_6_gram62.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram61_left = true :=
  Tree.checkToFrom_close_eq box10541_6_gram62_run (by decide +kernel)

private def box10541_6_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram61_right.bind (run row10541Orientation.signs 10 0x8094906292717261217061406130607372637063))).map Grid.toRows)
private def box10541_6_gram63_run0 : Option (Grid 12) := box10541_6_gram63_run0Rows.map Grid.ofRows
private theorem box10541_6_gram63_run0_eq : (box10541_6_gram61_right.bind (run row10541Orientation.signs 10 0x8094906292717261217061406130607372637063)) = box10541_6_gram63_run0 := by decide +kernel

private theorem box10541_6_gram63_run : box10541_6_gram61_right.bind (run row10541Orientation.signs 10 0x8094906292717261217061406130607372637063) = box10541_6_gram63_run0 :=
  box10541_6_gram63_run0_eq

def box10541_6_gram63 : Tree 12 := .close 10 0x8094906292717261217061406130607372637063
private theorem box10541_6_gram63_checked : box10541_6_gram63.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram61_right = true :=
  Tree.checkToFrom_close_eq box10541_6_gram63_run (by decide +kernel)

def box10541_6_gram61 : Tree 12 := .split 10 0x97647430708387a3a3949384749698a4a964a643 3 6 (136507749586643) box10541_6_gram62 box10541_6_gram63
private theorem box10541_6_gram61_checked : box10541_6_gram61.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram60_left = true :=
  Tree.checkToFrom_split_eq box10541_6_gram61_run box10541_6_gram61_left_eq box10541_6_gram61_right_eq box10541_6_gram62_checked box10541_6_gram63_checked

private def box10541_6_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram60_right.bind (run row10541Orientation.signs 9 0x209660949084906298719271976197646140))).map Grid.toRows)
private def box10541_6_gram64_run0 : Option (Grid 12) := box10541_6_gram64_run0Rows.map Grid.ofRows
private theorem box10541_6_gram64_run0_eq : (box10541_6_gram60_right.bind (run row10541Orientation.signs 9 0x209660949084906298719271976197646140)) = box10541_6_gram64_run0 := by decide +kernel

private theorem box10541_6_gram64_run : box10541_6_gram60_right.bind (run row10541Orientation.signs 9 0x209660949084906298719271976197646140) = box10541_6_gram64_run0 :=
  box10541_6_gram64_run0_eq

def box10541_6_gram64 : Tree 12 := .close 9 0x209660949084906298719271976197646140
private theorem box10541_6_gram64_checked : box10541_6_gram64.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram60_right = true :=
  Tree.checkToFrom_close_eq box10541_6_gram64_run (by decide +kernel)

def box10541_6_gram60 : Tree 12 := .split 13 0x61306073743070838143a0438043431072637063904140314310 4 6 (-159796477886777) box10541_6_gram61 box10541_6_gram64
private theorem box10541_6_gram60_checked : box10541_6_gram60.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram59_left = true :=
  Tree.checkToFrom_split_eq box10541_6_gram60_run box10541_6_gram60_left_eq box10541_6_gram60_right_eq box10541_6_gram61_checked box10541_6_gram64_checked

private def box10541_6_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram59_right.bind (run row10541Orientation.signs 15 0x432042969271726121707260643061303276708360737063804340314310))).map Grid.toRows)
private def box10541_6_gram65_run0 : Option (Grid 12) := box10541_6_gram65_run0Rows.map Grid.ofRows
private theorem box10541_6_gram65_run0_eq : (box10541_6_gram59_right.bind (run row10541Orientation.signs 15 0x432042969271726121707260643061303276708360737063804340314310)) = box10541_6_gram65_run0 := by decide +kernel

private theorem box10541_6_gram65_run : box10541_6_gram59_right.bind (run row10541Orientation.signs 15 0x432042969271726121707260643061303276708360737063804340314310) = box10541_6_gram65_run0 :=
  box10541_6_gram65_run0_eq

def box10541_6_gram65 : Tree 12 := .close 15 0x432042969271726121707260643061303276708360737063804340314310
private theorem box10541_6_gram65_checked : box10541_6_gram65.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram59_right = true :=
  Tree.checkToFrom_close_eq box10541_6_gram65_run (by decide +kernel)

def box10541_6_gram59 : Tree 12 := .split 7 0x7083804340314310403143104031 3 6 (159796477886776) box10541_6_gram60 box10541_6_gram65
private theorem box10541_6_gram59_checked : box10541_6_gram59.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram43_right = true :=
  Tree.checkToFrom_split_eq box10541_6_gram59_run box10541_6_gram59_left_eq box10541_6_gram59_right_eq box10541_6_gram60_checked box10541_6_gram65_checked

def box10541_6_gram43 : Tree 12 := .split 0 0x0 3 4 (92782523551194) box10541_6_gram44 box10541_6_gram59
private theorem box10541_6_gram43_checked : box10541_6_gram43.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram42_left = true :=
  Tree.checkToFrom_split_eq box10541_6_gram43_run box10541_6_gram43_left_eq box10541_6_gram43_right_eq box10541_6_gram44_checked box10541_6_gram59_checked

private def box10541_6_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram42_right.bind (run row10541Orientation.signs 1 0x4310))).map Grid.toRows)
private def box10541_6_gram66_run0 : Option (Grid 12) := box10541_6_gram66_run0Rows.map Grid.ofRows
private theorem box10541_6_gram66_run0_eq : (box10541_6_gram42_right.bind (run row10541Orientation.signs 1 0x4310)) = box10541_6_gram66_run0 := by decide +kernel

private theorem box10541_6_gram66_run : box10541_6_gram42_right.bind (run row10541Orientation.signs 1 0x4310) = box10541_6_gram66_run0 :=
  box10541_6_gram66_run0_eq

private def box10541_6_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram66_run0 0 0 3 4 (92782523551194) false).map Grid.toRows)
private def box10541_6_gram66_left : Option (Grid 12) := box10541_6_gram66_leftRows.map Grid.ofRows
private theorem box10541_6_gram66_left_eq : splitChild? row10541Orientation.signs box10541_6_gram66_run0 0 0 3 4 (92782523551194) false = box10541_6_gram66_left := by decide +kernel

private def box10541_6_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram66_run0 0 0 3 4 (92782523551194) true).map Grid.toRows)
private def box10541_6_gram66_right : Option (Grid 12) := box10541_6_gram66_rightRows.map Grid.ofRows
private theorem box10541_6_gram66_right_eq : splitChild? row10541Orientation.signs box10541_6_gram66_run0 0 0 3 4 (92782523551194) true = box10541_6_gram66_right := by decide +kernel

private def box10541_6_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram66_left.bind (run row10541Orientation.signs 4 0x4031438040314380))).map Grid.toRows)
private def box10541_6_gram67_run0 : Option (Grid 12) := box10541_6_gram67_run0Rows.map Grid.ofRows
private theorem box10541_6_gram67_run0_eq : (box10541_6_gram66_left.bind (run row10541Orientation.signs 4 0x4031438040314380)) = box10541_6_gram67_run0 := by decide +kernel

private theorem box10541_6_gram67_run : box10541_6_gram66_left.bind (run row10541Orientation.signs 4 0x4031438040314380) = box10541_6_gram67_run0 :=
  box10541_6_gram67_run0_eq

private def box10541_6_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram67_run0 0 0 3 6 (159796477886776) false).map Grid.toRows)
private def box10541_6_gram67_left : Option (Grid 12) := box10541_6_gram67_leftRows.map Grid.ofRows
private theorem box10541_6_gram67_left_eq : splitChild? row10541Orientation.signs box10541_6_gram67_run0 0 0 3 6 (159796477886776) false = box10541_6_gram67_left := by decide +kernel

private def box10541_6_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram67_run0 0 0 3 6 (159796477886776) true).map Grid.toRows)
private def box10541_6_gram67_right : Option (Grid 12) := box10541_6_gram67_rightRows.map Grid.ofRows
private theorem box10541_6_gram67_right_eq : splitChild? row10541Orientation.signs box10541_6_gram67_run0 0 0 3 6 (159796477886776) true = box10541_6_gram67_right := by decide +kernel

private def box10541_6_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram67_left.bind (run row10541Orientation.signs 6 0x643043104063604363406043))).map Grid.toRows)
private def box10541_6_gram68_run0 : Option (Grid 12) := box10541_6_gram68_run0Rows.map Grid.ofRows
private theorem box10541_6_gram68_run0_eq : (box10541_6_gram67_left.bind (run row10541Orientation.signs 6 0x643043104063604363406043)) = box10541_6_gram68_run0 := by decide +kernel

private theorem box10541_6_gram68_run : box10541_6_gram67_left.bind (run row10541Orientation.signs 6 0x643043104063604363406043) = box10541_6_gram68_run0 :=
  box10541_6_gram68_run0_eq

def box10541_6_gram68 : Tree 12 := .close 6 0x643043104063604363406043
private theorem box10541_6_gram68_checked : box10541_6_gram68.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram67_left = true :=
  Tree.checkToFrom_close_eq box10541_6_gram68_run (by decide +kernel)

private def box10541_6_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram67_right.bind (run row10541Orientation.signs 4 0x3210213032766073))).map Grid.toRows)
private def box10541_6_gram69_run0 : Option (Grid 12) := box10541_6_gram69_run0Rows.map Grid.ofRows
private theorem box10541_6_gram69_run0_eq : (box10541_6_gram67_right.bind (run row10541Orientation.signs 4 0x3210213032766073)) = box10541_6_gram69_run0 := by decide +kernel

private theorem box10541_6_gram69_run : box10541_6_gram67_right.bind (run row10541Orientation.signs 4 0x3210213032766073) = box10541_6_gram69_run0 :=
  box10541_6_gram69_run0_eq

private def box10541_6_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram69_run0 0 0 4 6 (-66641564686245) false).map Grid.toRows)
private def box10541_6_gram69_left : Option (Grid 12) := box10541_6_gram69_leftRows.map Grid.ofRows
private theorem box10541_6_gram69_left_eq : splitChild? row10541Orientation.signs box10541_6_gram69_run0 0 0 4 6 (-66641564686245) false = box10541_6_gram69_left := by decide +kernel

private def box10541_6_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram69_run0 0 0 4 6 (-66641564686245) true).map Grid.toRows)
private def box10541_6_gram69_right : Option (Grid 12) := box10541_6_gram69_rightRows.map Grid.ofRows
private theorem box10541_6_gram69_right_eq : splitChild? row10541Orientation.signs box10541_6_gram69_run0 0 0 4 6 (-66641564686245) true = box10541_6_gram69_right := by decide +kernel

private theorem box10541_6_gram70_run : box10541_6_gram69_left.bind (run row10541Orientation.signs 0 0x0) = box10541_6_gram69_left :=
  run_from_zero row10541Orientation.signs 0 box10541_6_gram69_left

private def box10541_6_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram69_left 0 0 3 6 (183085206186909) false).map Grid.toRows)
private def box10541_6_gram70_left : Option (Grid 12) := box10541_6_gram70_leftRows.map Grid.ofRows
private theorem box10541_6_gram70_left_eq : splitChild? row10541Orientation.signs box10541_6_gram69_left 0 0 3 6 (183085206186909) false = box10541_6_gram70_left := by decide +kernel

private def box10541_6_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram69_left 0 0 3 6 (183085206186909) true).map Grid.toRows)
private def box10541_6_gram70_right : Option (Grid 12) := box10541_6_gram70_rightRows.map Grid.ofRows
private theorem box10541_6_gram70_right_eq : splitChild? row10541Orientation.signs box10541_6_gram69_left 0 0 3 6 (183085206186909) true = box10541_6_gram70_right := by decide +kernel

private def box10541_6_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram70_left.bind (run row10541Orientation.signs 13 0x9176618486738143972121707260873064306130807370636043))).map Grid.toRows)
private def box10541_6_gram71_run0 : Option (Grid 12) := box10541_6_gram71_run0Rows.map Grid.ofRows
private theorem box10541_6_gram71_run0_eq : (box10541_6_gram70_left.bind (run row10541Orientation.signs 13 0x9176618486738143972121707260873064306130807370636043)) = box10541_6_gram71_run0 := by decide +kernel

private theorem box10541_6_gram71_run : box10541_6_gram70_left.bind (run row10541Orientation.signs 13 0x9176618486738143972121707260873064306130807370636043) = box10541_6_gram71_run0 :=
  box10541_6_gram71_run0_eq

def box10541_6_gram71 : Tree 12 := .close 13 0x9176618486738143972121707260873064306130807370636043
private theorem box10541_6_gram71_checked : box10541_6_gram71.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram70_left = true :=
  Tree.checkToFrom_close_eq box10541_6_gram71_run (by decide +kernel)

private def box10541_6_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram70_right.bind (run row10541Orientation.signs 10 0x2196927692719721726061302130327660737063))).map Grid.toRows)
private def box10541_6_gram72_run0 : Option (Grid 12) := box10541_6_gram72_run0Rows.map Grid.ofRows
private theorem box10541_6_gram72_run0_eq : (box10541_6_gram70_right.bind (run row10541Orientation.signs 10 0x2196927692719721726061302130327660737063)) = box10541_6_gram72_run0 := by decide +kernel

private theorem box10541_6_gram72_run : box10541_6_gram70_right.bind (run row10541Orientation.signs 10 0x2196927692719721726061302130327660737063) = box10541_6_gram72_run0 :=
  box10541_6_gram72_run0_eq

def box10541_6_gram72 : Tree 12 := .close 10 0x2196927692719721726061302130327660737063
private theorem box10541_6_gram72_checked : box10541_6_gram72.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram70_right = true :=
  Tree.checkToFrom_close_eq box10541_6_gram72_run (by decide +kernel)

def box10541_6_gram70 : Tree 12 := .split 0 0x0 3 6 (183085206186909) box10541_6_gram71 box10541_6_gram72
private theorem box10541_6_gram70_checked : box10541_6_gram70.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram69_left = true :=
  Tree.checkToFrom_split_eq box10541_6_gram70_run box10541_6_gram70_left_eq box10541_6_gram70_right_eq box10541_6_gram71_checked box10541_6_gram72_checked

private def box10541_6_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram69_right.bind (run row10541Orientation.signs 4 0x6430431040636043))).map Grid.toRows)
private def box10541_6_gram73_run0 : Option (Grid 12) := box10541_6_gram73_run0Rows.map Grid.ofRows
private theorem box10541_6_gram73_run0_eq : (box10541_6_gram69_right.bind (run row10541Orientation.signs 4 0x6430431040636043)) = box10541_6_gram73_run0 := by decide +kernel

private theorem box10541_6_gram73_run : box10541_6_gram69_right.bind (run row10541Orientation.signs 4 0x6430431040636043) = box10541_6_gram73_run0 :=
  box10541_6_gram73_run0_eq

def box10541_6_gram73 : Tree 12 := .close 4 0x6430431040636043
private theorem box10541_6_gram73_checked : box10541_6_gram73.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram69_right = true :=
  Tree.checkToFrom_close_eq box10541_6_gram73_run (by decide +kernel)

def box10541_6_gram69 : Tree 12 := .split 4 0x3210213032766073 4 6 (-66641564686245) box10541_6_gram70 box10541_6_gram73
private theorem box10541_6_gram69_checked : box10541_6_gram69.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram67_right = true :=
  Tree.checkToFrom_split_eq box10541_6_gram69_run box10541_6_gram69_left_eq box10541_6_gram69_right_eq box10541_6_gram70_checked box10541_6_gram73_checked

def box10541_6_gram67 : Tree 12 := .split 4 0x4031438040314380 3 6 (159796477886776) box10541_6_gram68 box10541_6_gram69
private theorem box10541_6_gram67_checked : box10541_6_gram67.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram66_left = true :=
  Tree.checkToFrom_split_eq box10541_6_gram67_run box10541_6_gram67_left_eq box10541_6_gram67_right_eq box10541_6_gram68_checked box10541_6_gram69_checked

private def box10541_6_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram66_right.bind (run row10541Orientation.signs 32 0x40966094906460739062927163402130642072a842769764708360738243804374a2904182314231634032407430213064204310708360738143804342314031324082302130431070838043423140313240431042104031431042764031743043104031))).map Grid.toRows)
private def box10541_6_gram74_run0 : Option (Grid 12) := box10541_6_gram74_run0Rows.map Grid.ofRows
private theorem box10541_6_gram74_run0_eq : (box10541_6_gram66_right.bind (run row10541Orientation.signs 32 0x40966094906460739062927163402130642072a842769764708360738243804374a2904182314231634032407430213064204310708360738143804342314031324082302130431070838043423140313240431042104031431042764031743043104031)) = box10541_6_gram74_run0 := by decide +kernel

private def box10541_6_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram74_run0.bind (run row10541Orientation.signs 18 0x40966094906460739062927163402130642072a842769764708360738243804374a29041))).map Grid.toRows)
private def box10541_6_gram74_run32 : Option (Grid 12) := box10541_6_gram74_run32Rows.map Grid.ofRows
private theorem box10541_6_gram74_run32_eq : (box10541_6_gram74_run0.bind (run row10541Orientation.signs 18 0x40966094906460739062927163402130642072a842769764708360738243804374a29041)) = box10541_6_gram74_run32 := by decide +kernel

private theorem box10541_6_gram74_run : box10541_6_gram66_right.bind (run row10541Orientation.signs 50 0x40966094906460739062927163402130642072a842769764708360738243804374a2904182314231634032407430213064204310708360738143804342314031324082302130431070838043423140313240431042104031431042764031743043104031) = box10541_6_gram74_run32 :=
  run_from_eq row10541Orientation.signs 32 18 0x40966094906460739062927163402130642072a842769764708360738243804374a2904182314231634032407430213064204310708360738143804342314031324082302130431070838043423140313240431042104031431042764031743043104031 box10541_6_gram74_run0_eq (box10541_6_gram74_run32_eq)

def box10541_6_gram74 : Tree 12 := .close 50 0x40966094906460739062927163402130642072a842769764708360738243804374a2904182314231634032407430213064204310708360738143804342314031324082302130431070838043423140313240431042104031431042764031743043104031
private theorem box10541_6_gram74_checked : box10541_6_gram74.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram66_right = true :=
  Tree.checkToFrom_close_eq box10541_6_gram74_run (by decide +kernel)

def box10541_6_gram66 : Tree 12 := .split 1 0x4310 3 4 (92782523551194) box10541_6_gram67 box10541_6_gram74
private theorem box10541_6_gram66_checked : box10541_6_gram66.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram42_right = true :=
  Tree.checkToFrom_split_eq box10541_6_gram66_run box10541_6_gram66_left_eq box10541_6_gram66_right_eq box10541_6_gram67_checked box10541_6_gram74_checked

def box10541_6_gram42 : Tree 12 := .split 15 0x403143804310403143804310403143804310403143804310607340314380 4 6 (-113219021286511) box10541_6_gram43 box10541_6_gram66
theorem box10541_6_gram42_checked : box10541_6_gram42.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box10541_6_gram42_run box10541_6_gram42_left_eq box10541_6_gram42_right_eq box10541_6_gram43_checked box10541_6_gram66_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
