module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box15.Bounds

/-! # Gram checks for row 30373 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30373_15_gram43_run : box30373_15_gram21_right.bind (run row30373Orientation.signs 0 0x0) = box30373_15_gram21_right :=
  run_from_zero row30373Orientation.signs 0 box30373_15_gram21_right

private def box30373_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram21_right 0 0 0 5 (66159452896526) false).map Grid.toRows)
private def box30373_15_gram43_left : Option (Grid 12) := box30373_15_gram43_leftRows.map Grid.ofRows
private theorem box30373_15_gram43_left_eq : splitChild? row30373Orientation.signs box30373_15_gram21_right 0 0 0 5 (66159452896526) false = box30373_15_gram43_left := by decide +kernel

private def box30373_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram21_right 0 0 0 5 (66159452896526) true).map Grid.toRows)
private def box30373_15_gram43_right : Option (Grid 12) := box30373_15_gram43_rightRows.map Grid.ofRows
private theorem box30373_15_gram43_right_eq : splitChild? row30373Orientation.signs box30373_15_gram21_right 0 0 0 5 (66159452896526) true = box30373_15_gram43_right := by decide +kernel

private def box30373_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram43_left.bind (run row30373Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30373_15_gram44_run0 : Option (Grid 12) := box30373_15_gram44_run0Rows.map Grid.ofRows
private theorem box30373_15_gram44_run0_eq : (box30373_15_gram43_left.bind (run row30373Orientation.signs 1 0x2150)) = box30373_15_gram44_run0 := by decide +kernel

private theorem box30373_15_gram44_run : box30373_15_gram43_left.bind (run row30373Orientation.signs 1 0x2150) = box30373_15_gram44_run0 :=
  box30373_15_gram44_run0_eq

def box30373_15_gram44 : Tree 12 := .close 1 0x2150
private theorem box30373_15_gram44_checked : box30373_15_gram44.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram43_left = true :=
  Tree.checkToFrom_close_eq box30373_15_gram44_run (by decide +kernel)

private def box30373_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram43_right.bind (run row30373Orientation.signs 15 0x917292307285825371803270825082108073705370859253805321509530))).map Grid.toRows)
private def box30373_15_gram45_run0 : Option (Grid 12) := box30373_15_gram45_run0Rows.map Grid.ofRows
private theorem box30373_15_gram45_run0_eq : (box30373_15_gram43_right.bind (run row30373Orientation.signs 15 0x917292307285825371803270825082108073705370859253805321509530)) = box30373_15_gram45_run0 := by decide +kernel

private theorem box30373_15_gram45_run : box30373_15_gram43_right.bind (run row30373Orientation.signs 15 0x917292307285825371803270825082108073705370859253805321509530) = box30373_15_gram45_run0 :=
  box30373_15_gram45_run0_eq

private def box30373_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram45_run0 0 0 0 9 (189926758731338) false).map Grid.toRows)
private def box30373_15_gram45_left : Option (Grid 12) := box30373_15_gram45_leftRows.map Grid.ofRows
private theorem box30373_15_gram45_left_eq : splitChild? row30373Orientation.signs box30373_15_gram45_run0 0 0 0 9 (189926758731338) false = box30373_15_gram45_left := by decide +kernel

private def box30373_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram45_run0 0 0 0 9 (189926758731338) true).map Grid.toRows)
private def box30373_15_gram45_right : Option (Grid 12) := box30373_15_gram45_rightRows.map Grid.ofRows
private theorem box30373_15_gram45_right_eq : splitChild? row30373Orientation.signs box30373_15_gram45_run0 0 0 0 9 (189926758731338) true = box30373_15_gram45_right := by decide +kernel

private def box30373_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram45_left.bind (run row30373Orientation.signs 5 0x91809853915295109210))).map Grid.toRows)
private def box30373_15_gram46_run0 : Option (Grid 12) := box30373_15_gram46_run0Rows.map Grid.ofRows
private theorem box30373_15_gram46_run0_eq : (box30373_15_gram45_left.bind (run row30373Orientation.signs 5 0x91809853915295109210)) = box30373_15_gram46_run0 := by decide +kernel

private theorem box30373_15_gram46_run : box30373_15_gram45_left.bind (run row30373Orientation.signs 5 0x91809853915295109210) = box30373_15_gram46_run0 :=
  box30373_15_gram46_run0_eq

private def box30373_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram46_run0 0 0 0 5 (84300993367988) false).map Grid.toRows)
private def box30373_15_gram46_left : Option (Grid 12) := box30373_15_gram46_leftRows.map Grid.ofRows
private theorem box30373_15_gram46_left_eq : splitChild? row30373Orientation.signs box30373_15_gram46_run0 0 0 0 5 (84300993367988) false = box30373_15_gram46_left := by decide +kernel

private def box30373_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram46_run0 0 0 0 5 (84300993367988) true).map Grid.toRows)
private def box30373_15_gram46_right : Option (Grid 12) := box30373_15_gram46_rightRows.map Grid.ofRows
private theorem box30373_15_gram46_right_eq : splitChild? row30373Orientation.signs box30373_15_gram46_run0 0 0 0 5 (84300993367988) true = box30373_15_gram46_right := by decide +kernel

private def box30373_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram46_left.bind (run row30373Orientation.signs 15 0x503131903150319443929251425190515490329092509150215095309510))).map Grid.toRows)
private def box30373_15_gram47_run0 : Option (Grid 12) := box30373_15_gram47_run0Rows.map Grid.ofRows
private theorem box30373_15_gram47_run0_eq : (box30373_15_gram46_left.bind (run row30373Orientation.signs 15 0x503131903150319443929251425190515490329092509150215095309510)) = box30373_15_gram47_run0 := by decide +kernel

private theorem box30373_15_gram47_run : box30373_15_gram46_left.bind (run row30373Orientation.signs 15 0x503131903150319443929251425190515490329092509150215095309510) = box30373_15_gram47_run0 :=
  box30373_15_gram47_run0_eq

def box30373_15_gram47 : Tree 12 := .close 15 0x503131903150319443929251425190515490329092509150215095309510
private theorem box30373_15_gram47_checked : box30373_15_gram47.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram46_left = true :=
  Tree.checkToFrom_close_eq box30373_15_gram47_run (by decide +kernel)

private def box30373_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram46_right.bind (run row30373Orientation.signs 10 0x3150315232508150328580537053985082502150))).map Grid.toRows)
private def box30373_15_gram48_run0 : Option (Grid 12) := box30373_15_gram48_run0Rows.map Grid.ofRows
private theorem box30373_15_gram48_run0_eq : (box30373_15_gram46_right.bind (run row30373Orientation.signs 10 0x3150315232508150328580537053985082502150)) = box30373_15_gram48_run0 := by decide +kernel

private theorem box30373_15_gram48_run : box30373_15_gram46_right.bind (run row30373Orientation.signs 10 0x3150315232508150328580537053985082502150) = box30373_15_gram48_run0 :=
  box30373_15_gram48_run0_eq

private def box30373_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram48_run0 0 0 0 9 (180040709272288) false).map Grid.toRows)
private def box30373_15_gram48_left : Option (Grid 12) := box30373_15_gram48_leftRows.map Grid.ofRows
private theorem box30373_15_gram48_left_eq : splitChild? row30373Orientation.signs box30373_15_gram48_run0 0 0 0 9 (180040709272288) false = box30373_15_gram48_left := by decide +kernel

private def box30373_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram48_run0 0 0 0 9 (180040709272288) true).map Grid.toRows)
private def box30373_15_gram48_right : Option (Grid 12) := box30373_15_gram48_rightRows.map Grid.ofRows
private theorem box30373_15_gram48_right_eq : splitChild? row30373Orientation.signs box30373_15_gram48_run0 0 0 0 9 (180040709272288) true = box30373_15_gram48_right := by decide +kernel

private def box30373_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram48_left.bind (run row30373Orientation.signs 32 0x904343a24392a372a34242514051543154213240542042a7a297a2b6728540938253215374924392321042a7ba97b297a2b67492a972a94254324231ba80b780921042a7b297b097a2b6728582532153a072ba81b780b1809210321074b9b297b197b097a2b67285a184a08482532153ba81b780b18071809210321084b9b297b197b0977285a1848093a983978398538253215395318431b780b480b18071809510841092103210b09784938093409397839853815321534391409131909250953091309510))).map Grid.toRows)
private def box30373_15_gram49_run0 : Option (Grid 12) := box30373_15_gram49_run0Rows.map Grid.ofRows
private theorem box30373_15_gram49_run0_eq : (box30373_15_gram48_left.bind (run row30373Orientation.signs 32 0x904343a24392a372a34242514051543154213240542042a7a297a2b6728540938253215374924392321042a7ba97b297a2b67492a972a94254324231ba80b780921042a7b297b097a2b6728582532153a072ba81b780b1809210321074b9b297b197b097a2b67285a184a08482532153ba81b780b18071809210321084b9b297b197b0977285a1848093a983978398538253215395318431b780b480b18071809510841092103210b09784938093409397839853815321534391409131909250953091309510)) = box30373_15_gram49_run0 := by decide +kernel

private def box30373_15_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram49_run0.bind (run row30373Orientation.signs 32 0x904343a24392a372a34242514051543154213240542042a7a297a2b6728540938253215374924392321042a7ba97b297a2b67492a972a94254324231ba80b780921042a7b297b097a2b6728582532153a072ba81b780b1809210321074b9b297b197b097a2b67285a184a08482532153ba81b780b18071809210321084b9b297b197b0977285))).map Grid.toRows)
private def box30373_15_gram49_run32 : Option (Grid 12) := box30373_15_gram49_run32Rows.map Grid.ofRows
private theorem box30373_15_gram49_run32_eq : (box30373_15_gram49_run0.bind (run row30373Orientation.signs 32 0x904343a24392a372a34242514051543154213240542042a7a297a2b6728540938253215374924392321042a7ba97b297a2b67492a972a94254324231ba80b780921042a7b297b097a2b6728582532153a072ba81b780b1809210321074b9b297b197b097a2b67285a184a08482532153ba81b780b18071809210321084b9b297b197b0977285)) = box30373_15_gram49_run32 := by decide +kernel

private def box30373_15_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram49_run32.bind (run row30373Orientation.signs 32 0x904343a24392a372a34242514051543154213240542042a7a297a2b6728540938253215374924392321042a7ba97b297a2b67492a972a94254324231ba80b780921042a7b297))).map Grid.toRows)
private def box30373_15_gram49_run64 : Option (Grid 12) := box30373_15_gram49_run64Rows.map Grid.ofRows
private theorem box30373_15_gram49_run64_eq : (box30373_15_gram49_run32.bind (run row30373Orientation.signs 32 0x904343a24392a372a34242514051543154213240542042a7a297a2b6728540938253215374924392321042a7ba97b297a2b67492a972a94254324231ba80b780921042a7b297)) = box30373_15_gram49_run64 := by decide +kernel

private def box30373_15_gram49_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram49_run64.bind (run row30373Orientation.signs 3 0x904343a24392))).map Grid.toRows)
private def box30373_15_gram49_run96 : Option (Grid 12) := box30373_15_gram49_run96Rows.map Grid.ofRows
private theorem box30373_15_gram49_run96_eq : (box30373_15_gram49_run64.bind (run row30373Orientation.signs 3 0x904343a24392)) = box30373_15_gram49_run96 := by decide +kernel

private theorem box30373_15_gram49_run : box30373_15_gram48_left.bind (run row30373Orientation.signs 99 0x904343a24392a372a34242514051543154213240542042a7a297a2b6728540938253215374924392321042a7ba97b297a2b67492a972a94254324231ba80b780921042a7b297b097a2b6728582532153a072ba81b780b1809210321074b9b297b197b097a2b67285a184a08482532153ba81b780b18071809210321084b9b297b197b0977285a1848093a983978398538253215395318431b780b480b18071809510841092103210b09784938093409397839853815321534391409131909250953091309510) = box30373_15_gram49_run96 :=
  run_from_eq row30373Orientation.signs 32 67 0x904343a24392a372a34242514051543154213240542042a7a297a2b6728540938253215374924392321042a7ba97b297a2b67492a972a94254324231ba80b780921042a7b297b097a2b6728582532153a072ba81b780b1809210321074b9b297b197b097a2b67285a184a08482532153ba81b780b18071809210321084b9b297b197b0977285a1848093a983978398538253215395318431b780b480b18071809510841092103210b09784938093409397839853815321534391409131909250953091309510 box30373_15_gram49_run0_eq (run_from_eq row30373Orientation.signs 32 35 0x904343a24392a372a34242514051543154213240542042a7a297a2b6728540938253215374924392321042a7ba97b297a2b67492a972a94254324231ba80b780921042a7b297b097a2b6728582532153a072ba81b780b1809210321074b9b297b197b097a2b67285a184a08482532153ba81b780b18071809210321084b9b297b197b0977285 box30373_15_gram49_run32_eq (run_from_eq row30373Orientation.signs 32 3 0x904343a24392a372a34242514051543154213240542042a7a297a2b6728540938253215374924392321042a7ba97b297a2b67492a972a94254324231ba80b780921042a7b297 box30373_15_gram49_run64_eq (box30373_15_gram49_run96_eq)))

def box30373_15_gram49 : Tree 12 := .close 99 0x904343a24392a372a34242514051543154213240542042a7a297a2b6728540938253215374924392321042a7ba97b297a2b67492a972a94254324231ba80b780921042a7b297b097a2b6728582532153a072ba81b780b1809210321074b9b297b197b097a2b67285a184a08482532153ba81b780b18071809210321084b9b297b197b0977285a1848093a983978398538253215395318431b780b480b18071809510841092103210b09784938093409397839853815321534391409131909250953091309510
private theorem box30373_15_gram49_checked : box30373_15_gram49.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram48_left = true :=
  Tree.checkToFrom_close_eq box30373_15_gram49_run (by decide +kernel)

private def box30373_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram48_right.bind (run row30373Orientation.signs 3 0x905195309130))).map Grid.toRows)
private def box30373_15_gram50_run0 : Option (Grid 12) := box30373_15_gram50_run0Rows.map Grid.ofRows
private theorem box30373_15_gram50_run0_eq : (box30373_15_gram48_right.bind (run row30373Orientation.signs 3 0x905195309130)) = box30373_15_gram50_run0 := by decide +kernel

private theorem box30373_15_gram50_run : box30373_15_gram48_right.bind (run row30373Orientation.signs 3 0x905195309130) = box30373_15_gram50_run0 :=
  box30373_15_gram50_run0_eq

def box30373_15_gram50 : Tree 12 := .close 3 0x905195309130
private theorem box30373_15_gram50_checked : box30373_15_gram50.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram48_right = true :=
  Tree.checkToFrom_close_eq box30373_15_gram50_run (by decide +kernel)

def box30373_15_gram48 : Tree 12 := .split 10 0x3150315232508150328580537053985082502150 0 9 (180040709272288) box30373_15_gram49 box30373_15_gram50
private theorem box30373_15_gram48_checked : box30373_15_gram48.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram46_right = true :=
  Tree.checkToFrom_split_eq box30373_15_gram48_run box30373_15_gram48_left_eq box30373_15_gram48_right_eq box30373_15_gram49_checked box30373_15_gram50_checked

def box30373_15_gram46 : Tree 12 := .split 5 0x91809853915295109210 0 5 (84300993367988) box30373_15_gram47 box30373_15_gram48
private theorem box30373_15_gram46_checked : box30373_15_gram46.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram45_left = true :=
  Tree.checkToFrom_split_eq box30373_15_gram46_run box30373_15_gram46_left_eq box30373_15_gram46_right_eq box30373_15_gram47_checked box30373_15_gram48_checked

private def box30373_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram45_right.bind (run row30373Orientation.signs 9 0x918098109853915292509530913095109210))).map Grid.toRows)
private def box30373_15_gram51_run0 : Option (Grid 12) := box30373_15_gram51_run0Rows.map Grid.ofRows
private theorem box30373_15_gram51_run0_eq : (box30373_15_gram45_right.bind (run row30373Orientation.signs 9 0x918098109853915292509530913095109210)) = box30373_15_gram51_run0 := by decide +kernel

private theorem box30373_15_gram51_run : box30373_15_gram45_right.bind (run row30373Orientation.signs 9 0x918098109853915292509530913095109210) = box30373_15_gram51_run0 :=
  box30373_15_gram51_run0_eq

private def box30373_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram51_run0 0 0 0 5 (84300993367988) false).map Grid.toRows)
private def box30373_15_gram51_left : Option (Grid 12) := box30373_15_gram51_leftRows.map Grid.ofRows
private theorem box30373_15_gram51_left_eq : splitChild? row30373Orientation.signs box30373_15_gram51_run0 0 0 0 5 (84300993367988) false = box30373_15_gram51_left := by decide +kernel

private def box30373_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram51_run0 0 0 0 5 (84300993367988) true).map Grid.toRows)
private def box30373_15_gram51_right : Option (Grid 12) := box30373_15_gram51_rightRows.map Grid.ofRows
private theorem box30373_15_gram51_right_eq : splitChild? row30373Orientation.signs box30373_15_gram51_run0 0 0 0 5 (84300993367988) true = box30373_15_gram51_right := by decide +kernel

private def box30373_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram51_left.bind (run row30373Orientation.signs 4 0x9051915095309510))).map Grid.toRows)
private def box30373_15_gram52_run0 : Option (Grid 12) := box30373_15_gram52_run0Rows.map Grid.ofRows
private theorem box30373_15_gram52_run0_eq : (box30373_15_gram51_left.bind (run row30373Orientation.signs 4 0x9051915095309510)) = box30373_15_gram52_run0 := by decide +kernel

private theorem box30373_15_gram52_run : box30373_15_gram51_left.bind (run row30373Orientation.signs 4 0x9051915095309510) = box30373_15_gram52_run0 :=
  box30373_15_gram52_run0_eq

def box30373_15_gram52 : Tree 12 := .close 4 0x9051915095309510
private theorem box30373_15_gram52_checked : box30373_15_gram52.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram51_left = true :=
  Tree.checkToFrom_close_eq box30373_15_gram52_run (by decide +kernel)

private def box30373_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram51_right.bind (run row30373Orientation.signs 4 0x9051915095309510))).map Grid.toRows)
private def box30373_15_gram53_run0 : Option (Grid 12) := box30373_15_gram53_run0Rows.map Grid.ofRows
private theorem box30373_15_gram53_run0_eq : (box30373_15_gram51_right.bind (run row30373Orientation.signs 4 0x9051915095309510)) = box30373_15_gram53_run0 := by decide +kernel

private theorem box30373_15_gram53_run : box30373_15_gram51_right.bind (run row30373Orientation.signs 4 0x9051915095309510) = box30373_15_gram53_run0 :=
  box30373_15_gram53_run0_eq

def box30373_15_gram53 : Tree 12 := .close 4 0x9051915095309510
private theorem box30373_15_gram53_checked : box30373_15_gram53.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram51_right = true :=
  Tree.checkToFrom_close_eq box30373_15_gram53_run (by decide +kernel)

def box30373_15_gram51 : Tree 12 := .split 9 0x918098109853915292509530913095109210 0 5 (84300993367988) box30373_15_gram52 box30373_15_gram53
private theorem box30373_15_gram51_checked : box30373_15_gram51.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram45_right = true :=
  Tree.checkToFrom_split_eq box30373_15_gram51_run box30373_15_gram51_left_eq box30373_15_gram51_right_eq box30373_15_gram52_checked box30373_15_gram53_checked

def box30373_15_gram45 : Tree 12 := .split 15 0x917292307285825371803270825082108073705370859253805321509530 0 9 (189926758731338) box30373_15_gram46 box30373_15_gram51
private theorem box30373_15_gram45_checked : box30373_15_gram45.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram43_right = true :=
  Tree.checkToFrom_split_eq box30373_15_gram45_run box30373_15_gram45_left_eq box30373_15_gram45_right_eq box30373_15_gram46_checked box30373_15_gram51_checked

def box30373_15_gram43 : Tree 12 := .split 0 0x0 0 5 (66159452896526) box30373_15_gram44 box30373_15_gram45
theorem box30373_15_gram43_checked : box30373_15_gram43.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram21_right = true :=
  Tree.checkToFrom_split_eq box30373_15_gram43_run box30373_15_gram43_left_eq box30373_15_gram43_right_eq box30373_15_gram44_checked box30373_15_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
