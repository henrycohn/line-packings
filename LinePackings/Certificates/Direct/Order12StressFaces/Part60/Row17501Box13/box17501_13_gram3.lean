module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box13.Bounds

/-! # Gram checks for row 17501 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17501_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram2_left.bind (run row17501Orientation.signs 6 0x986380326032326060323260))).map Grid.toRows)
private def box17501_13_gram3_run0 : Option (Grid 12) := box17501_13_gram3_run0Rows.map Grid.ofRows
private theorem box17501_13_gram3_run0_eq : (box17501_13_gram2_left.bind (run row17501Orientation.signs 6 0x986380326032326060323260)) = box17501_13_gram3_run0 := by decide +kernel

private theorem box17501_13_gram3_run : box17501_13_gram2_left.bind (run row17501Orientation.signs 6 0x986380326032326060323260) = box17501_13_gram3_run0 :=
  box17501_13_gram3_run0_eq

private def box17501_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_13_gram3_run0 0 0 3 6 (-184978590676631) false).map Grid.toRows)
private def box17501_13_gram3_left : Option (Grid 12) := box17501_13_gram3_leftRows.map Grid.ofRows
private theorem box17501_13_gram3_left_eq : splitChild? row17501Orientation.signs box17501_13_gram3_run0 0 0 3 6 (-184978590676631) false = box17501_13_gram3_left := by decide +kernel

private def box17501_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_13_gram3_run0 0 0 3 6 (-184978590676631) true).map Grid.toRows)
private def box17501_13_gram3_right : Option (Grid 12) := box17501_13_gram3_rightRows.map Grid.ofRows
private theorem box17501_13_gram3_right_eq : splitChild? row17501Orientation.signs box17501_13_gram3_run0 0 0 3 6 (-184978590676631) true = box17501_13_gram3_right := by decide +kernel

private def box17501_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram3_left.bind (run row17501Orientation.signs 1 0x6130))).map Grid.toRows)
private def box17501_13_gram4_run0 : Option (Grid 12) := box17501_13_gram4_run0Rows.map Grid.ofRows
private theorem box17501_13_gram4_run0_eq : (box17501_13_gram3_left.bind (run row17501Orientation.signs 1 0x6130)) = box17501_13_gram4_run0 := by decide +kernel

private theorem box17501_13_gram4_run : box17501_13_gram3_left.bind (run row17501Orientation.signs 1 0x6130) = box17501_13_gram4_run0 :=
  box17501_13_gram4_run0_eq

def box17501_13_gram4 : Tree 12 := .close 1 0x6130
private theorem box17501_13_gram4_checked : box17501_13_gram4.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box17501_13_gram4_run (by decide +kernel)

private def box17501_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram3_right.bind (run row17501Orientation.signs 22 0x5386a37521638532538673956193859291305386918685936193908398639263806353626132918032602130))).map Grid.toRows)
private def box17501_13_gram5_run0 : Option (Grid 12) := box17501_13_gram5_run0Rows.map Grid.ofRows
private theorem box17501_13_gram5_run0_eq : (box17501_13_gram3_right.bind (run row17501Orientation.signs 22 0x5386a37521638532538673956193859291305386918685936193908398639263806353626132918032602130)) = box17501_13_gram5_run0 := by decide +kernel

private theorem box17501_13_gram5_run : box17501_13_gram3_right.bind (run row17501Orientation.signs 22 0x5386a37521638532538673956193859291305386918685936193908398639263806353626132918032602130) = box17501_13_gram5_run0 :=
  box17501_13_gram5_run0_eq

private def box17501_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_13_gram5_run0 0 0 2 3 (42850932142654) false).map Grid.toRows)
private def box17501_13_gram5_left : Option (Grid 12) := box17501_13_gram5_leftRows.map Grid.ofRows
private theorem box17501_13_gram5_left_eq : splitChild? row17501Orientation.signs box17501_13_gram5_run0 0 0 2 3 (42850932142654) false = box17501_13_gram5_left := by decide +kernel

private def box17501_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_13_gram5_run0 0 0 2 3 (42850932142654) true).map Grid.toRows)
private def box17501_13_gram5_right : Option (Grid 12) := box17501_13_gram5_rightRows.map Grid.ofRows
private theorem box17501_13_gram5_right_eq : splitChild? row17501Orientation.signs box17501_13_gram5_run0 0 0 2 3 (42850932142654) true = box17501_13_gram5_right := by decide +kernel

private def box17501_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram5_left.bind (run row17501Orientation.signs 17 0xba42a243432142534321b9864253b6814321a3954253536281326132603243212130))).map Grid.toRows)
private def box17501_13_gram6_run0 : Option (Grid 12) := box17501_13_gram6_run0Rows.map Grid.ofRows
private theorem box17501_13_gram6_run0_eq : (box17501_13_gram5_left.bind (run row17501Orientation.signs 17 0xba42a243432142534321b9864253b6814321a3954253536281326132603243212130)) = box17501_13_gram6_run0 := by decide +kernel

private theorem box17501_13_gram6_run : box17501_13_gram5_left.bind (run row17501Orientation.signs 17 0xba42a243432142534321b9864253b6814321a3954253536281326132603243212130) = box17501_13_gram6_run0 :=
  box17501_13_gram6_run0_eq

private def box17501_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_13_gram6_run0 0 0 3 6 (-174309576539447) false).map Grid.toRows)
private def box17501_13_gram6_left : Option (Grid 12) := box17501_13_gram6_leftRows.map Grid.ofRows
private theorem box17501_13_gram6_left_eq : splitChild? row17501Orientation.signs box17501_13_gram6_run0 0 0 3 6 (-174309576539447) false = box17501_13_gram6_left := by decide +kernel

private def box17501_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_13_gram6_run0 0 0 3 6 (-174309576539447) true).map Grid.toRows)
private def box17501_13_gram6_right : Option (Grid 12) := box17501_13_gram6_rightRows.map Grid.ofRows
private theorem box17501_13_gram6_right_eq : splitChild? row17501Orientation.signs box17501_13_gram6_run0 0 0 3 6 (-174309576539447) true = box17501_13_gram6_right := by decide +kernel

private def box17501_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram6_left.bind (run row17501Orientation.signs 1 0x6130))).map Grid.toRows)
private def box17501_13_gram7_run0 : Option (Grid 12) := box17501_13_gram7_run0Rows.map Grid.ofRows
private theorem box17501_13_gram7_run0_eq : (box17501_13_gram6_left.bind (run row17501Orientation.signs 1 0x6130)) = box17501_13_gram7_run0 := by decide +kernel

private theorem box17501_13_gram7_run : box17501_13_gram6_left.bind (run row17501Orientation.signs 1 0x6130) = box17501_13_gram7_run0 :=
  box17501_13_gram7_run0_eq

def box17501_13_gram7 : Tree 12 := .close 1 0x6130
private theorem box17501_13_gram7_checked : box17501_13_gram7.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box17501_13_gram7_run (by decide +kernel)

private def box17501_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram6_right.bind (run row17501Orientation.signs 32 0x8097709697a5a5b4ba43b54343b275929782b382b562956287b176b182b1432197ba71b992a8a2b7b2a7b9a597a5a895a395a8b4a5b4b15442b3b983b683b283ba43b54384b2b382b532b132a2b7b2a7b3a4ba43b382b2a7ba63a243b382a690b2a7a395b3a4ba63a543a243b382a072a690b2a7a395b3a4a543a243a072ba32b2a7b386a395b3a4a543a243ba328432b6817120b297b287518697a5a395b9a48193916394534253a643a543a24371326132703243219586b38673a5a3952163a2534253a543b38295628562b981b68182965386928681936193809390839863926391638063))).map Grid.toRows)
private def box17501_13_gram8_run0 : Option (Grid 12) := box17501_13_gram8_run0Rows.map Grid.ofRows
private theorem box17501_13_gram8_run0_eq : (box17501_13_gram6_right.bind (run row17501Orientation.signs 32 0x8097709697a5a5b4ba43b54343b275929782b382b562956287b176b182b1432197ba71b992a8a2b7b2a7b9a597a5a895a395a8b4a5b4b15442b3b983b683b283ba43b54384b2b382b532b132a2b7b2a7b3a4ba43b382b2a7ba63a243b382a690b2a7a395b3a4ba63a543a243b382a072a690b2a7a395b3a4a543a243a072ba32b2a7b386a395b3a4a543a243ba328432b6817120b297b287518697a5a395b9a48193916394534253a643a543a24371326132703243219586b38673a5a3952163a2534253a543b38295628562b981b68182965386928681936193809390839863926391638063)) = box17501_13_gram8_run0 := by decide +kernel

private def box17501_13_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram8_run0.bind (run row17501Orientation.signs 32 0x8097709697a5a5b4ba43b54343b275929782b382b562956287b176b182b1432197ba71b992a8a2b7b2a7b9a597a5a895a395a8b4a5b4b15442b3b983b683b283ba43b54384b2b382b532b132a2b7b2a7b3a4ba43b382b2a7ba63a243b382a690b2a7a395b3a4ba63a543a243b382a072a690b2a7a395b3a4a543a243a072ba32b2a7b386a395b3a4a543a243ba328432b6817120b297b287518697a5a395b9a4819391639453))).map Grid.toRows)
private def box17501_13_gram8_run32 : Option (Grid 12) := box17501_13_gram8_run32Rows.map Grid.ofRows
private theorem box17501_13_gram8_run32_eq : (box17501_13_gram8_run0.bind (run row17501Orientation.signs 32 0x8097709697a5a5b4ba43b54343b275929782b382b562956287b176b182b1432197ba71b992a8a2b7b2a7b9a597a5a895a395a8b4a5b4b15442b3b983b683b283ba43b54384b2b382b532b132a2b7b2a7b3a4ba43b382b2a7ba63a243b382a690b2a7a395b3a4ba63a543a243b382a072a690b2a7a395b3a4a543a243a072ba32b2a7b386a395b3a4a543a243ba328432b6817120b297b287518697a5a395b9a4819391639453)) = box17501_13_gram8_run32 := by decide +kernel

private def box17501_13_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram8_run32.bind (run row17501Orientation.signs 32 0x8097709697a5a5b4ba43b54343b275929782b382b562956287b176b182b1432197ba71b992a8a2b7b2a7b9a597a5a895a395a8b4a5b4b15442b3b983b683b283ba43b54384b2b382b532b132a2b7b2a7b3a4ba43b382b2a7ba63a243b382a690b2a7a395b3a4))).map Grid.toRows)
private def box17501_13_gram8_run64 : Option (Grid 12) := box17501_13_gram8_run64Rows.map Grid.ofRows
private theorem box17501_13_gram8_run64_eq : (box17501_13_gram8_run32.bind (run row17501Orientation.signs 32 0x8097709697a5a5b4ba43b54343b275929782b382b562956287b176b182b1432197ba71b992a8a2b7b2a7b9a597a5a895a395a8b4a5b4b15442b3b983b683b283ba43b54384b2b382b532b132a2b7b2a7b3a4ba43b382b2a7ba63a243b382a690b2a7a395b3a4)) = box17501_13_gram8_run64 := by decide +kernel

private def box17501_13_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram8_run64.bind (run row17501Orientation.signs 19 0x8097709697a5a5b4ba43b54343b275929782b382b562956287b176b182b1432197ba71b992a8))).map Grid.toRows)
private def box17501_13_gram8_run96 : Option (Grid 12) := box17501_13_gram8_run96Rows.map Grid.ofRows
private theorem box17501_13_gram8_run96_eq : (box17501_13_gram8_run64.bind (run row17501Orientation.signs 19 0x8097709697a5a5b4ba43b54343b275929782b382b562956287b176b182b1432197ba71b992a8)) = box17501_13_gram8_run96 := by decide +kernel

private theorem box17501_13_gram8_run : box17501_13_gram6_right.bind (run row17501Orientation.signs 115 0x8097709697a5a5b4ba43b54343b275929782b382b562956287b176b182b1432197ba71b992a8a2b7b2a7b9a597a5a895a395a8b4a5b4b15442b3b983b683b283ba43b54384b2b382b532b132a2b7b2a7b3a4ba43b382b2a7ba63a243b382a690b2a7a395b3a4ba63a543a243b382a072a690b2a7a395b3a4a543a243a072ba32b2a7b386a395b3a4a543a243ba328432b6817120b297b287518697a5a395b9a48193916394534253a643a543a24371326132703243219586b38673a5a3952163a2534253a543b38295628562b981b68182965386928681936193809390839863926391638063) = box17501_13_gram8_run96 :=
  run_from_eq row17501Orientation.signs 32 83 0x8097709697a5a5b4ba43b54343b275929782b382b562956287b176b182b1432197ba71b992a8a2b7b2a7b9a597a5a895a395a8b4a5b4b15442b3b983b683b283ba43b54384b2b382b532b132a2b7b2a7b3a4ba43b382b2a7ba63a243b382a690b2a7a395b3a4ba63a543a243b382a072a690b2a7a395b3a4a543a243a072ba32b2a7b386a395b3a4a543a243ba328432b6817120b297b287518697a5a395b9a48193916394534253a643a543a24371326132703243219586b38673a5a3952163a2534253a543b38295628562b981b68182965386928681936193809390839863926391638063 box17501_13_gram8_run0_eq (run_from_eq row17501Orientation.signs 32 51 0x8097709697a5a5b4ba43b54343b275929782b382b562956287b176b182b1432197ba71b992a8a2b7b2a7b9a597a5a895a395a8b4a5b4b15442b3b983b683b283ba43b54384b2b382b532b132a2b7b2a7b3a4ba43b382b2a7ba63a243b382a690b2a7a395b3a4ba63a543a243b382a072a690b2a7a395b3a4a543a243a072ba32b2a7b386a395b3a4a543a243ba328432b6817120b297b287518697a5a395b9a4819391639453 box17501_13_gram8_run32_eq (run_from_eq row17501Orientation.signs 32 19 0x8097709697a5a5b4ba43b54343b275929782b382b562956287b176b182b1432197ba71b992a8a2b7b2a7b9a597a5a895a395a8b4a5b4b15442b3b983b683b283ba43b54384b2b382b532b132a2b7b2a7b3a4ba43b382b2a7ba63a243b382a690b2a7a395b3a4 box17501_13_gram8_run64_eq (box17501_13_gram8_run96_eq)))

def box17501_13_gram8 : Tree 12 := .close 115 0x8097709697a5a5b4ba43b54343b275929782b382b562956287b176b182b1432197ba71b992a8a2b7b2a7b9a597a5a895a395a8b4a5b4b15442b3b983b683b283ba43b54384b2b382b532b132a2b7b2a7b3a4ba43b382b2a7ba63a243b382a690b2a7a395b3a4ba63a543a243b382a072a690b2a7a395b3a4a543a243a072ba32b2a7b386a395b3a4a543a243ba328432b6817120b297b287518697a5a395b9a48193916394534253a643a543a24371326132703243219586b38673a5a3952163a2534253a543b38295628562b981b68182965386928681936193809390839863926391638063
private theorem box17501_13_gram8_checked : box17501_13_gram8.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box17501_13_gram8_run (by decide +kernel)

def box17501_13_gram6 : Tree 12 := .split 17 0xba42a243432142534321b9864253b6814321a3954253536281326132603243212130 3 6 (-174309576539447) box17501_13_gram7 box17501_13_gram8
private theorem box17501_13_gram6_checked : box17501_13_gram6.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box17501_13_gram6_run box17501_13_gram6_left_eq box17501_13_gram6_right_eq box17501_13_gram7_checked box17501_13_gram8_checked

private def box17501_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram5_right.bind (run row17501Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17501_13_gram9_run0 : Option (Grid 12) := box17501_13_gram9_run0Rows.map Grid.ofRows
private theorem box17501_13_gram9_run0_eq : (box17501_13_gram5_right.bind (run row17501Orientation.signs 1 0x3120)) = box17501_13_gram9_run0 := by decide +kernel

private theorem box17501_13_gram9_run : box17501_13_gram5_right.bind (run row17501Orientation.signs 1 0x3120) = box17501_13_gram9_run0 :=
  box17501_13_gram9_run0_eq

def box17501_13_gram9 : Tree 12 := .close 1 0x3120
private theorem box17501_13_gram9_checked : box17501_13_gram9.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box17501_13_gram9_run (by decide +kernel)

def box17501_13_gram5 : Tree 12 := .split 22 0x5386a37521638532538673956193859291305386918685936193908398639263806353626132918032602130 2 3 (42850932142654) box17501_13_gram6 box17501_13_gram9
private theorem box17501_13_gram5_checked : box17501_13_gram5.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box17501_13_gram5_run box17501_13_gram5_left_eq box17501_13_gram5_right_eq box17501_13_gram6_checked box17501_13_gram9_checked

def box17501_13_gram3 : Tree 12 := .split 6 0x986380326032326060323260 3 6 (-184978590676631) box17501_13_gram4 box17501_13_gram5
theorem box17501_13_gram3_checked : box17501_13_gram3.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box17501_13_gram3_run box17501_13_gram3_left_eq box17501_13_gram3_right_eq box17501_13_gram4_checked box17501_13_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
