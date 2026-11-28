module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27639 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27639_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27639Pattern row27639Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box27639_8_start : Option (Grid 12) := box27639_8_startRows.map Grid.ofRows
private theorem box27639_8_start_eq : (some (angleStart row27639Pattern row27639Cuts (206743370393976, 207112806300908))) = box27639_8_start := by decide +kernel

private def box27639_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_8_start.bind (run row27639Orientation.signs 2 0x86b19140))).map Grid.toRows)
private def box27639_8_gram0_run0 : Option (Grid 12) := box27639_8_gram0_run0Rows.map Grid.ofRows
private theorem box27639_8_gram0_run0_eq : (box27639_8_start.bind (run row27639Orientation.signs 2 0x86b19140)) = box27639_8_gram0_run0 := by decide +kernel

private theorem box27639_8_gram0_run : box27639_8_start.bind (run row27639Orientation.signs 2 0x86b19140) = box27639_8_gram0_run0 :=
  box27639_8_gram0_run0_eq

private def box27639_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_8_gram0_run0 0 0 1 9 (126943906612381) false).map Grid.toRows)
private def box27639_8_gram0_left : Option (Grid 12) := box27639_8_gram0_leftRows.map Grid.ofRows
private theorem box27639_8_gram0_left_eq : splitChild? row27639Orientation.signs box27639_8_gram0_run0 0 0 1 9 (126943906612381) false = box27639_8_gram0_left := by decide +kernel

private def box27639_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_8_gram0_run0 0 0 1 9 (126943906612381) true).map Grid.toRows)
private def box27639_8_gram0_right : Option (Grid 12) := box27639_8_gram0_rightRows.map Grid.ofRows
private theorem box27639_8_gram0_right_eq : splitChild? row27639Orientation.signs box27639_8_gram0_run0 0 0 1 9 (126943906612381) true = box27639_8_gram0_right := by decide +kernel

private def box27639_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_8_gram0_left.bind (run row27639Orientation.signs 1 0x9681))).map Grid.toRows)
private def box27639_8_gram1_run0 : Option (Grid 12) := box27639_8_gram1_run0Rows.map Grid.ofRows
private theorem box27639_8_gram1_run0_eq : (box27639_8_gram0_left.bind (run row27639Orientation.signs 1 0x9681)) = box27639_8_gram1_run0 := by decide +kernel

private theorem box27639_8_gram1_run : box27639_8_gram0_left.bind (run row27639Orientation.signs 1 0x9681) = box27639_8_gram1_run0 :=
  box27639_8_gram1_run0_eq

private def box27639_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_8_gram1_run0 0 0 1 9 (86859456768117) false).map Grid.toRows)
private def box27639_8_gram1_left : Option (Grid 12) := box27639_8_gram1_leftRows.map Grid.ofRows
private theorem box27639_8_gram1_left_eq : splitChild? row27639Orientation.signs box27639_8_gram1_run0 0 0 1 9 (86859456768117) false = box27639_8_gram1_left := by decide +kernel

private def box27639_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_8_gram1_run0 0 0 1 9 (86859456768117) true).map Grid.toRows)
private def box27639_8_gram1_right : Option (Grid 12) := box27639_8_gram1_rightRows.map Grid.ofRows
private theorem box27639_8_gram1_right_eq : splitChild? row27639Orientation.signs box27639_8_gram1_run0 0 0 1 9 (86859456768117) true = box27639_8_gram1_right := by decide +kernel

private def box27639_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_8_gram1_left.bind (run row27639Orientation.signs 15 0x651061b991b6b18660946184849386916591439150914091968198619041))).map Grid.toRows)
private def box27639_8_gram2_run0 : Option (Grid 12) := box27639_8_gram2_run0Rows.map Grid.ofRows
private theorem box27639_8_gram2_run0_eq : (box27639_8_gram1_left.bind (run row27639Orientation.signs 15 0x651061b991b6b18660946184849386916591439150914091968198619041)) = box27639_8_gram2_run0 := by decide +kernel

private theorem box27639_8_gram2_run : box27639_8_gram1_left.bind (run row27639Orientation.signs 15 0x651061b991b6b18660946184849386916591439150914091968198619041) = box27639_8_gram2_run0 :=
  box27639_8_gram2_run0_eq

def box27639_8_gram2 : Tree 12 := .close 15 0x651061b991b6b18660946184849386916591439150914091968198619041
private theorem box27639_8_gram2_checked : box27639_8_gram2.checkToFrom row27639Orientation.signs (fun _ => false) box27639_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box27639_8_gram2_run (by decide +kernel)

private def box27639_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_8_gram1_right.bind (run row27639Orientation.signs 16 0x9681826121606194819396816081986161946094819343918091968198619031))).map Grid.toRows)
private def box27639_8_gram3_run0 : Option (Grid 12) := box27639_8_gram3_run0Rows.map Grid.ofRows
private theorem box27639_8_gram3_run0_eq : (box27639_8_gram1_right.bind (run row27639Orientation.signs 16 0x9681826121606194819396816081986161946094819343918091968198619031)) = box27639_8_gram3_run0 := by decide +kernel

private theorem box27639_8_gram3_run : box27639_8_gram1_right.bind (run row27639Orientation.signs 16 0x9681826121606194819396816081986161946094819343918091968198619031) = box27639_8_gram3_run0 :=
  box27639_8_gram3_run0_eq

private def box27639_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_8_gram3_run0 0 0 1 11 (57450389147159) false).map Grid.toRows)
private def box27639_8_gram3_left : Option (Grid 12) := box27639_8_gram3_leftRows.map Grid.ofRows
private theorem box27639_8_gram3_left_eq : splitChild? row27639Orientation.signs box27639_8_gram3_run0 0 0 1 11 (57450389147159) false = box27639_8_gram3_left := by decide +kernel

private def box27639_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_8_gram3_run0 0 0 1 11 (57450389147159) true).map Grid.toRows)
private def box27639_8_gram3_right : Option (Grid 12) := box27639_8_gram3_rightRows.map Grid.ofRows
private theorem box27639_8_gram3_right_eq : splitChild? row27639Orientation.signs box27639_8_gram3_run0 0 0 1 11 (57450389147159) true = box27639_8_gram3_right := by decide +kernel

private def box27639_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_8_gram3_left.bind (run row27639Orientation.signs 3 0x918698b196b1))).map Grid.toRows)
private def box27639_8_gram4_run0 : Option (Grid 12) := box27639_8_gram4_run0Rows.map Grid.ofRows
private theorem box27639_8_gram4_run0_eq : (box27639_8_gram3_left.bind (run row27639Orientation.signs 3 0x918698b196b1)) = box27639_8_gram4_run0 := by decide +kernel

private theorem box27639_8_gram4_run : box27639_8_gram3_left.bind (run row27639Orientation.signs 3 0x918698b196b1) = box27639_8_gram4_run0 :=
  box27639_8_gram4_run0_eq

def box27639_8_gram4 : Tree 12 := .close 3 0x918698b196b1
private theorem box27639_8_gram4_checked : box27639_8_gram4.checkToFrom row27639Orientation.signs (fun _ => false) box27639_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box27639_8_gram4_run (by decide +kernel)

private def box27639_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_8_gram3_right.bind (run row27639Orientation.signs 32 0x63212130321063b9b396b386619496839863b3923261923163212130321063b9b398b38663956194968365b198615361b2619261326163212130321063956194819365b19681986132612190b18663956394619481939681986192619231219032108193925365b196819861926152612190321092b69253968192819861b261826152612190321096b898b692b6b286b1866194819365b198618261219096b898b692b6b286b18686b1b261))).map Grid.toRows)
private def box27639_8_gram5_run0 : Option (Grid 12) := box27639_8_gram5_run0Rows.map Grid.ofRows
private theorem box27639_8_gram5_run0_eq : (box27639_8_gram3_right.bind (run row27639Orientation.signs 32 0x63212130321063b9b396b386619496839863b3923261923163212130321063b9b398b38663956194968365b198615361b2619261326163212130321063956194819365b19681986132612190b18663956394619481939681986192619231219032108193925365b196819861926152612190321092b69253968192819861b261826152612190321096b898b692b6b286b1866194819365b198618261219096b898b692b6b286b18686b1b261)) = box27639_8_gram5_run0 := by decide +kernel

private def box27639_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_8_gram5_run0.bind (run row27639Orientation.signs 32 0x63212130321063b9b396b386619496839863b3923261923163212130321063b9b398b38663956194968365b198615361b2619261326163212130321063956194819365b19681986132612190b18663956394619481939681986192619231219032108193925365b196819861))).map Grid.toRows)
private def box27639_8_gram5_run32 : Option (Grid 12) := box27639_8_gram5_run32Rows.map Grid.ofRows
private theorem box27639_8_gram5_run32_eq : (box27639_8_gram5_run0.bind (run row27639Orientation.signs 32 0x63212130321063b9b396b386619496839863b3923261923163212130321063b9b398b38663956194968365b198615361b2619261326163212130321063956194819365b19681986132612190b18663956394619481939681986192619231219032108193925365b196819861)) = box27639_8_gram5_run32 := by decide +kernel

private def box27639_8_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_8_gram5_run32.bind (run row27639Orientation.signs 22 0x63212130321063b9b396b386619496839863b3923261923163212130321063b9b398b38663956194968365b1))).map Grid.toRows)
private def box27639_8_gram5_run64 : Option (Grid 12) := box27639_8_gram5_run64Rows.map Grid.ofRows
private theorem box27639_8_gram5_run64_eq : (box27639_8_gram5_run32.bind (run row27639Orientation.signs 22 0x63212130321063b9b396b386619496839863b3923261923163212130321063b9b398b38663956194968365b1)) = box27639_8_gram5_run64 := by decide +kernel

private theorem box27639_8_gram5_run : box27639_8_gram3_right.bind (run row27639Orientation.signs 86 0x63212130321063b9b396b386619496839863b3923261923163212130321063b9b398b38663956194968365b198615361b2619261326163212130321063956194819365b19681986132612190b18663956394619481939681986192619231219032108193925365b196819861926152612190321092b69253968192819861b261826152612190321096b898b692b6b286b1866194819365b198618261219096b898b692b6b286b18686b1b261) = box27639_8_gram5_run64 :=
  run_from_eq row27639Orientation.signs 32 54 0x63212130321063b9b396b386619496839863b3923261923163212130321063b9b398b38663956194968365b198615361b2619261326163212130321063956194819365b19681986132612190b18663956394619481939681986192619231219032108193925365b196819861926152612190321092b69253968192819861b261826152612190321096b898b692b6b286b1866194819365b198618261219096b898b692b6b286b18686b1b261 box27639_8_gram5_run0_eq (run_from_eq row27639Orientation.signs 32 22 0x63212130321063b9b396b386619496839863b3923261923163212130321063b9b398b38663956194968365b198615361b2619261326163212130321063956194819365b19681986132612190b18663956394619481939681986192619231219032108193925365b196819861 box27639_8_gram5_run32_eq (box27639_8_gram5_run64_eq))

def box27639_8_gram5 : Tree 12 := .close 86 0x63212130321063b9b396b386619496839863b3923261923163212130321063b9b398b38663956194968365b198615361b2619261326163212130321063956194819365b19681986132612190b18663956394619481939681986192619231219032108193925365b196819861926152612190321092b69253968192819861b261826152612190321096b898b692b6b286b1866194819365b198618261219096b898b692b6b286b18686b1b261
private theorem box27639_8_gram5_checked : box27639_8_gram5.checkToFrom row27639Orientation.signs (fun _ => false) box27639_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box27639_8_gram5_run (by decide +kernel)

def box27639_8_gram3 : Tree 12 := .split 16 0x9681826121606194819396816081986161946094819343918091968198619031 1 11 (57450389147159) box27639_8_gram4 box27639_8_gram5
private theorem box27639_8_gram3_checked : box27639_8_gram3.checkToFrom row27639Orientation.signs (fun _ => false) box27639_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box27639_8_gram3_run box27639_8_gram3_left_eq box27639_8_gram3_right_eq box27639_8_gram4_checked box27639_8_gram5_checked

def box27639_8_gram1 : Tree 12 := .split 1 0x9681 1 9 (86859456768117) box27639_8_gram2 box27639_8_gram3
private theorem box27639_8_gram1_checked : box27639_8_gram1.checkToFrom row27639Orientation.signs (fun _ => false) box27639_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27639_8_gram1_run box27639_8_gram1_left_eq box27639_8_gram1_right_eq box27639_8_gram2_checked box27639_8_gram3_checked

private def box27639_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_8_gram0_right.bind (run row27639Orientation.signs 1 0xa195))).map Grid.toRows)
private def box27639_8_gram6_run0 : Option (Grid 12) := box27639_8_gram6_run0Rows.map Grid.ofRows
private theorem box27639_8_gram6_run0_eq : (box27639_8_gram0_right.bind (run row27639Orientation.signs 1 0xa195)) = box27639_8_gram6_run0 := by decide +kernel

private theorem box27639_8_gram6_run : box27639_8_gram0_right.bind (run row27639Orientation.signs 1 0xa195) = box27639_8_gram6_run0 :=
  box27639_8_gram6_run0_eq

private def box27639_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_8_gram6_run0 0 0 1 9 (167028356456644) false).map Grid.toRows)
private def box27639_8_gram6_left : Option (Grid 12) := box27639_8_gram6_leftRows.map Grid.ofRows
private theorem box27639_8_gram6_left_eq : splitChild? row27639Orientation.signs box27639_8_gram6_run0 0 0 1 9 (167028356456644) false = box27639_8_gram6_left := by decide +kernel

private def box27639_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_8_gram6_run0 0 0 1 9 (167028356456644) true).map Grid.toRows)
private def box27639_8_gram6_right : Option (Grid 12) := box27639_8_gram6_rightRows.map Grid.ofRows
private theorem box27639_8_gram6_right_eq : splitChild? row27639Orientation.signs box27639_8_gram6_run0 0 0 1 9 (167028356456644) true = box27639_8_gram6_right := by decide +kernel

private def box27639_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_8_gram6_left.bind (run row27639Orientation.signs 8 0x60212160619460948193968198619031))).map Grid.toRows)
private def box27639_8_gram7_run0 : Option (Grid 12) := box27639_8_gram7_run0Rows.map Grid.ofRows
private theorem box27639_8_gram7_run0_eq : (box27639_8_gram6_left.bind (run row27639Orientation.signs 8 0x60212160619460948193968198619031)) = box27639_8_gram7_run0 := by decide +kernel

private theorem box27639_8_gram7_run : box27639_8_gram6_left.bind (run row27639Orientation.signs 8 0x60212160619460948193968198619031) = box27639_8_gram7_run0 :=
  box27639_8_gram7_run0_eq

private def box27639_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_8_gram7_run0 0 0 1 11 (56992918734920) false).map Grid.toRows)
private def box27639_8_gram7_left : Option (Grid 12) := box27639_8_gram7_leftRows.map Grid.ofRows
private theorem box27639_8_gram7_left_eq : splitChild? row27639Orientation.signs box27639_8_gram7_run0 0 0 1 11 (56992918734920) false = box27639_8_gram7_left := by decide +kernel

private def box27639_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_8_gram7_run0 0 0 1 11 (56992918734920) true).map Grid.toRows)
private def box27639_8_gram7_right : Option (Grid 12) := box27639_8_gram7_rightRows.map Grid.ofRows
private theorem box27639_8_gram7_right_eq : splitChild? row27639Orientation.signs box27639_8_gram7_run0 0 0 1 11 (56992918734920) true = box27639_8_gram7_right := by decide +kernel

private def box27639_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_8_gram7_left.bind (run row27639Orientation.signs 2 0x60212160))).map Grid.toRows)
private def box27639_8_gram8_run0 : Option (Grid 12) := box27639_8_gram8_run0Rows.map Grid.ofRows
private theorem box27639_8_gram8_run0_eq : (box27639_8_gram7_left.bind (run row27639Orientation.signs 2 0x60212160)) = box27639_8_gram8_run0 := by decide +kernel

private theorem box27639_8_gram8_run : box27639_8_gram7_left.bind (run row27639Orientation.signs 2 0x60212160) = box27639_8_gram8_run0 :=
  box27639_8_gram8_run0_eq

private def box27639_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_8_gram8_run0 0 0 1 9 (146986131534512) false).map Grid.toRows)
private def box27639_8_gram8_left : Option (Grid 12) := box27639_8_gram8_leftRows.map Grid.ofRows
private theorem box27639_8_gram8_left_eq : splitChild? row27639Orientation.signs box27639_8_gram8_run0 0 0 1 9 (146986131534512) false = box27639_8_gram8_left := by decide +kernel

private def box27639_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_8_gram8_run0 0 0 1 9 (146986131534512) true).map Grid.toRows)
private def box27639_8_gram8_right : Option (Grid 12) := box27639_8_gram8_rightRows.map Grid.ofRows
private theorem box27639_8_gram8_right_eq : splitChild? row27639Orientation.signs box27639_8_gram8_run0 0 0 1 9 (146986131534512) true = box27639_8_gram8_right := by decide +kernel

private def box27639_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_8_gram8_left.bind (run row27639Orientation.signs 17 0x40b9b461b06160212160612060944031602121606194609443914091968198619031))).map Grid.toRows)
private def box27639_8_gram9_run0 : Option (Grid 12) := box27639_8_gram9_run0Rows.map Grid.ofRows
private theorem box27639_8_gram9_run0_eq : (box27639_8_gram8_left.bind (run row27639Orientation.signs 17 0x40b9b461b06160212160612060944031602121606194609443914091968198619031)) = box27639_8_gram9_run0 := by decide +kernel

private theorem box27639_8_gram9_run : box27639_8_gram8_left.bind (run row27639Orientation.signs 17 0x40b9b461b06160212160612060944031602121606194609443914091968198619031) = box27639_8_gram9_run0 :=
  box27639_8_gram9_run0_eq

def box27639_8_gram9 : Tree 12 := .close 17 0x40b9b461b06160212160612060944031602121606194609443914091968198619031
private theorem box27639_8_gram9_checked : box27639_8_gram9.checkToFrom row27639Orientation.signs (fun _ => false) box27639_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box27639_8_gram9_run (by decide +kernel)

private def box27639_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_8_gram8_right.bind (run row27639Orientation.signs 32 0xa621a290a190a63021306320612032102163a09292613261a0519231603163216021216063103210a28792b6b2618261a8419631602121606381846163416021216061206094a341403160212160a195619460948493819343915091409198619031))).map Grid.toRows)
private def box27639_8_gram10_run0 : Option (Grid 12) := box27639_8_gram10_run0Rows.map Grid.ofRows
private theorem box27639_8_gram10_run0_eq : (box27639_8_gram8_right.bind (run row27639Orientation.signs 32 0xa621a290a190a63021306320612032102163a09292613261a0519231603163216021216063103210a28792b6b2618261a8419631602121606381846163416021216061206094a341403160212160a195619460948493819343915091409198619031)) = box27639_8_gram10_run0 := by decide +kernel

private def box27639_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_8_gram10_run0.bind (run row27639Orientation.signs 17 0xa621a290a190a63021306320612032102163a09292613261a0519231603163216021))).map Grid.toRows)
private def box27639_8_gram10_run32 : Option (Grid 12) := box27639_8_gram10_run32Rows.map Grid.ofRows
private theorem box27639_8_gram10_run32_eq : (box27639_8_gram10_run0.bind (run row27639Orientation.signs 17 0xa621a290a190a63021306320612032102163a09292613261a0519231603163216021)) = box27639_8_gram10_run32 := by decide +kernel

private theorem box27639_8_gram10_run : box27639_8_gram8_right.bind (run row27639Orientation.signs 49 0xa621a290a190a63021306320612032102163a09292613261a0519231603163216021216063103210a28792b6b2618261a8419631602121606381846163416021216061206094a341403160212160a195619460948493819343915091409198619031) = box27639_8_gram10_run32 :=
  run_from_eq row27639Orientation.signs 32 17 0xa621a290a190a63021306320612032102163a09292613261a0519231603163216021216063103210a28792b6b2618261a8419631602121606381846163416021216061206094a341403160212160a195619460948493819343915091409198619031 box27639_8_gram10_run0_eq (box27639_8_gram10_run32_eq)

def box27639_8_gram10 : Tree 12 := .close 49 0xa621a290a190a63021306320612032102163a09292613261a0519231603163216021216063103210a28792b6b2618261a8419631602121606381846163416021216061206094a341403160212160a195619460948493819343915091409198619031
private theorem box27639_8_gram10_checked : box27639_8_gram10.checkToFrom row27639Orientation.signs (fun _ => false) box27639_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box27639_8_gram10_run (by decide +kernel)

def box27639_8_gram8 : Tree 12 := .split 2 0x60212160 1 9 (146986131534512) box27639_8_gram9 box27639_8_gram10
private theorem box27639_8_gram8_checked : box27639_8_gram8.checkToFrom row27639Orientation.signs (fun _ => false) box27639_8_gram7_left = true :=
  Tree.checkToFrom_split_eq box27639_8_gram8_run box27639_8_gram8_left_eq box27639_8_gram8_right_eq box27639_8_gram9_checked box27639_8_gram10_checked

private def box27639_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_8_gram7_right.bind (run row27639Orientation.signs 29 0x92b62160b261923160212160321096b898b692b660316021216096b898b6639565b16381b261602196b898b6b1866194819398b196b186b12160))).map Grid.toRows)
private def box27639_8_gram11_run0 : Option (Grid 12) := box27639_8_gram11_run0Rows.map Grid.ofRows
private theorem box27639_8_gram11_run0_eq : (box27639_8_gram7_right.bind (run row27639Orientation.signs 29 0x92b62160b261923160212160321096b898b692b660316021216096b898b6639565b16381b261602196b898b6b1866194819398b196b186b12160)) = box27639_8_gram11_run0 := by decide +kernel

private theorem box27639_8_gram11_run : box27639_8_gram7_right.bind (run row27639Orientation.signs 29 0x92b62160b261923160212160321096b898b692b660316021216096b898b6639565b16381b261602196b898b6b1866194819398b196b186b12160) = box27639_8_gram11_run0 :=
  box27639_8_gram11_run0_eq

private def box27639_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_8_gram11_run0 0 0 1 9 (146986131534512) false).map Grid.toRows)
private def box27639_8_gram11_left : Option (Grid 12) := box27639_8_gram11_leftRows.map Grid.ofRows
private theorem box27639_8_gram11_left_eq : splitChild? row27639Orientation.signs box27639_8_gram11_run0 0 0 1 9 (146986131534512) false = box27639_8_gram11_left := by decide +kernel

private def box27639_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_8_gram11_run0 0 0 1 9 (146986131534512) true).map Grid.toRows)
private def box27639_8_gram11_right : Option (Grid 12) := box27639_8_gram11_rightRows.map Grid.ofRows
private theorem box27639_8_gram11_right_eq : splitChild? row27639Orientation.signs box27639_8_gram11_run0 0 0 1 9 (146986131534512) true = box27639_8_gram11_right := by decide +kernel

private def box27639_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_8_gram11_left.bind (run row27639Orientation.signs 25 0x652121306120321052a9a28760949261826152613261a84192314031219092b66394619484934391b2619231903121903210))).map Grid.toRows)
private def box27639_8_gram12_run0 : Option (Grid 12) := box27639_8_gram12_run0Rows.map Grid.ofRows
private theorem box27639_8_gram12_run0_eq : (box27639_8_gram11_left.bind (run row27639Orientation.signs 25 0x652121306120321052a9a28760949261826152613261a84192314031219092b66394619484934391b2619231903121903210)) = box27639_8_gram12_run0 := by decide +kernel

private theorem box27639_8_gram12_run : box27639_8_gram11_left.bind (run row27639Orientation.signs 25 0x652121306120321052a9a28760949261826152613261a84192314031219092b66394619484934391b2619231903121903210) = box27639_8_gram12_run0 :=
  box27639_8_gram12_run0_eq

def box27639_8_gram12 : Tree 12 := .close 25 0x652121306120321052a9a28760949261826152613261a84192314031219092b66394619484934391b2619231903121903210
private theorem box27639_8_gram12_checked : box27639_8_gram12.checkToFrom row27639Orientation.signs (fun _ => false) box27639_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box27639_8_gram12_run (by decide +kernel)

private def box27639_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_8_gram11_right.bind (run row27639Orientation.signs 1 0xb091))).map Grid.toRows)
private def box27639_8_gram13_run0 : Option (Grid 12) := box27639_8_gram13_run0Rows.map Grid.ofRows
private theorem box27639_8_gram13_run0_eq : (box27639_8_gram11_right.bind (run row27639Orientation.signs 1 0xb091)) = box27639_8_gram13_run0 := by decide +kernel

private theorem box27639_8_gram13_run : box27639_8_gram11_right.bind (run row27639Orientation.signs 1 0xb091) = box27639_8_gram13_run0 :=
  box27639_8_gram13_run0_eq

def box27639_8_gram13 : Tree 12 := .close 1 0xb091
private theorem box27639_8_gram13_checked : box27639_8_gram13.checkToFrom row27639Orientation.signs (fun _ => false) box27639_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box27639_8_gram13_run (by decide +kernel)

def box27639_8_gram11 : Tree 12 := .split 29 0x92b62160b261923160212160321096b898b692b660316021216096b898b6639565b16381b261602196b898b6b1866194819398b196b186b12160 1 9 (146986131534512) box27639_8_gram12 box27639_8_gram13
private theorem box27639_8_gram11_checked : box27639_8_gram11.checkToFrom row27639Orientation.signs (fun _ => false) box27639_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box27639_8_gram11_run box27639_8_gram11_left_eq box27639_8_gram11_right_eq box27639_8_gram12_checked box27639_8_gram13_checked

def box27639_8_gram7 : Tree 12 := .split 8 0x60212160619460948193968198619031 1 11 (56992918734920) box27639_8_gram8 box27639_8_gram11
private theorem box27639_8_gram7_checked : box27639_8_gram7.checkToFrom row27639Orientation.signs (fun _ => false) box27639_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box27639_8_gram7_run box27639_8_gram7_left_eq box27639_8_gram7_right_eq box27639_8_gram8_checked box27639_8_gram11_checked

private def box27639_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_8_gram6_right.bind (run row27639Orientation.signs 2 0x98b196b1))).map Grid.toRows)
private def box27639_8_gram14_run0 : Option (Grid 12) := box27639_8_gram14_run0Rows.map Grid.ofRows
private theorem box27639_8_gram14_run0_eq : (box27639_8_gram6_right.bind (run row27639Orientation.signs 2 0x98b196b1)) = box27639_8_gram14_run0 := by decide +kernel

private theorem box27639_8_gram14_run : box27639_8_gram6_right.bind (run row27639Orientation.signs 2 0x98b196b1) = box27639_8_gram14_run0 :=
  box27639_8_gram14_run0_eq

private def box27639_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_8_gram14_run0 0 0 1 11 (43928658656278) false).map Grid.toRows)
private def box27639_8_gram14_left : Option (Grid 12) := box27639_8_gram14_leftRows.map Grid.ofRows
private theorem box27639_8_gram14_left_eq : splitChild? row27639Orientation.signs box27639_8_gram14_run0 0 0 1 11 (43928658656278) false = box27639_8_gram14_left := by decide +kernel

private def box27639_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_8_gram14_run0 0 0 1 11 (43928658656278) true).map Grid.toRows)
private def box27639_8_gram14_right : Option (Grid 12) := box27639_8_gram14_rightRows.map Grid.ofRows
private theorem box27639_8_gram14_right_eq : splitChild? row27639Orientation.signs box27639_8_gram14_run0 0 0 1 11 (43928658656278) true = box27639_8_gram14_right := by decide +kernel

private theorem box27639_8_gram15_run : box27639_8_gram14_left.bind (run row27639Orientation.signs 0 0x0) = box27639_8_gram14_left :=
  run_from_zero row27639Orientation.signs 0 box27639_8_gram14_left

private def box27639_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_8_gram14_left 0 0 1 9 (187070581378776) false).map Grid.toRows)
private def box27639_8_gram15_left : Option (Grid 12) := box27639_8_gram15_leftRows.map Grid.ofRows
private theorem box27639_8_gram15_left_eq : splitChild? row27639Orientation.signs box27639_8_gram14_left 0 0 1 9 (187070581378776) false = box27639_8_gram15_left := by decide +kernel

private def box27639_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_8_gram14_left 0 0 1 9 (187070581378776) true).map Grid.toRows)
private def box27639_8_gram15_right : Option (Grid 12) := box27639_8_gram15_rightRows.map Grid.ofRows
private theorem box27639_8_gram15_right_eq : splitChild? row27639Orientation.signs box27639_8_gram14_left 0 0 1 9 (187070581378776) true = box27639_8_gram15_right := by decide +kernel

private def box27639_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_8_gram15_left.bind (run row27639Orientation.signs 11 0x21606094804380b184614031619484934391b0919031))).map Grid.toRows)
private def box27639_8_gram16_run0 : Option (Grid 12) := box27639_8_gram16_run0Rows.map Grid.ofRows
private theorem box27639_8_gram16_run0_eq : (box27639_8_gram15_left.bind (run row27639Orientation.signs 11 0x21606094804380b184614031619484934391b0919031)) = box27639_8_gram16_run0 := by decide +kernel

private theorem box27639_8_gram16_run : box27639_8_gram15_left.bind (run row27639Orientation.signs 11 0x21606094804380b184614031619484934391b0919031) = box27639_8_gram16_run0 :=
  box27639_8_gram16_run0_eq

private def box27639_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_8_gram16_run0 0 0 1 11 (33079846527185) false).map Grid.toRows)
private def box27639_8_gram16_left : Option (Grid 12) := box27639_8_gram16_leftRows.map Grid.ofRows
private theorem box27639_8_gram16_left_eq : splitChild? row27639Orientation.signs box27639_8_gram16_run0 0 0 1 11 (33079846527185) false = box27639_8_gram16_left := by decide +kernel

private def box27639_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_8_gram16_run0 0 0 1 11 (33079846527185) true).map Grid.toRows)
private def box27639_8_gram16_right : Option (Grid 12) := box27639_8_gram16_rightRows.map Grid.ofRows
private theorem box27639_8_gram16_right_eq : splitChild? row27639Orientation.signs box27639_8_gram16_run0 0 0 1 11 (33079846527185) true = box27639_8_gram16_right := by decide +kernel

private def box27639_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_8_gram16_left.bind (run row27639Orientation.signs 4 0x65b1b261b0513210))).map Grid.toRows)
private def box27639_8_gram17_run0 : Option (Grid 12) := box27639_8_gram17_run0Rows.map Grid.ofRows
private theorem box27639_8_gram17_run0_eq : (box27639_8_gram16_left.bind (run row27639Orientation.signs 4 0x65b1b261b0513210)) = box27639_8_gram17_run0 := by decide +kernel

private theorem box27639_8_gram17_run : box27639_8_gram16_left.bind (run row27639Orientation.signs 4 0x65b1b261b0513210) = box27639_8_gram17_run0 :=
  box27639_8_gram17_run0_eq

private def box27639_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_8_gram17_run0 0 0 1 9 (177049468917710) false).map Grid.toRows)
private def box27639_8_gram17_left : Option (Grid 12) := box27639_8_gram17_leftRows.map Grid.ofRows
private theorem box27639_8_gram17_left_eq : splitChild? row27639Orientation.signs box27639_8_gram17_run0 0 0 1 9 (177049468917710) false = box27639_8_gram17_left := by decide +kernel

private def box27639_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_8_gram17_run0 0 0 1 9 (177049468917710) true).map Grid.toRows)
private def box27639_8_gram17_right : Option (Grid 12) := box27639_8_gram17_rightRows.map Grid.ofRows
private theorem box27639_8_gram17_right_eq : splitChild? row27639Orientation.signs box27639_8_gram17_run0 0 0 1 9 (177049468917710) true = box27639_8_gram17_right := by decide +kernel

private def box27639_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_8_gram17_left.bind (run row27639Orientation.signs 32 0xa287a29592655263925353626352653265b132b1b361b26182615261634121b0a8406120b2105210a095639460948493809395b192b14391b091509140919031))).map Grid.toRows)
private def box27639_8_gram18_run0 : Option (Grid 12) := box27639_8_gram18_run0Rows.map Grid.ofRows
private theorem box27639_8_gram18_run0_eq : (box27639_8_gram17_left.bind (run row27639Orientation.signs 32 0xa287a29592655263925353626352653265b132b1b361b26182615261634121b0a8406120b2105210a095639460948493809395b192b14391b091509140919031)) = box27639_8_gram18_run0 := by decide +kernel

private theorem box27639_8_gram18_run : box27639_8_gram17_left.bind (run row27639Orientation.signs 32 0xa287a29592655263925353626352653265b132b1b361b26182615261634121b0a8406120b2105210a095639460948493809395b192b14391b091509140919031) = box27639_8_gram18_run0 :=
  box27639_8_gram18_run0_eq

def box27639_8_gram18 : Tree 12 := .close 32 0xa287a29592655263925353626352653265b132b1b361b26182615261634121b0a8406120b2105210a095639460948493809395b192b14391b091509140919031
private theorem box27639_8_gram18_checked : box27639_8_gram18.checkToFrom row27639Orientation.signs (fun _ => false) box27639_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box27639_8_gram18_run (by decide +kernel)

private def box27639_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_8_gram17_right.bind (run row27639Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27639_8_gram19_run0 : Option (Grid 12) := box27639_8_gram19_run0Rows.map Grid.ofRows
private theorem box27639_8_gram19_run0_eq : (box27639_8_gram17_right.bind (run row27639Orientation.signs 1 0x9051)) = box27639_8_gram19_run0 := by decide +kernel

private theorem box27639_8_gram19_run : box27639_8_gram17_right.bind (run row27639Orientation.signs 1 0x9051) = box27639_8_gram19_run0 :=
  box27639_8_gram19_run0_eq

def box27639_8_gram19 : Tree 12 := .close 1 0x9051
private theorem box27639_8_gram19_checked : box27639_8_gram19.checkToFrom row27639Orientation.signs (fun _ => false) box27639_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box27639_8_gram19_run (by decide +kernel)

def box27639_8_gram17 : Tree 12 := .split 4 0x65b1b261b0513210 1 9 (177049468917710) box27639_8_gram18 box27639_8_gram19
private theorem box27639_8_gram17_checked : box27639_8_gram17.checkToFrom row27639Orientation.signs (fun _ => false) box27639_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box27639_8_gram17_run box27639_8_gram17_left_eq box27639_8_gram17_right_eq box27639_8_gram18_checked box27639_8_gram19_checked

private def box27639_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_8_gram16_right.bind (run row27639Orientation.signs 1 0xb091))).map Grid.toRows)
private def box27639_8_gram20_run0 : Option (Grid 12) := box27639_8_gram20_run0Rows.map Grid.ofRows
private theorem box27639_8_gram20_run0_eq : (box27639_8_gram16_right.bind (run row27639Orientation.signs 1 0xb091)) = box27639_8_gram20_run0 := by decide +kernel

private theorem box27639_8_gram20_run : box27639_8_gram16_right.bind (run row27639Orientation.signs 1 0xb091) = box27639_8_gram20_run0 :=
  box27639_8_gram20_run0_eq

def box27639_8_gram20 : Tree 12 := .close 1 0xb091
private theorem box27639_8_gram20_checked : box27639_8_gram20.checkToFrom row27639Orientation.signs (fun _ => false) box27639_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box27639_8_gram20_run (by decide +kernel)

def box27639_8_gram16 : Tree 12 := .split 11 0x21606094804380b184614031619484934391b0919031 1 11 (33079846527185) box27639_8_gram17 box27639_8_gram20
private theorem box27639_8_gram16_checked : box27639_8_gram16.checkToFrom row27639Orientation.signs (fun _ => false) box27639_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box27639_8_gram16_run box27639_8_gram16_left_eq box27639_8_gram16_right_eq box27639_8_gram17_checked box27639_8_gram20_checked

private def box27639_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_8_gram15_right.bind (run row27639Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27639_8_gram21_run0 : Option (Grid 12) := box27639_8_gram21_run0Rows.map Grid.ofRows
private theorem box27639_8_gram21_run0_eq : (box27639_8_gram15_right.bind (run row27639Orientation.signs 1 0x9051)) = box27639_8_gram21_run0 := by decide +kernel

private theorem box27639_8_gram21_run : box27639_8_gram15_right.bind (run row27639Orientation.signs 1 0x9051) = box27639_8_gram21_run0 :=
  box27639_8_gram21_run0_eq

def box27639_8_gram21 : Tree 12 := .close 1 0x9051
private theorem box27639_8_gram21_checked : box27639_8_gram21.checkToFrom row27639Orientation.signs (fun _ => false) box27639_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box27639_8_gram21_run (by decide +kernel)

def box27639_8_gram15 : Tree 12 := .split 0 0x0 1 9 (187070581378776) box27639_8_gram16 box27639_8_gram21
private theorem box27639_8_gram15_checked : box27639_8_gram15.checkToFrom row27639Orientation.signs (fun _ => false) box27639_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box27639_8_gram15_run box27639_8_gram15_left_eq box27639_8_gram15_right_eq box27639_8_gram16_checked box27639_8_gram21_checked

private def box27639_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_8_gram14_right.bind (run row27639Orientation.signs 1 0xb091))).map Grid.toRows)
private def box27639_8_gram22_run0 : Option (Grid 12) := box27639_8_gram22_run0Rows.map Grid.ofRows
private theorem box27639_8_gram22_run0_eq : (box27639_8_gram14_right.bind (run row27639Orientation.signs 1 0xb091)) = box27639_8_gram22_run0 := by decide +kernel

private theorem box27639_8_gram22_run : box27639_8_gram14_right.bind (run row27639Orientation.signs 1 0xb091) = box27639_8_gram22_run0 :=
  box27639_8_gram22_run0_eq

def box27639_8_gram22 : Tree 12 := .close 1 0xb091
private theorem box27639_8_gram22_checked : box27639_8_gram22.checkToFrom row27639Orientation.signs (fun _ => false) box27639_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box27639_8_gram22_run (by decide +kernel)

def box27639_8_gram14 : Tree 12 := .split 2 0x98b196b1 1 11 (43928658656278) box27639_8_gram15 box27639_8_gram22
private theorem box27639_8_gram14_checked : box27639_8_gram14.checkToFrom row27639Orientation.signs (fun _ => false) box27639_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box27639_8_gram14_run box27639_8_gram14_left_eq box27639_8_gram14_right_eq box27639_8_gram15_checked box27639_8_gram22_checked

def box27639_8_gram6 : Tree 12 := .split 1 0xa195 1 9 (167028356456644) box27639_8_gram7 box27639_8_gram14
private theorem box27639_8_gram6_checked : box27639_8_gram6.checkToFrom row27639Orientation.signs (fun _ => false) box27639_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27639_8_gram6_run box27639_8_gram6_left_eq box27639_8_gram6_right_eq box27639_8_gram7_checked box27639_8_gram14_checked

def box27639_8_gram0 : Tree 12 := .split 2 0x86b19140 1 9 (126943906612381) box27639_8_gram1 box27639_8_gram6
private theorem box27639_8_gram0_checked : box27639_8_gram0.checkToFrom row27639Orientation.signs (fun _ => false) box27639_8_start = true :=
  Tree.checkToFrom_split_eq box27639_8_gram0_run box27639_8_gram0_left_eq box27639_8_gram0_right_eq box27639_8_gram1_checked box27639_8_gram6_checked

def box27639_8 : CoherenceTree 12 := .box box27639_8_gram0

theorem box27639_8_checked : box27639_8.withAngles row27639Pattern row27639Orientation.signs row27639Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27639Pattern) (s := row27639Orientation.signs) (cuts := row27639Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27639_8_gram0)
    box27639_8_start_eq box27639_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
