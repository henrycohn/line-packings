module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27639 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27639_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27639Pattern row27639Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box27639_7_start : Option (Grid 12) := box27639_7_startRows.map Grid.ofRows
private theorem box27639_7_start_eq : (some (angleStart row27639Pattern row27639Cuts (206373934487043, 206743370393976))) = box27639_7_start := by decide +kernel

private def box27639_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_7_start.bind (run row27639Orientation.signs 2 0x86b19140))).map Grid.toRows)
private def box27639_7_gram0_run0 : Option (Grid 12) := box27639_7_gram0_run0Rows.map Grid.ofRows
private theorem box27639_7_gram0_run0_eq : (box27639_7_start.bind (run row27639Orientation.signs 2 0x86b19140)) = box27639_7_gram0_run0 := by decide +kernel

private theorem box27639_7_gram0_run : box27639_7_start.bind (run row27639Orientation.signs 2 0x86b19140) = box27639_7_gram0_run0 :=
  box27639_7_gram0_run0_eq

private def box27639_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_7_gram0_run0 0 0 1 9 (126379104998198) false).map Grid.toRows)
private def box27639_7_gram0_left : Option (Grid 12) := box27639_7_gram0_leftRows.map Grid.ofRows
private theorem box27639_7_gram0_left_eq : splitChild? row27639Orientation.signs box27639_7_gram0_run0 0 0 1 9 (126379104998198) false = box27639_7_gram0_left := by decide +kernel

private def box27639_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_7_gram0_run0 0 0 1 9 (126379104998198) true).map Grid.toRows)
private def box27639_7_gram0_right : Option (Grid 12) := box27639_7_gram0_rightRows.map Grid.ofRows
private theorem box27639_7_gram0_right_eq : splitChild? row27639Orientation.signs box27639_7_gram0_run0 0 0 1 9 (126379104998198) true = box27639_7_gram0_right := by decide +kernel

private def box27639_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_7_gram0_left.bind (run row27639Orientation.signs 3 0x968198619681))).map Grid.toRows)
private def box27639_7_gram1_run0 : Option (Grid 12) := box27639_7_gram1_run0Rows.map Grid.ofRows
private theorem box27639_7_gram1_run0_eq : (box27639_7_gram0_left.bind (run row27639Orientation.signs 3 0x968198619681)) = box27639_7_gram1_run0 := by decide +kernel

private theorem box27639_7_gram1_run : box27639_7_gram0_left.bind (run row27639Orientation.signs 3 0x968198619681) = box27639_7_gram1_run0 :=
  box27639_7_gram1_run0_eq

private def box27639_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_7_gram1_run0 0 0 1 9 (86196972300309) false).map Grid.toRows)
private def box27639_7_gram1_left : Option (Grid 12) := box27639_7_gram1_leftRows.map Grid.ofRows
private theorem box27639_7_gram1_left_eq : splitChild? row27639Orientation.signs box27639_7_gram1_run0 0 0 1 9 (86196972300309) false = box27639_7_gram1_left := by decide +kernel

private def box27639_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_7_gram1_run0 0 0 1 9 (86196972300309) true).map Grid.toRows)
private def box27639_7_gram1_right : Option (Grid 12) := box27639_7_gram1_rightRows.map Grid.ofRows
private theorem box27639_7_gram1_right_eq : splitChild? row27639Orientation.signs box27639_7_gram1_run0 0 0 1 9 (86196972300309) true = box27639_7_gram1_right := by decide +kernel

private def box27639_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_7_gram1_left.bind (run row27639Orientation.signs 9 0x43b9b486b386639484938691439196819861))).map Grid.toRows)
private def box27639_7_gram2_run0 : Option (Grid 12) := box27639_7_gram2_run0Rows.map Grid.ofRows
private theorem box27639_7_gram2_run0_eq : (box27639_7_gram1_left.bind (run row27639Orientation.signs 9 0x43b9b486b386639484938691439196819861)) = box27639_7_gram2_run0 := by decide +kernel

private theorem box27639_7_gram2_run : box27639_7_gram1_left.bind (run row27639Orientation.signs 9 0x43b9b486b386639484938691439196819861) = box27639_7_gram2_run0 :=
  box27639_7_gram2_run0_eq

def box27639_7_gram2 : Tree 12 := .close 9 0x43b9b486b386639484938691439196819861
private theorem box27639_7_gram2_checked : box27639_7_gram2.checkToFrom row27639Orientation.signs (fun _ => false) box27639_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box27639_7_gram2_run (by decide +kernel)

private def box27639_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_7_gram1_right.bind (run row27639Orientation.signs 15 0x602121606194819396819861619481939681986161946094819343919031))).map Grid.toRows)
private def box27639_7_gram3_run0 : Option (Grid 12) := box27639_7_gram3_run0Rows.map Grid.ofRows
private theorem box27639_7_gram3_run0_eq : (box27639_7_gram1_right.bind (run row27639Orientation.signs 15 0x602121606194819396819861619481939681986161946094819343919031)) = box27639_7_gram3_run0 := by decide +kernel

private theorem box27639_7_gram3_run : box27639_7_gram1_right.bind (run row27639Orientation.signs 15 0x602121606194819396819861619481939681986161946094819343919031) = box27639_7_gram3_run0 :=
  box27639_7_gram3_run0_eq

private def box27639_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_7_gram3_run0 0 0 1 11 (57648644698370) false).map Grid.toRows)
private def box27639_7_gram3_left : Option (Grid 12) := box27639_7_gram3_leftRows.map Grid.ofRows
private theorem box27639_7_gram3_left_eq : splitChild? row27639Orientation.signs box27639_7_gram3_run0 0 0 1 11 (57648644698370) false = box27639_7_gram3_left := by decide +kernel

private def box27639_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_7_gram3_run0 0 0 1 11 (57648644698370) true).map Grid.toRows)
private def box27639_7_gram3_right : Option (Grid 12) := box27639_7_gram3_rightRows.map Grid.ofRows
private theorem box27639_7_gram3_right_eq : splitChild? row27639Orientation.signs box27639_7_gram3_run0 0 0 1 11 (57648644698370) true = box27639_7_gram3_right := by decide +kernel

private def box27639_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_7_gram3_left.bind (run row27639Orientation.signs 2 0x918698b1))).map Grid.toRows)
private def box27639_7_gram4_run0 : Option (Grid 12) := box27639_7_gram4_run0Rows.map Grid.ofRows
private theorem box27639_7_gram4_run0_eq : (box27639_7_gram3_left.bind (run row27639Orientation.signs 2 0x918698b1)) = box27639_7_gram4_run0 := by decide +kernel

private theorem box27639_7_gram4_run : box27639_7_gram3_left.bind (run row27639Orientation.signs 2 0x918698b1) = box27639_7_gram4_run0 :=
  box27639_7_gram4_run0_eq

def box27639_7_gram4 : Tree 12 := .close 2 0x918698b1
private theorem box27639_7_gram4_checked : box27639_7_gram4.checkToFrom row27639Orientation.signs (fun _ => false) box27639_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box27639_7_gram4_run (by decide +kernel)

private def box27639_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_7_gram3_right.bind (run row27639Orientation.signs 32 0x6320321063b932a7a287b396b38673a5a3956395a295659396837382a372753252b1a8915361b261926182613261a34192316031632160212130321063b952a9b398a287b386b1866395a2956194968392838163a192738265b152b198615361b26192618261526132619231632121303210819332612190639563946194925365b132919681986192612190321092b6b186619481939253968192819861b261826152612190321092b6b286b1866194819365b1968198618261219096b898b692b6b286b18686b1b26182612160))).map Grid.toRows)
private def box27639_7_gram5_run0 : Option (Grid 12) := box27639_7_gram5_run0Rows.map Grid.ofRows
private theorem box27639_7_gram5_run0_eq : (box27639_7_gram3_right.bind (run row27639Orientation.signs 32 0x6320321063b932a7a287b396b38673a5a3956395a295659396837382a372753252b1a8915361b261926182613261a34192316031632160212130321063b952a9b398a287b386b1866395a2956194968392838163a192738265b152b198615361b26192618261526132619231632121303210819332612190639563946194925365b132919681986192612190321092b6b186619481939253968192819861b261826152612190321092b6b286b1866194819365b1968198618261219096b898b692b6b286b18686b1b26182612160)) = box27639_7_gram5_run0 := by decide +kernel

private def box27639_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_7_gram5_run0.bind (run row27639Orientation.signs 32 0x6320321063b932a7a287b396b38673a5a3956395a295659396837382a372753252b1a8915361b261926182613261a34192316031632160212130321063b952a9b398a287b386b1866395a2956194968392838163a192738265b152b198615361b26192618261526132619231632121303210819332612190639563946194925365b1329196819861926121903210))).map Grid.toRows)
private def box27639_7_gram5_run32 : Option (Grid 12) := box27639_7_gram5_run32Rows.map Grid.ofRows
private theorem box27639_7_gram5_run32_eq : (box27639_7_gram5_run0.bind (run row27639Orientation.signs 32 0x6320321063b932a7a287b396b38673a5a3956395a295659396837382a372753252b1a8915361b261926182613261a34192316031632160212130321063b952a9b398a287b386b1866395a2956194968392838163a192738265b152b198615361b26192618261526132619231632121303210819332612190639563946194925365b1329196819861926121903210)) = box27639_7_gram5_run32 := by decide +kernel

private def box27639_7_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_7_gram5_run32.bind (run row27639Orientation.signs 32 0x6320321063b932a7a287b396b38673a5a3956395a295659396837382a372753252b1a8915361b261926182613261a34192316031632160212130321063b952a9b398a287b386b1866395a2956194))).map Grid.toRows)
private def box27639_7_gram5_run64 : Option (Grid 12) := box27639_7_gram5_run64Rows.map Grid.ofRows
private theorem box27639_7_gram5_run64_eq : (box27639_7_gram5_run32.bind (run row27639Orientation.signs 32 0x6320321063b932a7a287b396b38673a5a3956395a295659396837382a372753252b1a8915361b261926182613261a34192316031632160212130321063b952a9b398a287b386b1866395a2956194)) = box27639_7_gram5_run64 := by decide +kernel

private def box27639_7_gram5_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_7_gram5_run64.bind (run row27639Orientation.signs 7 0x6320321063b932a7a287b396b386))).map Grid.toRows)
private def box27639_7_gram5_run96 : Option (Grid 12) := box27639_7_gram5_run96Rows.map Grid.ofRows
private theorem box27639_7_gram5_run96_eq : (box27639_7_gram5_run64.bind (run row27639Orientation.signs 7 0x6320321063b932a7a287b396b386)) = box27639_7_gram5_run96 := by decide +kernel

private theorem box27639_7_gram5_run : box27639_7_gram3_right.bind (run row27639Orientation.signs 103 0x6320321063b932a7a287b396b38673a5a3956395a295659396837382a372753252b1a8915361b261926182613261a34192316031632160212130321063b952a9b398a287b386b1866395a2956194968392838163a192738265b152b198615361b26192618261526132619231632121303210819332612190639563946194925365b132919681986192612190321092b6b186619481939253968192819861b261826152612190321092b6b286b1866194819365b1968198618261219096b898b692b6b286b18686b1b26182612160) = box27639_7_gram5_run96 :=
  run_from_eq row27639Orientation.signs 32 71 0x6320321063b932a7a287b396b38673a5a3956395a295659396837382a372753252b1a8915361b261926182613261a34192316031632160212130321063b952a9b398a287b386b1866395a2956194968392838163a192738265b152b198615361b26192618261526132619231632121303210819332612190639563946194925365b132919681986192612190321092b6b186619481939253968192819861b261826152612190321092b6b286b1866194819365b1968198618261219096b898b692b6b286b18686b1b26182612160 box27639_7_gram5_run0_eq (run_from_eq row27639Orientation.signs 32 39 0x6320321063b932a7a287b396b38673a5a3956395a295659396837382a372753252b1a8915361b261926182613261a34192316031632160212130321063b952a9b398a287b386b1866395a2956194968392838163a192738265b152b198615361b26192618261526132619231632121303210819332612190639563946194925365b1329196819861926121903210 box27639_7_gram5_run32_eq (run_from_eq row27639Orientation.signs 32 7 0x6320321063b932a7a287b396b38673a5a3956395a295659396837382a372753252b1a8915361b261926182613261a34192316031632160212130321063b952a9b398a287b386b1866395a2956194 box27639_7_gram5_run64_eq (box27639_7_gram5_run96_eq)))

def box27639_7_gram5 : Tree 12 := .close 103 0x6320321063b932a7a287b396b38673a5a3956395a295659396837382a372753252b1a8915361b261926182613261a34192316031632160212130321063b952a9b398a287b386b1866395a2956194968392838163a192738265b152b198615361b26192618261526132619231632121303210819332612190639563946194925365b132919681986192612190321092b6b186619481939253968192819861b261826152612190321092b6b286b1866194819365b1968198618261219096b898b692b6b286b18686b1b26182612160
private theorem box27639_7_gram5_checked : box27639_7_gram5.checkToFrom row27639Orientation.signs (fun _ => false) box27639_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box27639_7_gram5_run (by decide +kernel)

def box27639_7_gram3 : Tree 12 := .split 15 0x602121606194819396819861619481939681986161946094819343919031 1 11 (57648644698370) box27639_7_gram4 box27639_7_gram5
private theorem box27639_7_gram3_checked : box27639_7_gram3.checkToFrom row27639Orientation.signs (fun _ => false) box27639_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box27639_7_gram3_run box27639_7_gram3_left_eq box27639_7_gram3_right_eq box27639_7_gram4_checked box27639_7_gram5_checked

def box27639_7_gram1 : Tree 12 := .split 3 0x968198619681 1 9 (86196972300309) box27639_7_gram2 box27639_7_gram3
private theorem box27639_7_gram1_checked : box27639_7_gram1.checkToFrom row27639Orientation.signs (fun _ => false) box27639_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27639_7_gram1_run box27639_7_gram1_left_eq box27639_7_gram1_right_eq box27639_7_gram2_checked box27639_7_gram3_checked

private def box27639_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_7_gram0_right.bind (run row27639Orientation.signs 1 0xa195))).map Grid.toRows)
private def box27639_7_gram6_run0 : Option (Grid 12) := box27639_7_gram6_run0Rows.map Grid.ofRows
private theorem box27639_7_gram6_run0_eq : (box27639_7_gram0_right.bind (run row27639Orientation.signs 1 0xa195)) = box27639_7_gram6_run0 := by decide +kernel

private theorem box27639_7_gram6_run : box27639_7_gram0_right.bind (run row27639Orientation.signs 1 0xa195) = box27639_7_gram6_run0 :=
  box27639_7_gram6_run0_eq

private def box27639_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_7_gram6_run0 0 0 1 9 (166561237696087) false).map Grid.toRows)
private def box27639_7_gram6_left : Option (Grid 12) := box27639_7_gram6_leftRows.map Grid.ofRows
private theorem box27639_7_gram6_left_eq : splitChild? row27639Orientation.signs box27639_7_gram6_run0 0 0 1 9 (166561237696087) false = box27639_7_gram6_left := by decide +kernel

private def box27639_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_7_gram6_run0 0 0 1 9 (166561237696087) true).map Grid.toRows)
private def box27639_7_gram6_right : Option (Grid 12) := box27639_7_gram6_rightRows.map Grid.ofRows
private theorem box27639_7_gram6_right_eq : splitChild? row27639Orientation.signs box27639_7_gram6_run0 0 0 1 9 (166561237696087) true = box27639_7_gram6_right := by decide +kernel

private def box27639_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_7_gram6_left.bind (run row27639Orientation.signs 10 0x6194609481939681986161948193968198619031))).map Grid.toRows)
private def box27639_7_gram7_run0 : Option (Grid 12) := box27639_7_gram7_run0Rows.map Grid.ofRows
private theorem box27639_7_gram7_run0_eq : (box27639_7_gram6_left.bind (run row27639Orientation.signs 10 0x6194609481939681986161948193968198619031)) = box27639_7_gram7_run0 := by decide +kernel

private theorem box27639_7_gram7_run : box27639_7_gram6_left.bind (run row27639Orientation.signs 10 0x6194609481939681986161948193968198619031) = box27639_7_gram7_run0 :=
  box27639_7_gram7_run0_eq

private def box27639_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_7_gram7_run0 0 0 1 11 (57194085036593) false).map Grid.toRows)
private def box27639_7_gram7_left : Option (Grid 12) := box27639_7_gram7_leftRows.map Grid.ofRows
private theorem box27639_7_gram7_left_eq : splitChild? row27639Orientation.signs box27639_7_gram7_run0 0 0 1 11 (57194085036593) false = box27639_7_gram7_left := by decide +kernel

private def box27639_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_7_gram7_run0 0 0 1 11 (57194085036593) true).map Grid.toRows)
private def box27639_7_gram7_right : Option (Grid 12) := box27639_7_gram7_rightRows.map Grid.ofRows
private theorem box27639_7_gram7_right_eq : splitChild? row27639Orientation.signs box27639_7_gram7_run0 0 0 1 11 (57194085036593) true = box27639_7_gram7_right := by decide +kernel

private def box27639_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_7_gram7_left.bind (run row27639Orientation.signs 2 0x60212160))).map Grid.toRows)
private def box27639_7_gram8_run0 : Option (Grid 12) := box27639_7_gram8_run0Rows.map Grid.ofRows
private theorem box27639_7_gram8_run0_eq : (box27639_7_gram7_left.bind (run row27639Orientation.signs 2 0x60212160)) = box27639_7_gram8_run0 := by decide +kernel

private theorem box27639_7_gram8_run : box27639_7_gram7_left.bind (run row27639Orientation.signs 2 0x60212160) = box27639_7_gram8_run0 :=
  box27639_7_gram8_run0_eq

private def box27639_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_7_gram8_run0 0 0 1 9 (146470171347142) false).map Grid.toRows)
private def box27639_7_gram8_left : Option (Grid 12) := box27639_7_gram8_leftRows.map Grid.ofRows
private theorem box27639_7_gram8_left_eq : splitChild? row27639Orientation.signs box27639_7_gram8_run0 0 0 1 9 (146470171347142) false = box27639_7_gram8_left := by decide +kernel

private def box27639_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_7_gram8_run0 0 0 1 9 (146470171347142) true).map Grid.toRows)
private def box27639_7_gram8_right : Option (Grid 12) := box27639_7_gram8_rightRows.map Grid.ofRows
private theorem box27639_7_gram8_right_eq : splitChild? row27639Orientation.signs box27639_7_gram8_run0 0 0 1 9 (146470171347142) true = box27639_7_gram8_right := by decide +kernel

private def box27639_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_7_gram8_left.bind (run row27639Orientation.signs 17 0xb094b461b06140616021216061206094403160212160619460944391409196819031))).map Grid.toRows)
private def box27639_7_gram9_run0 : Option (Grid 12) := box27639_7_gram9_run0Rows.map Grid.ofRows
private theorem box27639_7_gram9_run0_eq : (box27639_7_gram8_left.bind (run row27639Orientation.signs 17 0xb094b461b06140616021216061206094403160212160619460944391409196819031)) = box27639_7_gram9_run0 := by decide +kernel

private theorem box27639_7_gram9_run : box27639_7_gram8_left.bind (run row27639Orientation.signs 17 0xb094b461b06140616021216061206094403160212160619460944391409196819031) = box27639_7_gram9_run0 :=
  box27639_7_gram9_run0_eq

def box27639_7_gram9 : Tree 12 := .close 17 0xb094b461b06140616021216061206094403160212160619460944391409196819031
private theorem box27639_7_gram9_checked : box27639_7_gram9.checkToFrom row27639Orientation.signs (fun _ => false) box27639_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box27639_7_gram9_run (by decide +kernel)

private def box27639_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_7_gram8_right.bind (run row27639Orientation.signs 21 0x306163416021216061206310603160212160631063416021216061206094403160212160609443919031))).map Grid.toRows)
private def box27639_7_gram10_run0 : Option (Grid 12) := box27639_7_gram10_run0Rows.map Grid.ofRows
private theorem box27639_7_gram10_run0_eq : (box27639_7_gram8_right.bind (run row27639Orientation.signs 21 0x306163416021216061206310603160212160631063416021216061206094403160212160609443919031)) = box27639_7_gram10_run0 := by decide +kernel

private theorem box27639_7_gram10_run : box27639_7_gram8_right.bind (run row27639Orientation.signs 21 0x306163416021216061206310603160212160631063416021216061206094403160212160609443919031) = box27639_7_gram10_run0 :=
  box27639_7_gram10_run0_eq

def box27639_7_gram10 : Tree 12 := .close 21 0x306163416021216061206310603160212160631063416021216061206094403160212160609443919031
private theorem box27639_7_gram10_checked : box27639_7_gram10.checkToFrom row27639Orientation.signs (fun _ => false) box27639_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box27639_7_gram10_run (by decide +kernel)

def box27639_7_gram8 : Tree 12 := .split 2 0x60212160 1 9 (146470171347142) box27639_7_gram9 box27639_7_gram10
private theorem box27639_7_gram8_checked : box27639_7_gram8.checkToFrom row27639Orientation.signs (fun _ => false) box27639_7_gram7_left = true :=
  Tree.checkToFrom_split_eq box27639_7_gram8_run box27639_7_gram8_left_eq box27639_7_gram8_right_eq box27639_7_gram9_checked box27639_7_gram10_checked

private def box27639_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_7_gram7_right.bind (run row27639Orientation.signs 22 0x92b6b26121606021216060316021216096b898b6639596b898b665b163818461b18698b196b186b160212160))).map Grid.toRows)
private def box27639_7_gram11_run0 : Option (Grid 12) := box27639_7_gram11_run0Rows.map Grid.ofRows
private theorem box27639_7_gram11_run0_eq : (box27639_7_gram7_right.bind (run row27639Orientation.signs 22 0x92b6b26121606021216060316021216096b898b6639596b898b665b163818461b18698b196b186b160212160)) = box27639_7_gram11_run0 := by decide +kernel

private theorem box27639_7_gram11_run : box27639_7_gram7_right.bind (run row27639Orientation.signs 22 0x92b6b26121606021216060316021216096b898b6639596b898b665b163818461b18698b196b186b160212160) = box27639_7_gram11_run0 :=
  box27639_7_gram11_run0_eq

private def box27639_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_7_gram11_run0 0 0 1 9 (146470171347142) false).map Grid.toRows)
private def box27639_7_gram11_left : Option (Grid 12) := box27639_7_gram11_leftRows.map Grid.ofRows
private theorem box27639_7_gram11_left_eq : splitChild? row27639Orientation.signs box27639_7_gram11_run0 0 0 1 9 (146470171347142) false = box27639_7_gram11_left := by decide +kernel

private def box27639_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_7_gram11_run0 0 0 1 9 (146470171347142) true).map Grid.toRows)
private def box27639_7_gram11_right : Option (Grid 12) := box27639_7_gram11_rightRows.map Grid.ofRows
private theorem box27639_7_gram11_right_eq : splitChild? row27639Orientation.signs box27639_7_gram11_run0 0 0 1 9 (146470171347142) true = box27639_7_gram11_right := by decide +kernel

private def box27639_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_7_gram11_left.bind (run row27639Orientation.signs 28 0x65212160612052a9a287a295609465b1926182615261a8419231403160212190321092b6b1866194849381934391b2619231903121903210))).map Grid.toRows)
private def box27639_7_gram12_run0 : Option (Grid 12) := box27639_7_gram12_run0Rows.map Grid.ofRows
private theorem box27639_7_gram12_run0_eq : (box27639_7_gram11_left.bind (run row27639Orientation.signs 28 0x65212160612052a9a287a295609465b1926182615261a8419231403160212190321092b6b1866194849381934391b2619231903121903210)) = box27639_7_gram12_run0 := by decide +kernel

private theorem box27639_7_gram12_run : box27639_7_gram11_left.bind (run row27639Orientation.signs 28 0x65212160612052a9a287a295609465b1926182615261a8419231403160212190321092b6b1866194849381934391b2619231903121903210) = box27639_7_gram12_run0 :=
  box27639_7_gram12_run0_eq

def box27639_7_gram12 : Tree 12 := .close 28 0x65212160612052a9a287a295609465b1926182615261a8419231403160212190321092b6b1866194849381934391b2619231903121903210
private theorem box27639_7_gram12_checked : box27639_7_gram12.checkToFrom row27639Orientation.signs (fun _ => false) box27639_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box27639_7_gram12_run (by decide +kernel)

private def box27639_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_7_gram11_right.bind (run row27639Orientation.signs 1 0xb091))).map Grid.toRows)
private def box27639_7_gram13_run0 : Option (Grid 12) := box27639_7_gram13_run0Rows.map Grid.ofRows
private theorem box27639_7_gram13_run0_eq : (box27639_7_gram11_right.bind (run row27639Orientation.signs 1 0xb091)) = box27639_7_gram13_run0 := by decide +kernel

private theorem box27639_7_gram13_run : box27639_7_gram11_right.bind (run row27639Orientation.signs 1 0xb091) = box27639_7_gram13_run0 :=
  box27639_7_gram13_run0_eq

def box27639_7_gram13 : Tree 12 := .close 1 0xb091
private theorem box27639_7_gram13_checked : box27639_7_gram13.checkToFrom row27639Orientation.signs (fun _ => false) box27639_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box27639_7_gram13_run (by decide +kernel)

def box27639_7_gram11 : Tree 12 := .split 22 0x92b6b26121606021216060316021216096b898b6639596b898b665b163818461b18698b196b186b160212160 1 9 (146470171347142) box27639_7_gram12 box27639_7_gram13
private theorem box27639_7_gram11_checked : box27639_7_gram11.checkToFrom row27639Orientation.signs (fun _ => false) box27639_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box27639_7_gram11_run box27639_7_gram11_left_eq box27639_7_gram11_right_eq box27639_7_gram12_checked box27639_7_gram13_checked

def box27639_7_gram7 : Tree 12 := .split 10 0x6194609481939681986161948193968198619031 1 11 (57194085036593) box27639_7_gram8 box27639_7_gram11
private theorem box27639_7_gram7_checked : box27639_7_gram7.checkToFrom row27639Orientation.signs (fun _ => false) box27639_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box27639_7_gram7_run box27639_7_gram7_left_eq box27639_7_gram7_right_eq box27639_7_gram8_checked box27639_7_gram11_checked

private def box27639_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_7_gram6_right.bind (run row27639Orientation.signs 1 0x96b1))).map Grid.toRows)
private def box27639_7_gram14_run0 : Option (Grid 12) := box27639_7_gram14_run0Rows.map Grid.ofRows
private theorem box27639_7_gram14_run0_eq : (box27639_7_gram6_right.bind (run row27639Orientation.signs 1 0x96b1)) = box27639_7_gram14_run0 := by decide +kernel

private theorem box27639_7_gram14_run : box27639_7_gram6_right.bind (run row27639Orientation.signs 1 0x96b1) = box27639_7_gram14_run0 :=
  box27639_7_gram14_run0_eq

private def box27639_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_7_gram14_run0 0 0 1 11 (45273182595608) false).map Grid.toRows)
private def box27639_7_gram14_left : Option (Grid 12) := box27639_7_gram14_leftRows.map Grid.ofRows
private theorem box27639_7_gram14_left_eq : splitChild? row27639Orientation.signs box27639_7_gram14_run0 0 0 1 11 (45273182595608) false = box27639_7_gram14_left := by decide +kernel

private def box27639_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_7_gram14_run0 0 0 1 11 (45273182595608) true).map Grid.toRows)
private def box27639_7_gram14_right : Option (Grid 12) := box27639_7_gram14_rightRows.map Grid.ofRows
private theorem box27639_7_gram14_right_eq : splitChild? row27639Orientation.signs box27639_7_gram14_run0 0 0 1 11 (45273182595608) true = box27639_7_gram14_right := by decide +kernel

private theorem box27639_7_gram15_run : box27639_7_gram14_left.bind (run row27639Orientation.signs 0 0x0) = box27639_7_gram14_left :=
  run_from_zero row27639Orientation.signs 0 box27639_7_gram14_left

private def box27639_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_7_gram14_left 0 0 1 9 (186652304045031) false).map Grid.toRows)
private def box27639_7_gram15_left : Option (Grid 12) := box27639_7_gram15_leftRows.map Grid.ofRows
private theorem box27639_7_gram15_left_eq : splitChild? row27639Orientation.signs box27639_7_gram14_left 0 0 1 9 (186652304045031) false = box27639_7_gram15_left := by decide +kernel

private def box27639_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_7_gram14_left 0 0 1 9 (186652304045031) true).map Grid.toRows)
private def box27639_7_gram15_right : Option (Grid 12) := box27639_7_gram15_rightRows.map Grid.ofRows
private theorem box27639_7_gram15_right_eq : splitChild? row27639Orientation.signs box27639_7_gram14_left 0 0 1 9 (186652304045031) true = box27639_7_gram15_right := by decide +kernel

private def box27639_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_7_gram15_left.bind (run row27639Orientation.signs 4 0x6094403143919031))).map Grid.toRows)
private def box27639_7_gram16_run0 : Option (Grid 12) := box27639_7_gram16_run0Rows.map Grid.ofRows
private theorem box27639_7_gram16_run0_eq : (box27639_7_gram15_left.bind (run row27639Orientation.signs 4 0x6094403143919031)) = box27639_7_gram16_run0 := by decide +kernel

private theorem box27639_7_gram16_run : box27639_7_gram15_left.bind (run row27639Orientation.signs 4 0x6094403143919031) = box27639_7_gram16_run0 :=
  box27639_7_gram16_run0_eq

private def box27639_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_7_gram16_run0 0 0 1 11 (33209892034194) false).map Grid.toRows)
private def box27639_7_gram16_left : Option (Grid 12) := box27639_7_gram16_leftRows.map Grid.ofRows
private theorem box27639_7_gram16_left_eq : splitChild? row27639Orientation.signs box27639_7_gram16_run0 0 0 1 11 (33209892034194) false = box27639_7_gram16_left := by decide +kernel

private def box27639_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_7_gram16_run0 0 0 1 11 (33209892034194) true).map Grid.toRows)
private def box27639_7_gram16_right : Option (Grid 12) := box27639_7_gram16_rightRows.map Grid.ofRows
private theorem box27639_7_gram16_right_eq : splitChild? row27639Orientation.signs box27639_7_gram16_run0 0 0 1 11 (33209892034194) true = box27639_7_gram16_right := by decide +kernel

private def box27639_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_7_gram16_left.bind (run row27639Orientation.signs 3 0x321065b12160))).map Grid.toRows)
private def box27639_7_gram17_run0 : Option (Grid 12) := box27639_7_gram17_run0Rows.map Grid.ofRows
private theorem box27639_7_gram17_run0_eq : (box27639_7_gram16_left.bind (run row27639Orientation.signs 3 0x321065b12160)) = box27639_7_gram17_run0 := by decide +kernel

private theorem box27639_7_gram17_run : box27639_7_gram16_left.bind (run row27639Orientation.signs 3 0x321065b12160) = box27639_7_gram17_run0 :=
  box27639_7_gram17_run0_eq

private def box27639_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_7_gram17_run0 0 0 1 9 (176606770870559) false).map Grid.toRows)
private def box27639_7_gram17_left : Option (Grid 12) := box27639_7_gram17_leftRows.map Grid.ofRows
private theorem box27639_7_gram17_left_eq : splitChild? row27639Orientation.signs box27639_7_gram17_run0 0 0 1 9 (176606770870559) false = box27639_7_gram17_left := by decide +kernel

private def box27639_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_7_gram17_run0 0 0 1 9 (176606770870559) true).map Grid.toRows)
private def box27639_7_gram17_right : Option (Grid 12) := box27639_7_gram17_rightRows.map Grid.ofRows
private theorem box27639_7_gram17_right_eq : splitChild? row27639Orientation.signs box27639_7_gram17_run0 0 0 1 9 (176606770870559) true = box27639_7_gram17_right := by decide +kernel

private def box27639_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_7_gram17_left.bind (run row27639Orientation.signs 17 0x21b32163635232b16381b361b2615261634121606120521060944391509140919031))).map Grid.toRows)
private def box27639_7_gram18_run0 : Option (Grid 12) := box27639_7_gram18_run0Rows.map Grid.ofRows
private theorem box27639_7_gram18_run0_eq : (box27639_7_gram17_left.bind (run row27639Orientation.signs 17 0x21b32163635232b16381b361b2615261634121606120521060944391509140919031)) = box27639_7_gram18_run0 := by decide +kernel

private theorem box27639_7_gram18_run : box27639_7_gram17_left.bind (run row27639Orientation.signs 17 0x21b32163635232b16381b361b2615261634121606120521060944391509140919031) = box27639_7_gram18_run0 :=
  box27639_7_gram18_run0_eq

def box27639_7_gram18 : Tree 12 := .close 17 0x21b32163635232b16381b361b2615261634121606120521060944391509140919031
private theorem box27639_7_gram18_checked : box27639_7_gram18.checkToFrom row27639Orientation.signs (fun _ => false) box27639_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box27639_7_gram18_run (by decide +kernel)

private def box27639_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_7_gram17_right.bind (run row27639Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27639_7_gram19_run0 : Option (Grid 12) := box27639_7_gram19_run0Rows.map Grid.ofRows
private theorem box27639_7_gram19_run0_eq : (box27639_7_gram17_right.bind (run row27639Orientation.signs 1 0x9051)) = box27639_7_gram19_run0 := by decide +kernel

private theorem box27639_7_gram19_run : box27639_7_gram17_right.bind (run row27639Orientation.signs 1 0x9051) = box27639_7_gram19_run0 :=
  box27639_7_gram19_run0_eq

def box27639_7_gram19 : Tree 12 := .close 1 0x9051
private theorem box27639_7_gram19_checked : box27639_7_gram19.checkToFrom row27639Orientation.signs (fun _ => false) box27639_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box27639_7_gram19_run (by decide +kernel)

def box27639_7_gram17 : Tree 12 := .split 3 0x321065b12160 1 9 (176606770870559) box27639_7_gram18 box27639_7_gram19
private theorem box27639_7_gram17_checked : box27639_7_gram17.checkToFrom row27639Orientation.signs (fun _ => false) box27639_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box27639_7_gram17_run box27639_7_gram17_left_eq box27639_7_gram17_right_eq box27639_7_gram18_checked box27639_7_gram19_checked

private def box27639_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_7_gram16_right.bind (run row27639Orientation.signs 1 0xb091))).map Grid.toRows)
private def box27639_7_gram20_run0 : Option (Grid 12) := box27639_7_gram20_run0Rows.map Grid.ofRows
private theorem box27639_7_gram20_run0_eq : (box27639_7_gram16_right.bind (run row27639Orientation.signs 1 0xb091)) = box27639_7_gram20_run0 := by decide +kernel

private theorem box27639_7_gram20_run : box27639_7_gram16_right.bind (run row27639Orientation.signs 1 0xb091) = box27639_7_gram20_run0 :=
  box27639_7_gram20_run0_eq

def box27639_7_gram20 : Tree 12 := .close 1 0xb091
private theorem box27639_7_gram20_checked : box27639_7_gram20.checkToFrom row27639Orientation.signs (fun _ => false) box27639_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box27639_7_gram20_run (by decide +kernel)

def box27639_7_gram16 : Tree 12 := .split 4 0x6094403143919031 1 11 (33209892034194) box27639_7_gram17 box27639_7_gram20
private theorem box27639_7_gram16_checked : box27639_7_gram16.checkToFrom row27639Orientation.signs (fun _ => false) box27639_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box27639_7_gram16_run box27639_7_gram16_left_eq box27639_7_gram16_right_eq box27639_7_gram17_checked box27639_7_gram20_checked

private def box27639_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_7_gram15_right.bind (run row27639Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27639_7_gram21_run0 : Option (Grid 12) := box27639_7_gram21_run0Rows.map Grid.ofRows
private theorem box27639_7_gram21_run0_eq : (box27639_7_gram15_right.bind (run row27639Orientation.signs 1 0x9051)) = box27639_7_gram21_run0 := by decide +kernel

private theorem box27639_7_gram21_run : box27639_7_gram15_right.bind (run row27639Orientation.signs 1 0x9051) = box27639_7_gram21_run0 :=
  box27639_7_gram21_run0_eq

def box27639_7_gram21 : Tree 12 := .close 1 0x9051
private theorem box27639_7_gram21_checked : box27639_7_gram21.checkToFrom row27639Orientation.signs (fun _ => false) box27639_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box27639_7_gram21_run (by decide +kernel)

def box27639_7_gram15 : Tree 12 := .split 0 0x0 1 9 (186652304045031) box27639_7_gram16 box27639_7_gram21
private theorem box27639_7_gram15_checked : box27639_7_gram15.checkToFrom row27639Orientation.signs (fun _ => false) box27639_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box27639_7_gram15_run box27639_7_gram15_left_eq box27639_7_gram15_right_eq box27639_7_gram16_checked box27639_7_gram21_checked

private def box27639_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_7_gram14_right.bind (run row27639Orientation.signs 1 0xb091))).map Grid.toRows)
private def box27639_7_gram22_run0 : Option (Grid 12) := box27639_7_gram22_run0Rows.map Grid.ofRows
private theorem box27639_7_gram22_run0_eq : (box27639_7_gram14_right.bind (run row27639Orientation.signs 1 0xb091)) = box27639_7_gram22_run0 := by decide +kernel

private theorem box27639_7_gram22_run : box27639_7_gram14_right.bind (run row27639Orientation.signs 1 0xb091) = box27639_7_gram22_run0 :=
  box27639_7_gram22_run0_eq

def box27639_7_gram22 : Tree 12 := .close 1 0xb091
private theorem box27639_7_gram22_checked : box27639_7_gram22.checkToFrom row27639Orientation.signs (fun _ => false) box27639_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box27639_7_gram22_run (by decide +kernel)

def box27639_7_gram14 : Tree 12 := .split 1 0x96b1 1 11 (45273182595608) box27639_7_gram15 box27639_7_gram22
private theorem box27639_7_gram14_checked : box27639_7_gram14.checkToFrom row27639Orientation.signs (fun _ => false) box27639_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box27639_7_gram14_run box27639_7_gram14_left_eq box27639_7_gram14_right_eq box27639_7_gram15_checked box27639_7_gram22_checked

def box27639_7_gram6 : Tree 12 := .split 1 0xa195 1 9 (166561237696087) box27639_7_gram7 box27639_7_gram14
private theorem box27639_7_gram6_checked : box27639_7_gram6.checkToFrom row27639Orientation.signs (fun _ => false) box27639_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27639_7_gram6_run box27639_7_gram6_left_eq box27639_7_gram6_right_eq box27639_7_gram7_checked box27639_7_gram14_checked

def box27639_7_gram0 : Tree 12 := .split 2 0x86b19140 1 9 (126379104998198) box27639_7_gram1 box27639_7_gram6
private theorem box27639_7_gram0_checked : box27639_7_gram0.checkToFrom row27639Orientation.signs (fun _ => false) box27639_7_start = true :=
  Tree.checkToFrom_split_eq box27639_7_gram0_run box27639_7_gram0_left_eq box27639_7_gram0_right_eq box27639_7_gram1_checked box27639_7_gram6_checked

def box27639_7 : CoherenceTree 12 := .box box27639_7_gram0

theorem box27639_7_checked : box27639_7.withAngles row27639Pattern row27639Orientation.signs row27639Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27639Pattern) (s := row27639Orientation.signs) (cuts := row27639Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27639_7_gram0)
    box27639_7_start_eq box27639_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
