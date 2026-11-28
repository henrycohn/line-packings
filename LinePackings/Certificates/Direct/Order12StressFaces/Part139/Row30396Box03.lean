module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30396 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30396_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30396Pattern row30396Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box30396_3_start : Option (Grid 12) := box30396_3_startRows.map Grid.ofRows
private theorem box30396_3_start_eq : (some (angleStart row30396Pattern row30396Cuts (205635062673177, 206004498580110))) = box30396_3_start := by decide +kernel

private def box30396_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_3_start.bind (run row30396Orientation.signs 8 0x6032326075b943a8a984a3847263a063))).map Grid.toRows)
private def box30396_3_gram0_run0 : Option (Grid 12) := box30396_3_gram0_run0Rows.map Grid.ofRows
private theorem box30396_3_gram0_run0_eq : (box30396_3_start.bind (run row30396Orientation.signs 8 0x6032326075b943a8a984a3847263a063)) = box30396_3_gram0_run0 := by decide +kernel

private theorem box30396_3_gram0_run : box30396_3_start.bind (run row30396Orientation.signs 8 0x6032326075b943a8a984a3847263a063) = box30396_3_gram0_run0 :=
  box30396_3_gram0_run0_eq

private def box30396_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_3_gram0_run0 0 0 0 6 (67779508845100) false).map Grid.toRows)
private def box30396_3_gram0_left : Option (Grid 12) := box30396_3_gram0_leftRows.map Grid.ofRows
private theorem box30396_3_gram0_left_eq : splitChild? row30396Orientation.signs box30396_3_gram0_run0 0 0 0 6 (67779508845100) false = box30396_3_gram0_left := by decide +kernel

private def box30396_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_3_gram0_run0 0 0 0 6 (67779508845100) true).map Grid.toRows)
private def box30396_3_gram0_right : Option (Grid 12) := box30396_3_gram0_rightRows.map Grid.ofRows
private theorem box30396_3_gram0_right_eq : splitChild? row30396Orientation.signs box30396_3_gram0_run0 0 0 0 6 (67779508845100) true = box30396_3_gram0_right := by decide +kernel

private def box30396_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_3_gram0_left.bind (run row30396Orientation.signs 10 0x4396408131906480809390634081618090866120))).map Grid.toRows)
private def box30396_3_gram1_run0 : Option (Grid 12) := box30396_3_gram1_run0Rows.map Grid.ofRows
private theorem box30396_3_gram1_run0_eq : (box30396_3_gram0_left.bind (run row30396Orientation.signs 10 0x4396408131906480809390634081618090866120)) = box30396_3_gram1_run0 := by decide +kernel

private theorem box30396_3_gram1_run : box30396_3_gram0_left.bind (run row30396Orientation.signs 10 0x4396408131906480809390634081618090866120) = box30396_3_gram1_run0 :=
  box30396_3_gram1_run0_eq

private def box30396_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_3_gram1_run0 0 0 0 6 (43381531541393) false).map Grid.toRows)
private def box30396_3_gram1_left : Option (Grid 12) := box30396_3_gram1_leftRows.map Grid.ofRows
private theorem box30396_3_gram1_left_eq : splitChild? row30396Orientation.signs box30396_3_gram1_run0 0 0 0 6 (43381531541393) false = box30396_3_gram1_left := by decide +kernel

private def box30396_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_3_gram1_run0 0 0 0 6 (43381531541393) true).map Grid.toRows)
private def box30396_3_gram1_right : Option (Grid 12) := box30396_3_gram1_rightRows.map Grid.ofRows
private theorem box30396_3_gram1_right_eq : splitChild? row30396Orientation.signs box30396_3_gram1_run0 0 0 0 6 (43381531541393) true = box30396_3_gram1_right := by decide +kernel

private def box30396_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_3_gram1_left.bind (run row30396Orientation.signs 32 0xb670b630763070b9b3a7b6a4ba73b0637063ba9276a1a361b041b360716031607130b3a771b5b6a4a963b16370636143ba92a361b0413160b3a7b195b6a476a3a96340636143ba92b092a3614380918061803180a260316091406430a0848093a96390634063a361618043603160))).map Grid.toRows)
private def box30396_3_gram2_run0 : Option (Grid 12) := box30396_3_gram2_run0Rows.map Grid.ofRows
private theorem box30396_3_gram2_run0_eq : (box30396_3_gram1_left.bind (run row30396Orientation.signs 32 0xb670b630763070b9b3a7b6a4ba73b0637063ba9276a1a361b041b360716031607130b3a771b5b6a4a963b16370636143ba92a361b0413160b3a7b195b6a476a3a96340636143ba92b092a3614380918061803180a260316091406430a0848093a96390634063a361618043603160)) = box30396_3_gram2_run0 := by decide +kernel

private def box30396_3_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_3_gram2_run0.bind (run row30396Orientation.signs 23 0xb670b630763070b9b3a7b6a4ba73b0637063ba9276a1a361b041b360716031607130b3a771b5b6a4a963b1637063))).map Grid.toRows)
private def box30396_3_gram2_run32 : Option (Grid 12) := box30396_3_gram2_run32Rows.map Grid.ofRows
private theorem box30396_3_gram2_run32_eq : (box30396_3_gram2_run0.bind (run row30396Orientation.signs 23 0xb670b630763070b9b3a7b6a4ba73b0637063ba9276a1a361b041b360716031607130b3a771b5b6a4a963b1637063)) = box30396_3_gram2_run32 := by decide +kernel

private theorem box30396_3_gram2_run : box30396_3_gram1_left.bind (run row30396Orientation.signs 55 0xb670b630763070b9b3a7b6a4ba73b0637063ba9276a1a361b041b360716031607130b3a771b5b6a4a963b16370636143ba92a361b0413160b3a7b195b6a476a3a96340636143ba92b092a3614380918061803180a260316091406430a0848093a96390634063a361618043603160) = box30396_3_gram2_run32 :=
  run_from_eq row30396Orientation.signs 32 23 0xb670b630763070b9b3a7b6a4ba73b0637063ba9276a1a361b041b360716031607130b3a771b5b6a4a963b16370636143ba92a361b0413160b3a7b195b6a476a3a96340636143ba92b092a3614380918061803180a260316091406430a0848093a96390634063a361618043603160 box30396_3_gram2_run0_eq (box30396_3_gram2_run32_eq)

def box30396_3_gram2 : Tree 12 := .close 55 0xb670b630763070b9b3a7b6a4ba73b0637063ba9276a1a361b041b360716031607130b3a771b5b6a4a963b16370636143ba92a361b0413160b3a7b195b6a476a3a96340636143ba92b092a3614380918061803180a260316091406430a0848093a96390634063a361618043603160
private theorem box30396_3_gram2_checked : box30396_3_gram2.checkToFrom row30396Orientation.signs (fun _ => false) box30396_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box30396_3_gram2_run (by decide +kernel)

private def box30396_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_3_gram1_right.bind (run row30396Orientation.signs 32 0x632032a7a273a263726372b9a3b7b285b8a476a3ba32a3b7b3a7b295ba73a263ba43b892b392a3613160a3b7b3a792868263ba43b392a3616180316092868293809392638263906361803260))).map Grid.toRows)
private def box30396_3_gram3_run0 : Option (Grid 12) := box30396_3_gram3_run0Rows.map Grid.ofRows
private theorem box30396_3_gram3_run0_eq : (box30396_3_gram1_right.bind (run row30396Orientation.signs 32 0x632032a7a273a263726372b9a3b7b285b8a476a3ba32a3b7b3a7b295ba73a263ba43b892b392a3613160a3b7b3a792868263ba43b392a3616180316092868293809392638263906361803260)) = box30396_3_gram3_run0 := by decide +kernel

private def box30396_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_3_gram3_run0.bind (run row30396Orientation.signs 6 0x632032a7a273a263726372b9))).map Grid.toRows)
private def box30396_3_gram3_run32 : Option (Grid 12) := box30396_3_gram3_run32Rows.map Grid.ofRows
private theorem box30396_3_gram3_run32_eq : (box30396_3_gram3_run0.bind (run row30396Orientation.signs 6 0x632032a7a273a263726372b9)) = box30396_3_gram3_run32 := by decide +kernel

private theorem box30396_3_gram3_run : box30396_3_gram1_right.bind (run row30396Orientation.signs 38 0x632032a7a273a263726372b9a3b7b285b8a476a3ba32a3b7b3a7b295ba73a263ba43b892b392a3613160a3b7b3a792868263ba43b392a3616180316092868293809392638263906361803260) = box30396_3_gram3_run32 :=
  run_from_eq row30396Orientation.signs 32 6 0x632032a7a273a263726372b9a3b7b285b8a476a3ba32a3b7b3a7b295ba73a263ba43b892b392a3613160a3b7b3a792868263ba43b392a3616180316092868293809392638263906361803260 box30396_3_gram3_run0_eq (box30396_3_gram3_run32_eq)

def box30396_3_gram3 : Tree 12 := .close 38 0x632032a7a273a263726372b9a3b7b285b8a476a3ba32a3b7b3a7b295ba73a263ba43b892b392a3613160a3b7b3a792868263ba43b392a3616180316092868293809392638263906361803260
private theorem box30396_3_gram3_checked : box30396_3_gram3.checkToFrom row30396Orientation.signs (fun _ => false) box30396_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box30396_3_gram3_run (by decide +kernel)

def box30396_3_gram1 : Tree 12 := .split 10 0x4396408131906480809390634081618090866120 0 6 (43381531541393) box30396_3_gram2 box30396_3_gram3
private theorem box30396_3_gram1_checked : box30396_3_gram1.checkToFrom row30396Orientation.signs (fun _ => false) box30396_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box30396_3_gram1_run box30396_3_gram1_left_eq box30396_3_gram1_right_eq box30396_3_gram2_checked box30396_3_gram3_checked

private def box30396_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_3_gram0_right.bind (run row30396Orientation.signs 12 0x928621868263326061202186729582936032618032606120))).map Grid.toRows)
private def box30396_3_gram4_run0 : Option (Grid 12) := box30396_3_gram4_run0Rows.map Grid.ofRows
private theorem box30396_3_gram4_run0_eq : (box30396_3_gram0_right.bind (run row30396Orientation.signs 12 0x928621868263326061202186729582936032618032606120)) = box30396_3_gram4_run0 := by decide +kernel

private theorem box30396_3_gram4_run : box30396_3_gram0_right.bind (run row30396Orientation.signs 12 0x928621868263326061202186729582936032618032606120) = box30396_3_gram4_run0 :=
  box30396_3_gram4_run0_eq

private def box30396_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_3_gram4_run0 0 0 0 6 (86422953186425) false).map Grid.toRows)
private def box30396_3_gram4_left : Option (Grid 12) := box30396_3_gram4_leftRows.map Grid.ofRows
private theorem box30396_3_gram4_left_eq : splitChild? row30396Orientation.signs box30396_3_gram4_run0 0 0 0 6 (86422953186425) false = box30396_3_gram4_left := by decide +kernel

private def box30396_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_3_gram4_run0 0 0 0 6 (86422953186425) true).map Grid.toRows)
private def box30396_3_gram4_right : Option (Grid 12) := box30396_3_gram4_rightRows.map Grid.ofRows
private theorem box30396_3_gram4_right_eq : splitChild? row30396Orientation.signs box30396_3_gram4_run0 0 0 0 6 (86422953186425) true = box30396_3_gram4_right := by decide +kernel

private def box30396_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_3_gram4_left.bind (run row30396Orientation.signs 26 0x632032a7a273a263726376a1a3616180713072b9a3b79286b295926382638063ba43b39271327032a36132603160216076306120))).map Grid.toRows)
private def box30396_3_gram5_run0 : Option (Grid 12) := box30396_3_gram5_run0Rows.map Grid.ofRows
private theorem box30396_3_gram5_run0_eq : (box30396_3_gram4_left.bind (run row30396Orientation.signs 26 0x632032a7a273a263726376a1a3616180713072b9a3b79286b295926382638063ba43b39271327032a36132603160216076306120)) = box30396_3_gram5_run0 := by decide +kernel

private theorem box30396_3_gram5_run : box30396_3_gram4_left.bind (run row30396Orientation.signs 26 0x632032a7a273a263726376a1a3616180713072b9a3b79286b295926382638063ba43b39271327032a36132603160216076306120) = box30396_3_gram5_run0 :=
  box30396_3_gram5_run0_eq

def box30396_3_gram5 : Tree 12 := .close 26 0x632032a7a273a263726376a1a3616180713072b9a3b79286b295926382638063ba43b39271327032a36132603160216076306120
private theorem box30396_3_gram5_checked : box30396_3_gram5.checkToFrom row30396Orientation.signs (fun _ => false) box30396_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box30396_3_gram5_run (by decide +kernel)

private def box30396_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_3_gram4_right.bind (run row30396Orientation.signs 22 0xb2737263b39276a1618032607130612031209286218682638063706371326032618032603160216076306120))).map Grid.toRows)
private def box30396_3_gram6_run0 : Option (Grid 12) := box30396_3_gram6_run0Rows.map Grid.ofRows
private theorem box30396_3_gram6_run0_eq : (box30396_3_gram4_right.bind (run row30396Orientation.signs 22 0xb2737263b39276a1618032607130612031209286218682638063706371326032618032603160216076306120)) = box30396_3_gram6_run0 := by decide +kernel

private theorem box30396_3_gram6_run : box30396_3_gram4_right.bind (run row30396Orientation.signs 22 0xb2737263b39276a1618032607130612031209286218682638063706371326032618032603160216076306120) = box30396_3_gram6_run0 :=
  box30396_3_gram6_run0_eq

def box30396_3_gram6 : Tree 12 := .close 22 0xb2737263b39276a1618032607130612031209286218682638063706371326032618032603160216076306120
private theorem box30396_3_gram6_checked : box30396_3_gram6.checkToFrom row30396Orientation.signs (fun _ => false) box30396_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box30396_3_gram6_run (by decide +kernel)

def box30396_3_gram4 : Tree 12 := .split 12 0x928621868263326061202186729582936032618032606120 0 6 (86422953186425) box30396_3_gram5 box30396_3_gram6
private theorem box30396_3_gram4_checked : box30396_3_gram4.checkToFrom row30396Orientation.signs (fun _ => false) box30396_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box30396_3_gram4_run box30396_3_gram4_left_eq box30396_3_gram4_right_eq box30396_3_gram5_checked box30396_3_gram6_checked

def box30396_3_gram0 : Tree 12 := .split 8 0x6032326075b943a8a984a3847263a063 0 6 (67779508845100) box30396_3_gram1 box30396_3_gram4
private theorem box30396_3_gram0_checked : box30396_3_gram0.checkToFrom row30396Orientation.signs (fun _ => false) box30396_3_start = true :=
  Tree.checkToFrom_split_eq box30396_3_gram0_run box30396_3_gram0_left_eq box30396_3_gram0_right_eq box30396_3_gram1_checked box30396_3_gram4_checked

def box30396_3 : CoherenceTree 12 := .box box30396_3_gram0

theorem box30396_3_checked : box30396_3.withAngles row30396Pattern row30396Orientation.signs row30396Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30396Pattern) (s := row30396Orientation.signs) (cuts := row30396Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box30396_3_gram0)
    box30396_3_start_eq box30396_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
