module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30396 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30396_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30396Pattern row30396Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box30396_4_start : Option (Grid 12) := box30396_4_startRows.map Grid.ofRows
private theorem box30396_4_start_eq : (some (angleStart row30396Pattern row30396Cuts (206004498580110, 206373934487043))) = box30396_4_start := by decide +kernel

private def box30396_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_4_start.bind (run row30396Orientation.signs 8 0x6032326075b943a8a984a3847263a063))).map Grid.toRows)
private def box30396_4_gram0_run0 : Option (Grid 12) := box30396_4_gram0_run0Rows.map Grid.ofRows
private theorem box30396_4_gram0_run0_eq : (box30396_4_start.bind (run row30396Orientation.signs 8 0x6032326075b943a8a984a3847263a063)) = box30396_4_gram0_run0 := by decide +kernel

private theorem box30396_4_gram0_run : box30396_4_start.bind (run row30396Orientation.signs 8 0x6032326075b943a8a984a3847263a063) = box30396_4_gram0_run0 :=
  box30396_4_gram0_run0_eq

private def box30396_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_4_gram0_run0 0 0 0 6 (68120551173760) false).map Grid.toRows)
private def box30396_4_gram0_left : Option (Grid 12) := box30396_4_gram0_leftRows.map Grid.ofRows
private theorem box30396_4_gram0_left_eq : splitChild? row30396Orientation.signs box30396_4_gram0_run0 0 0 0 6 (68120551173760) false = box30396_4_gram0_left := by decide +kernel

private def box30396_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_4_gram0_run0 0 0 0 6 (68120551173760) true).map Grid.toRows)
private def box30396_4_gram0_right : Option (Grid 12) := box30396_4_gram0_rightRows.map Grid.ofRows
private theorem box30396_4_gram0_right_eq : splitChild? row30396Orientation.signs box30396_4_gram0_run0 0 0 0 6 (68120551173760) true = box30396_4_gram0_right := by decide +kernel

private def box30396_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_4_gram0_left.bind (run row30396Orientation.signs 8 0x43964081648080939063408190866120))).map Grid.toRows)
private def box30396_4_gram1_run0 : Option (Grid 12) := box30396_4_gram1_run0Rows.map Grid.ofRows
private theorem box30396_4_gram1_run0_eq : (box30396_4_gram0_left.bind (run row30396Orientation.signs 8 0x43964081648080939063408190866120)) = box30396_4_gram1_run0 := by decide +kernel

private theorem box30396_4_gram1_run : box30396_4_gram0_left.bind (run row30396Orientation.signs 8 0x43964081648080939063408190866120) = box30396_4_gram1_run0 :=
  box30396_4_gram1_run0_eq

private def box30396_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_4_gram1_run0 0 0 0 6 (44092329629869) false).map Grid.toRows)
private def box30396_4_gram1_left : Option (Grid 12) := box30396_4_gram1_leftRows.map Grid.ofRows
private theorem box30396_4_gram1_left_eq : splitChild? row30396Orientation.signs box30396_4_gram1_run0 0 0 0 6 (44092329629869) false = box30396_4_gram1_left := by decide +kernel

private def box30396_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_4_gram1_run0 0 0 0 6 (44092329629869) true).map Grid.toRows)
private def box30396_4_gram1_right : Option (Grid 12) := box30396_4_gram1_rightRows.map Grid.ofRows
private theorem box30396_4_gram1_right_eq : splitChild? row30396Orientation.signs box30396_4_gram1_run0 0 0 0 6 (44092329629869) true = box30396_4_gram1_right := by decide +kernel

private def box30396_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_4_gram1_left.bind (run row30396Orientation.signs 32 0xb076b673706376a1b3607160b630b3a7b69771b4978374838763ba4387a176a1a361b041b3607160763070b9b09771b5b6a4b163b0637063614376a1b041716031607130b3a771b5b163706340636143ba92a3614380a260b640b3a74396b6a4ba94a08476a3a96340636143b092a361b0416180318031606430809390634063618043606430))).map Grid.toRows)
private def box30396_4_gram2_run0 : Option (Grid 12) := box30396_4_gram2_run0Rows.map Grid.ofRows
private theorem box30396_4_gram2_run0_eq : (box30396_4_gram1_left.bind (run row30396Orientation.signs 32 0xb076b673706376a1b3607160b630b3a7b69771b4978374838763ba4387a176a1a361b041b3607160763070b9b09771b5b6a4b163b0637063614376a1b041716031607130b3a771b5b163706340636143ba92a3614380a260b640b3a74396b6a4ba94a08476a3a96340636143b092a361b0416180318031606430809390634063618043606430)) = box30396_4_gram2_run0 := by decide +kernel

private def box30396_4_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_4_gram2_run0.bind (run row30396Orientation.signs 32 0xb076b673706376a1b3607160b630b3a7b69771b4978374838763ba4387a176a1a361b041b3607160763070b9b09771b5b6a4b163b0637063614376a1b041716031607130b3a7))).map Grid.toRows)
private def box30396_4_gram2_run32 : Option (Grid 12) := box30396_4_gram2_run32Rows.map Grid.ofRows
private theorem box30396_4_gram2_run32_eq : (box30396_4_gram2_run0.bind (run row30396Orientation.signs 32 0xb076b673706376a1b3607160b630b3a7b69771b4978374838763ba4387a176a1a361b041b3607160763070b9b09771b5b6a4b163b0637063614376a1b041716031607130b3a7)) = box30396_4_gram2_run32 := by decide +kernel

private def box30396_4_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_4_gram2_run32.bind (run row30396Orientation.signs 3 0xb076b6737063))).map Grid.toRows)
private def box30396_4_gram2_run64 : Option (Grid 12) := box30396_4_gram2_run64Rows.map Grid.ofRows
private theorem box30396_4_gram2_run64_eq : (box30396_4_gram2_run32.bind (run row30396Orientation.signs 3 0xb076b6737063)) = box30396_4_gram2_run64 := by decide +kernel

private theorem box30396_4_gram2_run : box30396_4_gram1_left.bind (run row30396Orientation.signs 67 0xb076b673706376a1b3607160b630b3a7b69771b4978374838763ba4387a176a1a361b041b3607160763070b9b09771b5b6a4b163b0637063614376a1b041716031607130b3a771b5b163706340636143ba92a3614380a260b640b3a74396b6a4ba94a08476a3a96340636143b092a361b0416180318031606430809390634063618043606430) = box30396_4_gram2_run64 :=
  run_from_eq row30396Orientation.signs 32 35 0xb076b673706376a1b3607160b630b3a7b69771b4978374838763ba4387a176a1a361b041b3607160763070b9b09771b5b6a4b163b0637063614376a1b041716031607130b3a771b5b163706340636143ba92a3614380a260b640b3a74396b6a4ba94a08476a3a96340636143b092a361b0416180318031606430809390634063618043606430 box30396_4_gram2_run0_eq (run_from_eq row30396Orientation.signs 32 3 0xb076b673706376a1b3607160b630b3a7b69771b4978374838763ba4387a176a1a361b041b3607160763070b9b09771b5b6a4b163b0637063614376a1b041716031607130b3a7 box30396_4_gram2_run32_eq (box30396_4_gram2_run64_eq))

def box30396_4_gram2 : Tree 12 := .close 67 0xb076b673706376a1b3607160b630b3a7b69771b4978374838763ba4387a176a1a361b041b3607160763070b9b09771b5b6a4b163b0637063614376a1b041716031607130b3a771b5b163706340636143ba92a3614380a260b640b3a74396b6a4ba94a08476a3a96340636143b092a361b0416180318031606430809390634063618043606430
private theorem box30396_4_gram2_checked : box30396_4_gram2.checkToFrom row30396Orientation.signs (fun _ => false) box30396_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box30396_4_gram2_run (by decide +kernel)

private def box30396_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_4_gram1_right.bind (run row30396Orientation.signs 11 0x928671b5b19591806180826082938093826390633260))).map Grid.toRows)
private def box30396_4_gram3_run0 : Option (Grid 12) := box30396_4_gram3_run0Rows.map Grid.ofRows
private theorem box30396_4_gram3_run0_eq : (box30396_4_gram1_right.bind (run row30396Orientation.signs 11 0x928671b5b19591806180826082938093826390633260)) = box30396_4_gram3_run0 := by decide +kernel

private theorem box30396_4_gram3_run : box30396_4_gram1_right.bind (run row30396Orientation.signs 11 0x928671b5b19591806180826082938093826390633260) = box30396_4_gram3_run0 :=
  box30396_4_gram3_run0_eq

private def box30396_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_4_gram3_run0 0 0 0 6 (56106440401814) false).map Grid.toRows)
private def box30396_4_gram3_left : Option (Grid 12) := box30396_4_gram3_leftRows.map Grid.ofRows
private theorem box30396_4_gram3_left_eq : splitChild? row30396Orientation.signs box30396_4_gram3_run0 0 0 0 6 (56106440401814) false = box30396_4_gram3_left := by decide +kernel

private def box30396_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_4_gram3_run0 0 0 0 6 (56106440401814) true).map Grid.toRows)
private def box30396_4_gram3_right : Option (Grid 12) := box30396_4_gram3_rightRows.map Grid.ofRows
private theorem box30396_4_gram3_right_eq : splitChild? row30396Orientation.signs box30396_4_gram3_run0 0 0 0 6 (56106440401814) true = box30396_4_gram3_right := by decide +kernel

private def box30396_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_4_gram3_left.bind (run row30396Orientation.signs 25 0xa273a263726376a1a361618031807160713072b9a3b7b285b8a476a38093ba7390637063ba43b892b392a361618032603160))).map Grid.toRows)
private def box30396_4_gram4_run0 : Option (Grid 12) := box30396_4_gram4_run0Rows.map Grid.ofRows
private theorem box30396_4_gram4_run0_eq : (box30396_4_gram3_left.bind (run row30396Orientation.signs 25 0xa273a263726376a1a361618031807160713072b9a3b7b285b8a476a38093ba7390637063ba43b892b392a361618032603160)) = box30396_4_gram4_run0 := by decide +kernel

private theorem box30396_4_gram4_run : box30396_4_gram3_left.bind (run row30396Orientation.signs 25 0xa273a263726376a1a361618031807160713072b9a3b7b285b8a476a38093ba7390637063ba43b892b392a361618032603160) = box30396_4_gram4_run0 :=
  box30396_4_gram4_run0_eq

def box30396_4_gram4 : Tree 12 := .close 25 0xa273a263726376a1a361618031807160713072b9a3b7b285b8a476a38093ba7390637063ba43b892b392a361618032603160
private theorem box30396_4_gram4_checked : box30396_4_gram4.checkToFrom row30396Orientation.signs (fun _ => false) box30396_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box30396_4_gram4_run (by decide +kernel)

private def box30396_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_4_gram3_right.bind (run row30396Orientation.signs 24 0xa273a263726376a1a361618031607630713072b9a3b7b285b8a4826380637063ba43b892b392a3616180826032603160))).map Grid.toRows)
private def box30396_4_gram5_run0 : Option (Grid 12) := box30396_4_gram5_run0Rows.map Grid.ofRows
private theorem box30396_4_gram5_run0_eq : (box30396_4_gram3_right.bind (run row30396Orientation.signs 24 0xa273a263726376a1a361618031607630713072b9a3b7b285b8a4826380637063ba43b892b392a3616180826032603160)) = box30396_4_gram5_run0 := by decide +kernel

private theorem box30396_4_gram5_run : box30396_4_gram3_right.bind (run row30396Orientation.signs 24 0xa273a263726376a1a361618031607630713072b9a3b7b285b8a4826380637063ba43b892b392a3616180826032603160) = box30396_4_gram5_run0 :=
  box30396_4_gram5_run0_eq

def box30396_4_gram5 : Tree 12 := .close 24 0xa273a263726376a1a361618031607630713072b9a3b7b285b8a4826380637063ba43b892b392a3616180826032603160
private theorem box30396_4_gram5_checked : box30396_4_gram5.checkToFrom row30396Orientation.signs (fun _ => false) box30396_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box30396_4_gram5_run (by decide +kernel)

def box30396_4_gram3 : Tree 12 := .split 11 0x928671b5b19591806180826082938093826390633260 0 6 (56106440401814) box30396_4_gram4 box30396_4_gram5
private theorem box30396_4_gram3_checked : box30396_4_gram3.checkToFrom row30396Orientation.signs (fun _ => false) box30396_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box30396_4_gram3_run box30396_4_gram3_left_eq box30396_4_gram3_right_eq box30396_4_gram4_checked box30396_4_gram5_checked

def box30396_4_gram1 : Tree 12 := .split 8 0x43964081648080939063408190866120 0 6 (44092329629869) box30396_4_gram2 box30396_4_gram3
private theorem box30396_4_gram1_checked : box30396_4_gram1.checkToFrom row30396Orientation.signs (fun _ => false) box30396_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box30396_4_gram1_run box30396_4_gram1_left_eq box30396_4_gram1_right_eq box30396_4_gram2_checked box30396_4_gram3_checked

private def box30396_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_4_gram0_right.bind (run row30396Orientation.signs 12 0x928621868263603261803260612072b98293806360323260))).map Grid.toRows)
private def box30396_4_gram6_run0 : Option (Grid 12) := box30396_4_gram6_run0Rows.map Grid.ofRows
private theorem box30396_4_gram6_run0_eq : (box30396_4_gram0_right.bind (run row30396Orientation.signs 12 0x928621868263603261803260612072b98293806360323260)) = box30396_4_gram6_run0 := by decide +kernel

private theorem box30396_4_gram6_run : box30396_4_gram0_right.bind (run row30396Orientation.signs 12 0x928621868263603261803260612072b98293806360323260) = box30396_4_gram6_run0 :=
  box30396_4_gram6_run0_eq

private def box30396_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_4_gram6_run0 0 0 0 6 (86313433340016) false).map Grid.toRows)
private def box30396_4_gram6_left : Option (Grid 12) := box30396_4_gram6_leftRows.map Grid.ofRows
private theorem box30396_4_gram6_left_eq : splitChild? row30396Orientation.signs box30396_4_gram6_run0 0 0 0 6 (86313433340016) false = box30396_4_gram6_left := by decide +kernel

private def box30396_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_4_gram6_run0 0 0 0 6 (86313433340016) true).map Grid.toRows)
private def box30396_4_gram6_right : Option (Grid 12) := box30396_4_gram6_rightRows.map Grid.ofRows
private theorem box30396_4_gram6_right_eq : splitChild? row30396Orientation.signs box30396_4_gram6_run0 0 0 0 6 (86313433340016) true = box30396_4_gram6_right := by decide +kernel

private def box30396_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_4_gram6_left.bind (run row30396Orientation.signs 31 0xa273a2637263a372a36276a172b9b295a273a2637263713276a1a3616180713072b9a3b7928682638063ba43b39271327032a36132603160216076306120))).map Grid.toRows)
private def box30396_4_gram7_run0 : Option (Grid 12) := box30396_4_gram7_run0Rows.map Grid.ofRows
private theorem box30396_4_gram7_run0_eq : (box30396_4_gram6_left.bind (run row30396Orientation.signs 31 0xa273a2637263a372a36276a172b9b295a273a2637263713276a1a3616180713072b9a3b7928682638063ba43b39271327032a36132603160216076306120)) = box30396_4_gram7_run0 := by decide +kernel

private theorem box30396_4_gram7_run : box30396_4_gram6_left.bind (run row30396Orientation.signs 31 0xa273a2637263a372a36276a172b9b295a273a2637263713276a1a3616180713072b9a3b7928682638063ba43b39271327032a36132603160216076306120) = box30396_4_gram7_run0 :=
  box30396_4_gram7_run0_eq

def box30396_4_gram7 : Tree 12 := .close 31 0xa273a2637263a372a36276a172b9b295a273a2637263713276a1a3616180713072b9a3b7928682638063ba43b39271327032a36132603160216076306120
private theorem box30396_4_gram7_checked : box30396_4_gram7.checkToFrom row30396Orientation.signs (fun _ => false) box30396_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box30396_4_gram7_run (by decide +kernel)

private def box30396_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_4_gram6_right.bind (run row30396Orientation.signs 22 0xb2737263b39276a1618032607130612031209286218682638063763271327032603261803260316021606120))).map Grid.toRows)
private def box30396_4_gram8_run0 : Option (Grid 12) := box30396_4_gram8_run0Rows.map Grid.ofRows
private theorem box30396_4_gram8_run0_eq : (box30396_4_gram6_right.bind (run row30396Orientation.signs 22 0xb2737263b39276a1618032607130612031209286218682638063763271327032603261803260316021606120)) = box30396_4_gram8_run0 := by decide +kernel

private theorem box30396_4_gram8_run : box30396_4_gram6_right.bind (run row30396Orientation.signs 22 0xb2737263b39276a1618032607130612031209286218682638063763271327032603261803260316021606120) = box30396_4_gram8_run0 :=
  box30396_4_gram8_run0_eq

def box30396_4_gram8 : Tree 12 := .close 22 0xb2737263b39276a1618032607130612031209286218682638063763271327032603261803260316021606120
private theorem box30396_4_gram8_checked : box30396_4_gram8.checkToFrom row30396Orientation.signs (fun _ => false) box30396_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box30396_4_gram8_run (by decide +kernel)

def box30396_4_gram6 : Tree 12 := .split 12 0x928621868263603261803260612072b98293806360323260 0 6 (86313433340016) box30396_4_gram7 box30396_4_gram8
private theorem box30396_4_gram6_checked : box30396_4_gram6.checkToFrom row30396Orientation.signs (fun _ => false) box30396_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box30396_4_gram6_run box30396_4_gram6_left_eq box30396_4_gram6_right_eq box30396_4_gram7_checked box30396_4_gram8_checked

def box30396_4_gram0 : Tree 12 := .split 8 0x6032326075b943a8a984a3847263a063 0 6 (68120551173760) box30396_4_gram1 box30396_4_gram6
private theorem box30396_4_gram0_checked : box30396_4_gram0.checkToFrom row30396Orientation.signs (fun _ => false) box30396_4_start = true :=
  Tree.checkToFrom_split_eq box30396_4_gram0_run box30396_4_gram0_left_eq box30396_4_gram0_right_eq box30396_4_gram1_checked box30396_4_gram6_checked

def box30396_4 : CoherenceTree 12 := .box box30396_4_gram0

theorem box30396_4_checked : box30396_4.withAngles row30396Pattern row30396Orientation.signs row30396Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30396Pattern) (s := row30396Orientation.signs) (cuts := row30396Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box30396_4_gram0)
    box30396_4_start_eq box30396_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
