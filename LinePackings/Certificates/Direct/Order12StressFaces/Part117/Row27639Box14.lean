module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27639 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27639_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27639Pattern row27639Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box27639_14_start : Option (Grid 12) := box27639_14_startRows.map Grid.ofRows
private theorem box27639_14_start_eq : (some (angleStart row27639Pattern row27639Cuts (208959985835573, 209329421742506))) = box27639_14_start := by decide +kernel

private def box27639_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_14_start.bind (run row27639Orientation.signs 2 0x86b19140))).map Grid.toRows)
private def box27639_14_gram0_run0 : Option (Grid 12) := box27639_14_gram0_run0Rows.map Grid.ofRows
private theorem box27639_14_gram0_run0_eq : (box27639_14_start.bind (run row27639Orientation.signs 2 0x86b19140)) = box27639_14_gram0_run0 := by decide +kernel

private theorem box27639_14_gram0_run : box27639_14_start.bind (run row27639Orientation.signs 2 0x86b19140) = box27639_14_gram0_run0 :=
  box27639_14_gram0_run0_eq

private def box27639_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_14_gram0_run0 0 0 1 9 (126587037229733) false).map Grid.toRows)
private def box27639_14_gram0_left : Option (Grid 12) := box27639_14_gram0_leftRows.map Grid.ofRows
private theorem box27639_14_gram0_left_eq : splitChild? row27639Orientation.signs box27639_14_gram0_run0 0 0 1 9 (126587037229733) false = box27639_14_gram0_left := by decide +kernel

private def box27639_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_14_gram0_run0 0 0 1 9 (126587037229733) true).map Grid.toRows)
private def box27639_14_gram0_right : Option (Grid 12) := box27639_14_gram0_rightRows.map Grid.ofRows
private theorem box27639_14_gram0_right_eq : splitChild? row27639Orientation.signs box27639_14_gram0_run0 0 0 1 9 (126587037229733) true = box27639_14_gram0_right := by decide +kernel

private def box27639_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_14_gram0_left.bind (run row27639Orientation.signs 1 0x9681))).map Grid.toRows)
private def box27639_14_gram1_run0 : Option (Grid 12) := box27639_14_gram1_run0Rows.map Grid.ofRows
private theorem box27639_14_gram1_run0_eq : (box27639_14_gram0_left.bind (run row27639Orientation.signs 1 0x9681)) = box27639_14_gram1_run0 := by decide +kernel

private theorem box27639_14_gram1_run : box27639_14_gram0_left.bind (run row27639Orientation.signs 1 0x9681) = box27639_14_gram1_run0 :=
  box27639_14_gram1_run0_eq

private def box27639_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_14_gram1_run0 0 0 1 9 (88989532615157) false).map Grid.toRows)
private def box27639_14_gram1_left : Option (Grid 12) := box27639_14_gram1_leftRows.map Grid.ofRows
private theorem box27639_14_gram1_left_eq : splitChild? row27639Orientation.signs box27639_14_gram1_run0 0 0 1 9 (88989532615157) false = box27639_14_gram1_left := by decide +kernel

private def box27639_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_14_gram1_run0 0 0 1 9 (88989532615157) true).map Grid.toRows)
private def box27639_14_gram1_right : Option (Grid 12) := box27639_14_gram1_rightRows.map Grid.ofRows
private theorem box27639_14_gram1_right_eq : splitChild? row27639Orientation.signs box27639_14_gram1_run0 0 0 1 9 (88989532615157) true = box27639_14_gram1_right := by decide +kernel

private def box27639_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_14_gram1_left.bind (run row27639Orientation.signs 10 0x943143b9b486b386639484938691439196819861))).map Grid.toRows)
private def box27639_14_gram2_run0 : Option (Grid 12) := box27639_14_gram2_run0Rows.map Grid.ofRows
private theorem box27639_14_gram2_run0_eq : (box27639_14_gram1_left.bind (run row27639Orientation.signs 10 0x943143b9b486b386639484938691439196819861)) = box27639_14_gram2_run0 := by decide +kernel

private theorem box27639_14_gram2_run : box27639_14_gram1_left.bind (run row27639Orientation.signs 10 0x943143b9b486b386639484938691439196819861) = box27639_14_gram2_run0 :=
  box27639_14_gram2_run0_eq

def box27639_14_gram2 : Tree 12 := .close 10 0x943143b9b486b386639484938691439196819861
private theorem box27639_14_gram2_checked : box27639_14_gram2.checkToFrom row27639Orientation.signs (fun _ => false) box27639_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box27639_14_gram2_run (by decide +kernel)

private def box27639_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_14_gram1_right.bind (run row27639Orientation.signs 8 0x61948193968198618193439198619031))).map Grid.toRows)
private def box27639_14_gram3_run0 : Option (Grid 12) := box27639_14_gram3_run0Rows.map Grid.ofRows
private theorem box27639_14_gram3_run0_eq : (box27639_14_gram1_right.bind (run row27639Orientation.signs 8 0x61948193968198618193439198619031)) = box27639_14_gram3_run0 := by decide +kernel

private theorem box27639_14_gram3_run : box27639_14_gram1_right.bind (run row27639Orientation.signs 8 0x61948193968198618193439198619031) = box27639_14_gram3_run0 :=
  box27639_14_gram3_run0_eq

private def box27639_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_14_gram3_run0 0 0 1 11 (55868810581344) false).map Grid.toRows)
private def box27639_14_gram3_left : Option (Grid 12) := box27639_14_gram3_leftRows.map Grid.ofRows
private theorem box27639_14_gram3_left_eq : splitChild? row27639Orientation.signs box27639_14_gram3_run0 0 0 1 11 (55868810581344) false = box27639_14_gram3_left := by decide +kernel

private def box27639_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_14_gram3_run0 0 0 1 11 (55868810581344) true).map Grid.toRows)
private def box27639_14_gram3_right : Option (Grid 12) := box27639_14_gram3_rightRows.map Grid.ofRows
private theorem box27639_14_gram3_right_eq : splitChild? row27639Orientation.signs box27639_14_gram3_run0 0 0 1 11 (55868810581344) true = box27639_14_gram3_right := by decide +kernel

private def box27639_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_14_gram3_left.bind (run row27639Orientation.signs 3 0x918698b196b1))).map Grid.toRows)
private def box27639_14_gram4_run0 : Option (Grid 12) := box27639_14_gram4_run0Rows.map Grid.ofRows
private theorem box27639_14_gram4_run0_eq : (box27639_14_gram3_left.bind (run row27639Orientation.signs 3 0x918698b196b1)) = box27639_14_gram4_run0 := by decide +kernel

private theorem box27639_14_gram4_run : box27639_14_gram3_left.bind (run row27639Orientation.signs 3 0x918698b196b1) = box27639_14_gram4_run0 :=
  box27639_14_gram4_run0_eq

def box27639_14_gram4 : Tree 12 := .close 3 0x918698b196b1
private theorem box27639_14_gram4_checked : box27639_14_gram4.checkToFrom row27639Orientation.signs (fun _ => false) box27639_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box27639_14_gram4_run (by decide +kernel)

private def box27639_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_14_gram3_right.bind (run row27639Orientation.signs 32 0xb6939683b392b26192613261923163212130321063b961988196b386b1869186968198613261632121303210b3986398619881969186986132612130321063986198819698613261219096b86398619898b692b68196918663949861b261219096b8619898b692b681b6b286b18686b196819861b2612160))).map Grid.toRows)
private def box27639_14_gram5_run0 : Option (Grid 12) := box27639_14_gram5_run0Rows.map Grid.ofRows
private theorem box27639_14_gram5_run0_eq : (box27639_14_gram3_right.bind (run row27639Orientation.signs 32 0xb6939683b392b26192613261923163212130321063b961988196b386b1869186968198613261632121303210b3986398619881969186986132612130321063986198819698613261219096b86398619898b692b68196918663949861b261219096b8619898b692b681b6b286b18686b196819861b2612160)) = box27639_14_gram5_run0 := by decide +kernel

private def box27639_14_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_14_gram5_run0.bind (run row27639Orientation.signs 28 0xb6939683b392b26192613261923163212130321063b961988196b386b1869186968198613261632121303210b39863986198819691869861))).map Grid.toRows)
private def box27639_14_gram5_run32 : Option (Grid 12) := box27639_14_gram5_run32Rows.map Grid.ofRows
private theorem box27639_14_gram5_run32_eq : (box27639_14_gram5_run0.bind (run row27639Orientation.signs 28 0xb6939683b392b26192613261923163212130321063b961988196b386b1869186968198613261632121303210b39863986198819691869861)) = box27639_14_gram5_run32 := by decide +kernel

private theorem box27639_14_gram5_run : box27639_14_gram3_right.bind (run row27639Orientation.signs 60 0xb6939683b392b26192613261923163212130321063b961988196b386b1869186968198613261632121303210b3986398619881969186986132612130321063986198819698613261219096b86398619898b692b68196918663949861b261219096b8619898b692b681b6b286b18686b196819861b2612160) = box27639_14_gram5_run32 :=
  run_from_eq row27639Orientation.signs 32 28 0xb6939683b392b26192613261923163212130321063b961988196b386b1869186968198613261632121303210b3986398619881969186986132612130321063986198819698613261219096b86398619898b692b68196918663949861b261219096b8619898b692b681b6b286b18686b196819861b2612160 box27639_14_gram5_run0_eq (box27639_14_gram5_run32_eq)

def box27639_14_gram5 : Tree 12 := .close 60 0xb6939683b392b26192613261923163212130321063b961988196b386b1869186968198613261632121303210b3986398619881969186986132612130321063986198819698613261219096b86398619898b692b68196918663949861b261219096b8619898b692b681b6b286b18686b196819861b2612160
private theorem box27639_14_gram5_checked : box27639_14_gram5.checkToFrom row27639Orientation.signs (fun _ => false) box27639_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box27639_14_gram5_run (by decide +kernel)

def box27639_14_gram3 : Tree 12 := .split 8 0x61948193968198618193439198619031 1 11 (55868810581344) box27639_14_gram4 box27639_14_gram5
private theorem box27639_14_gram3_checked : box27639_14_gram3.checkToFrom row27639Orientation.signs (fun _ => false) box27639_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box27639_14_gram3_run box27639_14_gram3_left_eq box27639_14_gram3_right_eq box27639_14_gram4_checked box27639_14_gram5_checked

def box27639_14_gram1 : Tree 12 := .split 1 0x9681 1 9 (88989532615157) box27639_14_gram2 box27639_14_gram3
private theorem box27639_14_gram1_checked : box27639_14_gram1.checkToFrom row27639Orientation.signs (fun _ => false) box27639_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27639_14_gram1_run box27639_14_gram1_left_eq box27639_14_gram1_right_eq box27639_14_gram2_checked box27639_14_gram3_checked

private def box27639_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_14_gram0_right.bind (run row27639Orientation.signs 1 0xa195))).map Grid.toRows)
private def box27639_14_gram6_run0 : Option (Grid 12) := box27639_14_gram6_run0Rows.map Grid.ofRows
private theorem box27639_14_gram6_run0_eq : (box27639_14_gram0_right.bind (run row27639Orientation.signs 1 0xa195)) = box27639_14_gram6_run0 := by decide +kernel

private theorem box27639_14_gram6_run : box27639_14_gram0_right.bind (run row27639Orientation.signs 1 0xa195) = box27639_14_gram6_run0 :=
  box27639_14_gram6_run0_eq

private def box27639_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_14_gram6_run0 0 0 1 9 (164184541844309) false).map Grid.toRows)
private def box27639_14_gram6_left : Option (Grid 12) := box27639_14_gram6_leftRows.map Grid.ofRows
private theorem box27639_14_gram6_left_eq : splitChild? row27639Orientation.signs box27639_14_gram6_run0 0 0 1 9 (164184541844309) false = box27639_14_gram6_left := by decide +kernel

private def box27639_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_14_gram6_run0 0 0 1 9 (164184541844309) true).map Grid.toRows)
private def box27639_14_gram6_right : Option (Grid 12) := box27639_14_gram6_rightRows.map Grid.ofRows
private theorem box27639_14_gram6_right_eq : splitChild? row27639Orientation.signs box27639_14_gram6_run0 0 0 1 9 (164184541844309) true = box27639_14_gram6_right := by decide +kernel

private def box27639_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_14_gram6_left.bind (run row27639Orientation.signs 8 0x32106081216060948193986196819031))).map Grid.toRows)
private def box27639_14_gram7_run0 : Option (Grid 12) := box27639_14_gram7_run0Rows.map Grid.ofRows
private theorem box27639_14_gram7_run0_eq : (box27639_14_gram6_left.bind (run row27639Orientation.signs 8 0x32106081216060948193986196819031)) = box27639_14_gram7_run0 := by decide +kernel

private theorem box27639_14_gram7_run : box27639_14_gram6_left.bind (run row27639Orientation.signs 8 0x32106081216060948193986196819031) = box27639_14_gram7_run0 :=
  box27639_14_gram7_run0_eq

private def box27639_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_14_gram7_run0 0 0 1 11 (55380839834576) false).map Grid.toRows)
private def box27639_14_gram7_left : Option (Grid 12) := box27639_14_gram7_leftRows.map Grid.ofRows
private theorem box27639_14_gram7_left_eq : splitChild? row27639Orientation.signs box27639_14_gram7_run0 0 0 1 11 (55380839834576) false = box27639_14_gram7_left := by decide +kernel

private def box27639_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_14_gram7_run0 0 0 1 11 (55380839834576) true).map Grid.toRows)
private def box27639_14_gram7_right : Option (Grid 12) := box27639_14_gram7_rightRows.map Grid.ofRows
private theorem box27639_14_gram7_right_eq : splitChild? row27639Orientation.signs box27639_14_gram7_run0 0 0 1 11 (55380839834576) true = box27639_14_gram7_right := by decide +kernel

private def box27639_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_14_gram7_left.bind (run row27639Orientation.signs 2 0xa0515061))).map Grid.toRows)
private def box27639_14_gram8_run0 : Option (Grid 12) := box27639_14_gram8_run0Rows.map Grid.ofRows
private theorem box27639_14_gram8_run0_eq : (box27639_14_gram7_left.bind (run row27639Orientation.signs 2 0xa0515061)) = box27639_14_gram8_run0 := by decide +kernel

private theorem box27639_14_gram8_run : box27639_14_gram7_left.bind (run row27639Orientation.signs 2 0xa0515061) = box27639_14_gram8_run0 :=
  box27639_14_gram8_run0_eq

private def box27639_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_14_gram8_run0 0 0 1 9 (145385789537021) false).map Grid.toRows)
private def box27639_14_gram8_left : Option (Grid 12) := box27639_14_gram8_leftRows.map Grid.ofRows
private theorem box27639_14_gram8_left_eq : splitChild? row27639Orientation.signs box27639_14_gram8_run0 0 0 1 9 (145385789537021) false = box27639_14_gram8_left := by decide +kernel

private def box27639_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_14_gram8_run0 0 0 1 9 (145385789537021) true).map Grid.toRows)
private def box27639_14_gram8_right : Option (Grid 12) := box27639_14_gram8_rightRows.map Grid.ofRows
private theorem box27639_14_gram8_right_eq : splitChild? row27639Orientation.signs box27639_14_gram8_run0 0 0 1 9 (145385789537021) true = box27639_14_gram8_right := by decide +kernel

private def box27639_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_14_gram8_left.bind (run row27639Orientation.signs 32 0x321021a9a287a192926182613261a841963192316321a290a190a94021303210a287a092a062926182613261a651a84192312190a28792b68193638198618461b2618261a8419231216092306120321060948461403160212160639461946094849381934391a0914091968198619031))).map Grid.toRows)
private def box27639_14_gram9_run0 : Option (Grid 12) := box27639_14_gram9_run0Rows.map Grid.ofRows
private theorem box27639_14_gram9_run0_eq : (box27639_14_gram8_left.bind (run row27639Orientation.signs 32 0x321021a9a287a192926182613261a841963192316321a290a190a94021303210a287a092a062926182613261a651a84192312190a28792b68193638198618461b2618261a8419231216092306120321060948461403160212160639461946094849381934391a0914091968198619031)) = box27639_14_gram9_run0 := by decide +kernel

private def box27639_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_14_gram9_run0.bind (run row27639Orientation.signs 24 0x321021a9a287a192926182613261a841963192316321a290a190a94021303210a287a092a062926182613261a651a841))).map Grid.toRows)
private def box27639_14_gram9_run32 : Option (Grid 12) := box27639_14_gram9_run32Rows.map Grid.ofRows
private theorem box27639_14_gram9_run32_eq : (box27639_14_gram9_run0.bind (run row27639Orientation.signs 24 0x321021a9a287a192926182613261a841963192316321a290a190a94021303210a287a092a062926182613261a651a841)) = box27639_14_gram9_run32 := by decide +kernel

private theorem box27639_14_gram9_run : box27639_14_gram8_left.bind (run row27639Orientation.signs 56 0x321021a9a287a192926182613261a841963192316321a290a190a94021303210a287a092a062926182613261a651a84192312190a28792b68193638198618461b2618261a8419231216092306120321060948461403160212160639461946094849381934391a0914091968198619031) = box27639_14_gram9_run32 :=
  run_from_eq row27639Orientation.signs 32 24 0x321021a9a287a192926182613261a841963192316321a290a190a94021303210a287a092a062926182613261a651a84192312190a28792b68193638198618461b2618261a8419231216092306120321060948461403160212160639461946094849381934391a0914091968198619031 box27639_14_gram9_run0_eq (box27639_14_gram9_run32_eq)

def box27639_14_gram9 : Tree 12 := .close 56 0x321021a9a287a192926182613261a841963192316321a290a190a94021303210a287a092a062926182613261a651a84192312190a28792b68193638198618461b2618261a8419231216092306120321060948461403160212160639461946094849381934391a0914091968198619031
private theorem box27639_14_gram9_checked : box27639_14_gram9.checkToFrom row27639Orientation.signs (fun _ => false) box27639_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box27639_14_gram9_run (by decide +kernel)

private def box27639_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_14_gram8_right.bind (run row27639Orientation.signs 32 0x91329261326196319231632121303210213032103261219032a9a28792b6b2618261a84192312190321092b6639163818461b2619231216061203210a3956094a3414031602121609230a195639461946094849381934391409196819031))).map Grid.toRows)
private def box27639_14_gram10_run0 : Option (Grid 12) := box27639_14_gram10_run0Rows.map Grid.ofRows
private theorem box27639_14_gram10_run0_eq : (box27639_14_gram8_right.bind (run row27639Orientation.signs 32 0x91329261326196319231632121303210213032103261219032a9a28792b6b2618261a84192312190321092b6639163818461b2619231216061203210a3956094a3414031602121609230a195639461946094849381934391409196819031)) = box27639_14_gram10_run0 := by decide +kernel

private def box27639_14_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_14_gram10_run0.bind (run row27639Orientation.signs 15 0x91329261326196319231632121303210213032103261219032a9a28792b6))).map Grid.toRows)
private def box27639_14_gram10_run32 : Option (Grid 12) := box27639_14_gram10_run32Rows.map Grid.ofRows
private theorem box27639_14_gram10_run32_eq : (box27639_14_gram10_run0.bind (run row27639Orientation.signs 15 0x91329261326196319231632121303210213032103261219032a9a28792b6)) = box27639_14_gram10_run32 := by decide +kernel

private theorem box27639_14_gram10_run : box27639_14_gram8_right.bind (run row27639Orientation.signs 47 0x91329261326196319231632121303210213032103261219032a9a28792b6b2618261a84192312190321092b6639163818461b2619231216061203210a3956094a3414031602121609230a195639461946094849381934391409196819031) = box27639_14_gram10_run32 :=
  run_from_eq row27639Orientation.signs 32 15 0x91329261326196319231632121303210213032103261219032a9a28792b6b2618261a84192312190321092b6639163818461b2619231216061203210a3956094a3414031602121609230a195639461946094849381934391409196819031 box27639_14_gram10_run0_eq (box27639_14_gram10_run32_eq)

def box27639_14_gram10 : Tree 12 := .close 47 0x91329261326196319231632121303210213032103261219032a9a28792b6b2618261a84192312190321092b6639163818461b2619231216061203210a3956094a3414031602121609230a195639461946094849381934391409196819031
private theorem box27639_14_gram10_checked : box27639_14_gram10.checkToFrom row27639Orientation.signs (fun _ => false) box27639_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box27639_14_gram10_run (by decide +kernel)

def box27639_14_gram8 : Tree 12 := .split 2 0xa0515061 1 9 (145385789537021) box27639_14_gram9 box27639_14_gram10
private theorem box27639_14_gram8_checked : box27639_14_gram8.checkToFrom row27639Orientation.signs (fun _ => false) box27639_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box27639_14_gram8_run box27639_14_gram8_left_eq box27639_14_gram8_right_eq box27639_14_gram9_checked box27639_14_gram10_checked

private def box27639_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_14_gram7_right.bind (run row27639Orientation.signs 14 0x92b6b261219096b898b692b6b261216096b898b6b186619496b186b1))).map Grid.toRows)
private def box27639_14_gram11_run0 : Option (Grid 12) := box27639_14_gram11_run0Rows.map Grid.ofRows
private theorem box27639_14_gram11_run0_eq : (box27639_14_gram7_right.bind (run row27639Orientation.signs 14 0x92b6b261219096b898b692b6b261216096b898b6b186619496b186b1)) = box27639_14_gram11_run0 := by decide +kernel

private theorem box27639_14_gram11_run : box27639_14_gram7_right.bind (run row27639Orientation.signs 14 0x92b6b261219096b898b692b6b261216096b898b6b186619496b186b1) = box27639_14_gram11_run0 :=
  box27639_14_gram11_run0_eq

private def box27639_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_14_gram11_run0 0 0 1 9 (145385789537021) false).map Grid.toRows)
private def box27639_14_gram11_left : Option (Grid 12) := box27639_14_gram11_leftRows.map Grid.ofRows
private theorem box27639_14_gram11_left_eq : splitChild? row27639Orientation.signs box27639_14_gram11_run0 0 0 1 9 (145385789537021) false = box27639_14_gram11_left := by decide +kernel

private def box27639_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_14_gram11_run0 0 0 1 9 (145385789537021) true).map Grid.toRows)
private def box27639_14_gram11_right : Option (Grid 12) := box27639_14_gram11_rightRows.map Grid.ofRows
private theorem box27639_14_gram11_right_eq : splitChild? row27639Orientation.signs box27639_14_gram11_run0 0 0 1 9 (145385789537021) true = box27639_14_gram11_right := by decide +kernel

private def box27639_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_14_gram11_left.bind (run row27639Orientation.signs 31 0xa15252b1a291b261526121306120321052a9a287609465b1826152613261a841923140312190321092b663946194849381934391b2619231903121903210))).map Grid.toRows)
private def box27639_14_gram12_run0 : Option (Grid 12) := box27639_14_gram12_run0Rows.map Grid.ofRows
private theorem box27639_14_gram12_run0_eq : (box27639_14_gram11_left.bind (run row27639Orientation.signs 31 0xa15252b1a291b261526121306120321052a9a287609465b1826152613261a841923140312190321092b663946194849381934391b2619231903121903210)) = box27639_14_gram12_run0 := by decide +kernel

private theorem box27639_14_gram12_run : box27639_14_gram11_left.bind (run row27639Orientation.signs 31 0xa15252b1a291b261526121306120321052a9a287609465b1826152613261a841923140312190321092b663946194849381934391b2619231903121903210) = box27639_14_gram12_run0 :=
  box27639_14_gram12_run0_eq

def box27639_14_gram12 : Tree 12 := .close 31 0xa15252b1a291b261526121306120321052a9a287609465b1826152613261a841923140312190321092b663946194849381934391b2619231903121903210
private theorem box27639_14_gram12_checked : box27639_14_gram12.checkToFrom row27639Orientation.signs (fun _ => false) box27639_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box27639_14_gram12_run (by decide +kernel)

private def box27639_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_14_gram11_right.bind (run row27639Orientation.signs 1 0xb091))).map Grid.toRows)
private def box27639_14_gram13_run0 : Option (Grid 12) := box27639_14_gram13_run0Rows.map Grid.ofRows
private theorem box27639_14_gram13_run0_eq : (box27639_14_gram11_right.bind (run row27639Orientation.signs 1 0xb091)) = box27639_14_gram13_run0 := by decide +kernel

private theorem box27639_14_gram13_run : box27639_14_gram11_right.bind (run row27639Orientation.signs 1 0xb091) = box27639_14_gram13_run0 :=
  box27639_14_gram13_run0_eq

def box27639_14_gram13 : Tree 12 := .close 1 0xb091
private theorem box27639_14_gram13_checked : box27639_14_gram13.checkToFrom row27639Orientation.signs (fun _ => false) box27639_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box27639_14_gram13_run (by decide +kernel)

def box27639_14_gram11 : Tree 12 := .split 14 0x92b6b261219096b898b692b6b261216096b898b6b186619496b186b1 1 9 (145385789537021) box27639_14_gram12 box27639_14_gram13
private theorem box27639_14_gram11_checked : box27639_14_gram11.checkToFrom row27639Orientation.signs (fun _ => false) box27639_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box27639_14_gram11_run box27639_14_gram11_left_eq box27639_14_gram11_right_eq box27639_14_gram12_checked box27639_14_gram13_checked

def box27639_14_gram7 : Tree 12 := .split 8 0x32106081216060948193986196819031 1 11 (55380839834576) box27639_14_gram8 box27639_14_gram11
private theorem box27639_14_gram7_checked : box27639_14_gram7.checkToFrom row27639Orientation.signs (fun _ => false) box27639_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box27639_14_gram7_run box27639_14_gram7_left_eq box27639_14_gram7_right_eq box27639_14_gram8_checked box27639_14_gram11_checked

private def box27639_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_14_gram6_right.bind (run row27639Orientation.signs 19 0xb19595b14351b19595b154914391b195915395b15341b195609495b154914391b195915396b1))).map Grid.toRows)
private def box27639_14_gram14_run0 : Option (Grid 12) := box27639_14_gram14_run0Rows.map Grid.ofRows
private theorem box27639_14_gram14_run0_eq : (box27639_14_gram6_right.bind (run row27639Orientation.signs 19 0xb19595b14351b19595b154914391b195915395b15341b195609495b154914391b195915396b1)) = box27639_14_gram14_run0 := by decide +kernel

private theorem box27639_14_gram14_run : box27639_14_gram6_right.bind (run row27639Orientation.signs 19 0xb19595b14351b19595b154914391b195915395b15341b195609495b154914391b195915396b1) = box27639_14_gram14_run0 :=
  box27639_14_gram14_run0_eq

private def box27639_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_14_gram14_run0 0 0 1 9 (180745360649140) false).map Grid.toRows)
private def box27639_14_gram14_left : Option (Grid 12) := box27639_14_gram14_leftRows.map Grid.ofRows
private theorem box27639_14_gram14_left_eq : splitChild? row27639Orientation.signs box27639_14_gram14_run0 0 0 1 9 (180745360649140) false = box27639_14_gram14_left := by decide +kernel

private def box27639_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_14_gram14_run0 0 0 1 9 (180745360649140) true).map Grid.toRows)
private def box27639_14_gram14_right : Option (Grid 12) := box27639_14_gram14_rightRows.map Grid.ofRows
private theorem box27639_14_gram14_right_eq : splitChild? row27639Orientation.signs box27639_14_gram14_run0 0 0 1 9 (180745360649140) true = box27639_14_gram14_right := by decide +kernel

private def box27639_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_14_gram14_left.bind (run row27639Orientation.signs 32 0x6032326163416021213061203210326163416031632121306120321032956094403152902190925052a992b66394b2614351953121605310b2105210b1956194609495b154914391b0915091903140312160))).map Grid.toRows)
private def box27639_14_gram15_run0 : Option (Grid 12) := box27639_14_gram15_run0Rows.map Grid.ofRows
private theorem box27639_14_gram15_run0_eq : (box27639_14_gram14_left.bind (run row27639Orientation.signs 32 0x6032326163416021213061203210326163416031632121306120321032956094403152902190925052a992b66394b2614351953121605310b2105210b1956194609495b154914391b0915091903140312160)) = box27639_14_gram15_run0 := by decide +kernel

private def box27639_14_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_14_gram15_run0.bind (run row27639Orientation.signs 9 0x603232616341602121306120321032616341))).map Grid.toRows)
private def box27639_14_gram15_run32 : Option (Grid 12) := box27639_14_gram15_run32Rows.map Grid.ofRows
private theorem box27639_14_gram15_run32_eq : (box27639_14_gram15_run0.bind (run row27639Orientation.signs 9 0x603232616341602121306120321032616341)) = box27639_14_gram15_run32 := by decide +kernel

private theorem box27639_14_gram15_run : box27639_14_gram14_left.bind (run row27639Orientation.signs 41 0x6032326163416021213061203210326163416031632121306120321032956094403152902190925052a992b66394b2614351953121605310b2105210b1956194609495b154914391b0915091903140312160) = box27639_14_gram15_run32 :=
  run_from_eq row27639Orientation.signs 32 9 0x6032326163416021213061203210326163416031632121306120321032956094403152902190925052a992b66394b2614351953121605310b2105210b1956194609495b154914391b0915091903140312160 box27639_14_gram15_run0_eq (box27639_14_gram15_run32_eq)

def box27639_14_gram15 : Tree 12 := .close 41 0x6032326163416021213061203210326163416031632121306120321032956094403152902190925052a992b66394b2614351953121605310b2105210b1956194609495b154914391b0915091903140312160
private theorem box27639_14_gram15_checked : box27639_14_gram15.checkToFrom row27639Orientation.signs (fun _ => false) box27639_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box27639_14_gram15_run (by decide +kernel)

private def box27639_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_14_gram14_right.bind (run row27639Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27639_14_gram16_run0 : Option (Grid 12) := box27639_14_gram16_run0Rows.map Grid.ofRows
private theorem box27639_14_gram16_run0_eq : (box27639_14_gram14_right.bind (run row27639Orientation.signs 1 0x9051)) = box27639_14_gram16_run0 := by decide +kernel

private theorem box27639_14_gram16_run : box27639_14_gram14_right.bind (run row27639Orientation.signs 1 0x9051) = box27639_14_gram16_run0 :=
  box27639_14_gram16_run0_eq

def box27639_14_gram16 : Tree 12 := .close 1 0x9051
private theorem box27639_14_gram16_checked : box27639_14_gram16.checkToFrom row27639Orientation.signs (fun _ => false) box27639_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box27639_14_gram16_run (by decide +kernel)

def box27639_14_gram14 : Tree 12 := .split 19 0xb19595b14351b19595b154914391b195915395b15341b195609495b154914391b195915396b1 1 9 (180745360649140) box27639_14_gram15 box27639_14_gram16
private theorem box27639_14_gram14_checked : box27639_14_gram14.checkToFrom row27639Orientation.signs (fun _ => false) box27639_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box27639_14_gram14_run box27639_14_gram14_left_eq box27639_14_gram14_right_eq box27639_14_gram15_checked box27639_14_gram16_checked

def box27639_14_gram6 : Tree 12 := .split 1 0xa195 1 9 (164184541844309) box27639_14_gram7 box27639_14_gram14
private theorem box27639_14_gram6_checked : box27639_14_gram6.checkToFrom row27639Orientation.signs (fun _ => false) box27639_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27639_14_gram6_run box27639_14_gram6_left_eq box27639_14_gram6_right_eq box27639_14_gram7_checked box27639_14_gram14_checked

def box27639_14_gram0 : Tree 12 := .split 2 0x86b19140 1 9 (126587037229733) box27639_14_gram1 box27639_14_gram6
private theorem box27639_14_gram0_checked : box27639_14_gram0.checkToFrom row27639Orientation.signs (fun _ => false) box27639_14_start = true :=
  Tree.checkToFrom_split_eq box27639_14_gram0_run box27639_14_gram0_left_eq box27639_14_gram0_right_eq box27639_14_gram1_checked box27639_14_gram6_checked

def box27639_14 : CoherenceTree 12 := .box box27639_14_gram0

theorem box27639_14_checked : box27639_14.withAngles row27639Pattern row27639Orientation.signs row27639Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27639Pattern) (s := row27639Orientation.signs) (cuts := row27639Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27639_14_gram0)
    box27639_14_start_eq box27639_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
