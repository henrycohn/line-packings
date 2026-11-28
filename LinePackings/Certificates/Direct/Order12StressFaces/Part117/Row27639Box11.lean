module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27639 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27639_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27639Pattern row27639Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box27639_11_start : Option (Grid 12) := box27639_11_startRows.map Grid.ofRows
private theorem box27639_11_start_eq : (some (angleStart row27639Pattern row27639Cuts (207851678114774, 208221114021707))) = box27639_11_start := by decide +kernel

private def box27639_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_11_start.bind (run row27639Orientation.signs 2 0x86b19140))).map Grid.toRows)
private def box27639_11_gram0_run0 : Option (Grid 12) := box27639_11_gram0_run0Rows.map Grid.ofRows
private theorem box27639_11_gram0_run0_eq : (box27639_11_start.bind (run row27639Orientation.signs 2 0x86b19140)) = box27639_11_gram0_run0 := by decide +kernel

private theorem box27639_11_gram0_run : box27639_11_start.bind (run row27639Orientation.signs 2 0x86b19140) = box27639_11_gram0_run0 :=
  box27639_11_gram0_run0_eq

private def box27639_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_11_gram0_run0 0 0 1 9 (126840235362682) false).map Grid.toRows)
private def box27639_11_gram0_left : Option (Grid 12) := box27639_11_gram0_leftRows.map Grid.ofRows
private theorem box27639_11_gram0_left_eq : splitChild? row27639Orientation.signs box27639_11_gram0_run0 0 0 1 9 (126840235362682) false = box27639_11_gram0_left := by decide +kernel

private def box27639_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_11_gram0_run0 0 0 1 9 (126840235362682) true).map Grid.toRows)
private def box27639_11_gram0_right : Option (Grid 12) := box27639_11_gram0_rightRows.map Grid.ofRows
private theorem box27639_11_gram0_right_eq : splitChild? row27639Orientation.signs box27639_11_gram0_run0 0 0 1 9 (126840235362682) true = box27639_11_gram0_right := by decide +kernel

private def box27639_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_11_gram0_left.bind (run row27639Orientation.signs 1 0x9681))).map Grid.toRows)
private def box27639_11_gram1_run0 : Option (Grid 12) := box27639_11_gram1_run0Rows.map Grid.ofRows
private theorem box27639_11_gram1_run0_eq : (box27639_11_gram0_left.bind (run row27639Orientation.signs 1 0x9681)) = box27639_11_gram1_run0 := by decide +kernel

private theorem box27639_11_gram1_run : box27639_11_gram0_left.bind (run row27639Orientation.signs 1 0x9681) = box27639_11_gram1_run0 :=
  box27639_11_gram1_run0_eq

private def box27639_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_11_gram1_run0 0 0 1 9 (87955814712927) false).map Grid.toRows)
private def box27639_11_gram1_left : Option (Grid 12) := box27639_11_gram1_leftRows.map Grid.ofRows
private theorem box27639_11_gram1_left_eq : splitChild? row27639Orientation.signs box27639_11_gram1_run0 0 0 1 9 (87955814712927) false = box27639_11_gram1_left := by decide +kernel

private def box27639_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_11_gram1_run0 0 0 1 9 (87955814712927) true).map Grid.toRows)
private def box27639_11_gram1_right : Option (Grid 12) := box27639_11_gram1_rightRows.map Grid.ofRows
private theorem box27639_11_gram1_right_eq : splitChild? row27639Orientation.signs box27639_11_gram1_run0 0 0 1 9 (87955814712927) true = box27639_11_gram1_right := by decide +kernel

private def box27639_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_11_gram1_left.bind (run row27639Orientation.signs 10 0x943143b9b486b386639484938691439196819861))).map Grid.toRows)
private def box27639_11_gram2_run0 : Option (Grid 12) := box27639_11_gram2_run0Rows.map Grid.ofRows
private theorem box27639_11_gram2_run0_eq : (box27639_11_gram1_left.bind (run row27639Orientation.signs 10 0x943143b9b486b386639484938691439196819861)) = box27639_11_gram2_run0 := by decide +kernel

private theorem box27639_11_gram2_run : box27639_11_gram1_left.bind (run row27639Orientation.signs 10 0x943143b9b486b386639484938691439196819861) = box27639_11_gram2_run0 :=
  box27639_11_gram2_run0_eq

def box27639_11_gram2 : Tree 12 := .close 10 0x943143b9b486b386639484938691439196819861
private theorem box27639_11_gram2_checked : box27639_11_gram2.checkToFrom row27639Orientation.signs (fun _ => false) box27639_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box27639_11_gram2_run (by decide +kernel)

private def box27639_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_11_gram1_right.bind (run row27639Orientation.signs 10 0x6194968198612160619481939681439198619031))).map Grid.toRows)
private def box27639_11_gram3_run0 : Option (Grid 12) := box27639_11_gram3_run0Rows.map Grid.ofRows
private theorem box27639_11_gram3_run0_eq : (box27639_11_gram1_right.bind (run row27639Orientation.signs 10 0x6194968198612160619481939681439198619031)) = box27639_11_gram3_run0 := by decide +kernel

private theorem box27639_11_gram3_run : box27639_11_gram1_right.bind (run row27639Orientation.signs 10 0x6194968198612160619481939681439198619031) = box27639_11_gram3_run0 :=
  box27639_11_gram3_run0_eq

private def box27639_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_11_gram3_run0 0 0 1 11 (56756548452699) false).map Grid.toRows)
private def box27639_11_gram3_left : Option (Grid 12) := box27639_11_gram3_leftRows.map Grid.ofRows
private theorem box27639_11_gram3_left_eq : splitChild? row27639Orientation.signs box27639_11_gram3_run0 0 0 1 11 (56756548452699) false = box27639_11_gram3_left := by decide +kernel

private def box27639_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_11_gram3_run0 0 0 1 11 (56756548452699) true).map Grid.toRows)
private def box27639_11_gram3_right : Option (Grid 12) := box27639_11_gram3_rightRows.map Grid.ofRows
private theorem box27639_11_gram3_right_eq : splitChild? row27639Orientation.signs box27639_11_gram3_run0 0 0 1 11 (56756548452699) true = box27639_11_gram3_right := by decide +kernel

private def box27639_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_11_gram3_left.bind (run row27639Orientation.signs 3 0x918698b196b1))).map Grid.toRows)
private def box27639_11_gram4_run0 : Option (Grid 12) := box27639_11_gram4_run0Rows.map Grid.ofRows
private theorem box27639_11_gram4_run0_eq : (box27639_11_gram3_left.bind (run row27639Orientation.signs 3 0x918698b196b1)) = box27639_11_gram4_run0 := by decide +kernel

private theorem box27639_11_gram4_run : box27639_11_gram3_left.bind (run row27639Orientation.signs 3 0x918698b196b1) = box27639_11_gram4_run0 :=
  box27639_11_gram4_run0_eq

def box27639_11_gram4 : Tree 12 := .close 3 0x918698b196b1
private theorem box27639_11_gram4_checked : box27639_11_gram4.checkToFrom row27639Orientation.signs (fun _ => false) box27639_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box27639_11_gram4_run (by decide +kernel)

private def box27639_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_11_gram3_right.bind (run row27639Orientation.signs 32 0xb6939683b392b26192613261923163212130321063b9b386b186918661949683326163212130321063b9b386326163212130321063b9b386326163212130321032612190b398639892b661948193b26192312190321096b898b692b69253b26152612190321096b898b692b66194925365b1b26152612190321096b898b692b6b286b1866394619465b18261219096b898b692b6b286b18686b1b261))).map Grid.toRows)
private def box27639_11_gram5_run0 : Option (Grid 12) := box27639_11_gram5_run0Rows.map Grid.ofRows
private theorem box27639_11_gram5_run0_eq : (box27639_11_gram3_right.bind (run row27639Orientation.signs 32 0xb6939683b392b26192613261923163212130321063b9b386b186918661949683326163212130321063b9b386326163212130321063b9b386326163212130321032612190b398639892b661948193b26192312190321096b898b692b69253b26152612190321096b898b692b66194925365b1b26152612190321096b898b692b6b286b1866394619465b18261219096b898b692b6b286b18686b1b261)) = box27639_11_gram5_run0 := by decide +kernel

private def box27639_11_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_11_gram5_run0.bind (run row27639Orientation.signs 32 0xb6939683b392b26192613261923163212130321063b9b386b186918661949683326163212130321063b9b386326163212130321063b9b386326163212130321032612190b398639892b661948193b26192312190321096b898b692b6))).map Grid.toRows)
private def box27639_11_gram5_run32 : Option (Grid 12) := box27639_11_gram5_run32Rows.map Grid.ofRows
private theorem box27639_11_gram5_run32_eq : (box27639_11_gram5_run0.bind (run row27639Orientation.signs 32 0xb6939683b392b26192613261923163212130321063b9b386b186918661949683326163212130321063b9b386326163212130321063b9b386326163212130321032612190b398639892b661948193b26192312190321096b898b692b6)) = box27639_11_gram5_run32 := by decide +kernel

private def box27639_11_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_11_gram5_run32.bind (run row27639Orientation.signs 14 0xb6939683b392b26192613261923163212130321063b9b386b1869186))).map Grid.toRows)
private def box27639_11_gram5_run64 : Option (Grid 12) := box27639_11_gram5_run64Rows.map Grid.ofRows
private theorem box27639_11_gram5_run64_eq : (box27639_11_gram5_run32.bind (run row27639Orientation.signs 14 0xb6939683b392b26192613261923163212130321063b9b386b1869186)) = box27639_11_gram5_run64 := by decide +kernel

private theorem box27639_11_gram5_run : box27639_11_gram3_right.bind (run row27639Orientation.signs 78 0xb6939683b392b26192613261923163212130321063b9b386b186918661949683326163212130321063b9b386326163212130321063b9b386326163212130321032612190b398639892b661948193b26192312190321096b898b692b69253b26152612190321096b898b692b66194925365b1b26152612190321096b898b692b6b286b1866394619465b18261219096b898b692b6b286b18686b1b261) = box27639_11_gram5_run64 :=
  run_from_eq row27639Orientation.signs 32 46 0xb6939683b392b26192613261923163212130321063b9b386b186918661949683326163212130321063b9b386326163212130321063b9b386326163212130321032612190b398639892b661948193b26192312190321096b898b692b69253b26152612190321096b898b692b66194925365b1b26152612190321096b898b692b6b286b1866394619465b18261219096b898b692b6b286b18686b1b261 box27639_11_gram5_run0_eq (run_from_eq row27639Orientation.signs 32 14 0xb6939683b392b26192613261923163212130321063b9b386b186918661949683326163212130321063b9b386326163212130321063b9b386326163212130321032612190b398639892b661948193b26192312190321096b898b692b6 box27639_11_gram5_run32_eq (box27639_11_gram5_run64_eq))

def box27639_11_gram5 : Tree 12 := .close 78 0xb6939683b392b26192613261923163212130321063b9b386b186918661949683326163212130321063b9b386326163212130321063b9b386326163212130321032612190b398639892b661948193b26192312190321096b898b692b69253b26152612190321096b898b692b66194925365b1b26152612190321096b898b692b6b286b1866394619465b18261219096b898b692b6b286b18686b1b261
private theorem box27639_11_gram5_checked : box27639_11_gram5.checkToFrom row27639Orientation.signs (fun _ => false) box27639_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box27639_11_gram5_run (by decide +kernel)

def box27639_11_gram3 : Tree 12 := .split 10 0x6194968198612160619481939681439198619031 1 11 (56756548452699) box27639_11_gram4 box27639_11_gram5
private theorem box27639_11_gram3_checked : box27639_11_gram3.checkToFrom row27639Orientation.signs (fun _ => false) box27639_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box27639_11_gram3_run box27639_11_gram3_left_eq box27639_11_gram3_right_eq box27639_11_gram4_checked box27639_11_gram5_checked

def box27639_11_gram1 : Tree 12 := .split 1 0x9681 1 9 (87955814712927) box27639_11_gram2 box27639_11_gram3
private theorem box27639_11_gram1_checked : box27639_11_gram1.checkToFrom row27639Orientation.signs (fun _ => false) box27639_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27639_11_gram1_run box27639_11_gram1_left_eq box27639_11_gram1_right_eq box27639_11_gram2_checked box27639_11_gram3_checked

private def box27639_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_11_gram0_right.bind (run row27639Orientation.signs 1 0xa195))).map Grid.toRows)
private def box27639_11_gram6_run0 : Option (Grid 12) := box27639_11_gram6_run0Rows.map Grid.ofRows
private theorem box27639_11_gram6_run0_eq : (box27639_11_gram0_right.bind (run row27639Orientation.signs 1 0xa195)) = box27639_11_gram6_run0 := by decide +kernel

private theorem box27639_11_gram6_run : box27639_11_gram0_right.bind (run row27639Orientation.signs 1 0xa195) = box27639_11_gram6_run0 :=
  box27639_11_gram6_run0_eq

private def box27639_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_11_gram6_run0 0 0 1 9 (165724656012436) false).map Grid.toRows)
private def box27639_11_gram6_left : Option (Grid 12) := box27639_11_gram6_leftRows.map Grid.ofRows
private theorem box27639_11_gram6_left_eq : splitChild? row27639Orientation.signs box27639_11_gram6_run0 0 0 1 9 (165724656012436) false = box27639_11_gram6_left := by decide +kernel

private def box27639_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_11_gram6_run0 0 0 1 9 (165724656012436) true).map Grid.toRows)
private def box27639_11_gram6_right : Option (Grid 12) := box27639_11_gram6_rightRows.map Grid.ofRows
private theorem box27639_11_gram6_right_eq : splitChild? row27639Orientation.signs box27639_11_gram6_run0 0 0 1 9 (165724656012436) true = box27639_11_gram6_right := by decide +kernel

private def box27639_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_11_gram6_left.bind (run row27639Orientation.signs 7 0x6021216061946094968198619031))).map Grid.toRows)
private def box27639_11_gram7_run0 : Option (Grid 12) := box27639_11_gram7_run0Rows.map Grid.ofRows
private theorem box27639_11_gram7_run0_eq : (box27639_11_gram6_left.bind (run row27639Orientation.signs 7 0x6021216061946094968198619031)) = box27639_11_gram7_run0 := by decide +kernel

private theorem box27639_11_gram7_run : box27639_11_gram6_left.bind (run row27639Orientation.signs 7 0x6021216061946094968198619031) = box27639_11_gram7_run0 :=
  box27639_11_gram7_run0_eq

private def box27639_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_11_gram7_run0 0 0 1 11 (56283562164433) false).map Grid.toRows)
private def box27639_11_gram7_left : Option (Grid 12) := box27639_11_gram7_leftRows.map Grid.ofRows
private theorem box27639_11_gram7_left_eq : splitChild? row27639Orientation.signs box27639_11_gram7_run0 0 0 1 11 (56283562164433) false = box27639_11_gram7_left := by decide +kernel

private def box27639_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_11_gram7_run0 0 0 1 11 (56283562164433) true).map Grid.toRows)
private def box27639_11_gram7_right : Option (Grid 12) := box27639_11_gram7_rightRows.map Grid.ofRows
private theorem box27639_11_gram7_right_eq : splitChild? row27639Orientation.signs box27639_11_gram7_run0 0 0 1 11 (56283562164433) true = box27639_11_gram7_right := by decide +kernel

private def box27639_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_11_gram7_left.bind (run row27639Orientation.signs 3 0x602121603210))).map Grid.toRows)
private def box27639_11_gram8_run0 : Option (Grid 12) := box27639_11_gram8_run0Rows.map Grid.ofRows
private theorem box27639_11_gram8_run0_eq : (box27639_11_gram7_left.bind (run row27639Orientation.signs 3 0x602121603210)) = box27639_11_gram8_run0 := by decide +kernel

private theorem box27639_11_gram8_run : box27639_11_gram7_left.bind (run row27639Orientation.signs 3 0x602121603210) = box27639_11_gram8_run0 :=
  box27639_11_gram8_run0_eq

private def box27639_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_11_gram8_run0 0 0 1 9 (146282445687559) false).map Grid.toRows)
private def box27639_11_gram8_left : Option (Grid 12) := box27639_11_gram8_leftRows.map Grid.ofRows
private theorem box27639_11_gram8_left_eq : splitChild? row27639Orientation.signs box27639_11_gram8_run0 0 0 1 9 (146282445687559) false = box27639_11_gram8_left := by decide +kernel

private def box27639_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_11_gram8_run0 0 0 1 9 (146282445687559) true).map Grid.toRows)
private def box27639_11_gram8_right : Option (Grid 12) := box27639_11_gram8_rightRows.map Grid.ofRows
private theorem box27639_11_gram8_right_eq : splitChild? row27639Orientation.signs box27639_11_gram8_run0 0 0 1 9 (146282445687559) true = box27639_11_gram8_right := by decide +kernel

private def box27639_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_11_gram8_left.bind (run row27639Orientation.signs 21 0x321021b632612160b210b094639196816381b461b0616021216061206094819396814031439198619031))).map Grid.toRows)
private def box27639_11_gram9_run0 : Option (Grid 12) := box27639_11_gram9_run0Rows.map Grid.ofRows
private theorem box27639_11_gram9_run0_eq : (box27639_11_gram8_left.bind (run row27639Orientation.signs 21 0x321021b632612160b210b094639196816381b461b0616021216061206094819396814031439198619031)) = box27639_11_gram9_run0 := by decide +kernel

private theorem box27639_11_gram9_run : box27639_11_gram8_left.bind (run row27639Orientation.signs 21 0x321021b632612160b210b094639196816381b461b0616021216061206094819396814031439198619031) = box27639_11_gram9_run0 :=
  box27639_11_gram9_run0_eq

def box27639_11_gram9 : Tree 12 := .close 21 0x321021b632612160b210b094639196816381b461b0616021216061206094819396814031439198619031
private theorem box27639_11_gram9_checked : box27639_11_gram9.checkToFrom row27639Orientation.signs (fun _ => false) box27639_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box27639_11_gram9_run (by decide +kernel)

private def box27639_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_11_gram8_right.bind (run row27639Orientation.signs 32 0x312032a9a287a863a6b2ba92a382a872b261926182613261a841963192316321a290a190a9402130321082a7a28792b6a092b26192618261326196319231a2902160a9406310a28792b6a092b2618261a841923160212190a28792b663918461b2618261a841634192312160612032106094928384618261a051a341403160212160a195619460948493819343915091409198619031))).map Grid.toRows)
private def box27639_11_gram10_run0 : Option (Grid 12) := box27639_11_gram10_run0Rows.map Grid.ofRows
private theorem box27639_11_gram10_run0_eq : (box27639_11_gram8_right.bind (run row27639Orientation.signs 32 0x312032a9a287a863a6b2ba92a382a872b261926182613261a841963192316321a290a190a9402130321082a7a28792b6a092b26192618261326196319231a2902160a9406310a28792b6a092b2618261a841923160212190a28792b663918461b2618261a841634192312160612032106094928384618261a051a341403160212160a195619460948493819343915091409198619031)) = box27639_11_gram10_run0 := by decide +kernel

private def box27639_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_11_gram10_run0.bind (run row27639Orientation.signs 32 0x312032a9a287a863a6b2ba92a382a872b261926182613261a841963192316321a290a190a9402130321082a7a28792b6a092b26192618261326196319231a2902160a9406310a28792b6a092b2618261a84192316021))).map Grid.toRows)
private def box27639_11_gram10_run32 : Option (Grid 12) := box27639_11_gram10_run32Rows.map Grid.ofRows
private theorem box27639_11_gram10_run32_eq : (box27639_11_gram10_run0.bind (run row27639Orientation.signs 32 0x312032a9a287a863a6b2ba92a382a872b261926182613261a841963192316321a290a190a9402130321082a7a28792b6a092b26192618261326196319231a2902160a9406310a28792b6a092b2618261a84192316021)) = box27639_11_gram10_run32 := by decide +kernel

private def box27639_11_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_11_gram10_run32.bind (run row27639Orientation.signs 11 0x312032a9a287a863a6b2ba92a382a872b26192618261))).map Grid.toRows)
private def box27639_11_gram10_run64 : Option (Grid 12) := box27639_11_gram10_run64Rows.map Grid.ofRows
private theorem box27639_11_gram10_run64_eq : (box27639_11_gram10_run32.bind (run row27639Orientation.signs 11 0x312032a9a287a863a6b2ba92a382a872b26192618261)) = box27639_11_gram10_run64 := by decide +kernel

private theorem box27639_11_gram10_run : box27639_11_gram8_right.bind (run row27639Orientation.signs 75 0x312032a9a287a863a6b2ba92a382a872b261926182613261a841963192316321a290a190a9402130321082a7a28792b6a092b26192618261326196319231a2902160a9406310a28792b6a092b2618261a841923160212190a28792b663918461b2618261a841634192312160612032106094928384618261a051a341403160212160a195619460948493819343915091409198619031) = box27639_11_gram10_run64 :=
  run_from_eq row27639Orientation.signs 32 43 0x312032a9a287a863a6b2ba92a382a872b261926182613261a841963192316321a290a190a9402130321082a7a28792b6a092b26192618261326196319231a2902160a9406310a28792b6a092b2618261a841923160212190a28792b663918461b2618261a841634192312160612032106094928384618261a051a341403160212160a195619460948493819343915091409198619031 box27639_11_gram10_run0_eq (run_from_eq row27639Orientation.signs 32 11 0x312032a9a287a863a6b2ba92a382a872b261926182613261a841963192316321a290a190a9402130321082a7a28792b6a092b26192618261326196319231a2902160a9406310a28792b6a092b2618261a84192316021 box27639_11_gram10_run32_eq (box27639_11_gram10_run64_eq))

def box27639_11_gram10 : Tree 12 := .close 75 0x312032a9a287a863a6b2ba92a382a872b261926182613261a841963192316321a290a190a9402130321082a7a28792b6a092b26192618261326196319231a2902160a9406310a28792b6a092b2618261a841923160212190a28792b663918461b2618261a841634192312160612032106094928384618261a051a341403160212160a195619460948493819343915091409198619031
private theorem box27639_11_gram10_checked : box27639_11_gram10.checkToFrom row27639Orientation.signs (fun _ => false) box27639_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box27639_11_gram10_run (by decide +kernel)

def box27639_11_gram8 : Tree 12 := .split 3 0x602121603210 1 9 (146282445687559) box27639_11_gram9 box27639_11_gram10
private theorem box27639_11_gram8_checked : box27639_11_gram8.checkToFrom row27639Orientation.signs (fun _ => false) box27639_11_gram7_left = true :=
  Tree.checkToFrom_split_eq box27639_11_gram8_run box27639_11_gram8_left_eq box27639_11_gram8_right_eq box27639_11_gram9_checked box27639_11_gram10_checked

private def box27639_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_11_gram7_right.bind (run row27639Orientation.signs 15 0x92b6321096b898b6b261216096b865b16081b1866194819398b196b186b1))).map Grid.toRows)
private def box27639_11_gram11_run0 : Option (Grid 12) := box27639_11_gram11_run0Rows.map Grid.ofRows
private theorem box27639_11_gram11_run0_eq : (box27639_11_gram7_right.bind (run row27639Orientation.signs 15 0x92b6321096b898b6b261216096b865b16081b1866194819398b196b186b1)) = box27639_11_gram11_run0 := by decide +kernel

private theorem box27639_11_gram11_run : box27639_11_gram7_right.bind (run row27639Orientation.signs 15 0x92b6321096b898b6b261216096b865b16081b1866194819398b196b186b1) = box27639_11_gram11_run0 :=
  box27639_11_gram11_run0_eq

private def box27639_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_11_gram11_run0 0 0 1 9 (146282445687559) false).map Grid.toRows)
private def box27639_11_gram11_left : Option (Grid 12) := box27639_11_gram11_leftRows.map Grid.ofRows
private theorem box27639_11_gram11_left_eq : splitChild? row27639Orientation.signs box27639_11_gram11_run0 0 0 1 9 (146282445687559) false = box27639_11_gram11_left := by decide +kernel

private def box27639_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_11_gram11_run0 0 0 1 9 (146282445687559) true).map Grid.toRows)
private def box27639_11_gram11_right : Option (Grid 12) := box27639_11_gram11_rightRows.map Grid.ofRows
private theorem box27639_11_gram11_right_eq : splitChild? row27639Orientation.signs box27639_11_gram11_run0 0 0 1 9 (146282445687559) true = box27639_11_gram11_right := by decide +kernel

private def box27639_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_11_gram11_left.bind (run row27639Orientation.signs 30 0xb261b25121306120321052a9a28792b66094b261826152613261a841923140312190321092b6326563946194849381934391b2615261923190312190))).map Grid.toRows)
private def box27639_11_gram12_run0 : Option (Grid 12) := box27639_11_gram12_run0Rows.map Grid.ofRows
private theorem box27639_11_gram12_run0_eq : (box27639_11_gram11_left.bind (run row27639Orientation.signs 30 0xb261b25121306120321052a9a28792b66094b261826152613261a841923140312190321092b6326563946194849381934391b2615261923190312190)) = box27639_11_gram12_run0 := by decide +kernel

private theorem box27639_11_gram12_run : box27639_11_gram11_left.bind (run row27639Orientation.signs 30 0xb261b25121306120321052a9a28792b66094b261826152613261a841923140312190321092b6326563946194849381934391b2615261923190312190) = box27639_11_gram12_run0 :=
  box27639_11_gram12_run0_eq

def box27639_11_gram12 : Tree 12 := .close 30 0xb261b25121306120321052a9a28792b66094b261826152613261a841923140312190321092b6326563946194849381934391b2615261923190312190
private theorem box27639_11_gram12_checked : box27639_11_gram12.checkToFrom row27639Orientation.signs (fun _ => false) box27639_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box27639_11_gram12_run (by decide +kernel)

private def box27639_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_11_gram11_right.bind (run row27639Orientation.signs 1 0xb091))).map Grid.toRows)
private def box27639_11_gram13_run0 : Option (Grid 12) := box27639_11_gram13_run0Rows.map Grid.ofRows
private theorem box27639_11_gram13_run0_eq : (box27639_11_gram11_right.bind (run row27639Orientation.signs 1 0xb091)) = box27639_11_gram13_run0 := by decide +kernel

private theorem box27639_11_gram13_run : box27639_11_gram11_right.bind (run row27639Orientation.signs 1 0xb091) = box27639_11_gram13_run0 :=
  box27639_11_gram13_run0_eq

def box27639_11_gram13 : Tree 12 := .close 1 0xb091
private theorem box27639_11_gram13_checked : box27639_11_gram13.checkToFrom row27639Orientation.signs (fun _ => false) box27639_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box27639_11_gram13_run (by decide +kernel)

def box27639_11_gram11 : Tree 12 := .split 15 0x92b6321096b898b6b261216096b865b16081b1866194819398b196b186b1 1 9 (146282445687559) box27639_11_gram12 box27639_11_gram13
private theorem box27639_11_gram11_checked : box27639_11_gram11.checkToFrom row27639Orientation.signs (fun _ => false) box27639_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box27639_11_gram11_run box27639_11_gram11_left_eq box27639_11_gram11_right_eq box27639_11_gram12_checked box27639_11_gram13_checked

def box27639_11_gram7 : Tree 12 := .split 7 0x6021216061946094968198619031 1 11 (56283562164433) box27639_11_gram8 box27639_11_gram11
private theorem box27639_11_gram7_checked : box27639_11_gram7.checkToFrom row27639Orientation.signs (fun _ => false) box27639_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box27639_11_gram7_run box27639_11_gram7_left_eq box27639_11_gram7_right_eq box27639_11_gram8_checked box27639_11_gram11_checked

private def box27639_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_11_gram6_right.bind (run row27639Orientation.signs 2 0xa19596b1))).map Grid.toRows)
private def box27639_11_gram14_run0 : Option (Grid 12) := box27639_11_gram14_run0Rows.map Grid.ofRows
private theorem box27639_11_gram14_run0_eq : (box27639_11_gram6_right.bind (run row27639Orientation.signs 2 0xa19596b1)) = box27639_11_gram14_run0 := by decide +kernel

private theorem box27639_11_gram14_run : box27639_11_gram6_right.bind (run row27639Orientation.signs 2 0xa19596b1) = box27639_11_gram14_run0 :=
  box27639_11_gram14_run0_eq

private def box27639_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_11_gram14_run0 0 0 1 9 (184471254877593) false).map Grid.toRows)
private def box27639_11_gram14_left : Option (Grid 12) := box27639_11_gram14_leftRows.map Grid.ofRows
private theorem box27639_11_gram14_left_eq : splitChild? row27639Orientation.signs box27639_11_gram14_run0 0 0 1 9 (184471254877593) false = box27639_11_gram14_left := by decide +kernel

private def box27639_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_11_gram14_run0 0 0 1 9 (184471254877593) true).map Grid.toRows)
private def box27639_11_gram14_right : Option (Grid 12) := box27639_11_gram14_rightRows.map Grid.ofRows
private theorem box27639_11_gram14_right_eq : splitChild? row27639Orientation.signs box27639_11_gram14_run0 0 0 1 9 (184471254877593) true = box27639_11_gram14_right := by decide +kernel

private def box27639_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_11_gram14_left.bind (run row27639Orientation.signs 26 0x923160212160a9406120321092b66094b261403121606120b19560944351a0519541543140315210619454914391b09150919031))).map Grid.toRows)
private def box27639_11_gram15_run0 : Option (Grid 12) := box27639_11_gram15_run0Rows.map Grid.ofRows
private theorem box27639_11_gram15_run0_eq : (box27639_11_gram14_left.bind (run row27639Orientation.signs 26 0x923160212160a9406120321092b66094b261403121606120b19560944351a0519541543140315210619454914391b09150919031)) = box27639_11_gram15_run0 := by decide +kernel

private theorem box27639_11_gram15_run : box27639_11_gram14_left.bind (run row27639Orientation.signs 26 0x923160212160a9406120321092b66094b261403121606120b19560944351a0519541543140315210619454914391b09150919031) = box27639_11_gram15_run0 :=
  box27639_11_gram15_run0_eq

private def box27639_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_11_gram15_run0 0 0 1 11 (41024606506548) false).map Grid.toRows)
private def box27639_11_gram15_left : Option (Grid 12) := box27639_11_gram15_leftRows.map Grid.ofRows
private theorem box27639_11_gram15_left_eq : splitChild? row27639Orientation.signs box27639_11_gram15_run0 0 0 1 11 (41024606506548) false = box27639_11_gram15_left := by decide +kernel

private def box27639_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_11_gram15_run0 0 0 1 11 (41024606506548) true).map Grid.toRows)
private def box27639_11_gram15_right : Option (Grid 12) := box27639_11_gram15_rightRows.map Grid.ofRows
private theorem box27639_11_gram15_right_eq : splitChild? row27639Orientation.signs box27639_11_gram15_run0 0 0 1 11 (41024606506548) true = box27639_11_gram15_right := by decide +kernel

private def box27639_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_11_gram15_left.bind (run row27639Orientation.signs 18 0x913232919231321092b6b26121303295529052a992b695b1b2619231a2902160b2103210))).map Grid.toRows)
private def box27639_11_gram16_run0 : Option (Grid 12) := box27639_11_gram16_run0Rows.map Grid.ofRows
private theorem box27639_11_gram16_run0_eq : (box27639_11_gram15_left.bind (run row27639Orientation.signs 18 0x913232919231321092b6b26121303295529052a992b695b1b2619231a2902160b2103210)) = box27639_11_gram16_run0 := by decide +kernel

private theorem box27639_11_gram16_run : box27639_11_gram15_left.bind (run row27639Orientation.signs 18 0x913232919231321092b6b26121303295529052a992b695b1b2619231a2902160b2103210) = box27639_11_gram16_run0 :=
  box27639_11_gram16_run0_eq

def box27639_11_gram16 : Tree 12 := .close 18 0x913232919231321092b6b26121303295529052a992b695b1b2619231a2902160b2103210
private theorem box27639_11_gram16_checked : box27639_11_gram16.checkToFrom row27639Orientation.signs (fun _ => false) box27639_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box27639_11_gram16_run (by decide +kernel)

private def box27639_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_11_gram15_right.bind (run row27639Orientation.signs 1 0xb091))).map Grid.toRows)
private def box27639_11_gram17_run0 : Option (Grid 12) := box27639_11_gram17_run0Rows.map Grid.ofRows
private theorem box27639_11_gram17_run0_eq : (box27639_11_gram15_right.bind (run row27639Orientation.signs 1 0xb091)) = box27639_11_gram17_run0 := by decide +kernel

private theorem box27639_11_gram17_run : box27639_11_gram15_right.bind (run row27639Orientation.signs 1 0xb091) = box27639_11_gram17_run0 :=
  box27639_11_gram17_run0_eq

def box27639_11_gram17 : Tree 12 := .close 1 0xb091
private theorem box27639_11_gram17_checked : box27639_11_gram17.checkToFrom row27639Orientation.signs (fun _ => false) box27639_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box27639_11_gram17_run (by decide +kernel)

def box27639_11_gram15 : Tree 12 := .split 26 0x923160212160a9406120321092b66094b261403121606120b19560944351a0519541543140315210619454914391b09150919031 1 11 (41024606506548) box27639_11_gram16 box27639_11_gram17
private theorem box27639_11_gram15_checked : box27639_11_gram15.checkToFrom row27639Orientation.signs (fun _ => false) box27639_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box27639_11_gram15_run box27639_11_gram15_left_eq box27639_11_gram15_right_eq box27639_11_gram16_checked box27639_11_gram17_checked

private def box27639_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_11_gram14_right.bind (run row27639Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27639_11_gram18_run0 : Option (Grid 12) := box27639_11_gram18_run0Rows.map Grid.ofRows
private theorem box27639_11_gram18_run0_eq : (box27639_11_gram14_right.bind (run row27639Orientation.signs 1 0x9051)) = box27639_11_gram18_run0 := by decide +kernel

private theorem box27639_11_gram18_run : box27639_11_gram14_right.bind (run row27639Orientation.signs 1 0x9051) = box27639_11_gram18_run0 :=
  box27639_11_gram18_run0_eq

def box27639_11_gram18 : Tree 12 := .close 1 0x9051
private theorem box27639_11_gram18_checked : box27639_11_gram18.checkToFrom row27639Orientation.signs (fun _ => false) box27639_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box27639_11_gram18_run (by decide +kernel)

def box27639_11_gram14 : Tree 12 := .split 2 0xa19596b1 1 9 (184471254877593) box27639_11_gram15 box27639_11_gram18
private theorem box27639_11_gram14_checked : box27639_11_gram14.checkToFrom row27639Orientation.signs (fun _ => false) box27639_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box27639_11_gram14_run box27639_11_gram14_left_eq box27639_11_gram14_right_eq box27639_11_gram15_checked box27639_11_gram18_checked

def box27639_11_gram6 : Tree 12 := .split 1 0xa195 1 9 (165724656012436) box27639_11_gram7 box27639_11_gram14
private theorem box27639_11_gram6_checked : box27639_11_gram6.checkToFrom row27639Orientation.signs (fun _ => false) box27639_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27639_11_gram6_run box27639_11_gram6_left_eq box27639_11_gram6_right_eq box27639_11_gram7_checked box27639_11_gram14_checked

def box27639_11_gram0 : Tree 12 := .split 2 0x86b19140 1 9 (126840235362682) box27639_11_gram1 box27639_11_gram6
private theorem box27639_11_gram0_checked : box27639_11_gram0.checkToFrom row27639Orientation.signs (fun _ => false) box27639_11_start = true :=
  Tree.checkToFrom_split_eq box27639_11_gram0_run box27639_11_gram0_left_eq box27639_11_gram0_right_eq box27639_11_gram1_checked box27639_11_gram6_checked

def box27639_11 : CoherenceTree 12 := .box box27639_11_gram0

theorem box27639_11_checked : box27639_11.withAngles row27639Pattern row27639Orientation.signs row27639Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27639Pattern) (s := row27639Orientation.signs) (cuts := row27639Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27639_11_gram0)
    box27639_11_start_eq box27639_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
