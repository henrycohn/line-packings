module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27639 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27639_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27639Pattern row27639Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27639_0_start : Option (Grid 12) := box27639_0_startRows.map Grid.ofRows
private theorem box27639_0_start_eq : (some (angleStart row27639Pattern row27639Cuts (203787883138514, 204157319045446))) = box27639_0_start := by decide +kernel

private theorem box27639_0_gram0_run : box27639_0_start.bind (run row27639Orientation.signs 0 0x0) = box27639_0_start :=
  run_from_zero row27639Orientation.signs 0 box27639_0_start

private def box27639_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_0_start 0 0 1 9 (122461523356815) false).map Grid.toRows)
private def box27639_0_gram0_left : Option (Grid 12) := box27639_0_gram0_leftRows.map Grid.ofRows
private theorem box27639_0_gram0_left_eq : splitChild? row27639Orientation.signs box27639_0_start 0 0 1 9 (122461523356815) false = box27639_0_gram0_left := by decide +kernel

private def box27639_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_0_start 0 0 1 9 (122461523356815) true).map Grid.toRows)
private def box27639_0_gram0_right : Option (Grid 12) := box27639_0_gram0_rightRows.map Grid.ofRows
private theorem box27639_0_gram0_right_eq : splitChild? row27639Orientation.signs box27639_0_start 0 0 1 9 (122461523356815) true = box27639_0_gram0_right := by decide +kernel

private def box27639_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_0_gram0_left.bind (run row27639Orientation.signs 2 0x96819861))).map Grid.toRows)
private def box27639_0_gram1_run0 : Option (Grid 12) := box27639_0_gram1_run0Rows.map Grid.ofRows
private theorem box27639_0_gram1_run0_eq : (box27639_0_gram0_left.bind (run row27639Orientation.signs 2 0x96819861)) = box27639_0_gram1_run0 := by decide +kernel

private theorem box27639_0_gram1_run : box27639_0_gram0_left.bind (run row27639Orientation.signs 2 0x96819861) = box27639_0_gram1_run0 :=
  box27639_0_gram1_run0_eq

private def box27639_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_0_gram1_run0 0 0 1 11 (59930355063743) false).map Grid.toRows)
private def box27639_0_gram1_left : Option (Grid 12) := box27639_0_gram1_leftRows.map Grid.ofRows
private theorem box27639_0_gram1_left_eq : splitChild? row27639Orientation.signs box27639_0_gram1_run0 0 0 1 11 (59930355063743) false = box27639_0_gram1_left := by decide +kernel

private def box27639_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_0_gram1_run0 0 0 1 11 (59930355063743) true).map Grid.toRows)
private def box27639_0_gram1_right : Option (Grid 12) := box27639_0_gram1_rightRows.map Grid.ofRows
private theorem box27639_0_gram1_right_eq : splitChild? row27639Orientation.signs box27639_0_gram1_run0 0 0 1 11 (59930355063743) true = box27639_0_gram1_right := by decide +kernel

private def box27639_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_0_gram1_left.bind (run row27639Orientation.signs 4 0x918698b196b191b6))).map Grid.toRows)
private def box27639_0_gram2_run0 : Option (Grid 12) := box27639_0_gram2_run0Rows.map Grid.ofRows
private theorem box27639_0_gram2_run0_eq : (box27639_0_gram1_left.bind (run row27639Orientation.signs 4 0x918698b196b191b6)) = box27639_0_gram2_run0 := by decide +kernel

private theorem box27639_0_gram2_run : box27639_0_gram1_left.bind (run row27639Orientation.signs 4 0x918698b196b191b6) = box27639_0_gram2_run0 :=
  box27639_0_gram2_run0_eq

def box27639_0_gram2 : Tree 12 := .close 4 0x918698b196b191b6
private theorem box27639_0_gram2_checked : box27639_0_gram2.checkToFrom row27639Orientation.signs (fun _ => false) box27639_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box27639_0_gram2_run (by decide +kernel)

private def box27639_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_0_gram1_right.bind (run row27639Orientation.signs 7 0x9186916565b196b898b6b18686b1))).map Grid.toRows)
private def box27639_0_gram3_run0 : Option (Grid 12) := box27639_0_gram3_run0Rows.map Grid.ofRows
private theorem box27639_0_gram3_run0_eq : (box27639_0_gram1_right.bind (run row27639Orientation.signs 7 0x9186916565b196b898b6b18686b1)) = box27639_0_gram3_run0 := by decide +kernel

private theorem box27639_0_gram3_run : box27639_0_gram1_right.bind (run row27639Orientation.signs 7 0x9186916565b196b898b6b18686b1) = box27639_0_gram3_run0 :=
  box27639_0_gram3_run0_eq

private def box27639_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_0_gram3_run0 0 0 1 9 (86601906198987) false).map Grid.toRows)
private def box27639_0_gram3_left : Option (Grid 12) := box27639_0_gram3_leftRows.map Grid.ofRows
private theorem box27639_0_gram3_left_eq : splitChild? row27639Orientation.signs box27639_0_gram3_run0 0 0 1 9 (86601906198987) false = box27639_0_gram3_left := by decide +kernel

private def box27639_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_0_gram3_run0 0 0 1 9 (86601906198987) true).map Grid.toRows)
private def box27639_0_gram3_right : Option (Grid 12) := box27639_0_gram3_rightRows.map Grid.ofRows
private theorem box27639_0_gram3_right_eq : splitChild? row27639Orientation.signs box27639_0_gram3_run0 0 0 1 9 (86601906198987) true = box27639_0_gram3_right := by decide +kernel

private def box27639_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_0_gram3_left.bind (run row27639Orientation.signs 9 0x916561848493869165914391968198619561))).map Grid.toRows)
private def box27639_0_gram4_run0 : Option (Grid 12) := box27639_0_gram4_run0Rows.map Grid.ofRows
private theorem box27639_0_gram4_run0_eq : (box27639_0_gram3_left.bind (run row27639Orientation.signs 9 0x916561848493869165914391968198619561)) = box27639_0_gram4_run0 := by decide +kernel

private theorem box27639_0_gram4_run : box27639_0_gram3_left.bind (run row27639Orientation.signs 9 0x916561848493869165914391968198619561) = box27639_0_gram4_run0 :=
  box27639_0_gram4_run0_eq

def box27639_0_gram4 : Tree 12 := .close 9 0x916561848493869165914391968198619561
private theorem box27639_0_gram4_checked : box27639_0_gram4.checkToFrom row27639Orientation.signs (fun _ => false) box27639_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box27639_0_gram4_run (by decide +kernel)

private def box27639_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_0_gram3_right.bind (run row27639Orientation.signs 18 0x612021a9a28792b66094a89196819861b261826140312160a19561946094819343919031))).map Grid.toRows)
private def box27639_0_gram5_run0 : Option (Grid 12) := box27639_0_gram5_run0Rows.map Grid.ofRows
private theorem box27639_0_gram5_run0_eq : (box27639_0_gram3_right.bind (run row27639Orientation.signs 18 0x612021a9a28792b66094a89196819861b261826140312160a19561946094819343919031)) = box27639_0_gram5_run0 := by decide +kernel

private theorem box27639_0_gram5_run : box27639_0_gram3_right.bind (run row27639Orientation.signs 18 0x612021a9a28792b66094a89196819861b261826140312160a19561946094819343919031) = box27639_0_gram5_run0 :=
  box27639_0_gram5_run0_eq

def box27639_0_gram5 : Tree 12 := .close 18 0x612021a9a28792b66094a89196819861b261826140312160a19561946094819343919031
private theorem box27639_0_gram5_checked : box27639_0_gram5.checkToFrom row27639Orientation.signs (fun _ => false) box27639_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box27639_0_gram5_run (by decide +kernel)

def box27639_0_gram3 : Tree 12 := .split 7 0x9186916565b196b898b6b18686b1 1 9 (86601906198987) box27639_0_gram4 box27639_0_gram5
private theorem box27639_0_gram3_checked : box27639_0_gram3.checkToFrom row27639Orientation.signs (fun _ => false) box27639_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box27639_0_gram3_run box27639_0_gram3_left_eq box27639_0_gram3_right_eq box27639_0_gram4_checked box27639_0_gram5_checked

def box27639_0_gram1 : Tree 12 := .split 2 0x96819861 1 11 (59930355063743) box27639_0_gram2 box27639_0_gram3
private theorem box27639_0_gram1_checked : box27639_0_gram1.checkToFrom row27639Orientation.signs (fun _ => false) box27639_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27639_0_gram1_run box27639_0_gram1_left_eq box27639_0_gram1_right_eq box27639_0_gram2_checked box27639_0_gram3_checked

private def box27639_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_0_gram0_right.bind (run row27639Orientation.signs 1 0xa195))).map Grid.toRows)
private def box27639_0_gram6_run0 : Option (Grid 12) := box27639_0_gram6_run0Rows.map Grid.ofRows
private theorem box27639_0_gram6_run0_eq : (box27639_0_gram0_right.bind (run row27639Orientation.signs 1 0xa195)) = box27639_0_gram6_run0 := by decide +kernel

private theorem box27639_0_gram6_run : box27639_0_gram0_right.bind (run row27639Orientation.signs 1 0xa195) = box27639_0_gram6_run0 :=
  box27639_0_gram6_run0_eq

private def box27639_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_0_gram6_run0 0 0 1 11 (59930355063743) false).map Grid.toRows)
private def box27639_0_gram6_left : Option (Grid 12) := box27639_0_gram6_leftRows.map Grid.ofRows
private theorem box27639_0_gram6_left_eq : splitChild? row27639Orientation.signs box27639_0_gram6_run0 0 0 1 11 (59930355063743) false = box27639_0_gram6_left := by decide +kernel

private def box27639_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_0_gram6_run0 0 0 1 11 (59930355063743) true).map Grid.toRows)
private def box27639_0_gram6_right : Option (Grid 12) := box27639_0_gram6_rightRows.map Grid.ofRows
private theorem box27639_0_gram6_right_eq : splitChild? row27639Orientation.signs box27639_0_gram6_run0 0 0 1 11 (59930355063743) true = box27639_0_gram6_right := by decide +kernel

private theorem box27639_0_gram7_run : box27639_0_gram6_left.bind (run row27639Orientation.signs 0 0x0) = box27639_0_gram6_left :=
  run_from_zero row27639Orientation.signs 0 box27639_0_gram6_left

private def box27639_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_0_gram6_left 0 0 1 9 (163309421201130) false).map Grid.toRows)
private def box27639_0_gram7_left : Option (Grid 12) := box27639_0_gram7_leftRows.map Grid.ofRows
private theorem box27639_0_gram7_left_eq : splitChild? row27639Orientation.signs box27639_0_gram6_left 0 0 1 9 (163309421201130) false = box27639_0_gram7_left := by decide +kernel

private def box27639_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_0_gram6_left 0 0 1 9 (163309421201130) true).map Grid.toRows)
private def box27639_0_gram7_right : Option (Grid 12) := box27639_0_gram7_rightRows.map Grid.ofRows
private theorem box27639_0_gram7_right_eq : splitChild? row27639Orientation.signs box27639_0_gram6_left 0 0 1 9 (163309421201130) true = box27639_0_gram7_right := by decide +kernel

private def box27639_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_0_gram7_left.bind (run row27639Orientation.signs 13 0x2160619496816021216061946094849381934391968198619031))).map Grid.toRows)
private def box27639_0_gram8_run0 : Option (Grid 12) := box27639_0_gram8_run0Rows.map Grid.ofRows
private theorem box27639_0_gram8_run0_eq : (box27639_0_gram7_left.bind (run row27639Orientation.signs 13 0x2160619496816021216061946094849381934391968198619031)) = box27639_0_gram8_run0 := by decide +kernel

private theorem box27639_0_gram8_run : box27639_0_gram7_left.bind (run row27639Orientation.signs 13 0x2160619496816021216061946094849381934391968198619031) = box27639_0_gram8_run0 :=
  box27639_0_gram8_run0_eq

private def box27639_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_0_gram8_run0 0 0 1 11 (36770116568826) false).map Grid.toRows)
private def box27639_0_gram8_left : Option (Grid 12) := box27639_0_gram8_leftRows.map Grid.ofRows
private theorem box27639_0_gram8_left_eq : splitChild? row27639Orientation.signs box27639_0_gram8_run0 0 0 1 11 (36770116568826) false = box27639_0_gram8_left := by decide +kernel

private def box27639_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_0_gram8_run0 0 0 1 11 (36770116568826) true).map Grid.toRows)
private def box27639_0_gram8_right : Option (Grid 12) := box27639_0_gram8_rightRows.map Grid.ofRows
private theorem box27639_0_gram8_right_eq : splitChild? row27639Orientation.signs box27639_0_gram8_run0 0 0 1 11 (36770116568826) true = box27639_0_gram8_right := by decide +kernel

private def box27639_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_0_gram8_left.bind (run row27639Orientation.signs 3 0xb481b461b061))).map Grid.toRows)
private def box27639_0_gram9_run0 : Option (Grid 12) := box27639_0_gram9_run0Rows.map Grid.ofRows
private theorem box27639_0_gram9_run0_eq : (box27639_0_gram8_left.bind (run row27639Orientation.signs 3 0xb481b461b061)) = box27639_0_gram9_run0 := by decide +kernel

private theorem box27639_0_gram9_run : box27639_0_gram8_left.bind (run row27639Orientation.signs 3 0xb481b461b061) = box27639_0_gram9_run0 :=
  box27639_0_gram9_run0_eq

private def box27639_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_0_gram9_run0 0 0 1 9 (142885472278972) false).map Grid.toRows)
private def box27639_0_gram9_left : Option (Grid 12) := box27639_0_gram9_leftRows.map Grid.ofRows
private theorem box27639_0_gram9_left_eq : splitChild? row27639Orientation.signs box27639_0_gram9_run0 0 0 1 9 (142885472278972) false = box27639_0_gram9_left := by decide +kernel

private def box27639_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_0_gram9_run0 0 0 1 9 (142885472278972) true).map Grid.toRows)
private def box27639_0_gram9_right : Option (Grid 12) := box27639_0_gram9_rightRows.map Grid.ofRows
private theorem box27639_0_gram9_right_eq : splitChild? row27639Orientation.signs box27639_0_gram9_run0 0 0 1 9 (142885472278972) true = box27639_0_gram9_right := by decide +kernel

private def box27639_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_0_gram9_left.bind (run row27639Orientation.signs 2 0x96b19681))).map Grid.toRows)
private def box27639_0_gram10_run0 : Option (Grid 12) := box27639_0_gram10_run0Rows.map Grid.ofRows
private theorem box27639_0_gram10_run0_eq : (box27639_0_gram9_left.bind (run row27639Orientation.signs 2 0x96b19681)) = box27639_0_gram10_run0 := by decide +kernel

private theorem box27639_0_gram10_run : box27639_0_gram9_left.bind (run row27639Orientation.signs 2 0x96b19681) = box27639_0_gram10_run0 :=
  box27639_0_gram10_run0_eq

def box27639_0_gram10 : Tree 12 := .close 2 0x96b19681
private theorem box27639_0_gram10_checked : box27639_0_gram10.checkToFrom row27639Orientation.signs (fun _ => false) box27639_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box27639_0_gram10_run (by decide +kernel)

private def box27639_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_0_gram9_right.bind (run row27639Orientation.signs 8 0x612021b66094b2106194b09440919031))).map Grid.toRows)
private def box27639_0_gram11_run0 : Option (Grid 12) := box27639_0_gram11_run0Rows.map Grid.ofRows
private theorem box27639_0_gram11_run0_eq : (box27639_0_gram9_right.bind (run row27639Orientation.signs 8 0x612021b66094b2106194b09440919031)) = box27639_0_gram11_run0 := by decide +kernel

private theorem box27639_0_gram11_run : box27639_0_gram9_right.bind (run row27639Orientation.signs 8 0x612021b66094b2106194b09440919031) = box27639_0_gram11_run0 :=
  box27639_0_gram11_run0_eq

def box27639_0_gram11 : Tree 12 := .close 8 0x612021b66094b2106194b09440919031
private theorem box27639_0_gram11_checked : box27639_0_gram11.checkToFrom row27639Orientation.signs (fun _ => false) box27639_0_gram9_right = true :=
  Tree.checkToFrom_close_eq box27639_0_gram11_run (by decide +kernel)

def box27639_0_gram9 : Tree 12 := .split 3 0xb481b461b061 1 9 (142885472278972) box27639_0_gram10 box27639_0_gram11
private theorem box27639_0_gram9_checked : box27639_0_gram9.checkToFrom row27639Orientation.signs (fun _ => false) box27639_0_gram8_left = true :=
  Tree.checkToFrom_split_eq box27639_0_gram9_run box27639_0_gram9_left_eq box27639_0_gram9_right_eq box27639_0_gram10_checked box27639_0_gram11_checked

private def box27639_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_0_gram8_right.bind (run row27639Orientation.signs 6 0x846192b686b165b1b2613210))).map Grid.toRows)
private def box27639_0_gram12_run0 : Option (Grid 12) := box27639_0_gram12_run0Rows.map Grid.ofRows
private theorem box27639_0_gram12_run0_eq : (box27639_0_gram8_right.bind (run row27639Orientation.signs 6 0x846192b686b165b1b2613210)) = box27639_0_gram12_run0 := by decide +kernel

private theorem box27639_0_gram12_run : box27639_0_gram8_right.bind (run row27639Orientation.signs 6 0x846192b686b165b1b2613210) = box27639_0_gram12_run0 :=
  box27639_0_gram12_run0_eq

private def box27639_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_0_gram12_run0 0 0 1 9 (142885472278972) false).map Grid.toRows)
private def box27639_0_gram12_left : Option (Grid 12) := box27639_0_gram12_leftRows.map Grid.ofRows
private theorem box27639_0_gram12_left_eq : splitChild? row27639Orientation.signs box27639_0_gram12_run0 0 0 1 9 (142885472278972) false = box27639_0_gram12_left := by decide +kernel

private def box27639_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_0_gram12_run0 0 0 1 9 (142885472278972) true).map Grid.toRows)
private def box27639_0_gram12_right : Option (Grid 12) := box27639_0_gram12_rightRows.map Grid.ofRows
private theorem box27639_0_gram12_right_eq : splitChild? row27639Orientation.signs box27639_0_gram12_run0 0 0 1 9 (142885472278972) true = box27639_0_gram12_right := by decide +kernel

private def box27639_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_0_gram12_left.bind (run row27639Orientation.signs 22 0xa287a295526365b163916381926182615261a841923121909230612060948493819343914091968198619031))).map Grid.toRows)
private def box27639_0_gram13_run0 : Option (Grid 12) := box27639_0_gram13_run0Rows.map Grid.ofRows
private theorem box27639_0_gram13_run0_eq : (box27639_0_gram12_left.bind (run row27639Orientation.signs 22 0xa287a295526365b163916381926182615261a841923121909230612060948493819343914091968198619031)) = box27639_0_gram13_run0 := by decide +kernel

private theorem box27639_0_gram13_run : box27639_0_gram12_left.bind (run row27639Orientation.signs 22 0xa287a295526365b163916381926182615261a841923121909230612060948493819343914091968198619031) = box27639_0_gram13_run0 :=
  box27639_0_gram13_run0_eq

def box27639_0_gram13 : Tree 12 := .close 22 0xa287a295526365b163916381926182615261a841923121909230612060948493819343914091968198619031
private theorem box27639_0_gram13_checked : box27639_0_gram13.checkToFrom row27639Orientation.signs (fun _ => false) box27639_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box27639_0_gram13_run (by decide +kernel)

private def box27639_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_0_gram12_right.bind (run row27639Orientation.signs 11 0x30616341602121606120609463814031602143919031))).map Grid.toRows)
private def box27639_0_gram14_run0 : Option (Grid 12) := box27639_0_gram14_run0Rows.map Grid.ofRows
private theorem box27639_0_gram14_run0_eq : (box27639_0_gram12_right.bind (run row27639Orientation.signs 11 0x30616341602121606120609463814031602143919031)) = box27639_0_gram14_run0 := by decide +kernel

private theorem box27639_0_gram14_run : box27639_0_gram12_right.bind (run row27639Orientation.signs 11 0x30616341602121606120609463814031602143919031) = box27639_0_gram14_run0 :=
  box27639_0_gram14_run0_eq

def box27639_0_gram14 : Tree 12 := .close 11 0x30616341602121606120609463814031602143919031
private theorem box27639_0_gram14_checked : box27639_0_gram14.checkToFrom row27639Orientation.signs (fun _ => false) box27639_0_gram12_right = true :=
  Tree.checkToFrom_close_eq box27639_0_gram14_run (by decide +kernel)

def box27639_0_gram12 : Tree 12 := .split 6 0x846192b686b165b1b2613210 1 9 (142885472278972) box27639_0_gram13 box27639_0_gram14
private theorem box27639_0_gram12_checked : box27639_0_gram12.checkToFrom row27639Orientation.signs (fun _ => false) box27639_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box27639_0_gram12_run box27639_0_gram12_left_eq box27639_0_gram12_right_eq box27639_0_gram13_checked box27639_0_gram14_checked

def box27639_0_gram8 : Tree 12 := .split 13 0x2160619496816021216061946094849381934391968198619031 1 11 (36770116568826) box27639_0_gram9 box27639_0_gram12
private theorem box27639_0_gram8_checked : box27639_0_gram8.checkToFrom row27639Orientation.signs (fun _ => false) box27639_0_gram7_left = true :=
  Tree.checkToFrom_split_eq box27639_0_gram8_run box27639_0_gram8_left_eq box27639_0_gram8_right_eq box27639_0_gram9_checked box27639_0_gram12_checked

private def box27639_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_0_gram7_right.bind (run row27639Orientation.signs 13 0x6021216060212160a34160212160a195609498b196b143919031))).map Grid.toRows)
private def box27639_0_gram15_run0 : Option (Grid 12) := box27639_0_gram15_run0Rows.map Grid.ofRows
private theorem box27639_0_gram15_run0_eq : (box27639_0_gram7_right.bind (run row27639Orientation.signs 13 0x6021216060212160a34160212160a195609498b196b143919031)) = box27639_0_gram15_run0 := by decide +kernel

private theorem box27639_0_gram15_run : box27639_0_gram7_right.bind (run row27639Orientation.signs 13 0x6021216060212160a34160212160a195609498b196b143919031) = box27639_0_gram15_run0 :=
  box27639_0_gram15_run0_eq

private def box27639_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_0_gram15_run0 0 0 1 11 (36770116568826) false).map Grid.toRows)
private def box27639_0_gram15_left : Option (Grid 12) := box27639_0_gram15_leftRows.map Grid.ofRows
private theorem box27639_0_gram15_left_eq : splitChild? row27639Orientation.signs box27639_0_gram15_run0 0 0 1 11 (36770116568826) false = box27639_0_gram15_left := by decide +kernel

private def box27639_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_0_gram15_run0 0 0 1 11 (36770116568826) true).map Grid.toRows)
private def box27639_0_gram15_right : Option (Grid 12) := box27639_0_gram15_rightRows.map Grid.ofRows
private theorem box27639_0_gram15_right_eq : splitChild? row27639Orientation.signs box27639_0_gram15_run0 0 0 1 11 (36770116568826) true = box27639_0_gram15_right := by decide +kernel

private theorem box27639_0_gram16_run : box27639_0_gram15_left.bind (run row27639Orientation.signs 0 0x0) = box27639_0_gram15_left :=
  run_from_zero row27639Orientation.signs 0 box27639_0_gram15_left

private def box27639_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_0_gram15_left 0 0 1 9 (183733370123288) false).map Grid.toRows)
private def box27639_0_gram16_left : Option (Grid 12) := box27639_0_gram16_leftRows.map Grid.ofRows
private theorem box27639_0_gram16_left_eq : splitChild? row27639Orientation.signs box27639_0_gram15_left 0 0 1 9 (183733370123288) false = box27639_0_gram16_left := by decide +kernel

private def box27639_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_0_gram15_left 0 0 1 9 (183733370123288) true).map Grid.toRows)
private def box27639_0_gram16_right : Option (Grid 12) := box27639_0_gram16_rightRows.map Grid.ofRows
private theorem box27639_0_gram16_right_eq : splitChild? row27639Orientation.signs box27639_0_gram15_left 0 0 1 9 (183733370123288) true = box27639_0_gram16_right := by decide +kernel

private def box27639_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_0_gram16_left.bind (run row27639Orientation.signs 32 0xa872a8328261326163416321a390a290a9409230213063206120321082a7a28792b6a395a09532656094a06286b165b182b1b26182615261a651a84163414031602184904390a290a940923021306120b210321052a9a28792b63265b09460948043a06286b165b16381b4618461b26182615261a651a84198416341b4314031b321602184904390a290216092306120b2103210a28792b6b0946094804386b165b1b4618461b2618261a841b43140316021439021606120609486b1b3818461a051403160212160521061946094849381934391b091509140919031))).map Grid.toRows)
private def box27639_0_gram17_run0 : Option (Grid 12) := box27639_0_gram17_run0Rows.map Grid.ofRows
private theorem box27639_0_gram17_run0_eq : (box27639_0_gram16_left.bind (run row27639Orientation.signs 32 0xa872a8328261326163416321a390a290a9409230213063206120321082a7a28792b6a395a09532656094a06286b165b182b1b26182615261a651a84163414031602184904390a290a940923021306120b210321052a9a28792b63265b09460948043a06286b165b16381b4618461b26182615261a651a84198416341b4314031b321602184904390a290216092306120b2103210a28792b6b0946094804386b165b1b4618461b2618261a841b43140316021439021606120609486b1b3818461a051403160212160521061946094849381934391b091509140919031)) = box27639_0_gram17_run0 := by decide +kernel

private def box27639_0_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_0_gram17_run0.bind (run row27639Orientation.signs 32 0xa872a8328261326163416321a390a290a9409230213063206120321082a7a28792b6a395a09532656094a06286b165b182b1b26182615261a651a84163414031602184904390a290a940923021306120b210321052a9a28792b63265b09460948043a06286b165b16381b4618461b26182615261a651a84198416341b4314031b321602184904390a290216092306120b2103210a28792b6b0946094))).map Grid.toRows)
private def box27639_0_gram17_run32 : Option (Grid 12) := box27639_0_gram17_run32Rows.map Grid.ofRows
private theorem box27639_0_gram17_run32_eq : (box27639_0_gram17_run0.bind (run row27639Orientation.signs 32 0xa872a8328261326163416321a390a290a9409230213063206120321082a7a28792b6a395a09532656094a06286b165b182b1b26182615261a651a84163414031602184904390a290a940923021306120b210321052a9a28792b63265b09460948043a06286b165b16381b4618461b26182615261a651a84198416341b4314031b321602184904390a290216092306120b2103210a28792b6b0946094)) = box27639_0_gram17_run32 := by decide +kernel

private def box27639_0_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_0_gram17_run32.bind (run row27639Orientation.signs 32 0xa872a8328261326163416321a390a290a9409230213063206120321082a7a28792b6a395a09532656094a06286b165b182b1b26182615261a651a84163414031602184904390a290a940923021306120b210321052a9a28792b63265))).map Grid.toRows)
private def box27639_0_gram17_run64 : Option (Grid 12) := box27639_0_gram17_run64Rows.map Grid.ofRows
private theorem box27639_0_gram17_run64_eq : (box27639_0_gram17_run32.bind (run row27639Orientation.signs 32 0xa872a8328261326163416321a390a290a9409230213063206120321082a7a28792b6a395a09532656094a06286b165b182b1b26182615261a651a84163414031602184904390a290a940923021306120b210321052a9a28792b63265)) = box27639_0_gram17_run64 := by decide +kernel

private def box27639_0_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_0_gram17_run64.bind (run row27639Orientation.signs 14 0xa872a8328261326163416321a390a290a94092302130632061203210))).map Grid.toRows)
private def box27639_0_gram17_run96 : Option (Grid 12) := box27639_0_gram17_run96Rows.map Grid.ofRows
private theorem box27639_0_gram17_run96_eq : (box27639_0_gram17_run64.bind (run row27639Orientation.signs 14 0xa872a8328261326163416321a390a290a94092302130632061203210)) = box27639_0_gram17_run96 := by decide +kernel

private theorem box27639_0_gram17_run : box27639_0_gram16_left.bind (run row27639Orientation.signs 110 0xa872a8328261326163416321a390a290a9409230213063206120321082a7a28792b6a395a09532656094a06286b165b182b1b26182615261a651a84163414031602184904390a290a940923021306120b210321052a9a28792b63265b09460948043a06286b165b16381b4618461b26182615261a651a84198416341b4314031b321602184904390a290216092306120b2103210a28792b6b0946094804386b165b1b4618461b2618261a841b43140316021439021606120609486b1b3818461a051403160212160521061946094849381934391b091509140919031) = box27639_0_gram17_run96 :=
  run_from_eq row27639Orientation.signs 32 78 0xa872a8328261326163416321a390a290a9409230213063206120321082a7a28792b6a395a09532656094a06286b165b182b1b26182615261a651a84163414031602184904390a290a940923021306120b210321052a9a28792b63265b09460948043a06286b165b16381b4618461b26182615261a651a84198416341b4314031b321602184904390a290216092306120b2103210a28792b6b0946094804386b165b1b4618461b2618261a841b43140316021439021606120609486b1b3818461a051403160212160521061946094849381934391b091509140919031 box27639_0_gram17_run0_eq (run_from_eq row27639Orientation.signs 32 46 0xa872a8328261326163416321a390a290a9409230213063206120321082a7a28792b6a395a09532656094a06286b165b182b1b26182615261a651a84163414031602184904390a290a940923021306120b210321052a9a28792b63265b09460948043a06286b165b16381b4618461b26182615261a651a84198416341b4314031b321602184904390a290216092306120b2103210a28792b6b0946094 box27639_0_gram17_run32_eq (run_from_eq row27639Orientation.signs 32 14 0xa872a8328261326163416321a390a290a9409230213063206120321082a7a28792b6a395a09532656094a06286b165b182b1b26182615261a651a84163414031602184904390a290a940923021306120b210321052a9a28792b63265 box27639_0_gram17_run64_eq (box27639_0_gram17_run96_eq)))

def box27639_0_gram17 : Tree 12 := .close 110 0xa872a8328261326163416321a390a290a9409230213063206120321082a7a28792b6a395a09532656094a06286b165b182b1b26182615261a651a84163414031602184904390a290a940923021306120b210321052a9a28792b63265b09460948043a06286b165b16381b4618461b26182615261a651a84198416341b4314031b321602184904390a290216092306120b2103210a28792b6b0946094804386b165b1b4618461b2618261a841b43140316021439021606120609486b1b3818461a051403160212160521061946094849381934391b091509140919031
private theorem box27639_0_gram17_checked : box27639_0_gram17.checkToFrom row27639Orientation.signs (fun _ => false) box27639_0_gram16_left = true :=
  Tree.checkToFrom_close_eq box27639_0_gram17_run (by decide +kernel)

private def box27639_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_0_gram16_right.bind (run row27639Orientation.signs 1 0x9351))).map Grid.toRows)
private def box27639_0_gram18_run0 : Option (Grid 12) := box27639_0_gram18_run0Rows.map Grid.ofRows
private theorem box27639_0_gram18_run0_eq : (box27639_0_gram16_right.bind (run row27639Orientation.signs 1 0x9351)) = box27639_0_gram18_run0 := by decide +kernel

private theorem box27639_0_gram18_run : box27639_0_gram16_right.bind (run row27639Orientation.signs 1 0x9351) = box27639_0_gram18_run0 :=
  box27639_0_gram18_run0_eq

def box27639_0_gram18 : Tree 12 := .close 1 0x9351
private theorem box27639_0_gram18_checked : box27639_0_gram18.checkToFrom row27639Orientation.signs (fun _ => false) box27639_0_gram16_right = true :=
  Tree.checkToFrom_close_eq box27639_0_gram18_run (by decide +kernel)

def box27639_0_gram16 : Tree 12 := .split 0 0x0 1 9 (183733370123288) box27639_0_gram17 box27639_0_gram18
private theorem box27639_0_gram16_checked : box27639_0_gram16.checkToFrom row27639Orientation.signs (fun _ => false) box27639_0_gram15_left = true :=
  Tree.checkToFrom_split_eq box27639_0_gram16_run box27639_0_gram16_left_eq box27639_0_gram16_right_eq box27639_0_gram17_checked box27639_0_gram18_checked

private theorem box27639_0_gram19_run : box27639_0_gram15_right.bind (run row27639Orientation.signs 0 0x0) = box27639_0_gram15_right :=
  run_from_zero row27639Orientation.signs 0 box27639_0_gram15_right

private def box27639_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_0_gram15_right 0 0 1 9 (183733370123288) false).map Grid.toRows)
private def box27639_0_gram19_left : Option (Grid 12) := box27639_0_gram19_leftRows.map Grid.ofRows
private theorem box27639_0_gram19_left_eq : splitChild? row27639Orientation.signs box27639_0_gram15_right 0 0 1 9 (183733370123288) false = box27639_0_gram19_left := by decide +kernel

private def box27639_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_0_gram15_right 0 0 1 9 (183733370123288) true).map Grid.toRows)
private def box27639_0_gram19_right : Option (Grid 12) := box27639_0_gram19_rightRows.map Grid.ofRows
private theorem box27639_0_gram19_right_eq : splitChild? row27639Orientation.signs box27639_0_gram15_right 0 0 1 9 (183733370123288) true = box27639_0_gram19_right := by decide +kernel

private def box27639_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_0_gram19_left.bind (run row27639Orientation.signs 7 0x612021b6b21061946094b0919031))).map Grid.toRows)
private def box27639_0_gram20_run0 : Option (Grid 12) := box27639_0_gram20_run0Rows.map Grid.ofRows
private theorem box27639_0_gram20_run0_eq : (box27639_0_gram19_left.bind (run row27639Orientation.signs 7 0x612021b6b21061946094b0919031)) = box27639_0_gram20_run0 := by decide +kernel

private theorem box27639_0_gram20_run : box27639_0_gram19_left.bind (run row27639Orientation.signs 7 0x612021b6b21061946094b0919031) = box27639_0_gram20_run0 :=
  box27639_0_gram20_run0_eq

def box27639_0_gram20 : Tree 12 := .close 7 0x612021b6b21061946094b0919031
private theorem box27639_0_gram20_checked : box27639_0_gram20.checkToFrom row27639Orientation.signs (fun _ => false) box27639_0_gram19_left = true :=
  Tree.checkToFrom_close_eq box27639_0_gram20_run (by decide +kernel)

private def box27639_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_0_gram19_right.bind (run row27639Orientation.signs 1 0x9351))).map Grid.toRows)
private def box27639_0_gram21_run0 : Option (Grid 12) := box27639_0_gram21_run0Rows.map Grid.ofRows
private theorem box27639_0_gram21_run0_eq : (box27639_0_gram19_right.bind (run row27639Orientation.signs 1 0x9351)) = box27639_0_gram21_run0 := by decide +kernel

private theorem box27639_0_gram21_run : box27639_0_gram19_right.bind (run row27639Orientation.signs 1 0x9351) = box27639_0_gram21_run0 :=
  box27639_0_gram21_run0_eq

def box27639_0_gram21 : Tree 12 := .close 1 0x9351
private theorem box27639_0_gram21_checked : box27639_0_gram21.checkToFrom row27639Orientation.signs (fun _ => false) box27639_0_gram19_right = true :=
  Tree.checkToFrom_close_eq box27639_0_gram21_run (by decide +kernel)

def box27639_0_gram19 : Tree 12 := .split 0 0x0 1 9 (183733370123288) box27639_0_gram20 box27639_0_gram21
private theorem box27639_0_gram19_checked : box27639_0_gram19.checkToFrom row27639Orientation.signs (fun _ => false) box27639_0_gram15_right = true :=
  Tree.checkToFrom_split_eq box27639_0_gram19_run box27639_0_gram19_left_eq box27639_0_gram19_right_eq box27639_0_gram20_checked box27639_0_gram21_checked

def box27639_0_gram15 : Tree 12 := .split 13 0x6021216060212160a34160212160a195609498b196b143919031 1 11 (36770116568826) box27639_0_gram16 box27639_0_gram19
private theorem box27639_0_gram15_checked : box27639_0_gram15.checkToFrom row27639Orientation.signs (fun _ => false) box27639_0_gram7_right = true :=
  Tree.checkToFrom_split_eq box27639_0_gram15_run box27639_0_gram15_left_eq box27639_0_gram15_right_eq box27639_0_gram16_checked box27639_0_gram19_checked

def box27639_0_gram7 : Tree 12 := .split 0 0x0 1 9 (163309421201130) box27639_0_gram8 box27639_0_gram15
private theorem box27639_0_gram7_checked : box27639_0_gram7.checkToFrom row27639Orientation.signs (fun _ => false) box27639_0_gram6_left = true :=
  Tree.checkToFrom_split_eq box27639_0_gram7_run box27639_0_gram7_left_eq box27639_0_gram7_right_eq box27639_0_gram8_checked box27639_0_gram15_checked

private def box27639_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_0_gram6_right.bind (run row27639Orientation.signs 1 0x86b1))).map Grid.toRows)
private def box27639_0_gram22_run0 : Option (Grid 12) := box27639_0_gram22_run0Rows.map Grid.ofRows
private theorem box27639_0_gram22_run0_eq : (box27639_0_gram6_right.bind (run row27639Orientation.signs 1 0x86b1)) = box27639_0_gram22_run0 := by decide +kernel

private theorem box27639_0_gram22_run : box27639_0_gram6_right.bind (run row27639Orientation.signs 1 0x86b1) = box27639_0_gram22_run0 :=
  box27639_0_gram22_run0_eq

private def box27639_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_0_gram22_run0 0 0 1 9 (156473728635042) false).map Grid.toRows)
private def box27639_0_gram22_left : Option (Grid 12) := box27639_0_gram22_leftRows.map Grid.ofRows
private theorem box27639_0_gram22_left_eq : splitChild? row27639Orientation.signs box27639_0_gram22_run0 0 0 1 9 (156473728635042) false = box27639_0_gram22_left := by decide +kernel

private def box27639_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_0_gram22_run0 0 0 1 9 (156473728635042) true).map Grid.toRows)
private def box27639_0_gram22_right : Option (Grid 12) := box27639_0_gram22_rightRows.map Grid.ofRows
private theorem box27639_0_gram22_right_eq : splitChild? row27639Orientation.signs box27639_0_gram22_run0 0 0 1 9 (156473728635042) true = box27639_0_gram22_right := by decide +kernel

private def box27639_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_0_gram22_left.bind (run row27639Orientation.signs 32 0x6193635252612190321052a9a28792b66395a2959253216032103295928365b1b26182615261a84160212160321092b6b18665b1849163818461b261602121606120609481939861403160212160b1866194609484934391968198619031))).map Grid.toRows)
private def box27639_0_gram23_run0 : Option (Grid 12) := box27639_0_gram23_run0Rows.map Grid.ofRows
private theorem box27639_0_gram23_run0_eq : (box27639_0_gram22_left.bind (run row27639Orientation.signs 32 0x6193635252612190321052a9a28792b66395a2959253216032103295928365b1b26182615261a84160212160321092b6b18665b1849163818461b261602121606120609481939861403160212160b1866194609484934391968198619031)) = box27639_0_gram23_run0 := by decide +kernel

private def box27639_0_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_0_gram23_run0.bind (run row27639Orientation.signs 15 0x6193635252612190321052a9a28792b66395a29592532160321032959283))).map Grid.toRows)
private def box27639_0_gram23_run32 : Option (Grid 12) := box27639_0_gram23_run32Rows.map Grid.ofRows
private theorem box27639_0_gram23_run32_eq : (box27639_0_gram23_run0.bind (run row27639Orientation.signs 15 0x6193635252612190321052a9a28792b66395a29592532160321032959283)) = box27639_0_gram23_run32 := by decide +kernel

private theorem box27639_0_gram23_run : box27639_0_gram22_left.bind (run row27639Orientation.signs 47 0x6193635252612190321052a9a28792b66395a2959253216032103295928365b1b26182615261a84160212160321092b6b18665b1849163818461b261602121606120609481939861403160212160b1866194609484934391968198619031) = box27639_0_gram23_run32 :=
  run_from_eq row27639Orientation.signs 32 15 0x6193635252612190321052a9a28792b66395a2959253216032103295928365b1b26182615261a84160212160321092b6b18665b1849163818461b261602121606120609481939861403160212160b1866194609484934391968198619031 box27639_0_gram23_run0_eq (box27639_0_gram23_run32_eq)

def box27639_0_gram23 : Tree 12 := .close 47 0x6193635252612190321052a9a28792b66395a2959253216032103295928365b1b26182615261a84160212160321092b6b18665b1849163818461b261602121606120609481939861403160212160b1866194609484934391968198619031
private theorem box27639_0_gram23_checked : box27639_0_gram23.checkToFrom row27639Orientation.signs (fun _ => false) box27639_0_gram22_left = true :=
  Tree.checkToFrom_close_eq box27639_0_gram23_run (by decide +kernel)

private def box27639_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_0_gram22_right.bind (run row27639Orientation.signs 1 0xb091))).map Grid.toRows)
private def box27639_0_gram24_run0 : Option (Grid 12) := box27639_0_gram24_run0Rows.map Grid.ofRows
private theorem box27639_0_gram24_run0_eq : (box27639_0_gram22_right.bind (run row27639Orientation.signs 1 0xb091)) = box27639_0_gram24_run0 := by decide +kernel

private theorem box27639_0_gram24_run : box27639_0_gram22_right.bind (run row27639Orientation.signs 1 0xb091) = box27639_0_gram24_run0 :=
  box27639_0_gram24_run0_eq

def box27639_0_gram24 : Tree 12 := .close 1 0xb091
private theorem box27639_0_gram24_checked : box27639_0_gram24.checkToFrom row27639Orientation.signs (fun _ => false) box27639_0_gram22_right = true :=
  Tree.checkToFrom_close_eq box27639_0_gram24_run (by decide +kernel)

def box27639_0_gram22 : Tree 12 := .split 1 0x86b1 1 9 (156473728635042) box27639_0_gram23 box27639_0_gram24
private theorem box27639_0_gram22_checked : box27639_0_gram22.checkToFrom row27639Orientation.signs (fun _ => false) box27639_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box27639_0_gram22_run box27639_0_gram22_left_eq box27639_0_gram22_right_eq box27639_0_gram23_checked box27639_0_gram24_checked

def box27639_0_gram6 : Tree 12 := .split 1 0xa195 1 11 (59930355063743) box27639_0_gram7 box27639_0_gram22
private theorem box27639_0_gram6_checked : box27639_0_gram6.checkToFrom row27639Orientation.signs (fun _ => false) box27639_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27639_0_gram6_run box27639_0_gram6_left_eq box27639_0_gram6_right_eq box27639_0_gram7_checked box27639_0_gram22_checked

def box27639_0_gram0 : Tree 12 := .split 0 0x0 1 9 (122461523356815) box27639_0_gram1 box27639_0_gram6
private theorem box27639_0_gram0_checked : box27639_0_gram0.checkToFrom row27639Orientation.signs (fun _ => false) box27639_0_start = true :=
  Tree.checkToFrom_split_eq box27639_0_gram0_run box27639_0_gram0_left_eq box27639_0_gram0_right_eq box27639_0_gram1_checked box27639_0_gram6_checked

def box27639_0 : CoherenceTree 12 := .box box27639_0_gram0

theorem box27639_0_checked : box27639_0.withAngles row27639Pattern row27639Orientation.signs row27639Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27639Pattern) (s := row27639Orientation.signs) (cuts := row27639Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27639_0_gram0)
    box27639_0_start_eq box27639_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
