module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27639 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27639_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27639Pattern row27639Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box27639_10_start : Option (Grid 12) := box27639_10_startRows.map Grid.ofRows
private theorem box27639_10_start_eq : (some (angleStart row27639Pattern row27639Cuts (207482242207841, 207851678114774))) = box27639_10_start := by decide +kernel

private def box27639_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_10_start.bind (run row27639Orientation.signs 2 0x86b19140))).map Grid.toRows)
private def box27639_10_gram0_run0 : Option (Grid 12) := box27639_10_gram0_run0Rows.map Grid.ofRows
private theorem box27639_10_gram0_run0_eq : (box27639_10_start.bind (run row27639Orientation.signs 2 0x86b19140)) = box27639_10_gram0_run0 := by decide +kernel

private theorem box27639_10_gram0_run : box27639_10_start.bind (run row27639Orientation.signs 2 0x86b19140) = box27639_10_gram0_run0 :=
  box27639_10_gram0_run0_eq

private def box27639_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_10_gram0_run0 0 0 1 9 (126913955578578) false).map Grid.toRows)
private def box27639_10_gram0_left : Option (Grid 12) := box27639_10_gram0_leftRows.map Grid.ofRows
private theorem box27639_10_gram0_left_eq : splitChild? row27639Orientation.signs box27639_10_gram0_run0 0 0 1 9 (126913955578578) false = box27639_10_gram0_left := by decide +kernel

private def box27639_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_10_gram0_run0 0 0 1 9 (126913955578578) true).map Grid.toRows)
private def box27639_10_gram0_right : Option (Grid 12) := box27639_10_gram0_rightRows.map Grid.ofRows
private theorem box27639_10_gram0_right_eq : splitChild? row27639Orientation.signs box27639_10_gram0_run0 0 0 1 9 (126913955578578) true = box27639_10_gram0_right := by decide +kernel

private def box27639_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_10_gram0_left.bind (run row27639Orientation.signs 1 0x9681))).map Grid.toRows)
private def box27639_10_gram1_run0 : Option (Grid 12) := box27639_10_gram1_run0Rows.map Grid.ofRows
private theorem box27639_10_gram1_run0_eq : (box27639_10_gram0_left.bind (run row27639Orientation.signs 1 0x9681)) = box27639_10_gram1_run0 := by decide +kernel

private theorem box27639_10_gram1_run : box27639_10_gram0_left.bind (run row27639Orientation.signs 1 0x9681) = box27639_10_gram1_run0 :=
  box27639_10_gram1_run0_eq

private def box27639_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_10_gram1_run0 0 0 1 9 (87608609857980) false).map Grid.toRows)
private def box27639_10_gram1_left : Option (Grid 12) := box27639_10_gram1_leftRows.map Grid.ofRows
private theorem box27639_10_gram1_left_eq : splitChild? row27639Orientation.signs box27639_10_gram1_run0 0 0 1 9 (87608609857980) false = box27639_10_gram1_left := by decide +kernel

private def box27639_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_10_gram1_run0 0 0 1 9 (87608609857980) true).map Grid.toRows)
private def box27639_10_gram1_right : Option (Grid 12) := box27639_10_gram1_rightRows.map Grid.ofRows
private theorem box27639_10_gram1_right_eq : splitChild? row27639Orientation.signs box27639_10_gram1_run0 0 0 1 9 (87608609857980) true = box27639_10_gram1_right := by decide +kernel

private def box27639_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_10_gram1_left.bind (run row27639Orientation.signs 10 0x943143b9b486b386639484938691439196819861))).map Grid.toRows)
private def box27639_10_gram2_run0 : Option (Grid 12) := box27639_10_gram2_run0Rows.map Grid.ofRows
private theorem box27639_10_gram2_run0_eq : (box27639_10_gram1_left.bind (run row27639Orientation.signs 10 0x943143b9b486b386639484938691439196819861)) = box27639_10_gram2_run0 := by decide +kernel

private theorem box27639_10_gram2_run : box27639_10_gram1_left.bind (run row27639Orientation.signs 10 0x943143b9b486b386639484938691439196819861) = box27639_10_gram2_run0 :=
  box27639_10_gram2_run0_eq

def box27639_10_gram2 : Tree 12 := .close 10 0x943143b9b486b386639484938691439196819861
private theorem box27639_10_gram2_checked : box27639_10_gram2.checkToFrom row27639Orientation.signs (fun _ => false) box27639_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box27639_10_gram2_run (by decide +kernel)

private def box27639_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_10_gram1_right.bind (run row27639Orientation.signs 14 0x61949681986121606194819396819861619481934391968198619031))).map Grid.toRows)
private def box27639_10_gram3_run0 : Option (Grid 12) := box27639_10_gram3_run0Rows.map Grid.ofRows
private theorem box27639_10_gram3_run0_eq : (box27639_10_gram1_right.bind (run row27639Orientation.signs 14 0x61949681986121606194819396819861619481934391968198619031)) = box27639_10_gram3_run0 := by decide +kernel

private theorem box27639_10_gram3_run : box27639_10_gram1_right.bind (run row27639Orientation.signs 14 0x61949681986121606194819396819861619481934391968198619031) = box27639_10_gram3_run0 :=
  box27639_10_gram3_run0_eq

private def box27639_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_10_gram3_run0 0 0 1 11 (57007189293535) false).map Grid.toRows)
private def box27639_10_gram3_left : Option (Grid 12) := box27639_10_gram3_leftRows.map Grid.ofRows
private theorem box27639_10_gram3_left_eq : splitChild? row27639Orientation.signs box27639_10_gram3_run0 0 0 1 11 (57007189293535) false = box27639_10_gram3_left := by decide +kernel

private def box27639_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_10_gram3_run0 0 0 1 11 (57007189293535) true).map Grid.toRows)
private def box27639_10_gram3_right : Option (Grid 12) := box27639_10_gram3_rightRows.map Grid.ofRows
private theorem box27639_10_gram3_right_eq : splitChild? row27639Orientation.signs box27639_10_gram3_run0 0 0 1 11 (57007189293535) true = box27639_10_gram3_right := by decide +kernel

private def box27639_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_10_gram3_left.bind (run row27639Orientation.signs 3 0x918698b196b1))).map Grid.toRows)
private def box27639_10_gram4_run0 : Option (Grid 12) := box27639_10_gram4_run0Rows.map Grid.ofRows
private theorem box27639_10_gram4_run0_eq : (box27639_10_gram3_left.bind (run row27639Orientation.signs 3 0x918698b196b1)) = box27639_10_gram4_run0 := by decide +kernel

private theorem box27639_10_gram4_run : box27639_10_gram3_left.bind (run row27639Orientation.signs 3 0x918698b196b1) = box27639_10_gram4_run0 :=
  box27639_10_gram4_run0_eq

def box27639_10_gram4 : Tree 12 := .close 3 0x918698b196b1
private theorem box27639_10_gram4_checked : box27639_10_gram4.checkToFrom row27639Orientation.signs (fun _ => false) box27639_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box27639_10_gram4_run (by decide +kernel)

private def box27639_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_10_gram3_right.bind (run row27639Orientation.signs 32 0x623163212130321063b9b396b38661949683b392b2619261326163212130321063b9b39898b6b386619496833261923163212130321063b9b386326163212130321032612190b39898b692b6b26192312190321092b663956394925365b1b26152612190321092b661949253b26152612190321096b898b692b6b286b186619465b18261219096b898b692b6b286b18686b1b261))).map Grid.toRows)
private def box27639_10_gram5_run0 : Option (Grid 12) := box27639_10_gram5_run0Rows.map Grid.ofRows
private theorem box27639_10_gram5_run0_eq : (box27639_10_gram3_right.bind (run row27639Orientation.signs 32 0x623163212130321063b9b396b38661949683b392b2619261326163212130321063b9b39898b6b386619496833261923163212130321063b9b386326163212130321032612190b39898b692b6b26192312190321092b663956394925365b1b26152612190321092b661949253b26152612190321096b898b692b6b286b186619465b18261219096b898b692b6b286b18686b1b261)) = box27639_10_gram5_run0 := by decide +kernel

private def box27639_10_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_10_gram5_run0.bind (run row27639Orientation.signs 32 0x623163212130321063b9b396b38661949683b392b2619261326163212130321063b9b39898b6b386619496833261923163212130321063b9b386326163212130321032612190b39898b692b6b261923121903210))).map Grid.toRows)
private def box27639_10_gram5_run32 : Option (Grid 12) := box27639_10_gram5_run32Rows.map Grid.ofRows
private theorem box27639_10_gram5_run32_eq : (box27639_10_gram5_run0.bind (run row27639Orientation.signs 32 0x623163212130321063b9b396b38661949683b392b2619261326163212130321063b9b39898b6b386619496833261923163212130321063b9b386326163212130321032612190b39898b692b6b261923121903210)) = box27639_10_gram5_run32 := by decide +kernel

private def box27639_10_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_10_gram5_run32.bind (run row27639Orientation.signs 10 0x623163212130321063b9b396b38661949683b392))).map Grid.toRows)
private def box27639_10_gram5_run64 : Option (Grid 12) := box27639_10_gram5_run64Rows.map Grid.ofRows
private theorem box27639_10_gram5_run64_eq : (box27639_10_gram5_run32.bind (run row27639Orientation.signs 10 0x623163212130321063b9b396b38661949683b392)) = box27639_10_gram5_run64 := by decide +kernel

private theorem box27639_10_gram5_run : box27639_10_gram3_right.bind (run row27639Orientation.signs 74 0x623163212130321063b9b396b38661949683b392b2619261326163212130321063b9b39898b6b386619496833261923163212130321063b9b386326163212130321032612190b39898b692b6b26192312190321092b663956394925365b1b26152612190321092b661949253b26152612190321096b898b692b6b286b186619465b18261219096b898b692b6b286b18686b1b261) = box27639_10_gram5_run64 :=
  run_from_eq row27639Orientation.signs 32 42 0x623163212130321063b9b396b38661949683b392b2619261326163212130321063b9b39898b6b386619496833261923163212130321063b9b386326163212130321032612190b39898b692b6b26192312190321092b663956394925365b1b26152612190321092b661949253b26152612190321096b898b692b6b286b186619465b18261219096b898b692b6b286b18686b1b261 box27639_10_gram5_run0_eq (run_from_eq row27639Orientation.signs 32 10 0x623163212130321063b9b396b38661949683b392b2619261326163212130321063b9b39898b6b386619496833261923163212130321063b9b386326163212130321032612190b39898b692b6b261923121903210 box27639_10_gram5_run32_eq (box27639_10_gram5_run64_eq))

def box27639_10_gram5 : Tree 12 := .close 74 0x623163212130321063b9b396b38661949683b392b2619261326163212130321063b9b39898b6b386619496833261923163212130321063b9b386326163212130321032612190b39898b692b6b26192312190321092b663956394925365b1b26152612190321092b661949253b26152612190321096b898b692b6b286b186619465b18261219096b898b692b6b286b18686b1b261
private theorem box27639_10_gram5_checked : box27639_10_gram5.checkToFrom row27639Orientation.signs (fun _ => false) box27639_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box27639_10_gram5_run (by decide +kernel)

def box27639_10_gram3 : Tree 12 := .split 14 0x61949681986121606194819396819861619481934391968198619031 1 11 (57007189293535) box27639_10_gram4 box27639_10_gram5
private theorem box27639_10_gram3_checked : box27639_10_gram3.checkToFrom row27639Orientation.signs (fun _ => false) box27639_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box27639_10_gram3_run box27639_10_gram3_left_eq box27639_10_gram3_right_eq box27639_10_gram4_checked box27639_10_gram5_checked

def box27639_10_gram1 : Tree 12 := .split 1 0x9681 1 9 (87608609857980) box27639_10_gram2 box27639_10_gram3
private theorem box27639_10_gram1_checked : box27639_10_gram1.checkToFrom row27639Orientation.signs (fun _ => false) box27639_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27639_10_gram1_run box27639_10_gram1_left_eq box27639_10_gram1_right_eq box27639_10_gram2_checked box27639_10_gram3_checked

private def box27639_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_10_gram0_right.bind (run row27639Orientation.signs 1 0xa195))).map Grid.toRows)
private def box27639_10_gram6_run0 : Option (Grid 12) := box27639_10_gram6_run0Rows.map Grid.ofRows
private theorem box27639_10_gram6_run0_eq : (box27639_10_gram0_right.bind (run row27639Orientation.signs 1 0xa195)) = box27639_10_gram6_run0 := by decide +kernel

private theorem box27639_10_gram6_run : box27639_10_gram0_right.bind (run row27639Orientation.signs 1 0xa195) = box27639_10_gram6_run0 :=
  box27639_10_gram6_run0_eq

private def box27639_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_10_gram6_run0 0 0 1 9 (166219301299176) false).map Grid.toRows)
private def box27639_10_gram6_left : Option (Grid 12) := box27639_10_gram6_leftRows.map Grid.ofRows
private theorem box27639_10_gram6_left_eq : splitChild? row27639Orientation.signs box27639_10_gram6_run0 0 0 1 9 (166219301299176) false = box27639_10_gram6_left := by decide +kernel

private def box27639_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_10_gram6_run0 0 0 1 9 (166219301299176) true).map Grid.toRows)
private def box27639_10_gram6_right : Option (Grid 12) := box27639_10_gram6_rightRows.map Grid.ofRows
private theorem box27639_10_gram6_right_eq : splitChild? row27639Orientation.signs box27639_10_gram6_run0 0 0 1 9 (166219301299176) true = box27639_10_gram6_right := by decide +kernel

private def box27639_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_10_gram6_left.bind (run row27639Orientation.signs 15 0x602121606194609496814031602121606194609481934391968198619031))).map Grid.toRows)
private def box27639_10_gram7_run0 : Option (Grid 12) := box27639_10_gram7_run0Rows.map Grid.ofRows
private theorem box27639_10_gram7_run0_eq : (box27639_10_gram6_left.bind (run row27639Orientation.signs 15 0x602121606194609496814031602121606194609481934391968198619031)) = box27639_10_gram7_run0 := by decide +kernel

private theorem box27639_10_gram7_run : box27639_10_gram6_left.bind (run row27639Orientation.signs 15 0x602121606194609496814031602121606194609481934391968198619031) = box27639_10_gram7_run0 :=
  box27639_10_gram7_run0_eq

private def box27639_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_10_gram7_run0 0 0 1 11 (56539477158321) false).map Grid.toRows)
private def box27639_10_gram7_left : Option (Grid 12) := box27639_10_gram7_leftRows.map Grid.ofRows
private theorem box27639_10_gram7_left_eq : splitChild? row27639Orientation.signs box27639_10_gram7_run0 0 0 1 11 (56539477158321) false = box27639_10_gram7_left := by decide +kernel

private def box27639_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_10_gram7_run0 0 0 1 11 (56539477158321) true).map Grid.toRows)
private def box27639_10_gram7_right : Option (Grid 12) := box27639_10_gram7_rightRows.map Grid.ofRows
private theorem box27639_10_gram7_right_eq : splitChild? row27639Orientation.signs box27639_10_gram7_run0 0 0 1 11 (56539477158321) true = box27639_10_gram7_right := by decide +kernel

private def box27639_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_10_gram7_left.bind (run row27639Orientation.signs 3 0x602121603210))).map Grid.toRows)
private def box27639_10_gram8_run0 : Option (Grid 12) := box27639_10_gram8_run0Rows.map Grid.ofRows
private theorem box27639_10_gram8_run0_eq : (box27639_10_gram7_left.bind (run row27639Orientation.signs 3 0x602121603210)) = box27639_10_gram8_run0 := by decide +kernel

private theorem box27639_10_gram8_run : box27639_10_gram7_left.bind (run row27639Orientation.signs 3 0x602121603210) = box27639_10_gram8_run0 :=
  box27639_10_gram8_run0_eq

private def box27639_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_10_gram8_run0 0 0 1 9 (146566628438877) false).map Grid.toRows)
private def box27639_10_gram8_left : Option (Grid 12) := box27639_10_gram8_leftRows.map Grid.ofRows
private theorem box27639_10_gram8_left_eq : splitChild? row27639Orientation.signs box27639_10_gram8_run0 0 0 1 9 (146566628438877) false = box27639_10_gram8_left := by decide +kernel

private def box27639_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_10_gram8_run0 0 0 1 9 (146566628438877) true).map Grid.toRows)
private def box27639_10_gram8_right : Option (Grid 12) := box27639_10_gram8_rightRows.map Grid.ofRows
private theorem box27639_10_gram8_right_eq : splitChild? row27639Orientation.signs box27639_10_gram8_run0 0 0 1 9 (146566628438877) true = box27639_10_gram8_right := by decide +kernel

private def box27639_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_10_gram8_left.bind (run row27639Orientation.signs 24 0xb062b06160316321602121b06310b2103210b0946391b461b261b0616341602121606120609440316021216043919031))).map Grid.toRows)
private def box27639_10_gram9_run0 : Option (Grid 12) := box27639_10_gram9_run0Rows.map Grid.ofRows
private theorem box27639_10_gram9_run0_eq : (box27639_10_gram8_left.bind (run row27639Orientation.signs 24 0xb062b06160316321602121b06310b2103210b0946391b461b261b0616341602121606120609440316021216043919031)) = box27639_10_gram9_run0 := by decide +kernel

private theorem box27639_10_gram9_run : box27639_10_gram8_left.bind (run row27639Orientation.signs 24 0xb062b06160316321602121b06310b2103210b0946391b461b261b0616341602121606120609440316021216043919031) = box27639_10_gram9_run0 :=
  box27639_10_gram9_run0_eq

def box27639_10_gram9 : Tree 12 := .close 24 0xb062b06160316321602121b06310b2103210b0946391b461b261b0616341602121606120609440316021216043919031
private theorem box27639_10_gram9_checked : box27639_10_gram9.checkToFrom row27639Orientation.signs (fun _ => false) box27639_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box27639_10_gram9_run (by decide +kernel)

private def box27639_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_10_gram8_right.bind (run row27639Orientation.signs 32 0xa0838063a092a382a872926182613261806163419631923163216021a290a94021306120321082a7a287a09292618261326192316031a2902160a94063103210a28792b6a092b2618261a8419631923160212190a28792b68461b2618261a8416341923121606120321060949283638184618261a051a341403160212160a195619460948493819343915091409198619031))).map Grid.toRows)
private def box27639_10_gram10_run0 : Option (Grid 12) := box27639_10_gram10_run0Rows.map Grid.ofRows
private theorem box27639_10_gram10_run0_eq : (box27639_10_gram8_right.bind (run row27639Orientation.signs 32 0xa0838063a092a382a872926182613261806163419631923163216021a290a94021306120321082a7a287a09292618261326192316031a2902160a94063103210a28792b6a092b2618261a8419631923160212190a28792b68461b2618261a8416341923121606120321060949283638184618261a051a341403160212160a195619460948493819343915091409198619031)) = box27639_10_gram10_run0 := by decide +kernel

private def box27639_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_10_gram10_run0.bind (run row27639Orientation.signs 32 0xa0838063a092a382a872926182613261806163419631923163216021a290a94021306120321082a7a287a09292618261326192316031a2902160a94063103210a28792b6a092b2618261a841963192316021))).map Grid.toRows)
private def box27639_10_gram10_run32 : Option (Grid 12) := box27639_10_gram10_run32Rows.map Grid.ofRows
private theorem box27639_10_gram10_run32_eq : (box27639_10_gram10_run0.bind (run row27639Orientation.signs 32 0xa0838063a092a382a872926182613261806163419631923163216021a290a94021306120321082a7a287a09292618261326192316031a2902160a94063103210a28792b6a092b2618261a841963192316021)) = box27639_10_gram10_run32 := by decide +kernel

private def box27639_10_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_10_gram10_run32.bind (run row27639Orientation.signs 9 0xa0838063a092a382a8729261826132618061))).map Grid.toRows)
private def box27639_10_gram10_run64 : Option (Grid 12) := box27639_10_gram10_run64Rows.map Grid.ofRows
private theorem box27639_10_gram10_run64_eq : (box27639_10_gram10_run32.bind (run row27639Orientation.signs 9 0xa0838063a092a382a8729261826132618061)) = box27639_10_gram10_run64 := by decide +kernel

private theorem box27639_10_gram10_run : box27639_10_gram8_right.bind (run row27639Orientation.signs 73 0xa0838063a092a382a872926182613261806163419631923163216021a290a94021306120321082a7a287a09292618261326192316031a2902160a94063103210a28792b6a092b2618261a8419631923160212190a28792b68461b2618261a8416341923121606120321060949283638184618261a051a341403160212160a195619460948493819343915091409198619031) = box27639_10_gram10_run64 :=
  run_from_eq row27639Orientation.signs 32 41 0xa0838063a092a382a872926182613261806163419631923163216021a290a94021306120321082a7a287a09292618261326192316031a2902160a94063103210a28792b6a092b2618261a8419631923160212190a28792b68461b2618261a8416341923121606120321060949283638184618261a051a341403160212160a195619460948493819343915091409198619031 box27639_10_gram10_run0_eq (run_from_eq row27639Orientation.signs 32 9 0xa0838063a092a382a872926182613261806163419631923163216021a290a94021306120321082a7a287a09292618261326192316031a2902160a94063103210a28792b6a092b2618261a841963192316021 box27639_10_gram10_run32_eq (box27639_10_gram10_run64_eq))

def box27639_10_gram10 : Tree 12 := .close 73 0xa0838063a092a382a872926182613261806163419631923163216021a290a94021306120321082a7a287a09292618261326192316031a2902160a94063103210a28792b6a092b2618261a8419631923160212190a28792b68461b2618261a8416341923121606120321060949283638184618261a051a341403160212160a195619460948493819343915091409198619031
private theorem box27639_10_gram10_checked : box27639_10_gram10.checkToFrom row27639Orientation.signs (fun _ => false) box27639_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box27639_10_gram10_run (by decide +kernel)

def box27639_10_gram8 : Tree 12 := .split 3 0x602121603210 1 9 (146566628438877) box27639_10_gram9 box27639_10_gram10
private theorem box27639_10_gram8_checked : box27639_10_gram8.checkToFrom row27639Orientation.signs (fun _ => false) box27639_10_gram7_left = true :=
  Tree.checkToFrom_split_eq box27639_10_gram8_run box27639_10_gram8_left_eq box27639_10_gram8_right_eq box27639_10_gram9_checked box27639_10_gram10_checked

private def box27639_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_10_gram7_right.bind (run row27639Orientation.signs 31 0x321092b6b26192312160321092b6b2616021216060316021216096b898b66395603196b898b6639565b16381608196b898b6b1866194819398b196b186b1))).map Grid.toRows)
private def box27639_10_gram11_run0 : Option (Grid 12) := box27639_10_gram11_run0Rows.map Grid.ofRows
private theorem box27639_10_gram11_run0_eq : (box27639_10_gram7_right.bind (run row27639Orientation.signs 31 0x321092b6b26192312160321092b6b2616021216060316021216096b898b66395603196b898b6639565b16381608196b898b6b1866194819398b196b186b1)) = box27639_10_gram11_run0 := by decide +kernel

private theorem box27639_10_gram11_run : box27639_10_gram7_right.bind (run row27639Orientation.signs 31 0x321092b6b26192312160321092b6b2616021216060316021216096b898b66395603196b898b6639565b16381608196b898b6b1866194819398b196b186b1) = box27639_10_gram11_run0 :=
  box27639_10_gram11_run0_eq

private def box27639_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_10_gram11_run0 0 0 1 9 (146566628438877) false).map Grid.toRows)
private def box27639_10_gram11_left : Option (Grid 12) := box27639_10_gram11_leftRows.map Grid.ofRows
private theorem box27639_10_gram11_left_eq : splitChild? row27639Orientation.signs box27639_10_gram11_run0 0 0 1 9 (146566628438877) false = box27639_10_gram11_left := by decide +kernel

private def box27639_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_10_gram11_run0 0 0 1 9 (146566628438877) true).map Grid.toRows)
private def box27639_10_gram11_right : Option (Grid 12) := box27639_10_gram11_rightRows.map Grid.ofRows
private theorem box27639_10_gram11_right_eq : splitChild? row27639Orientation.signs box27639_10_gram11_run0 0 0 1 9 (146566628438877) true = box27639_10_gram11_right := by decide +kernel

private def box27639_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_10_gram11_left.bind (run row27639Orientation.signs 30 0x526121306120321052a9a28792b6a295609465b1b261826152613261a84192314031219092b6326563946194849381934391b2615261923190312190))).map Grid.toRows)
private def box27639_10_gram12_run0 : Option (Grid 12) := box27639_10_gram12_run0Rows.map Grid.ofRows
private theorem box27639_10_gram12_run0_eq : (box27639_10_gram11_left.bind (run row27639Orientation.signs 30 0x526121306120321052a9a28792b6a295609465b1b261826152613261a84192314031219092b6326563946194849381934391b2615261923190312190)) = box27639_10_gram12_run0 := by decide +kernel

private theorem box27639_10_gram12_run : box27639_10_gram11_left.bind (run row27639Orientation.signs 30 0x526121306120321052a9a28792b6a295609465b1b261826152613261a84192314031219092b6326563946194849381934391b2615261923190312190) = box27639_10_gram12_run0 :=
  box27639_10_gram12_run0_eq

def box27639_10_gram12 : Tree 12 := .close 30 0x526121306120321052a9a28792b6a295609465b1b261826152613261a84192314031219092b6326563946194849381934391b2615261923190312190
private theorem box27639_10_gram12_checked : box27639_10_gram12.checkToFrom row27639Orientation.signs (fun _ => false) box27639_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box27639_10_gram12_run (by decide +kernel)

private def box27639_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_10_gram11_right.bind (run row27639Orientation.signs 1 0xb091))).map Grid.toRows)
private def box27639_10_gram13_run0 : Option (Grid 12) := box27639_10_gram13_run0Rows.map Grid.ofRows
private theorem box27639_10_gram13_run0_eq : (box27639_10_gram11_right.bind (run row27639Orientation.signs 1 0xb091)) = box27639_10_gram13_run0 := by decide +kernel

private theorem box27639_10_gram13_run : box27639_10_gram11_right.bind (run row27639Orientation.signs 1 0xb091) = box27639_10_gram13_run0 :=
  box27639_10_gram13_run0_eq

def box27639_10_gram13 : Tree 12 := .close 1 0xb091
private theorem box27639_10_gram13_checked : box27639_10_gram13.checkToFrom row27639Orientation.signs (fun _ => false) box27639_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box27639_10_gram13_run (by decide +kernel)

def box27639_10_gram11 : Tree 12 := .split 31 0x321092b6b26192312160321092b6b2616021216060316021216096b898b66395603196b898b6639565b16381608196b898b6b1866194819398b196b186b1 1 9 (146566628438877) box27639_10_gram12 box27639_10_gram13
private theorem box27639_10_gram11_checked : box27639_10_gram11.checkToFrom row27639Orientation.signs (fun _ => false) box27639_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box27639_10_gram11_run box27639_10_gram11_left_eq box27639_10_gram11_right_eq box27639_10_gram12_checked box27639_10_gram13_checked

def box27639_10_gram7 : Tree 12 := .split 15 0x602121606194609496814031602121606194609481934391968198619031 1 11 (56539477158321) box27639_10_gram8 box27639_10_gram11
private theorem box27639_10_gram7_checked : box27639_10_gram7.checkToFrom row27639Orientation.signs (fun _ => false) box27639_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box27639_10_gram7_run box27639_10_gram7_left_eq box27639_10_gram7_right_eq box27639_10_gram8_checked box27639_10_gram11_checked

private def box27639_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_10_gram6_right.bind (run row27639Orientation.signs 1 0x96b1))).map Grid.toRows)
private def box27639_10_gram14_run0 : Option (Grid 12) := box27639_10_gram14_run0Rows.map Grid.ofRows
private theorem box27639_10_gram14_run0_eq : (box27639_10_gram6_right.bind (run row27639Orientation.signs 1 0x96b1)) = box27639_10_gram14_run0 := by decide +kernel

private theorem box27639_10_gram14_run : box27639_10_gram6_right.bind (run row27639Orientation.signs 1 0x96b1) = box27639_10_gram14_run0 :=
  box27639_10_gram14_run0_eq

private def box27639_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_10_gram14_run0 0 0 1 9 (185429867418096) false).map Grid.toRows)
private def box27639_10_gram14_left : Option (Grid 12) := box27639_10_gram14_leftRows.map Grid.ofRows
private theorem box27639_10_gram14_left_eq : splitChild? row27639Orientation.signs box27639_10_gram14_run0 0 0 1 9 (185429867418096) false = box27639_10_gram14_left := by decide +kernel

private def box27639_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_10_gram14_run0 0 0 1 9 (185429867418096) true).map Grid.toRows)
private def box27639_10_gram14_right : Option (Grid 12) := box27639_10_gram14_rightRows.map Grid.ofRows
private theorem box27639_10_gram14_right_eq : splitChild? row27639Orientation.signs box27639_10_gram14_run0 0 0 1 9 (185429867418096) true = box27639_10_gram14_right := by decide +kernel

private def box27639_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_10_gram14_left.bind (run row27639Orientation.signs 14 0x602121606021216060212160612060944031435154914391b0919031))).map Grid.toRows)
private def box27639_10_gram15_run0 : Option (Grid 12) := box27639_10_gram15_run0Rows.map Grid.ofRows
private theorem box27639_10_gram15_run0_eq : (box27639_10_gram14_left.bind (run row27639Orientation.signs 14 0x602121606021216060212160612060944031435154914391b0919031)) = box27639_10_gram15_run0 := by decide +kernel

private theorem box27639_10_gram15_run : box27639_10_gram14_left.bind (run row27639Orientation.signs 14 0x602121606021216060212160612060944031435154914391b0919031) = box27639_10_gram15_run0 :=
  box27639_10_gram15_run0_eq

private def box27639_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_10_gram15_run0 0 0 1 11 (41304347999287) false).map Grid.toRows)
private def box27639_10_gram15_left : Option (Grid 12) := box27639_10_gram15_leftRows.map Grid.ofRows
private theorem box27639_10_gram15_left_eq : splitChild? row27639Orientation.signs box27639_10_gram15_run0 0 0 1 11 (41304347999287) false = box27639_10_gram15_left := by decide +kernel

private def box27639_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_10_gram15_run0 0 0 1 11 (41304347999287) true).map Grid.toRows)
private def box27639_10_gram15_right : Option (Grid 12) := box27639_10_gram15_rightRows.map Grid.ofRows
private theorem box27639_10_gram15_right_eq : splitChild? row27639Orientation.signs box27639_10_gram15_run0 0 0 1 11 (41304347999287) true = box27639_10_gram15_right := by decide +kernel

private def box27639_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_10_gram15_left.bind (run row27639Orientation.signs 5 0x92b6b2612160b2103210))).map Grid.toRows)
private def box27639_10_gram16_run0 : Option (Grid 12) := box27639_10_gram16_run0Rows.map Grid.ofRows
private theorem box27639_10_gram16_run0_eq : (box27639_10_gram15_left.bind (run row27639Orientation.signs 5 0x92b6b2612160b2103210)) = box27639_10_gram16_run0 := by decide +kernel

private theorem box27639_10_gram16_run : box27639_10_gram15_left.bind (run row27639Orientation.signs 5 0x92b6b2612160b2103210) = box27639_10_gram16_run0 :=
  box27639_10_gram16_run0_eq

private def box27639_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_10_gram16_run0 0 0 1 9 (175824584358636) false).map Grid.toRows)
private def box27639_10_gram16_left : Option (Grid 12) := box27639_10_gram16_leftRows.map Grid.ofRows
private theorem box27639_10_gram16_left_eq : splitChild? row27639Orientation.signs box27639_10_gram16_run0 0 0 1 9 (175824584358636) false = box27639_10_gram16_left := by decide +kernel

private def box27639_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_10_gram16_run0 0 0 1 9 (175824584358636) true).map Grid.toRows)
private def box27639_10_gram16_right : Option (Grid 12) := box27639_10_gram16_rightRows.map Grid.ofRows
private theorem box27639_10_gram16_right_eq : splitChild? row27639Orientation.signs box27639_10_gram16_run0 0 0 1 9 (175824584358636) true = box27639_10_gram16_right := by decide +kernel

private def box27639_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_10_gram16_left.bind (run row27639Orientation.signs 18 0x2163635265b132b1b361b26163415290219061205210609495b143915091409192319031))).map Grid.toRows)
private def box27639_10_gram17_run0 : Option (Grid 12) := box27639_10_gram17_run0Rows.map Grid.ofRows
private theorem box27639_10_gram17_run0_eq : (box27639_10_gram16_left.bind (run row27639Orientation.signs 18 0x2163635265b132b1b361b26163415290219061205210609495b143915091409192319031)) = box27639_10_gram17_run0 := by decide +kernel

private theorem box27639_10_gram17_run : box27639_10_gram16_left.bind (run row27639Orientation.signs 18 0x2163635265b132b1b361b26163415290219061205210609495b143915091409192319031) = box27639_10_gram17_run0 :=
  box27639_10_gram17_run0_eq

def box27639_10_gram17 : Tree 12 := .close 18 0x2163635265b132b1b361b26163415290219061205210609495b143915091409192319031
private theorem box27639_10_gram17_checked : box27639_10_gram17.checkToFrom row27639Orientation.signs (fun _ => false) box27639_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box27639_10_gram17_run (by decide +kernel)

private def box27639_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_10_gram16_right.bind (run row27639Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27639_10_gram18_run0 : Option (Grid 12) := box27639_10_gram18_run0Rows.map Grid.ofRows
private theorem box27639_10_gram18_run0_eq : (box27639_10_gram16_right.bind (run row27639Orientation.signs 1 0x9051)) = box27639_10_gram18_run0 := by decide +kernel

private theorem box27639_10_gram18_run : box27639_10_gram16_right.bind (run row27639Orientation.signs 1 0x9051) = box27639_10_gram18_run0 :=
  box27639_10_gram18_run0_eq

def box27639_10_gram18 : Tree 12 := .close 1 0x9051
private theorem box27639_10_gram18_checked : box27639_10_gram18.checkToFrom row27639Orientation.signs (fun _ => false) box27639_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box27639_10_gram18_run (by decide +kernel)

def box27639_10_gram16 : Tree 12 := .split 5 0x92b6b2612160b2103210 1 9 (175824584358636) box27639_10_gram17 box27639_10_gram18
private theorem box27639_10_gram16_checked : box27639_10_gram16.checkToFrom row27639Orientation.signs (fun _ => false) box27639_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box27639_10_gram16_run box27639_10_gram16_left_eq box27639_10_gram16_right_eq box27639_10_gram17_checked box27639_10_gram18_checked

private def box27639_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_10_gram15_right.bind (run row27639Orientation.signs 1 0xb091))).map Grid.toRows)
private def box27639_10_gram19_run0 : Option (Grid 12) := box27639_10_gram19_run0Rows.map Grid.ofRows
private theorem box27639_10_gram19_run0_eq : (box27639_10_gram15_right.bind (run row27639Orientation.signs 1 0xb091)) = box27639_10_gram19_run0 := by decide +kernel

private theorem box27639_10_gram19_run : box27639_10_gram15_right.bind (run row27639Orientation.signs 1 0xb091) = box27639_10_gram19_run0 :=
  box27639_10_gram19_run0_eq

def box27639_10_gram19 : Tree 12 := .close 1 0xb091
private theorem box27639_10_gram19_checked : box27639_10_gram19.checkToFrom row27639Orientation.signs (fun _ => false) box27639_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box27639_10_gram19_run (by decide +kernel)

def box27639_10_gram15 : Tree 12 := .split 14 0x602121606021216060212160612060944031435154914391b0919031 1 11 (41304347999287) box27639_10_gram16 box27639_10_gram19
private theorem box27639_10_gram15_checked : box27639_10_gram15.checkToFrom row27639Orientation.signs (fun _ => false) box27639_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box27639_10_gram15_run box27639_10_gram15_left_eq box27639_10_gram15_right_eq box27639_10_gram16_checked box27639_10_gram19_checked

private def box27639_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_10_gram14_right.bind (run row27639Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27639_10_gram20_run0 : Option (Grid 12) := box27639_10_gram20_run0Rows.map Grid.ofRows
private theorem box27639_10_gram20_run0_eq : (box27639_10_gram14_right.bind (run row27639Orientation.signs 1 0x9051)) = box27639_10_gram20_run0 := by decide +kernel

private theorem box27639_10_gram20_run : box27639_10_gram14_right.bind (run row27639Orientation.signs 1 0x9051) = box27639_10_gram20_run0 :=
  box27639_10_gram20_run0_eq

def box27639_10_gram20 : Tree 12 := .close 1 0x9051
private theorem box27639_10_gram20_checked : box27639_10_gram20.checkToFrom row27639Orientation.signs (fun _ => false) box27639_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box27639_10_gram20_run (by decide +kernel)

def box27639_10_gram14 : Tree 12 := .split 1 0x96b1 1 9 (185429867418096) box27639_10_gram15 box27639_10_gram20
private theorem box27639_10_gram14_checked : box27639_10_gram14.checkToFrom row27639Orientation.signs (fun _ => false) box27639_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box27639_10_gram14_run box27639_10_gram14_left_eq box27639_10_gram14_right_eq box27639_10_gram15_checked box27639_10_gram20_checked

def box27639_10_gram6 : Tree 12 := .split 1 0xa195 1 9 (166219301299176) box27639_10_gram7 box27639_10_gram14
private theorem box27639_10_gram6_checked : box27639_10_gram6.checkToFrom row27639Orientation.signs (fun _ => false) box27639_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27639_10_gram6_run box27639_10_gram6_left_eq box27639_10_gram6_right_eq box27639_10_gram7_checked box27639_10_gram14_checked

def box27639_10_gram0 : Tree 12 := .split 2 0x86b19140 1 9 (126913955578578) box27639_10_gram1 box27639_10_gram6
private theorem box27639_10_gram0_checked : box27639_10_gram0.checkToFrom row27639Orientation.signs (fun _ => false) box27639_10_start = true :=
  Tree.checkToFrom_split_eq box27639_10_gram0_run box27639_10_gram0_left_eq box27639_10_gram0_right_eq box27639_10_gram1_checked box27639_10_gram6_checked

def box27639_10 : CoherenceTree 12 := .box box27639_10_gram0

theorem box27639_10_checked : box27639_10.withAngles row27639Pattern row27639Orientation.signs row27639Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27639Pattern) (s := row27639Orientation.signs) (cuts := row27639Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27639_10_gram0)
    box27639_10_start_eq box27639_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
