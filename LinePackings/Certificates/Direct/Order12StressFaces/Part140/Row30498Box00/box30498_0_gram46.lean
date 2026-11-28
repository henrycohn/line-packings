module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box00.Bounds

/-! # Gram checks for row 30498 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30498_0_gram46_run : box30498_0_gram12_right.bind (run row30498Orientation.signs 0 0x0) = box30498_0_gram12_right :=
  run_from_zero row30498Orientation.signs 0 box30498_0_gram12_right

private def box30498_0_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram12_right 0 0 2 10 (-61246738316794) false).map Grid.toRows)
private def box30498_0_gram46_left : Option (Grid 12) := box30498_0_gram46_leftRows.map Grid.ofRows
private theorem box30498_0_gram46_left_eq : splitChild? row30498Orientation.signs box30498_0_gram12_right 0 0 2 10 (-61246738316794) false = box30498_0_gram46_left := by decide +kernel

private def box30498_0_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram12_right 0 0 2 10 (-61246738316794) true).map Grid.toRows)
private def box30498_0_gram46_right : Option (Grid 12) := box30498_0_gram46_rightRows.map Grid.ofRows
private theorem box30498_0_gram46_right_eq : splitChild? row30498Orientation.signs box30498_0_gram12_right 0 0 2 10 (-61246738316794) true = box30498_0_gram46_right := by decide +kernel

private def box30498_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram46_left.bind (run row30498Orientation.signs 2 0x76a2a082))).map Grid.toRows)
private def box30498_0_gram47_run0 : Option (Grid 12) := box30498_0_gram47_run0Rows.map Grid.ofRows
private theorem box30498_0_gram47_run0_eq : (box30498_0_gram46_left.bind (run row30498Orientation.signs 2 0x76a2a082)) = box30498_0_gram47_run0 := by decide +kernel

private theorem box30498_0_gram47_run : box30498_0_gram46_left.bind (run row30498Orientation.signs 2 0x76a2a082) = box30498_0_gram47_run0 :=
  box30498_0_gram47_run0_eq

private def box30498_0_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram47_run0 0 0 5 10 (144814185917458) false).map Grid.toRows)
private def box30498_0_gram47_left : Option (Grid 12) := box30498_0_gram47_leftRows.map Grid.ofRows
private theorem box30498_0_gram47_left_eq : splitChild? row30498Orientation.signs box30498_0_gram47_run0 0 0 5 10 (144814185917458) false = box30498_0_gram47_left := by decide +kernel

private def box30498_0_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram47_run0 0 0 5 10 (144814185917458) true).map Grid.toRows)
private def box30498_0_gram47_right : Option (Grid 12) := box30498_0_gram47_rightRows.map Grid.ofRows
private theorem box30498_0_gram47_right_eq : splitChild? row30498Orientation.signs box30498_0_gram47_run0 0 0 5 10 (144814185917458) true = box30498_0_gram47_right := by decide +kernel

private def box30498_0_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram47_left.bind (run row30498Orientation.signs 3 0xb762b7a5b2a5))).map Grid.toRows)
private def box30498_0_gram48_run0 : Option (Grid 12) := box30498_0_gram48_run0Rows.map Grid.ofRows
private theorem box30498_0_gram48_run0_eq : (box30498_0_gram47_left.bind (run row30498Orientation.signs 3 0xb762b7a5b2a5)) = box30498_0_gram48_run0 := by decide +kernel

private theorem box30498_0_gram48_run : box30498_0_gram47_left.bind (run row30498Orientation.signs 3 0xb762b7a5b2a5) = box30498_0_gram48_run0 :=
  box30498_0_gram48_run0_eq

private def box30498_0_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram48_run0 0 0 2 10 (-85065168438236) false).map Grid.toRows)
private def box30498_0_gram48_left : Option (Grid 12) := box30498_0_gram48_leftRows.map Grid.ofRows
private theorem box30498_0_gram48_left_eq : splitChild? row30498Orientation.signs box30498_0_gram48_run0 0 0 2 10 (-85065168438236) false = box30498_0_gram48_left := by decide +kernel

private def box30498_0_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram48_run0 0 0 2 10 (-85065168438236) true).map Grid.toRows)
private def box30498_0_gram48_right : Option (Grid 12) := box30498_0_gram48_rightRows.map Grid.ofRows
private theorem box30498_0_gram48_right_eq : splitChild? row30498Orientation.signs box30498_0_gram48_run0 0 0 2 10 (-85065168438236) true = box30498_0_gram48_right := by decide +kernel

private def box30498_0_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram48_left.bind (run row30498Orientation.signs 15 0x504140ba54b7b49750a2a072ba62b762b05250a870a6b2a576a2a082a072))).map Grid.toRows)
private def box30498_0_gram49_run0 : Option (Grid 12) := box30498_0_gram49_run0Rows.map Grid.ofRows
private theorem box30498_0_gram49_run0_eq : (box30498_0_gram48_left.bind (run row30498Orientation.signs 15 0x504140ba54b7b49750a2a072ba62b762b05250a870a6b2a576a2a082a072)) = box30498_0_gram49_run0 := by decide +kernel

private theorem box30498_0_gram49_run : box30498_0_gram48_left.bind (run row30498Orientation.signs 15 0x504140ba54b7b49750a2a072ba62b762b05250a870a6b2a576a2a082a072) = box30498_0_gram49_run0 :=
  box30498_0_gram49_run0_eq

def box30498_0_gram49 : Tree 12 := .close 15 0x504140ba54b7b49750a2a072ba62b762b05250a870a6b2a576a2a082a072
private theorem box30498_0_gram49_checked : box30498_0_gram49.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram48_left = true :=
  Tree.checkToFrom_close_eq box30498_0_gram49_run (by decide +kernel)

private def box30498_0_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram48_right.bind (run row30498Orientation.signs 3 0x70a676a2a072))).map Grid.toRows)
private def box30498_0_gram50_run0 : Option (Grid 12) := box30498_0_gram50_run0Rows.map Grid.ofRows
private theorem box30498_0_gram50_run0_eq : (box30498_0_gram48_right.bind (run row30498Orientation.signs 3 0x70a676a2a072)) = box30498_0_gram50_run0 := by decide +kernel

private theorem box30498_0_gram50_run : box30498_0_gram48_right.bind (run row30498Orientation.signs 3 0x70a676a2a072) = box30498_0_gram50_run0 :=
  box30498_0_gram50_run0_eq

private def box30498_0_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram50_run0 0 0 5 10 (123417952773275) false).map Grid.toRows)
private def box30498_0_gram50_left : Option (Grid 12) := box30498_0_gram50_leftRows.map Grid.ofRows
private theorem box30498_0_gram50_left_eq : splitChild? row30498Orientation.signs box30498_0_gram50_run0 0 0 5 10 (123417952773275) false = box30498_0_gram50_left := by decide +kernel

private def box30498_0_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram50_run0 0 0 5 10 (123417952773275) true).map Grid.toRows)
private def box30498_0_gram50_right : Option (Grid 12) := box30498_0_gram50_rightRows.map Grid.ofRows
private theorem box30498_0_gram50_right_eq : splitChild? row30498Orientation.signs box30498_0_gram50_run0 0 0 5 10 (123417952773275) true = box30498_0_gram50_right := by decide +kernel

private def box30498_0_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram50_left.bind (run row30498Orientation.signs 11 0x549784a595b7b4975497b762b05250a895b7b7a5b2a5))).map Grid.toRows)
private def box30498_0_gram51_run0 : Option (Grid 12) := box30498_0_gram51_run0Rows.map Grid.ofRows
private theorem box30498_0_gram51_run0_eq : (box30498_0_gram50_left.bind (run row30498Orientation.signs 11 0x549784a595b7b4975497b762b05250a895b7b7a5b2a5)) = box30498_0_gram51_run0 := by decide +kernel

private theorem box30498_0_gram51_run : box30498_0_gram50_left.bind (run row30498Orientation.signs 11 0x549784a595b7b4975497b762b05250a895b7b7a5b2a5) = box30498_0_gram51_run0 :=
  box30498_0_gram51_run0_eq

private def box30498_0_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram51_run0 0 0 2 10 (-73155953377515) false).map Grid.toRows)
private def box30498_0_gram51_left : Option (Grid 12) := box30498_0_gram51_leftRows.map Grid.ofRows
private theorem box30498_0_gram51_left_eq : splitChild? row30498Orientation.signs box30498_0_gram51_run0 0 0 2 10 (-73155953377515) false = box30498_0_gram51_left := by decide +kernel

private def box30498_0_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram51_run0 0 0 2 10 (-73155953377515) true).map Grid.toRows)
private def box30498_0_gram51_right : Option (Grid 12) := box30498_0_gram51_rightRows.map Grid.ofRows
private theorem box30498_0_gram51_right_eq : splitChild? row30498Orientation.signs box30498_0_gram51_run0 0 0 2 10 (-73155953377515) true = box30498_0_gram51_right := by decide +kernel

private def box30498_0_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram51_left.bind (run row30498Orientation.signs 23 0x60a4a05240515041648040ba54b7b497a0b4b0a250a2a0726072ba62b762b052405170a6b2a576a250a2a082a072))).map Grid.toRows)
private def box30498_0_gram52_run0 : Option (Grid 12) := box30498_0_gram52_run0Rows.map Grid.ofRows
private theorem box30498_0_gram52_run0_eq : (box30498_0_gram51_left.bind (run row30498Orientation.signs 23 0x60a4a05240515041648040ba54b7b497a0b4b0a250a2a0726072ba62b762b052405170a6b2a576a250a2a082a072)) = box30498_0_gram52_run0 := by decide +kernel

private theorem box30498_0_gram52_run : box30498_0_gram51_left.bind (run row30498Orientation.signs 23 0x60a4a05240515041648040ba54b7b497a0b4b0a250a2a0726072ba62b762b052405170a6b2a576a250a2a082a072) = box30498_0_gram52_run0 :=
  box30498_0_gram52_run0_eq

def box30498_0_gram52 : Tree 12 := .close 23 0x60a4a05240515041648040ba54b7b497a0b4b0a250a2a0726072ba62b762b052405170a6b2a576a250a2a082a072
private theorem box30498_0_gram52_checked : box30498_0_gram52.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram51_left = true :=
  Tree.checkToFrom_close_eq box30498_0_gram52_run (by decide +kernel)

private def box30498_0_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram51_right.bind (run row30498Orientation.signs 32 0x60a4a0544051504154a06480541050a840a6a0b4a072b05240515041648040ba50a8549770a684a5a0b4a072b052405140ba95b7549770a6ba7576a275a2b0a250a2a072ba62))).map Grid.toRows)
private def box30498_0_gram53_run0 : Option (Grid 12) := box30498_0_gram53_run0Rows.map Grid.ofRows
private theorem box30498_0_gram53_run0_eq : (box30498_0_gram51_right.bind (run row30498Orientation.signs 32 0x60a4a0544051504154a06480541050a840a6a0b4a072b05240515041648040ba50a8549770a684a5a0b4a072b052405140ba95b7549770a6ba7576a275a2b0a250a2a072ba62)) = box30498_0_gram53_run0 := by decide +kernel

private def box30498_0_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram53_run0.bind (run row30498Orientation.signs 3 0x60a4a0544051))).map Grid.toRows)
private def box30498_0_gram53_run32 : Option (Grid 12) := box30498_0_gram53_run32Rows.map Grid.ofRows
private theorem box30498_0_gram53_run32_eq : (box30498_0_gram53_run0.bind (run row30498Orientation.signs 3 0x60a4a0544051)) = box30498_0_gram53_run32 := by decide +kernel

private theorem box30498_0_gram53_run : box30498_0_gram51_right.bind (run row30498Orientation.signs 35 0x60a4a0544051504154a06480541050a840a6a0b4a072b05240515041648040ba50a8549770a684a5a0b4a072b052405140ba95b7549770a6ba7576a275a2b0a250a2a072ba62) = box30498_0_gram53_run32 :=
  run_from_eq row30498Orientation.signs 32 3 0x60a4a0544051504154a06480541050a840a6a0b4a072b05240515041648040ba50a8549770a684a5a0b4a072b052405140ba95b7549770a6ba7576a275a2b0a250a2a072ba62 box30498_0_gram53_run0_eq (box30498_0_gram53_run32_eq)

def box30498_0_gram53 : Tree 12 := .close 35 0x60a4a0544051504154a06480541050a840a6a0b4a072b05240515041648040ba50a8549770a684a5a0b4a072b052405140ba95b7549770a6ba7576a275a2b0a250a2a072ba62
private theorem box30498_0_gram53_checked : box30498_0_gram53.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram51_right = true :=
  Tree.checkToFrom_close_eq box30498_0_gram53_run (by decide +kernel)

def box30498_0_gram51 : Tree 12 := .split 11 0x549784a595b7b4975497b762b05250a895b7b7a5b2a5 2 10 (-73155953377515) box30498_0_gram52 box30498_0_gram53
private theorem box30498_0_gram51_checked : box30498_0_gram51.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram50_left = true :=
  Tree.checkToFrom_split_eq box30498_0_gram51_run box30498_0_gram51_left_eq box30498_0_gram51_right_eq box30498_0_gram52_checked box30498_0_gram53_checked

private def box30498_0_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram50_right.bind (run row30498Orientation.signs 19 0x504140ba50a854b7b497a0b4a072ba62b762b0527032405150a854b732a7b497b7a5b2a5a375))).map Grid.toRows)
private def box30498_0_gram54_run0 : Option (Grid 12) := box30498_0_gram54_run0Rows.map Grid.ofRows
private theorem box30498_0_gram54_run0_eq : (box30498_0_gram50_right.bind (run row30498Orientation.signs 19 0x504140ba50a854b7b497a0b4a072ba62b762b0527032405150a854b732a7b497b7a5b2a5a375)) = box30498_0_gram54_run0 := by decide +kernel

private theorem box30498_0_gram54_run : box30498_0_gram50_right.bind (run row30498Orientation.signs 19 0x504140ba50a854b7b497a0b4a072ba62b762b0527032405150a854b732a7b497b7a5b2a5a375) = box30498_0_gram54_run0 :=
  box30498_0_gram54_run0_eq

def box30498_0_gram54 : Tree 12 := .close 19 0x504140ba50a854b7b497a0b4a072ba62b762b0527032405150a854b732a7b497b7a5b2a5a375
private theorem box30498_0_gram54_checked : box30498_0_gram54.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram50_right = true :=
  Tree.checkToFrom_close_eq box30498_0_gram54_run (by decide +kernel)

def box30498_0_gram50 : Tree 12 := .split 3 0x70a676a2a072 5 10 (123417952773275) box30498_0_gram51 box30498_0_gram54
private theorem box30498_0_gram50_checked : box30498_0_gram50.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram48_right = true :=
  Tree.checkToFrom_split_eq box30498_0_gram50_run box30498_0_gram50_left_eq box30498_0_gram50_right_eq box30498_0_gram51_checked box30498_0_gram54_checked

def box30498_0_gram48 : Tree 12 := .split 3 0xb762b7a5b2a5 2 10 (-85065168438236) box30498_0_gram49 box30498_0_gram50
private theorem box30498_0_gram48_checked : box30498_0_gram48.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram47_left = true :=
  Tree.checkToFrom_split_eq box30498_0_gram48_run box30498_0_gram48_left_eq box30498_0_gram48_right_eq box30498_0_gram49_checked box30498_0_gram50_checked

private def box30498_0_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram47_right.bind (run row30498Orientation.signs 1 0xba52))).map Grid.toRows)
private def box30498_0_gram55_run0 : Option (Grid 12) := box30498_0_gram55_run0Rows.map Grid.ofRows
private theorem box30498_0_gram55_run0_eq : (box30498_0_gram47_right.bind (run row30498Orientation.signs 1 0xba52)) = box30498_0_gram55_run0 := by decide +kernel

private theorem box30498_0_gram55_run : box30498_0_gram47_right.bind (run row30498Orientation.signs 1 0xba52) = box30498_0_gram55_run0 :=
  box30498_0_gram55_run0_eq

def box30498_0_gram55 : Tree 12 := .close 1 0xba52
private theorem box30498_0_gram55_checked : box30498_0_gram55.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram47_right = true :=
  Tree.checkToFrom_close_eq box30498_0_gram55_run (by decide +kernel)

def box30498_0_gram47 : Tree 12 := .split 2 0x76a2a082 5 10 (144814185917458) box30498_0_gram48 box30498_0_gram55
private theorem box30498_0_gram47_checked : box30498_0_gram47.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram46_left = true :=
  Tree.checkToFrom_split_eq box30498_0_gram47_run box30498_0_gram47_left_eq box30498_0_gram47_right_eq box30498_0_gram48_checked box30498_0_gram55_checked

private def box30498_0_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram46_right.bind (run row30498Orientation.signs 32 0x40a66475a0b460a440a2b05242514051504164502150541040ba50a8a0b4b0524051504140ba50a8b4975497a0b4807387a2b0a26072ba62b762b052405140ba50a8a5b795b7b4975497a276b265a0b4807387a276a265a2b0a2ba62b762b052405140ba95b7b4975497a276b265a0b476a265a2b0a270a2a082ba62b7625062b052405140ba95b7b4975497a276b26576a265a2b0a2b7625062b05295b7a276b26576a265a2ba62b762a276b26576a265a270a6a27676a250a2a082a27676a2876242a7a27676a2a062))).map Grid.toRows)
private def box30498_0_gram56_run0 : Option (Grid 12) := box30498_0_gram56_run0Rows.map Grid.ofRows
private theorem box30498_0_gram56_run0_eq : (box30498_0_gram46_right.bind (run row30498Orientation.signs 32 0x40a66475a0b460a440a2b05242514051504164502150541040ba50a8a0b4b0524051504140ba50a8b4975497a0b4807387a2b0a26072ba62b762b052405140ba50a8a5b795b7b4975497a276b265a0b4807387a276a265a2b0a2ba62b762b052405140ba95b7b4975497a276b265a0b476a265a2b0a270a2a082ba62b7625062b052405140ba95b7b4975497a276b26576a265a2b0a2b7625062b05295b7a276b26576a265a2ba62b762a276b26576a265a270a6a27676a250a2a082a27676a2876242a7a27676a2a062)) = box30498_0_gram56_run0 := by decide +kernel

private def box30498_0_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram56_run0.bind (run row30498Orientation.signs 32 0x40a66475a0b460a440a2b05242514051504164502150541040ba50a8a0b4b0524051504140ba50a8b4975497a0b4807387a2b0a26072ba62b762b052405140ba50a8a5b795b7b4975497a276b265a0b4807387a276a265a2b0a2ba62b762b052405140ba95b7b4975497a276b265a0b476a265a2b0a270a2a082ba62b7625062b052405140ba95b7b497))).map Grid.toRows)
private def box30498_0_gram56_run32 : Option (Grid 12) := box30498_0_gram56_run32Rows.map Grid.ofRows
private theorem box30498_0_gram56_run32_eq : (box30498_0_gram56_run0.bind (run row30498Orientation.signs 32 0x40a66475a0b460a440a2b05242514051504164502150541040ba50a8a0b4b0524051504140ba50a8b4975497a0b4807387a2b0a26072ba62b762b052405140ba50a8a5b795b7b4975497a276b265a0b4807387a276a265a2b0a2ba62b762b052405140ba95b7b4975497a276b265a0b476a265a2b0a270a2a082ba62b7625062b052405140ba95b7b497)) = box30498_0_gram56_run32 := by decide +kernel

private def box30498_0_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram56_run32.bind (run row30498Orientation.signs 32 0x40a66475a0b460a440a2b05242514051504164502150541040ba50a8a0b4b0524051504140ba50a8b4975497a0b4807387a2b0a26072ba62b762b052405140ba50a8a5b795b7b4975497))).map Grid.toRows)
private def box30498_0_gram56_run64 : Option (Grid 12) := box30498_0_gram56_run64Rows.map Grid.ofRows
private theorem box30498_0_gram56_run64_eq : (box30498_0_gram56_run32.bind (run row30498Orientation.signs 32 0x40a66475a0b460a440a2b05242514051504164502150541040ba50a8a0b4b0524051504140ba50a8b4975497a0b4807387a2b0a26072ba62b762b052405140ba50a8a5b795b7b4975497)) = box30498_0_gram56_run64 := by decide +kernel

private def box30498_0_gram56_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram56_run64.bind (run row30498Orientation.signs 5 0x40a66475a0b460a440a2))).map Grid.toRows)
private def box30498_0_gram56_run96 : Option (Grid 12) := box30498_0_gram56_run96Rows.map Grid.ofRows
private theorem box30498_0_gram56_run96_eq : (box30498_0_gram56_run64.bind (run row30498Orientation.signs 5 0x40a66475a0b460a440a2)) = box30498_0_gram56_run96 := by decide +kernel

private theorem box30498_0_gram56_run : box30498_0_gram46_right.bind (run row30498Orientation.signs 101 0x40a66475a0b460a440a2b05242514051504164502150541040ba50a8a0b4b0524051504140ba50a8b4975497a0b4807387a2b0a26072ba62b762b052405140ba50a8a5b795b7b4975497a276b265a0b4807387a276a265a2b0a2ba62b762b052405140ba95b7b4975497a276b265a0b476a265a2b0a270a2a082ba62b7625062b052405140ba95b7b4975497a276b26576a265a2b0a2b7625062b05295b7a276b26576a265a2ba62b762a276b26576a265a270a6a27676a250a2a082a27676a2876242a7a27676a2a062) = box30498_0_gram56_run96 :=
  run_from_eq row30498Orientation.signs 32 69 0x40a66475a0b460a440a2b05242514051504164502150541040ba50a8a0b4b0524051504140ba50a8b4975497a0b4807387a2b0a26072ba62b762b052405140ba50a8a5b795b7b4975497a276b265a0b4807387a276a265a2b0a2ba62b762b052405140ba95b7b4975497a276b265a0b476a265a2b0a270a2a082ba62b7625062b052405140ba95b7b4975497a276b26576a265a2b0a2b7625062b05295b7a276b26576a265a2ba62b762a276b26576a265a270a6a27676a250a2a082a27676a2876242a7a27676a2a062 box30498_0_gram56_run0_eq (run_from_eq row30498Orientation.signs 32 37 0x40a66475a0b460a440a2b05242514051504164502150541040ba50a8a0b4b0524051504140ba50a8b4975497a0b4807387a2b0a26072ba62b762b052405140ba50a8a5b795b7b4975497a276b265a0b4807387a276a265a2b0a2ba62b762b052405140ba95b7b4975497a276b265a0b476a265a2b0a270a2a082ba62b7625062b052405140ba95b7b497 box30498_0_gram56_run32_eq (run_from_eq row30498Orientation.signs 32 5 0x40a66475a0b460a440a2b05242514051504164502150541040ba50a8a0b4b0524051504140ba50a8b4975497a0b4807387a2b0a26072ba62b762b052405140ba50a8a5b795b7b4975497 box30498_0_gram56_run64_eq (box30498_0_gram56_run96_eq)))

def box30498_0_gram56 : Tree 12 := .close 101 0x40a66475a0b460a440a2b05242514051504164502150541040ba50a8a0b4b0524051504140ba50a8b4975497a0b4807387a2b0a26072ba62b762b052405140ba50a8a5b795b7b4975497a276b265a0b4807387a276a265a2b0a2ba62b762b052405140ba95b7b4975497a276b265a0b476a265a2b0a270a2a082ba62b7625062b052405140ba95b7b4975497a276b26576a265a2b0a2b7625062b05295b7a276b26576a265a2ba62b762a276b26576a265a270a6a27676a250a2a082a27676a2876242a7a27676a2a062
private theorem box30498_0_gram56_checked : box30498_0_gram56.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram46_right = true :=
  Tree.checkToFrom_close_eq box30498_0_gram56_run (by decide +kernel)

def box30498_0_gram46 : Tree 12 := .split 0 0x0 2 10 (-61246738316794) box30498_0_gram47 box30498_0_gram56
theorem box30498_0_gram46_checked : box30498_0_gram46.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram12_right = true :=
  Tree.checkToFrom_split_eq box30498_0_gram46_run box30498_0_gram46_left_eq box30498_0_gram46_right_eq box30498_0_gram47_checked box30498_0_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
