module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box01.Bounds

/-! # Gram checks for row 30498 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_1_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram10_right.bind (run row30498Orientation.signs 1 0xa375))).map Grid.toRows)
private def box30498_1_gram46_run0 : Option (Grid 12) := box30498_1_gram46_run0Rows.map Grid.ofRows
private theorem box30498_1_gram46_run0_eq : (box30498_1_gram10_right.bind (run row30498Orientation.signs 1 0xa375)) = box30498_1_gram46_run0 := by decide +kernel

private theorem box30498_1_gram46_run : box30498_1_gram10_right.bind (run row30498Orientation.signs 1 0xa375) = box30498_1_gram46_run0 :=
  box30498_1_gram46_run0_eq

private def box30498_1_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram46_run0 0 0 2 10 (-62142239410325) false).map Grid.toRows)
private def box30498_1_gram46_left : Option (Grid 12) := box30498_1_gram46_leftRows.map Grid.ofRows
private theorem box30498_1_gram46_left_eq : splitChild? row30498Orientation.signs box30498_1_gram46_run0 0 0 2 10 (-62142239410325) false = box30498_1_gram46_left := by decide +kernel

private def box30498_1_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram46_run0 0 0 2 10 (-62142239410325) true).map Grid.toRows)
private def box30498_1_gram46_right : Option (Grid 12) := box30498_1_gram46_rightRows.map Grid.ofRows
private theorem box30498_1_gram46_right_eq : splitChild? row30498Orientation.signs box30498_1_gram46_run0 0 0 2 10 (-62142239410325) true = box30498_1_gram46_right := by decide +kernel

private def box30498_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram46_left.bind (run row30498Orientation.signs 3 0x703232a7a082))).map Grid.toRows)
private def box30498_1_gram47_run0 : Option (Grid 12) := box30498_1_gram47_run0Rows.map Grid.ofRows
private theorem box30498_1_gram47_run0_eq : (box30498_1_gram46_left.bind (run row30498Orientation.signs 3 0x703232a7a082)) = box30498_1_gram47_run0 := by decide +kernel

private theorem box30498_1_gram47_run : box30498_1_gram46_left.bind (run row30498Orientation.signs 3 0x703232a7a082) = box30498_1_gram47_run0 :=
  box30498_1_gram47_run0_eq

private def box30498_1_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram47_run0 0 0 5 10 (143314659768092) false).map Grid.toRows)
private def box30498_1_gram47_left : Option (Grid 12) := box30498_1_gram47_leftRows.map Grid.ofRows
private theorem box30498_1_gram47_left_eq : splitChild? row30498Orientation.signs box30498_1_gram47_run0 0 0 5 10 (143314659768092) false = box30498_1_gram47_left := by decide +kernel

private def box30498_1_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram47_run0 0 0 5 10 (143314659768092) true).map Grid.toRows)
private def box30498_1_gram47_right : Option (Grid 12) := box30498_1_gram47_rightRows.map Grid.ofRows
private theorem box30498_1_gram47_right_eq : splitChild? row30498Orientation.signs box30498_1_gram47_run0 0 0 5 10 (143314659768092) true = box30498_1_gram47_right := by decide +kernel

private def box30498_1_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram47_left.bind (run row30498Orientation.signs 1 0xb7a5))).map Grid.toRows)
private def box30498_1_gram48_run0 : Option (Grid 12) := box30498_1_gram48_run0Rows.map Grid.ofRows
private theorem box30498_1_gram48_run0_eq : (box30498_1_gram47_left.bind (run row30498Orientation.signs 1 0xb7a5)) = box30498_1_gram48_run0 := by decide +kernel

private theorem box30498_1_gram48_run : box30498_1_gram47_left.bind (run row30498Orientation.signs 1 0xb7a5) = box30498_1_gram48_run0 :=
  box30498_1_gram48_run0_eq

private def box30498_1_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram48_run0 0 0 2 10 (-85872992000668) false).map Grid.toRows)
private def box30498_1_gram48_left : Option (Grid 12) := box30498_1_gram48_leftRows.map Grid.ofRows
private theorem box30498_1_gram48_left_eq : splitChild? row30498Orientation.signs box30498_1_gram48_run0 0 0 2 10 (-85872992000668) false = box30498_1_gram48_left := by decide +kernel

private def box30498_1_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram48_run0 0 0 2 10 (-85872992000668) true).map Grid.toRows)
private def box30498_1_gram48_right : Option (Grid 12) := box30498_1_gram48_rightRows.map Grid.ofRows
private theorem box30498_1_gram48_right_eq : splitChild? row30498Orientation.signs box30498_1_gram48_run0 0 0 2 10 (-85872992000668) true = box30498_1_gram48_right := by decide +kernel

private def box30498_1_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram48_left.bind (run row30498Orientation.signs 15 0x504140ba54b7b49750a2a072ba62b762b05270a6b2a576a250a2a082a072))).map Grid.toRows)
private def box30498_1_gram49_run0 : Option (Grid 12) := box30498_1_gram49_run0Rows.map Grid.ofRows
private theorem box30498_1_gram49_run0_eq : (box30498_1_gram48_left.bind (run row30498Orientation.signs 15 0x504140ba54b7b49750a2a072ba62b762b05270a6b2a576a250a2a082a072)) = box30498_1_gram49_run0 := by decide +kernel

private theorem box30498_1_gram49_run : box30498_1_gram48_left.bind (run row30498Orientation.signs 15 0x504140ba54b7b49750a2a072ba62b762b05270a6b2a576a250a2a082a072) = box30498_1_gram49_run0 :=
  box30498_1_gram49_run0_eq

def box30498_1_gram49 : Tree 12 := .close 15 0x504140ba54b7b49750a2a072ba62b762b05270a6b2a576a250a2a082a072
private theorem box30498_1_gram49_checked : box30498_1_gram49.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram48_left = true :=
  Tree.checkToFrom_close_eq box30498_1_gram49_run (by decide +kernel)

private def box30498_1_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram48_right.bind (run row30498Orientation.signs 3 0xa072876276a2))).map Grid.toRows)
private def box30498_1_gram50_run0 : Option (Grid 12) := box30498_1_gram50_run0Rows.map Grid.ofRows
private theorem box30498_1_gram50_run0_eq : (box30498_1_gram48_right.bind (run row30498Orientation.signs 3 0xa072876276a2)) = box30498_1_gram50_run0 := by decide +kernel

private theorem box30498_1_gram50_run : box30498_1_gram48_right.bind (run row30498Orientation.signs 3 0xa072876276a2) = box30498_1_gram50_run0 :=
  box30498_1_gram50_run0_eq

private def box30498_1_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram50_run0 0 0 5 10 (122560918410499) false).map Grid.toRows)
private def box30498_1_gram50_left : Option (Grid 12) := box30498_1_gram50_leftRows.map Grid.ofRows
private theorem box30498_1_gram50_left_eq : splitChild? row30498Orientation.signs box30498_1_gram50_run0 0 0 5 10 (122560918410499) false = box30498_1_gram50_left := by decide +kernel

private def box30498_1_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram50_run0 0 0 5 10 (122560918410499) true).map Grid.toRows)
private def box30498_1_gram50_right : Option (Grid 12) := box30498_1_gram50_rightRows.map Grid.ofRows
private theorem box30498_1_gram50_right_eq : splitChild? row30498Orientation.signs box30498_1_gram50_run0 0 0 5 10 (122560918410499) true = box30498_1_gram50_right := by decide +kernel

private def box30498_1_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram50_left.bind (run row30498Orientation.signs 4 0xb497b762b7a5b2a5))).map Grid.toRows)
private def box30498_1_gram51_run0 : Option (Grid 12) := box30498_1_gram51_run0Rows.map Grid.ofRows
private theorem box30498_1_gram51_run0_eq : (box30498_1_gram50_left.bind (run row30498Orientation.signs 4 0xb497b762b7a5b2a5)) = box30498_1_gram51_run0 := by decide +kernel

private theorem box30498_1_gram51_run : box30498_1_gram50_left.bind (run row30498Orientation.signs 4 0xb497b762b7a5b2a5) = box30498_1_gram51_run0 :=
  box30498_1_gram51_run0_eq

private def box30498_1_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram51_run0 0 0 2 10 (-74007615705497) false).map Grid.toRows)
private def box30498_1_gram51_left : Option (Grid 12) := box30498_1_gram51_leftRows.map Grid.ofRows
private theorem box30498_1_gram51_left_eq : splitChild? row30498Orientation.signs box30498_1_gram51_run0 0 0 2 10 (-74007615705497) false = box30498_1_gram51_left := by decide +kernel

private def box30498_1_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram51_run0 0 0 2 10 (-74007615705497) true).map Grid.toRows)
private def box30498_1_gram51_right : Option (Grid 12) := box30498_1_gram51_rightRows.map Grid.ofRows
private theorem box30498_1_gram51_right_eq : splitChild? row30498Orientation.signs box30498_1_gram51_run0 0 0 2 10 (-74007615705497) true = box30498_1_gram51_right := by decide +kernel

private def box30498_1_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram51_left.bind (run row30498Orientation.signs 17 0xb0a4b0524051504140ba54b7b497b0a250a2a072ba62b762b05250a870a6b2a576a2))).map Grid.toRows)
private def box30498_1_gram52_run0 : Option (Grid 12) := box30498_1_gram52_run0Rows.map Grid.ofRows
private theorem box30498_1_gram52_run0_eq : (box30498_1_gram51_left.bind (run row30498Orientation.signs 17 0xb0a4b0524051504140ba54b7b497b0a250a2a072ba62b762b05250a870a6b2a576a2)) = box30498_1_gram52_run0 := by decide +kernel

private theorem box30498_1_gram52_run : box30498_1_gram51_left.bind (run row30498Orientation.signs 17 0xb0a4b0524051504140ba54b7b497b0a250a2a072ba62b762b05250a870a6b2a576a2) = box30498_1_gram52_run0 :=
  box30498_1_gram52_run0_eq

def box30498_1_gram52 : Tree 12 := .close 17 0xb0a4b0524051504140ba54b7b497b0a250a2a072ba62b762b05250a870a6b2a576a2
private theorem box30498_1_gram52_checked : box30498_1_gram52.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram51_left = true :=
  Tree.checkToFrom_close_eq box30498_1_gram52_run (by decide +kernel)

private def box30498_1_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram51_right.bind (run row30498Orientation.signs 32 0x504240515470745042507540541050a842a640a6a0b4b05240515041648050a840a6a0b4b0a2b0524051648040ba50a884a5a0b4a072b052405140ba5497807387a2b0a270a250a2a082a072b05250a895b770a682a5ba7576a275a2))).map Grid.toRows)
private def box30498_1_gram53_run0 : Option (Grid 12) := box30498_1_gram53_run0Rows.map Grid.ofRows
private theorem box30498_1_gram53_run0_eq : (box30498_1_gram51_right.bind (run row30498Orientation.signs 32 0x504240515470745042507540541050a842a640a6a0b4b05240515041648050a840a6a0b4b0a2b0524051648040ba50a884a5a0b4a072b052405140ba5497807387a2b0a270a250a2a082a072b05250a895b770a682a5ba7576a275a2)) = box30498_1_gram53_run0 := by decide +kernel

private def box30498_1_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram53_run0.bind (run row30498Orientation.signs 14 0x504240515470745042507540541050a842a640a6a0b4b05240515041))).map Grid.toRows)
private def box30498_1_gram53_run32 : Option (Grid 12) := box30498_1_gram53_run32Rows.map Grid.ofRows
private theorem box30498_1_gram53_run32_eq : (box30498_1_gram53_run0.bind (run row30498Orientation.signs 14 0x504240515470745042507540541050a842a640a6a0b4b05240515041)) = box30498_1_gram53_run32 := by decide +kernel

private theorem box30498_1_gram53_run : box30498_1_gram51_right.bind (run row30498Orientation.signs 46 0x504240515470745042507540541050a842a640a6a0b4b05240515041648050a840a6a0b4b0a2b0524051648040ba50a884a5a0b4a072b052405140ba5497807387a2b0a270a250a2a082a072b05250a895b770a682a5ba7576a275a2) = box30498_1_gram53_run32 :=
  run_from_eq row30498Orientation.signs 32 14 0x504240515470745042507540541050a842a640a6a0b4b05240515041648050a840a6a0b4b0a2b0524051648040ba50a884a5a0b4a072b052405140ba5497807387a2b0a270a250a2a082a072b05250a895b770a682a5ba7576a275a2 box30498_1_gram53_run0_eq (box30498_1_gram53_run32_eq)

def box30498_1_gram53 : Tree 12 := .close 46 0x504240515470745042507540541050a842a640a6a0b4b05240515041648050a840a6a0b4b0a2b0524051648040ba50a884a5a0b4a072b052405140ba5497807387a2b0a270a250a2a082a072b05250a895b770a682a5ba7576a275a2
private theorem box30498_1_gram53_checked : box30498_1_gram53.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram51_right = true :=
  Tree.checkToFrom_close_eq box30498_1_gram53_run (by decide +kernel)

def box30498_1_gram51 : Tree 12 := .split 4 0xb497b762b7a5b2a5 2 10 (-74007615705497) box30498_1_gram52 box30498_1_gram53
private theorem box30498_1_gram51_checked : box30498_1_gram51.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram50_left = true :=
  Tree.checkToFrom_split_eq box30498_1_gram51_run box30498_1_gram51_left_eq box30498_1_gram51_right_eq box30498_1_gram52_checked box30498_1_gram53_checked

private def box30498_1_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram50_right.bind (run row30498Orientation.signs 18 0x705370a2a052504140ba54b7b497ba75a072b762b052703253a850a832a7b7a5b2a5a375))).map Grid.toRows)
private def box30498_1_gram54_run0 : Option (Grid 12) := box30498_1_gram54_run0Rows.map Grid.ofRows
private theorem box30498_1_gram54_run0_eq : (box30498_1_gram50_right.bind (run row30498Orientation.signs 18 0x705370a2a052504140ba54b7b497ba75a072b762b052703253a850a832a7b7a5b2a5a375)) = box30498_1_gram54_run0 := by decide +kernel

private theorem box30498_1_gram54_run : box30498_1_gram50_right.bind (run row30498Orientation.signs 18 0x705370a2a052504140ba54b7b497ba75a072b762b052703253a850a832a7b7a5b2a5a375) = box30498_1_gram54_run0 :=
  box30498_1_gram54_run0_eq

def box30498_1_gram54 : Tree 12 := .close 18 0x705370a2a052504140ba54b7b497ba75a072b762b052703253a850a832a7b7a5b2a5a375
private theorem box30498_1_gram54_checked : box30498_1_gram54.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram50_right = true :=
  Tree.checkToFrom_close_eq box30498_1_gram54_run (by decide +kernel)

def box30498_1_gram50 : Tree 12 := .split 3 0xa072876276a2 5 10 (122560918410499) box30498_1_gram51 box30498_1_gram54
private theorem box30498_1_gram50_checked : box30498_1_gram50.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram48_right = true :=
  Tree.checkToFrom_split_eq box30498_1_gram50_run box30498_1_gram50_left_eq box30498_1_gram50_right_eq box30498_1_gram51_checked box30498_1_gram54_checked

def box30498_1_gram48 : Tree 12 := .split 1 0xb7a5 2 10 (-85872992000668) box30498_1_gram49 box30498_1_gram50
private theorem box30498_1_gram48_checked : box30498_1_gram48.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram47_left = true :=
  Tree.checkToFrom_split_eq box30498_1_gram48_run box30498_1_gram48_left_eq box30498_1_gram48_right_eq box30498_1_gram49_checked box30498_1_gram50_checked

private def box30498_1_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram47_right.bind (run row30498Orientation.signs 1 0xb2a5))).map Grid.toRows)
private def box30498_1_gram55_run0 : Option (Grid 12) := box30498_1_gram55_run0Rows.map Grid.ofRows
private theorem box30498_1_gram55_run0_eq : (box30498_1_gram47_right.bind (run row30498Orientation.signs 1 0xb2a5)) = box30498_1_gram55_run0 := by decide +kernel

private theorem box30498_1_gram55_run : box30498_1_gram47_right.bind (run row30498Orientation.signs 1 0xb2a5) = box30498_1_gram55_run0 :=
  box30498_1_gram55_run0_eq

def box30498_1_gram55 : Tree 12 := .close 1 0xb2a5
private theorem box30498_1_gram55_checked : box30498_1_gram55.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram47_right = true :=
  Tree.checkToFrom_close_eq box30498_1_gram55_run (by decide +kernel)

def box30498_1_gram47 : Tree 12 := .split 3 0x703232a7a082 5 10 (143314659768092) box30498_1_gram48 box30498_1_gram55
private theorem box30498_1_gram47_checked : box30498_1_gram47.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram46_left = true :=
  Tree.checkToFrom_split_eq box30498_1_gram47_run box30498_1_gram47_left_eq box30498_1_gram47_right_eq box30498_1_gram48_checked box30498_1_gram55_checked

private def box30498_1_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram46_right.bind (run row30498Orientation.signs 13 0xa27676a270a6a27676a2a27676a2a082876242a7a27676a2a062))).map Grid.toRows)
private def box30498_1_gram56_run0 : Option (Grid 12) := box30498_1_gram56_run0Rows.map Grid.ofRows
private theorem box30498_1_gram56_run0_eq : (box30498_1_gram46_right.bind (run row30498Orientation.signs 13 0xa27676a270a6a27676a2a27676a2a082876242a7a27676a2a062)) = box30498_1_gram56_run0 := by decide +kernel

private theorem box30498_1_gram56_run : box30498_1_gram46_right.bind (run row30498Orientation.signs 13 0xa27676a270a6a27676a2a27676a2a082876242a7a27676a2a062) = box30498_1_gram56_run0 :=
  box30498_1_gram56_run0_eq

private def box30498_1_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram56_run0 0 0 5 10 (140867673899121) false).map Grid.toRows)
private def box30498_1_gram56_left : Option (Grid 12) := box30498_1_gram56_leftRows.map Grid.ofRows
private theorem box30498_1_gram56_left_eq : splitChild? row30498Orientation.signs box30498_1_gram56_run0 0 0 5 10 (140867673899121) false = box30498_1_gram56_left := by decide +kernel

private def box30498_1_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram56_run0 0 0 5 10 (140867673899121) true).map Grid.toRows)
private def box30498_1_gram56_right : Option (Grid 12) := box30498_1_gram56_rightRows.map Grid.ofRows
private theorem box30498_1_gram56_right_eq : splitChild? row30498Orientation.signs box30498_1_gram56_run0 0 0 5 10 (140867673899121) true = box30498_1_gram56_right := by decide +kernel

private def box30498_1_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram56_left.bind (run row30498Orientation.signs 17 0x807387a2b0a270a2a082b05295b7b497a27676a2ba62b7625062a276b26576a265a2))).map Grid.toRows)
private def box30498_1_gram57_run0 : Option (Grid 12) := box30498_1_gram57_run0Rows.map Grid.ofRows
private theorem box30498_1_gram57_run0_eq : (box30498_1_gram56_left.bind (run row30498Orientation.signs 17 0x807387a2b0a270a2a082b05295b7b497a27676a2ba62b7625062a276b26576a265a2)) = box30498_1_gram57_run0 := by decide +kernel

private theorem box30498_1_gram57_run : box30498_1_gram56_left.bind (run row30498Orientation.signs 17 0x807387a2b0a270a2a082b05295b7b497a27676a2ba62b7625062a276b26576a265a2) = box30498_1_gram57_run0 :=
  box30498_1_gram57_run0_eq

private def box30498_1_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram57_run0 0 0 5 10 (121337425476014) false).map Grid.toRows)
private def box30498_1_gram57_left : Option (Grid 12) := box30498_1_gram57_leftRows.map Grid.ofRows
private theorem box30498_1_gram57_left_eq : splitChild? row30498Orientation.signs box30498_1_gram57_run0 0 0 5 10 (121337425476014) false = box30498_1_gram57_left := by decide +kernel

private def box30498_1_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram57_run0 0 0 5 10 (121337425476014) true).map Grid.toRows)
private def box30498_1_gram57_right : Option (Grid 12) := box30498_1_gram57_rightRows.map Grid.ofRows
private theorem box30498_1_gram57_right_eq : splitChild? row30498Orientation.signs box30498_1_gram57_run0 0 0 5 10 (121337425476014) true = box30498_1_gram57_right := by decide +kernel

private def box30498_1_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram57_left.bind (run row30498Orientation.signs 22 0x504140ba50a854b7b497ba75b765a0b4807387a265a270a2a082b0524051504140ba65a7549782a5ba7575a2))).map Grid.toRows)
private def box30498_1_gram58_run0 : Option (Grid 12) := box30498_1_gram58_run0Rows.map Grid.ofRows
private theorem box30498_1_gram58_run0_eq : (box30498_1_gram57_left.bind (run row30498Orientation.signs 22 0x504140ba50a854b7b497ba75b765a0b4807387a265a270a2a082b0524051504140ba65a7549782a5ba7575a2)) = box30498_1_gram58_run0 := by decide +kernel

private theorem box30498_1_gram58_run : box30498_1_gram57_left.bind (run row30498Orientation.signs 22 0x504140ba50a854b7b497ba75b765a0b4807387a265a270a2a082b0524051504140ba65a7549782a5ba7575a2) = box30498_1_gram58_run0 :=
  box30498_1_gram58_run0_eq

def box30498_1_gram58 : Tree 12 := .close 22 0x504140ba50a854b7b497ba75b765a0b4807387a265a270a2a082b0524051504140ba65a7549782a5ba7575a2
private theorem box30498_1_gram58_checked : box30498_1_gram58.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram57_left = true :=
  Tree.checkToFrom_close_eq box30498_1_gram58_run (by decide +kernel)

private def box30498_1_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram57_right.bind (run row30498Orientation.signs 19 0x541040ba50a854b7b497a0b4b0a4ba62b762b0524051504140bab7a5b2a554a2b0a250a2ba52))).map Grid.toRows)
private def box30498_1_gram59_run0 : Option (Grid 12) := box30498_1_gram59_run0Rows.map Grid.ofRows
private theorem box30498_1_gram59_run0_eq : (box30498_1_gram57_right.bind (run row30498Orientation.signs 19 0x541040ba50a854b7b497a0b4b0a4ba62b762b0524051504140bab7a5b2a554a2b0a250a2ba52)) = box30498_1_gram59_run0 := by decide +kernel

private theorem box30498_1_gram59_run : box30498_1_gram57_right.bind (run row30498Orientation.signs 19 0x541040ba50a854b7b497a0b4b0a4ba62b762b0524051504140bab7a5b2a554a2b0a250a2ba52) = box30498_1_gram59_run0 :=
  box30498_1_gram59_run0_eq

def box30498_1_gram59 : Tree 12 := .close 19 0x541040ba50a854b7b497a0b4b0a4ba62b762b0524051504140bab7a5b2a554a2b0a250a2ba52
private theorem box30498_1_gram59_checked : box30498_1_gram59.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram57_right = true :=
  Tree.checkToFrom_close_eq box30498_1_gram59_run (by decide +kernel)

def box30498_1_gram57 : Tree 12 := .split 17 0x807387a2b0a270a2a082b05295b7b497a27676a2ba62b7625062a276b26576a265a2 5 10 (121337425476014) box30498_1_gram58 box30498_1_gram59
private theorem box30498_1_gram57_checked : box30498_1_gram57.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram56_left = true :=
  Tree.checkToFrom_split_eq box30498_1_gram57_run box30498_1_gram57_left_eq box30498_1_gram57_right_eq box30498_1_gram58_checked box30498_1_gram59_checked

private def box30498_1_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram56_right.bind (run row30498Orientation.signs 1 0xb2a5))).map Grid.toRows)
private def box30498_1_gram60_run0 : Option (Grid 12) := box30498_1_gram60_run0Rows.map Grid.ofRows
private theorem box30498_1_gram60_run0_eq : (box30498_1_gram56_right.bind (run row30498Orientation.signs 1 0xb2a5)) = box30498_1_gram60_run0 := by decide +kernel

private theorem box30498_1_gram60_run : box30498_1_gram56_right.bind (run row30498Orientation.signs 1 0xb2a5) = box30498_1_gram60_run0 :=
  box30498_1_gram60_run0_eq

def box30498_1_gram60 : Tree 12 := .close 1 0xb2a5
private theorem box30498_1_gram60_checked : box30498_1_gram60.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram56_right = true :=
  Tree.checkToFrom_close_eq box30498_1_gram60_run (by decide +kernel)

def box30498_1_gram56 : Tree 12 := .split 13 0xa27676a270a6a27676a2a27676a2a082876242a7a27676a2a062 5 10 (140867673899121) box30498_1_gram57 box30498_1_gram60
private theorem box30498_1_gram56_checked : box30498_1_gram56.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram46_right = true :=
  Tree.checkToFrom_split_eq box30498_1_gram56_run box30498_1_gram56_left_eq box30498_1_gram56_right_eq box30498_1_gram57_checked box30498_1_gram60_checked

def box30498_1_gram46 : Tree 12 := .split 1 0xa375 2 10 (-62142239410325) box30498_1_gram47 box30498_1_gram56
theorem box30498_1_gram46_checked : box30498_1_gram46.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram10_right = true :=
  Tree.checkToFrom_split_eq box30498_1_gram46_run box30498_1_gram46_left_eq box30498_1_gram46_right_eq box30498_1_gram47_checked box30498_1_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
