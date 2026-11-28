module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box03.Bounds

/-! # Gram checks for row 30498 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_3_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram10_right.bind (run row30498Orientation.signs 1 0xa375))).map Grid.toRows)
private def box30498_3_gram50_run0 : Option (Grid 12) := box30498_3_gram50_run0Rows.map Grid.ofRows
private theorem box30498_3_gram50_run0_eq : (box30498_3_gram10_right.bind (run row30498Orientation.signs 1 0xa375)) = box30498_3_gram50_run0 := by decide +kernel

private theorem box30498_3_gram50_run : box30498_3_gram10_right.bind (run row30498Orientation.signs 1 0xa375) = box30498_3_gram50_run0 :=
  box30498_3_gram50_run0_eq

private def box30498_3_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram50_run0 0 0 2 10 (-63937605559043) false).map Grid.toRows)
private def box30498_3_gram50_left : Option (Grid 12) := box30498_3_gram50_leftRows.map Grid.ofRows
private theorem box30498_3_gram50_left_eq : splitChild? row30498Orientation.signs box30498_3_gram50_run0 0 0 2 10 (-63937605559043) false = box30498_3_gram50_left := by decide +kernel

private def box30498_3_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram50_run0 0 0 2 10 (-63937605559043) true).map Grid.toRows)
private def box30498_3_gram50_right : Option (Grid 12) := box30498_3_gram50_rightRows.map Grid.ofRows
private theorem box30498_3_gram50_right_eq : splitChild? row30498Orientation.signs box30498_3_gram50_run0 0 0 2 10 (-63937605559043) true = box30498_3_gram50_right := by decide +kernel

private def box30498_3_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram50_left.bind (run row30498Orientation.signs 3 0x703232a7a082))).map Grid.toRows)
private def box30498_3_gram51_run0 : Option (Grid 12) := box30498_3_gram51_run0Rows.map Grid.ofRows
private theorem box30498_3_gram51_run0_eq : (box30498_3_gram50_left.bind (run row30498Orientation.signs 3 0x703232a7a082)) = box30498_3_gram51_run0 := by decide +kernel

private theorem box30498_3_gram51_run : box30498_3_gram50_left.bind (run row30498Orientation.signs 3 0x703232a7a082) = box30498_3_gram51_run0 :=
  box30498_3_gram51_run0_eq

private def box30498_3_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram51_run0 0 0 5 10 (140418031842787) false).map Grid.toRows)
private def box30498_3_gram51_left : Option (Grid 12) := box30498_3_gram51_leftRows.map Grid.ofRows
private theorem box30498_3_gram51_left_eq : splitChild? row30498Orientation.signs box30498_3_gram51_run0 0 0 5 10 (140418031842787) false = box30498_3_gram51_left := by decide +kernel

private def box30498_3_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram51_run0 0 0 5 10 (140418031842787) true).map Grid.toRows)
private def box30498_3_gram51_right : Option (Grid 12) := box30498_3_gram51_rightRows.map Grid.ofRows
private theorem box30498_3_gram51_right_eq : splitChild? row30498Orientation.signs box30498_3_gram51_run0 0 0 5 10 (140418031842787) true = box30498_3_gram51_right := by decide +kernel

private def box30498_3_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram51_left.bind (run row30498Orientation.signs 1 0xb7a5))).map Grid.toRows)
private def box30498_3_gram52_run0 : Option (Grid 12) := box30498_3_gram52_run0Rows.map Grid.ofRows
private theorem box30498_3_gram52_run0_eq : (box30498_3_gram51_left.bind (run row30498Orientation.signs 1 0xb7a5)) = box30498_3_gram52_run0 := by decide +kernel

private theorem box30498_3_gram52_run : box30498_3_gram51_left.bind (run row30498Orientation.signs 1 0xb7a5) = box30498_3_gram52_run0 :=
  box30498_3_gram52_run0_eq

private def box30498_3_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram52_run0 0 0 2 10 (-87492275760244) false).map Grid.toRows)
private def box30498_3_gram52_left : Option (Grid 12) := box30498_3_gram52_leftRows.map Grid.ofRows
private theorem box30498_3_gram52_left_eq : splitChild? row30498Orientation.signs box30498_3_gram52_run0 0 0 2 10 (-87492275760244) false = box30498_3_gram52_left := by decide +kernel

private def box30498_3_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram52_run0 0 0 2 10 (-87492275760244) true).map Grid.toRows)
private def box30498_3_gram52_right : Option (Grid 12) := box30498_3_gram52_rightRows.map Grid.ofRows
private theorem box30498_3_gram52_right_eq : splitChild? row30498Orientation.signs box30498_3_gram52_run0 0 0 2 10 (-87492275760244) true = box30498_3_gram52_right := by decide +kernel

private def box30498_3_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram52_left.bind (run row30498Orientation.signs 22 0x507470a240515041541040ba50a854b7b49750a2a072ba62b762b052703250a832a7b2a576a250a2a082a072))).map Grid.toRows)
private def box30498_3_gram53_run0 : Option (Grid 12) := box30498_3_gram53_run0Rows.map Grid.ofRows
private theorem box30498_3_gram53_run0_eq : (box30498_3_gram52_left.bind (run row30498Orientation.signs 22 0x507470a240515041541040ba50a854b7b49750a2a072ba62b762b052703250a832a7b2a576a250a2a082a072)) = box30498_3_gram53_run0 := by decide +kernel

private theorem box30498_3_gram53_run : box30498_3_gram52_left.bind (run row30498Orientation.signs 22 0x507470a240515041541040ba50a854b7b49750a2a072ba62b762b052703250a832a7b2a576a250a2a082a072) = box30498_3_gram53_run0 :=
  box30498_3_gram53_run0_eq

def box30498_3_gram53 : Tree 12 := .close 22 0x507470a240515041541040ba50a854b7b49750a2a072ba62b762b052703250a832a7b2a576a250a2a082a072
private theorem box30498_3_gram53_checked : box30498_3_gram53.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram52_left = true :=
  Tree.checkToFrom_close_eq box30498_3_gram53_run (by decide +kernel)

private def box30498_3_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram52_right.bind (run row30498Orientation.signs 4 0x876270a676a2a072))).map Grid.toRows)
private def box30498_3_gram54_run0 : Option (Grid 12) := box30498_3_gram54_run0Rows.map Grid.ofRows
private theorem box30498_3_gram54_run0_eq : (box30498_3_gram52_right.bind (run row30498Orientation.signs 4 0x876270a676a2a072)) = box30498_3_gram54_run0 := by decide +kernel

private theorem box30498_3_gram54_run : box30498_3_gram52_right.bind (run row30498Orientation.signs 4 0x876270a676a2a072) = box30498_3_gram54_run0 :=
  box30498_3_gram54_run0_eq

private def box30498_3_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram54_run0 0 0 5 10 (120858628908493) false).map Grid.toRows)
private def box30498_3_gram54_left : Option (Grid 12) := box30498_3_gram54_leftRows.map Grid.ofRows
private theorem box30498_3_gram54_left_eq : splitChild? row30498Orientation.signs box30498_3_gram54_run0 0 0 5 10 (120858628908493) false = box30498_3_gram54_left := by decide +kernel

private def box30498_3_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram54_run0 0 0 5 10 (120858628908493) true).map Grid.toRows)
private def box30498_3_gram54_right : Option (Grid 12) := box30498_3_gram54_rightRows.map Grid.ofRows
private theorem box30498_3_gram54_right_eq : splitChild? row30498Orientation.signs box30498_3_gram54_run0 0 0 5 10 (120858628908493) true = box30498_3_gram54_right := by decide +kernel

private def box30498_3_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram54_left.bind (run row30498Orientation.signs 4 0x95b7b762b7a5b2a5))).map Grid.toRows)
private def box30498_3_gram55_run0 : Option (Grid 12) := box30498_3_gram55_run0Rows.map Grid.ofRows
private theorem box30498_3_gram55_run0_eq : (box30498_3_gram54_left.bind (run row30498Orientation.signs 4 0x95b7b762b7a5b2a5)) = box30498_3_gram55_run0 := by decide +kernel

private theorem box30498_3_gram55_run : box30498_3_gram54_left.bind (run row30498Orientation.signs 4 0x95b7b762b7a5b2a5) = box30498_3_gram55_run0 :=
  box30498_3_gram55_run0_eq

private def box30498_3_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram55_run0 0 0 2 10 (-75714940659644) false).map Grid.toRows)
private def box30498_3_gram55_left : Option (Grid 12) := box30498_3_gram55_leftRows.map Grid.ofRows
private theorem box30498_3_gram55_left_eq : splitChild? row30498Orientation.signs box30498_3_gram55_run0 0 0 2 10 (-75714940659644) false = box30498_3_gram55_left := by decide +kernel

private def box30498_3_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram55_run0 0 0 2 10 (-75714940659644) true).map Grid.toRows)
private def box30498_3_gram55_right : Option (Grid 12) := box30498_3_gram55_rightRows.map Grid.ofRows
private theorem box30498_3_gram55_right_eq : splitChild? row30498Orientation.signs box30498_3_gram55_run0 0 0 2 10 (-75714940659644) true = box30498_3_gram55_right := by decide +kernel

private def box30498_3_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram55_left.bind (run row30498Orientation.signs 27 0xb0a4b0524051504140ba50a85497a0b4b0524051504140ba95b754b7b497b0a250a2a072ba62b762b052b2a576a270a250a2a082a072))).map Grid.toRows)
private def box30498_3_gram56_run0 : Option (Grid 12) := box30498_3_gram56_run0Rows.map Grid.ofRows
private theorem box30498_3_gram56_run0_eq : (box30498_3_gram55_left.bind (run row30498Orientation.signs 27 0xb0a4b0524051504140ba50a85497a0b4b0524051504140ba95b754b7b497b0a250a2a072ba62b762b052b2a576a270a250a2a082a072)) = box30498_3_gram56_run0 := by decide +kernel

private theorem box30498_3_gram56_run : box30498_3_gram55_left.bind (run row30498Orientation.signs 27 0xb0a4b0524051504140ba50a85497a0b4b0524051504140ba95b754b7b497b0a250a2a072ba62b762b052b2a576a270a250a2a082a072) = box30498_3_gram56_run0 :=
  box30498_3_gram56_run0_eq

def box30498_3_gram56 : Tree 12 := .close 27 0xb0a4b0524051504140ba50a85497a0b4b0524051504140ba95b754b7b497b0a250a2a072ba62b762b052b2a576a270a250a2a082a072
private theorem box30498_3_gram56_checked : box30498_3_gram56.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram55_left = true :=
  Tree.checkToFrom_close_eq box30498_3_gram56_run (by decide +kernel)

private def box30498_3_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram55_right.bind (run row30498Orientation.signs 6 0x807387a2a07270a682a576a2))).map Grid.toRows)
private def box30498_3_gram57_run0 : Option (Grid 12) := box30498_3_gram57_run0Rows.map Grid.ofRows
private theorem box30498_3_gram57_run0_eq : (box30498_3_gram55_right.bind (run row30498Orientation.signs 6 0x807387a2a07270a682a576a2)) = box30498_3_gram57_run0 := by decide +kernel

private theorem box30498_3_gram57_run : box30498_3_gram55_right.bind (run row30498Orientation.signs 6 0x807387a2a07270a682a576a2) = box30498_3_gram57_run0 :=
  box30498_3_gram57_run0_eq

private def box30498_3_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram57_run0 0 0 5 10 (111078927441346) false).map Grid.toRows)
private def box30498_3_gram57_left : Option (Grid 12) := box30498_3_gram57_leftRows.map Grid.ofRows
private theorem box30498_3_gram57_left_eq : splitChild? row30498Orientation.signs box30498_3_gram57_run0 0 0 5 10 (111078927441346) false = box30498_3_gram57_left := by decide +kernel

private def box30498_3_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram57_run0 0 0 5 10 (111078927441346) true).map Grid.toRows)
private def box30498_3_gram57_right : Option (Grid 12) := box30498_3_gram57_rightRows.map Grid.ofRows
private theorem box30498_3_gram57_right_eq : splitChild? row30498Orientation.signs box30498_3_gram57_run0 0 0 5 10 (111078927441346) true = box30498_3_gram57_right := by decide +kernel

private def box30498_3_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram57_left.bind (run row30498Orientation.signs 32 0x40a5a08550a440515041541050a840a6a0b4b4a2b0526052504164a06480428042a640a6a0b484a2b05240515041648042804210549740a684a550a2a0824051648095b7b497549784a52185ba75b765807386a265a250a2a0826082405195b765a75497b7a587a582a581a575a250a2))).map Grid.toRows)
private def box30498_3_gram58_run0 : Option (Grid 12) := box30498_3_gram58_run0Rows.map Grid.ofRows
private theorem box30498_3_gram58_run0_eq : (box30498_3_gram57_left.bind (run row30498Orientation.signs 32 0x40a5a08550a440515041541050a840a6a0b4b4a2b0526052504164a06480428042a640a6a0b484a2b05240515041648042804210549740a684a550a2a0824051648095b7b497549784a52185ba75b765807386a265a250a2a0826082405195b765a75497b7a587a582a581a575a250a2)) = box30498_3_gram58_run0 := by decide +kernel

private def box30498_3_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram58_run0.bind (run row30498Orientation.signs 24 0x40a5a08550a440515041541050a840a6a0b4b4a2b0526052504164a06480428042a640a6a0b484a2b052405150416480))).map Grid.toRows)
private def box30498_3_gram58_run32 : Option (Grid 12) := box30498_3_gram58_run32Rows.map Grid.ofRows
private theorem box30498_3_gram58_run32_eq : (box30498_3_gram58_run0.bind (run row30498Orientation.signs 24 0x40a5a08550a440515041541050a840a6a0b4b4a2b0526052504164a06480428042a640a6a0b484a2b052405150416480)) = box30498_3_gram58_run32 := by decide +kernel

private theorem box30498_3_gram58_run : box30498_3_gram57_left.bind (run row30498Orientation.signs 56 0x40a5a08550a440515041541050a840a6a0b4b4a2b0526052504164a06480428042a640a6a0b484a2b05240515041648042804210549740a684a550a2a0824051648095b7b497549784a52185ba75b765807386a265a250a2a0826082405195b765a75497b7a587a582a581a575a250a2) = box30498_3_gram58_run32 :=
  run_from_eq row30498Orientation.signs 32 24 0x40a5a08550a440515041541050a840a6a0b4b4a2b0526052504164a06480428042a640a6a0b484a2b05240515041648042804210549740a684a550a2a0824051648095b7b497549784a52185ba75b765807386a265a250a2a0826082405195b765a75497b7a587a582a581a575a250a2 box30498_3_gram58_run0_eq (box30498_3_gram58_run32_eq)

def box30498_3_gram58 : Tree 12 := .close 56 0x40a5a08550a440515041541050a840a6a0b4b4a2b0526052504164a06480428042a640a6a0b484a2b05240515041648042804210549740a684a550a2a0824051648095b7b497549784a52185ba75b765807386a265a250a2a0826082405195b765a75497b7a587a582a581a575a250a2
private theorem box30498_3_gram58_checked : box30498_3_gram58.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram57_left = true :=
  Tree.checkToFrom_close_eq box30498_3_gram58_run (by decide +kernel)

private def box30498_3_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram57_right.bind (run row30498Orientation.signs 32 0x754171b0b7507450541040ba50a8549770a6a0b4b0a48073b05260524051504140ba95b7549787a5ba7575a275a895b7b49787a2b0a2a082ba62b762b052b7a5b2a582a565a250a2))).map Grid.toRows)
private def box30498_3_gram59_run0 : Option (Grid 12) := box30498_3_gram59_run0Rows.map Grid.ofRows
private theorem box30498_3_gram59_run0_eq : (box30498_3_gram57_right.bind (run row30498Orientation.signs 32 0x754171b0b7507450541040ba50a8549770a6a0b4b0a48073b05260524051504140ba95b7549787a5ba7575a275a895b7b49787a2b0a2a082ba62b762b052b7a5b2a582a565a250a2)) = box30498_3_gram59_run0 := by decide +kernel

private def box30498_3_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram59_run0.bind (run row30498Orientation.signs 4 0x754171b0b7507450))).map Grid.toRows)
private def box30498_3_gram59_run32 : Option (Grid 12) := box30498_3_gram59_run32Rows.map Grid.ofRows
private theorem box30498_3_gram59_run32_eq : (box30498_3_gram59_run0.bind (run row30498Orientation.signs 4 0x754171b0b7507450)) = box30498_3_gram59_run32 := by decide +kernel

private theorem box30498_3_gram59_run : box30498_3_gram57_right.bind (run row30498Orientation.signs 36 0x754171b0b7507450541040ba50a8549770a6a0b4b0a48073b05260524051504140ba95b7549787a5ba7575a275a895b7b49787a2b0a2a082ba62b762b052b7a5b2a582a565a250a2) = box30498_3_gram59_run32 :=
  run_from_eq row30498Orientation.signs 32 4 0x754171b0b7507450541040ba50a8549770a6a0b4b0a48073b05260524051504140ba95b7549787a5ba7575a275a895b7b49787a2b0a2a082ba62b762b052b7a5b2a582a565a250a2 box30498_3_gram59_run0_eq (box30498_3_gram59_run32_eq)

def box30498_3_gram59 : Tree 12 := .close 36 0x754171b0b7507450541040ba50a8549770a6a0b4b0a48073b05260524051504140ba95b7549787a5ba7575a275a895b7b49787a2b0a2a082ba62b762b052b7a5b2a582a565a250a2
private theorem box30498_3_gram59_checked : box30498_3_gram59.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram57_right = true :=
  Tree.checkToFrom_close_eq box30498_3_gram59_run (by decide +kernel)

def box30498_3_gram57 : Tree 12 := .split 6 0x807387a2a07270a682a576a2 5 10 (111078927441346) box30498_3_gram58 box30498_3_gram59
private theorem box30498_3_gram57_checked : box30498_3_gram57.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram55_right = true :=
  Tree.checkToFrom_split_eq box30498_3_gram57_run box30498_3_gram57_left_eq box30498_3_gram57_right_eq box30498_3_gram58_checked box30498_3_gram59_checked

def box30498_3_gram55 : Tree 12 := .split 4 0x95b7b762b7a5b2a5 2 10 (-75714940659644) box30498_3_gram56 box30498_3_gram57
private theorem box30498_3_gram55_checked : box30498_3_gram55.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram54_left = true :=
  Tree.checkToFrom_split_eq box30498_3_gram55_run box30498_3_gram55_left_eq box30498_3_gram55_right_eq box30498_3_gram56_checked box30498_3_gram57_checked

private def box30498_3_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram54_right.bind (run row30498Orientation.signs 22 0x504140ba50a8a0b4b0a4b0524051504140ba54b7b497ba7550a2a072b762b052703250a832a7b7a5b2a5a375))).map Grid.toRows)
private def box30498_3_gram60_run0 : Option (Grid 12) := box30498_3_gram60_run0Rows.map Grid.ofRows
private theorem box30498_3_gram60_run0_eq : (box30498_3_gram54_right.bind (run row30498Orientation.signs 22 0x504140ba50a8a0b4b0a4b0524051504140ba54b7b497ba7550a2a072b762b052703250a832a7b7a5b2a5a375)) = box30498_3_gram60_run0 := by decide +kernel

private theorem box30498_3_gram60_run : box30498_3_gram54_right.bind (run row30498Orientation.signs 22 0x504140ba50a8a0b4b0a4b0524051504140ba54b7b497ba7550a2a072b762b052703250a832a7b7a5b2a5a375) = box30498_3_gram60_run0 :=
  box30498_3_gram60_run0_eq

def box30498_3_gram60 : Tree 12 := .close 22 0x504140ba50a8a0b4b0a4b0524051504140ba54b7b497ba7550a2a072b762b052703250a832a7b7a5b2a5a375
private theorem box30498_3_gram60_checked : box30498_3_gram60.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram54_right = true :=
  Tree.checkToFrom_close_eq box30498_3_gram60_run (by decide +kernel)

def box30498_3_gram54 : Tree 12 := .split 4 0x876270a676a2a072 5 10 (120858628908493) box30498_3_gram55 box30498_3_gram60
private theorem box30498_3_gram54_checked : box30498_3_gram54.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram52_right = true :=
  Tree.checkToFrom_split_eq box30498_3_gram54_run box30498_3_gram54_left_eq box30498_3_gram54_right_eq box30498_3_gram55_checked box30498_3_gram60_checked

def box30498_3_gram52 : Tree 12 := .split 1 0xb7a5 2 10 (-87492275760244) box30498_3_gram53 box30498_3_gram54
private theorem box30498_3_gram52_checked : box30498_3_gram52.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram51_left = true :=
  Tree.checkToFrom_split_eq box30498_3_gram52_run box30498_3_gram52_left_eq box30498_3_gram52_right_eq box30498_3_gram53_checked box30498_3_gram54_checked

private def box30498_3_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram51_right.bind (run row30498Orientation.signs 1 0xb2a5))).map Grid.toRows)
private def box30498_3_gram61_run0 : Option (Grid 12) := box30498_3_gram61_run0Rows.map Grid.ofRows
private theorem box30498_3_gram61_run0_eq : (box30498_3_gram51_right.bind (run row30498Orientation.signs 1 0xb2a5)) = box30498_3_gram61_run0 := by decide +kernel

private theorem box30498_3_gram61_run : box30498_3_gram51_right.bind (run row30498Orientation.signs 1 0xb2a5) = box30498_3_gram61_run0 :=
  box30498_3_gram61_run0_eq

def box30498_3_gram61 : Tree 12 := .close 1 0xb2a5
private theorem box30498_3_gram61_checked : box30498_3_gram61.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram51_right = true :=
  Tree.checkToFrom_close_eq box30498_3_gram61_run (by decide +kernel)

def box30498_3_gram51 : Tree 12 := .split 3 0x703232a7a082 5 10 (140418031842787) box30498_3_gram52 box30498_3_gram61
private theorem box30498_3_gram51_checked : box30498_3_gram51.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram50_left = true :=
  Tree.checkToFrom_split_eq box30498_3_gram51_run box30498_3_gram51_left_eq box30498_3_gram51_right_eq box30498_3_gram52_checked box30498_3_gram61_checked

private def box30498_3_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram50_right.bind (run row30498Orientation.signs 11 0x70a6a27676a2a27676a2a082876242a7a27676a2a062))).map Grid.toRows)
private def box30498_3_gram62_run0 : Option (Grid 12) := box30498_3_gram62_run0Rows.map Grid.ofRows
private theorem box30498_3_gram62_run0_eq : (box30498_3_gram50_right.bind (run row30498Orientation.signs 11 0x70a6a27676a2a27676a2a082876242a7a27676a2a062)) = box30498_3_gram62_run0 := by decide +kernel

private theorem box30498_3_gram62_run : box30498_3_gram50_right.bind (run row30498Orientation.signs 11 0x70a6a27676a2a27676a2a082876242a7a27676a2a062) = box30498_3_gram62_run0 :=
  box30498_3_gram62_run0_eq

private def box30498_3_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram62_run0 0 0 5 10 (138709503838423) false).map Grid.toRows)
private def box30498_3_gram62_left : Option (Grid 12) := box30498_3_gram62_leftRows.map Grid.ofRows
private theorem box30498_3_gram62_left_eq : splitChild? row30498Orientation.signs box30498_3_gram62_run0 0 0 5 10 (138709503838423) false = box30498_3_gram62_left := by decide +kernel

private def box30498_3_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram62_run0 0 0 5 10 (138709503838423) true).map Grid.toRows)
private def box30498_3_gram62_right : Option (Grid 12) := box30498_3_gram62_rightRows.map Grid.ofRows
private theorem box30498_3_gram62_right_eq : splitChild? row30498Orientation.signs box30498_3_gram62_run0 0 0 5 10 (138709503838423) true = box30498_3_gram62_right := by decide +kernel

private def box30498_3_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram62_left.bind (run row30498Orientation.signs 14 0xb762b052a276b265807387a276a270a25062a27676a2a27676a265a2))).map Grid.toRows)
private def box30498_3_gram63_run0 : Option (Grid 12) := box30498_3_gram63_run0Rows.map Grid.ofRows
private theorem box30498_3_gram63_run0_eq : (box30498_3_gram62_left.bind (run row30498Orientation.signs 14 0xb762b052a276b265807387a276a270a25062a27676a2a27676a265a2)) = box30498_3_gram63_run0 := by decide +kernel

private theorem box30498_3_gram63_run : box30498_3_gram62_left.bind (run row30498Orientation.signs 14 0xb762b052a276b265807387a276a270a25062a27676a2a27676a265a2) = box30498_3_gram63_run0 :=
  box30498_3_gram63_run0_eq

private def box30498_3_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram63_run0 0 0 5 10 (120004364906311) false).map Grid.toRows)
private def box30498_3_gram63_left : Option (Grid 12) := box30498_3_gram63_leftRows.map Grid.ofRows
private theorem box30498_3_gram63_left_eq : splitChild? row30498Orientation.signs box30498_3_gram63_run0 0 0 5 10 (120004364906311) false = box30498_3_gram63_left := by decide +kernel

private def box30498_3_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram63_run0 0 0 5 10 (120004364906311) true).map Grid.toRows)
private def box30498_3_gram63_right : Option (Grid 12) := box30498_3_gram63_rightRows.map Grid.ofRows
private theorem box30498_3_gram63_right_eq : splitChild? row30498Orientation.signs box30498_3_gram63_run0 0 0 5 10 (120004364906311) true = box30498_3_gram63_right := by decide +kernel

private def box30498_3_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram63_left.bind (run row30498Orientation.signs 21 0xb0a4a082b0524051504140ba54b7b497ba75b765b265807387a265a2b0a250a2a08265a782a5ba7575a2))).map Grid.toRows)
private def box30498_3_gram64_run0 : Option (Grid 12) := box30498_3_gram64_run0Rows.map Grid.ofRows
private theorem box30498_3_gram64_run0_eq : (box30498_3_gram63_left.bind (run row30498Orientation.signs 21 0xb0a4a082b0524051504140ba54b7b497ba75b765b265807387a265a2b0a250a2a08265a782a5ba7575a2)) = box30498_3_gram64_run0 := by decide +kernel

private theorem box30498_3_gram64_run : box30498_3_gram63_left.bind (run row30498Orientation.signs 21 0xb0a4a082b0524051504140ba54b7b497ba75b765b265807387a265a2b0a250a2a08265a782a5ba7575a2) = box30498_3_gram64_run0 :=
  box30498_3_gram64_run0_eq

def box30498_3_gram64 : Tree 12 := .close 21 0xb0a4a082b0524051504140ba54b7b497ba75b765b265807387a265a2b0a250a2a08265a782a5ba7575a2
private theorem box30498_3_gram64_checked : box30498_3_gram64.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram63_left = true :=
  Tree.checkToFrom_close_eq box30498_3_gram64_run (by decide +kernel)

private def box30498_3_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram63_right.bind (run row30498Orientation.signs 18 0x50415420421040ba50a8b497a0b4b762b0524051504140bab497b2a554a2b0a250a2ba52))).map Grid.toRows)
private def box30498_3_gram65_run0 : Option (Grid 12) := box30498_3_gram65_run0Rows.map Grid.ofRows
private theorem box30498_3_gram65_run0_eq : (box30498_3_gram63_right.bind (run row30498Orientation.signs 18 0x50415420421040ba50a8b497a0b4b762b0524051504140bab497b2a554a2b0a250a2ba52)) = box30498_3_gram65_run0 := by decide +kernel

private theorem box30498_3_gram65_run : box30498_3_gram63_right.bind (run row30498Orientation.signs 18 0x50415420421040ba50a8b497a0b4b762b0524051504140bab497b2a554a2b0a250a2ba52) = box30498_3_gram65_run0 :=
  box30498_3_gram65_run0_eq

def box30498_3_gram65 : Tree 12 := .close 18 0x50415420421040ba50a8b497a0b4b762b0524051504140bab497b2a554a2b0a250a2ba52
private theorem box30498_3_gram65_checked : box30498_3_gram65.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram63_right = true :=
  Tree.checkToFrom_close_eq box30498_3_gram65_run (by decide +kernel)

def box30498_3_gram63 : Tree 12 := .split 14 0xb762b052a276b265807387a276a270a25062a27676a2a27676a265a2 5 10 (120004364906311) box30498_3_gram64 box30498_3_gram65
private theorem box30498_3_gram63_checked : box30498_3_gram63.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram62_left = true :=
  Tree.checkToFrom_split_eq box30498_3_gram63_run box30498_3_gram63_left_eq box30498_3_gram63_right_eq box30498_3_gram64_checked box30498_3_gram65_checked

private def box30498_3_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram62_right.bind (run row30498Orientation.signs 1 0xb2a5))).map Grid.toRows)
private def box30498_3_gram66_run0 : Option (Grid 12) := box30498_3_gram66_run0Rows.map Grid.ofRows
private theorem box30498_3_gram66_run0_eq : (box30498_3_gram62_right.bind (run row30498Orientation.signs 1 0xb2a5)) = box30498_3_gram66_run0 := by decide +kernel

private theorem box30498_3_gram66_run : box30498_3_gram62_right.bind (run row30498Orientation.signs 1 0xb2a5) = box30498_3_gram66_run0 :=
  box30498_3_gram66_run0_eq

def box30498_3_gram66 : Tree 12 := .close 1 0xb2a5
private theorem box30498_3_gram66_checked : box30498_3_gram66.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram62_right = true :=
  Tree.checkToFrom_close_eq box30498_3_gram66_run (by decide +kernel)

def box30498_3_gram62 : Tree 12 := .split 11 0x70a6a27676a2a27676a2a082876242a7a27676a2a062 5 10 (138709503838423) box30498_3_gram63 box30498_3_gram66
private theorem box30498_3_gram62_checked : box30498_3_gram62.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram50_right = true :=
  Tree.checkToFrom_split_eq box30498_3_gram62_run box30498_3_gram62_left_eq box30498_3_gram62_right_eq box30498_3_gram63_checked box30498_3_gram66_checked

def box30498_3_gram50 : Tree 12 := .split 1 0xa375 2 10 (-63937605559043) box30498_3_gram51 box30498_3_gram62
theorem box30498_3_gram50_checked : box30498_3_gram50.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram10_right = true :=
  Tree.checkToFrom_split_eq box30498_3_gram50_run box30498_3_gram50_left_eq box30498_3_gram50_right_eq box30498_3_gram51_checked box30498_3_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
