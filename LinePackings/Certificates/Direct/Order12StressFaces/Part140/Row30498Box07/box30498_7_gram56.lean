module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box07.Bounds

/-! # Gram checks for row 30498 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram2_right.bind (run row30498Orientation.signs 1 0xa375))).map Grid.toRows)
private def box30498_7_gram56_run0 : Option (Grid 12) := box30498_7_gram56_run0Rows.map Grid.ofRows
private theorem box30498_7_gram56_run0_eq : (box30498_7_gram2_right.bind (run row30498Orientation.signs 1 0xa375)) = box30498_7_gram56_run0 := by decide +kernel

private theorem box30498_7_gram56_run : box30498_7_gram2_right.bind (run row30498Orientation.signs 1 0xa375) = box30498_7_gram56_run0 :=
  box30498_7_gram56_run0_eq

private def box30498_7_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram56_run0 0 0 2 10 (-67545793703079) false).map Grid.toRows)
private def box30498_7_gram56_left : Option (Grid 12) := box30498_7_gram56_leftRows.map Grid.ofRows
private theorem box30498_7_gram56_left_eq : splitChild? row30498Orientation.signs box30498_7_gram56_run0 0 0 2 10 (-67545793703079) false = box30498_7_gram56_left := by decide +kernel

private def box30498_7_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram56_run0 0 0 2 10 (-67545793703079) true).map Grid.toRows)
private def box30498_7_gram56_right : Option (Grid 12) := box30498_7_gram56_rightRows.map Grid.ofRows
private theorem box30498_7_gram56_right_eq : splitChild? row30498Orientation.signs box30498_7_gram56_run0 0 0 2 10 (-67545793703079) true = box30498_7_gram56_right := by decide +kernel

private def box30498_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram56_left.bind (run row30498Orientation.signs 3 0x703232a7a082))).map Grid.toRows)
private def box30498_7_gram57_run0 : Option (Grid 12) := box30498_7_gram57_run0Rows.map Grid.ofRows
private theorem box30498_7_gram57_run0_eq : (box30498_7_gram56_left.bind (run row30498Orientation.signs 3 0x703232a7a082)) = box30498_7_gram57_run0 := by decide +kernel

private theorem box30498_7_gram57_run : box30498_7_gram56_left.bind (run row30498Orientation.signs 3 0x703232a7a082) = box30498_7_gram57_run0 :=
  box30498_7_gram57_run0_eq

private def box30498_7_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram57_run0 0 0 5 10 (134874401377308) false).map Grid.toRows)
private def box30498_7_gram57_left : Option (Grid 12) := box30498_7_gram57_leftRows.map Grid.ofRows
private theorem box30498_7_gram57_left_eq : splitChild? row30498Orientation.signs box30498_7_gram57_run0 0 0 5 10 (134874401377308) false = box30498_7_gram57_left := by decide +kernel

private def box30498_7_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram57_run0 0 0 5 10 (134874401377308) true).map Grid.toRows)
private def box30498_7_gram57_right : Option (Grid 12) := box30498_7_gram57_rightRows.map Grid.ofRows
private theorem box30498_7_gram57_right_eq : splitChild? row30498Orientation.signs box30498_7_gram57_run0 0 0 5 10 (134874401377308) true = box30498_7_gram57_right := by decide +kernel

private def box30498_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram57_left.bind (run row30498Orientation.signs 1 0xb7a5))).map Grid.toRows)
private def box30498_7_gram58_run0 : Option (Grid 12) := box30498_7_gram58_run0Rows.map Grid.ofRows
private theorem box30498_7_gram58_run0_eq : (box30498_7_gram57_left.bind (run row30498Orientation.signs 1 0xb7a5)) = box30498_7_gram58_run0 := by decide +kernel

private theorem box30498_7_gram58_run : box30498_7_gram57_left.bind (run row30498Orientation.signs 1 0xb7a5) = box30498_7_gram58_run0 :=
  box30498_7_gram58_run0_eq

private def box30498_7_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram58_run0 0 0 2 10 (-90745389818229) false).map Grid.toRows)
private def box30498_7_gram58_left : Option (Grid 12) := box30498_7_gram58_leftRows.map Grid.ofRows
private theorem box30498_7_gram58_left_eq : splitChild? row30498Orientation.signs box30498_7_gram58_run0 0 0 2 10 (-90745389818229) false = box30498_7_gram58_left := by decide +kernel

private def box30498_7_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram58_run0 0 0 2 10 (-90745389818229) true).map Grid.toRows)
private def box30498_7_gram58_right : Option (Grid 12) := box30498_7_gram58_rightRows.map Grid.ofRows
private theorem box30498_7_gram58_right_eq : splitChild? row30498Orientation.signs box30498_7_gram58_run0 0 0 2 10 (-90745389818229) true = box30498_7_gram58_right := by decide +kernel

private def box30498_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram58_left.bind (run row30498Orientation.signs 32 0xb1757165b1a461a4a15454a275425471a1b071b061b064a042a0ba606520742070ba42a640a642a56475a0b4b0a46082b052b47154714051504171b0ba607120541040ba50a854b7b49750a2a0726072ba62b762b052405150a861b5b2a576a265a270a250a2a082a072))).map Grid.toRows)
private def box30498_7_gram59_run0 : Option (Grid 12) := box30498_7_gram59_run0Rows.map Grid.ofRows
private theorem box30498_7_gram59_run0_eq : (box30498_7_gram58_left.bind (run row30498Orientation.signs 32 0xb1757165b1a461a4a15454a275425471a1b071b061b064a042a0ba606520742070ba42a640a642a56475a0b4b0a46082b052b47154714051504171b0ba607120541040ba50a854b7b49750a2a0726072ba62b762b052405150a861b5b2a576a265a270a250a2a082a072)) = box30498_7_gram59_run0 := by decide +kernel

private def box30498_7_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram59_run0.bind (run row30498Orientation.signs 21 0xb1757165b1a461a4a15454a275425471a1b071b061b064a042a0ba606520742070ba42a640a642a56475))).map Grid.toRows)
private def box30498_7_gram59_run32 : Option (Grid 12) := box30498_7_gram59_run32Rows.map Grid.ofRows
private theorem box30498_7_gram59_run32_eq : (box30498_7_gram59_run0.bind (run row30498Orientation.signs 21 0xb1757165b1a461a4a15454a275425471a1b071b061b064a042a0ba606520742070ba42a640a642a56475)) = box30498_7_gram59_run32 := by decide +kernel

private theorem box30498_7_gram59_run : box30498_7_gram58_left.bind (run row30498Orientation.signs 53 0xb1757165b1a461a4a15454a275425471a1b071b061b064a042a0ba606520742070ba42a640a642a56475a0b4b0a46082b052b47154714051504171b0ba607120541040ba50a854b7b49750a2a0726072ba62b762b052405150a861b5b2a576a265a270a250a2a082a072) = box30498_7_gram59_run32 :=
  run_from_eq row30498Orientation.signs 32 21 0xb1757165b1a461a4a15454a275425471a1b071b061b064a042a0ba606520742070ba42a640a642a56475a0b4b0a46082b052b47154714051504171b0ba607120541040ba50a854b7b49750a2a0726072ba62b762b052405150a861b5b2a576a265a270a250a2a082a072 box30498_7_gram59_run0_eq (box30498_7_gram59_run32_eq)

def box30498_7_gram59 : Tree 12 := .close 53 0xb1757165b1a461a4a15454a275425471a1b071b061b064a042a0ba606520742070ba42a640a642a56475a0b4b0a46082b052b47154714051504171b0ba607120541040ba50a854b7b49750a2a0726072ba62b762b052405150a861b5b2a576a265a270a250a2a082a072
private theorem box30498_7_gram59_checked : box30498_7_gram59.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram58_left = true :=
  Tree.checkToFrom_close_eq box30498_7_gram59_run (by decide +kernel)

private def box30498_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram58_right.bind (run row30498Orientation.signs 5 0xa072876270a676a2a072))).map Grid.toRows)
private def box30498_7_gram60_run0 : Option (Grid 12) := box30498_7_gram60_run0Rows.map Grid.ofRows
private theorem box30498_7_gram60_run0_eq : (box30498_7_gram58_right.bind (run row30498Orientation.signs 5 0xa072876270a676a2a072)) = box30498_7_gram60_run0 := by decide +kernel

private theorem box30498_7_gram60_run : box30498_7_gram58_right.bind (run row30498Orientation.signs 5 0xa072876270a676a2a072) = box30498_7_gram60_run0 :=
  box30498_7_gram60_run0_eq

private def box30498_7_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram60_run0 0 0 5 10 (117413585203543) false).map Grid.toRows)
private def box30498_7_gram60_left : Option (Grid 12) := box30498_7_gram60_leftRows.map Grid.ofRows
private theorem box30498_7_gram60_left_eq : splitChild? row30498Orientation.signs box30498_7_gram60_run0 0 0 5 10 (117413585203543) false = box30498_7_gram60_left := by decide +kernel

private def box30498_7_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram60_run0 0 0 5 10 (117413585203543) true).map Grid.toRows)
private def box30498_7_gram60_right : Option (Grid 12) := box30498_7_gram60_rightRows.map Grid.ofRows
private theorem box30498_7_gram60_right_eq : splitChild? row30498Orientation.signs box30498_7_gram60_run0 0 0 5 10 (117413585203543) true = box30498_7_gram60_right := by decide +kernel

private theorem box30498_7_gram61_run : box30498_7_gram60_left.bind (run row30498Orientation.signs 0 0x0) = box30498_7_gram60_left :=
  run_from_zero row30498Orientation.signs 0 box30498_7_gram60_left

private def box30498_7_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram60_left 0 0 2 10 (-79145591760654) false).map Grid.toRows)
private def box30498_7_gram61_left : Option (Grid 12) := box30498_7_gram61_leftRows.map Grid.ofRows
private theorem box30498_7_gram61_left_eq : splitChild? row30498Orientation.signs box30498_7_gram60_left 0 0 2 10 (-79145591760654) false = box30498_7_gram61_left := by decide +kernel

private def box30498_7_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram60_left 0 0 2 10 (-79145591760654) true).map Grid.toRows)
private def box30498_7_gram61_right : Option (Grid 12) := box30498_7_gram61_rightRows.map Grid.ofRows
private theorem box30498_7_gram61_right_eq : splitChild? row30498Orientation.signs box30498_7_gram60_left 0 0 2 10 (-79145591760654) true = box30498_7_gram61_right := by decide +kernel

private def box30498_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram61_left.bind (run row30498Orientation.signs 5 0x6072b762b2a576a2a072))).map Grid.toRows)
private def box30498_7_gram62_run0 : Option (Grid 12) := box30498_7_gram62_run0Rows.map Grid.ofRows
private theorem box30498_7_gram62_run0_eq : (box30498_7_gram61_left.bind (run row30498Orientation.signs 5 0x6072b762b2a576a2a072)) = box30498_7_gram62_run0 := by decide +kernel

private theorem box30498_7_gram62_run : box30498_7_gram61_left.bind (run row30498Orientation.signs 5 0x6072b762b2a576a2a072) = box30498_7_gram62_run0 :=
  box30498_7_gram62_run0_eq

private def box30498_7_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram62_run0 0 0 5 10 (108683177116661) false).map Grid.toRows)
private def box30498_7_gram62_left : Option (Grid 12) := box30498_7_gram62_leftRows.map Grid.ofRows
private theorem box30498_7_gram62_left_eq : splitChild? row30498Orientation.signs box30498_7_gram62_run0 0 0 5 10 (108683177116661) false = box30498_7_gram62_left := by decide +kernel

private def box30498_7_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram62_run0 0 0 5 10 (108683177116661) true).map Grid.toRows)
private def box30498_7_gram62_right : Option (Grid 12) := box30498_7_gram62_rightRows.map Grid.ofRows
private theorem box30498_7_gram62_right_eq : splitChild? row30498Orientation.signs box30498_7_gram62_run0 0 0 5 10 (108683177116661) true = box30498_7_gram62_right := by decide +kernel

private def box30498_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram62_left.bind (run row30498Orientation.signs 2 0x608295b7))).map Grid.toRows)
private def box30498_7_gram63_run0 : Option (Grid 12) := box30498_7_gram63_run0Rows.map Grid.ofRows
private theorem box30498_7_gram63_run0_eq : (box30498_7_gram62_left.bind (run row30498Orientation.signs 2 0x608295b7)) = box30498_7_gram63_run0 := by decide +kernel

private theorem box30498_7_gram63_run : box30498_7_gram62_left.bind (run row30498Orientation.signs 2 0x608295b7) = box30498_7_gram63_run0 :=
  box30498_7_gram63_run0_eq

private def box30498_7_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram63_run0 0 0 2 10 (-84945490789442) false).map Grid.toRows)
private def box30498_7_gram63_left : Option (Grid 12) := box30498_7_gram63_leftRows.map Grid.ofRows
private theorem box30498_7_gram63_left_eq : splitChild? row30498Orientation.signs box30498_7_gram63_run0 0 0 2 10 (-84945490789442) false = box30498_7_gram63_left := by decide +kernel

private def box30498_7_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram63_run0 0 0 2 10 (-84945490789442) true).map Grid.toRows)
private def box30498_7_gram63_right : Option (Grid 12) := box30498_7_gram63_rightRows.map Grid.ofRows
private theorem box30498_7_gram63_right_eq : splitChild? row30498Orientation.signs box30498_7_gram63_run0 0 0 2 10 (-84945490789442) true = box30498_7_gram63_right := by decide +kernel

private def box30498_7_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram63_left.bind (run row30498Orientation.signs 22 0x504154b7b49740a66475a08260826072b7624051541050a840a6b2a582a5647576a275a265a250a2a082a072))).map Grid.toRows)
private def box30498_7_gram64_run0 : Option (Grid 12) := box30498_7_gram64_run0Rows.map Grid.ofRows
private theorem box30498_7_gram64_run0_eq : (box30498_7_gram63_left.bind (run row30498Orientation.signs 22 0x504154b7b49740a66475a08260826072b7624051541050a840a6b2a582a5647576a275a265a250a2a082a072)) = box30498_7_gram64_run0 := by decide +kernel

private theorem box30498_7_gram64_run : box30498_7_gram63_left.bind (run row30498Orientation.signs 22 0x504154b7b49740a66475a08260826072b7624051541050a840a6b2a582a5647576a275a265a250a2a082a072) = box30498_7_gram64_run0 :=
  box30498_7_gram64_run0_eq

def box30498_7_gram64 : Tree 12 := .close 22 0x504154b7b49740a66475a08260826072b7624051541050a840a6b2a582a5647576a275a265a250a2a082a072
private theorem box30498_7_gram64_checked : box30498_7_gram64.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram63_left = true :=
  Tree.checkToFrom_close_eq box30498_7_gram64_run (by decide +kernel)

private def box30498_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram63_right.bind (run row30498Orientation.signs 31 0xa24042a640a6a05460524051504164a054a06480541040bab497549784a5a0826072b762b052405150a895b75497807387a276a275a265a250a2a072ba62))).map Grid.toRows)
private def box30498_7_gram65_run0 : Option (Grid 12) := box30498_7_gram65_run0Rows.map Grid.ofRows
private theorem box30498_7_gram65_run0_eq : (box30498_7_gram63_right.bind (run row30498Orientation.signs 31 0xa24042a640a6a05460524051504164a054a06480541040bab497549784a5a0826072b762b052405150a895b75497807387a276a275a265a250a2a072ba62)) = box30498_7_gram65_run0 := by decide +kernel

private theorem box30498_7_gram65_run : box30498_7_gram63_right.bind (run row30498Orientation.signs 31 0xa24042a640a6a05460524051504164a054a06480541040bab497549784a5a0826072b762b052405150a895b75497807387a276a275a265a250a2a072ba62) = box30498_7_gram65_run0 :=
  box30498_7_gram65_run0_eq

def box30498_7_gram65 : Tree 12 := .close 31 0xa24042a640a6a05460524051504164a054a06480541040bab497549784a5a0826072b762b052405150a895b75497807387a276a275a265a250a2a072ba62
private theorem box30498_7_gram65_checked : box30498_7_gram65.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram63_right = true :=
  Tree.checkToFrom_close_eq box30498_7_gram65_run (by decide +kernel)

def box30498_7_gram63 : Tree 12 := .split 2 0x608295b7 2 10 (-84945490789442) box30498_7_gram64 box30498_7_gram65
private theorem box30498_7_gram63_checked : box30498_7_gram63.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram62_left = true :=
  Tree.checkToFrom_split_eq box30498_7_gram63_run box30498_7_gram63_left_eq box30498_7_gram63_right_eq box30498_7_gram64_checked box30498_7_gram65_checked

private def box30498_7_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram62_right.bind (run row30498Orientation.signs 22 0xa042405154a242a642a56475547171b07120541040ba70a2a082ba62b762b052405150a8b497b2a565a250a2))).map Grid.toRows)
private def box30498_7_gram66_run0 : Option (Grid 12) := box30498_7_gram66_run0Rows.map Grid.ofRows
private theorem box30498_7_gram66_run0_eq : (box30498_7_gram62_right.bind (run row30498Orientation.signs 22 0xa042405154a242a642a56475547171b07120541040ba70a2a082ba62b762b052405150a8b497b2a565a250a2)) = box30498_7_gram66_run0 := by decide +kernel

private theorem box30498_7_gram66_run : box30498_7_gram62_right.bind (run row30498Orientation.signs 22 0xa042405154a242a642a56475547171b07120541040ba70a2a082ba62b762b052405150a8b497b2a565a250a2) = box30498_7_gram66_run0 :=
  box30498_7_gram66_run0_eq

def box30498_7_gram66 : Tree 12 := .close 22 0xa042405154a242a642a56475547171b07120541040ba70a2a082ba62b762b052405150a8b497b2a565a250a2
private theorem box30498_7_gram66_checked : box30498_7_gram66.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram62_right = true :=
  Tree.checkToFrom_close_eq box30498_7_gram66_run (by decide +kernel)

def box30498_7_gram62 : Tree 12 := .split 5 0x6072b762b2a576a2a072 5 10 (108683177116661) box30498_7_gram63 box30498_7_gram66
private theorem box30498_7_gram62_checked : box30498_7_gram62.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram61_left = true :=
  Tree.checkToFrom_split_eq box30498_7_gram62_run box30498_7_gram62_left_eq box30498_7_gram62_right_eq box30498_7_gram63_checked box30498_7_gram66_checked

private theorem box30498_7_gram67_run : box30498_7_gram61_right.bind (run row30498Orientation.signs 0 0x0) = box30498_7_gram61_right :=
  run_from_zero row30498Orientation.signs 0 box30498_7_gram61_right

private def box30498_7_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram61_right 0 0 5 10 (108683177116661) false).map Grid.toRows)
private def box30498_7_gram67_left : Option (Grid 12) := box30498_7_gram67_leftRows.map Grid.ofRows
private theorem box30498_7_gram67_left_eq : splitChild? row30498Orientation.signs box30498_7_gram61_right 0 0 5 10 (108683177116661) false = box30498_7_gram67_left := by decide +kernel

private def box30498_7_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram61_right 0 0 5 10 (108683177116661) true).map Grid.toRows)
private def box30498_7_gram67_right : Option (Grid 12) := box30498_7_gram67_rightRows.map Grid.ofRows
private theorem box30498_7_gram67_right_eq : splitChild? row30498Orientation.signs box30498_7_gram61_right 0 0 5 10 (108683177116661) true = box30498_7_gram67_right := by decide +kernel

private def box30498_7_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram67_left.bind (run row30498Orientation.signs 5 0xb76265a7b2a582a575a2))).map Grid.toRows)
private def box30498_7_gram68_run0 : Option (Grid 12) := box30498_7_gram68_run0Rows.map Grid.ofRows
private theorem box30498_7_gram68_run0_eq : (box30498_7_gram67_left.bind (run row30498Orientation.signs 5 0xb76265a7b2a582a575a2)) = box30498_7_gram68_run0 := by decide +kernel

private theorem box30498_7_gram68_run : box30498_7_gram67_left.bind (run row30498Orientation.signs 5 0xb76265a7b2a582a575a2) = box30498_7_gram68_run0 :=
  box30498_7_gram68_run0_eq

private def box30498_7_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram68_run0 0 0 2 10 (-73345692731867) false).map Grid.toRows)
private def box30498_7_gram68_left : Option (Grid 12) := box30498_7_gram68_leftRows.map Grid.ofRows
private theorem box30498_7_gram68_left_eq : splitChild? row30498Orientation.signs box30498_7_gram68_run0 0 0 2 10 (-73345692731867) false = box30498_7_gram68_left := by decide +kernel

private def box30498_7_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram68_run0 0 0 2 10 (-73345692731867) true).map Grid.toRows)
private def box30498_7_gram68_right : Option (Grid 12) := box30498_7_gram68_rightRows.map Grid.ofRows
private theorem box30498_7_gram68_right_eq : splitChild? row30498Orientation.signs box30498_7_gram68_run0 0 0 2 10 (-73345692731867) true = box30498_7_gram68_right := by decide +kernel

private def box30498_7_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram68_left.bind (run row30498Orientation.signs 32 0x927697b596b592b5967595749274978374a254a2984284a054a042a04280842042a684a56475a0b4a082b05240515041541092ba40ba549792b6a9759675807387a2b0a2ba62b052405195b754b7b49782a5b765b26576a275a265a250a2a082a072))).map Grid.toRows)
private def box30498_7_gram69_run0 : Option (Grid 12) := box30498_7_gram69_run0Rows.map Grid.ofRows
private theorem box30498_7_gram69_run0_eq : (box30498_7_gram68_left.bind (run row30498Orientation.signs 32 0x927697b596b592b5967595749274978374a254a2984284a054a042a04280842042a684a56475a0b4a082b05240515041541092ba40ba549792b6a9759675807387a2b0a2ba62b052405195b754b7b49782a5b765b26576a275a265a250a2a082a072)) = box30498_7_gram69_run0 := by decide +kernel

private def box30498_7_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram69_run0.bind (run row30498Orientation.signs 17 0x927697b596b592b5967595749274978374a254a2984284a054a042a04280842042a6))).map Grid.toRows)
private def box30498_7_gram69_run32 : Option (Grid 12) := box30498_7_gram69_run32Rows.map Grid.ofRows
private theorem box30498_7_gram69_run32_eq : (box30498_7_gram69_run0.bind (run row30498Orientation.signs 17 0x927697b596b592b5967595749274978374a254a2984284a054a042a04280842042a6)) = box30498_7_gram69_run32 := by decide +kernel

private theorem box30498_7_gram69_run : box30498_7_gram68_left.bind (run row30498Orientation.signs 49 0x927697b596b592b5967595749274978374a254a2984284a054a042a04280842042a684a56475a0b4a082b05240515041541092ba40ba549792b6a9759675807387a2b0a2ba62b052405195b754b7b49782a5b765b26576a275a265a250a2a082a072) = box30498_7_gram69_run32 :=
  run_from_eq row30498Orientation.signs 32 17 0x927697b596b592b5967595749274978374a254a2984284a054a042a04280842042a684a56475a0b4a082b05240515041541092ba40ba549792b6a9759675807387a2b0a2ba62b052405195b754b7b49782a5b765b26576a275a265a250a2a082a072 box30498_7_gram69_run0_eq (box30498_7_gram69_run32_eq)

def box30498_7_gram69 : Tree 12 := .close 49 0x927697b596b592b5967595749274978374a254a2984284a054a042a04280842042a684a56475a0b4a082b05240515041541092ba40ba549792b6a9759675807387a2b0a2ba62b052405195b754b7b49782a5b765b26576a275a265a250a2a082a072
private theorem box30498_7_gram69_checked : box30498_7_gram69.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram68_left = true :=
  Tree.checkToFrom_close_eq box30498_7_gram69_run (by decide +kernel)

private def box30498_7_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram68_right.bind (run row30498Orientation.signs 30 0x504150b660b540a5b0a450a440515041541040ba5497b0a250a2a082b052405195b754b7b49782a5ba75b765b265807387a276a275a265a250a2a072))).map Grid.toRows)
private def box30498_7_gram70_run0 : Option (Grid 12) := box30498_7_gram70_run0Rows.map Grid.ofRows
private theorem box30498_7_gram70_run0_eq : (box30498_7_gram68_right.bind (run row30498Orientation.signs 30 0x504150b660b540a5b0a450a440515041541040ba5497b0a250a2a082b052405195b754b7b49782a5ba75b765b265807387a276a275a265a250a2a072)) = box30498_7_gram70_run0 := by decide +kernel

private theorem box30498_7_gram70_run : box30498_7_gram68_right.bind (run row30498Orientation.signs 30 0x504150b660b540a5b0a450a440515041541040ba5497b0a250a2a082b052405195b754b7b49782a5ba75b765b265807387a276a275a265a250a2a072) = box30498_7_gram70_run0 :=
  box30498_7_gram70_run0_eq

def box30498_7_gram70 : Tree 12 := .close 30 0x504150b660b540a5b0a450a440515041541040ba5497b0a250a2a082b052405195b754b7b49782a5ba75b765b265807387a276a275a265a250a2a072
private theorem box30498_7_gram70_checked : box30498_7_gram70.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram68_right = true :=
  Tree.checkToFrom_close_eq box30498_7_gram70_run (by decide +kernel)

def box30498_7_gram68 : Tree 12 := .split 5 0xb76265a7b2a582a575a2 2 10 (-73345692731867) box30498_7_gram69 box30498_7_gram70
private theorem box30498_7_gram68_checked : box30498_7_gram68.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram67_left = true :=
  Tree.checkToFrom_split_eq box30498_7_gram68_run box30498_7_gram68_left_eq box30498_7_gram68_right_eq box30498_7_gram69_checked box30498_7_gram70_checked

private def box30498_7_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram67_right.bind (run row30498Orientation.signs 9 0x75a895b787a2b76250a8b7a5b2a582a581a5))).map Grid.toRows)
private def box30498_7_gram71_run0 : Option (Grid 12) := box30498_7_gram71_run0Rows.map Grid.ofRows
private theorem box30498_7_gram71_run0_eq : (box30498_7_gram67_right.bind (run row30498Orientation.signs 9 0x75a895b787a2b76250a8b7a5b2a582a581a5)) = box30498_7_gram71_run0 := by decide +kernel

private theorem box30498_7_gram71_run : box30498_7_gram67_right.bind (run row30498Orientation.signs 9 0x75a895b787a2b76250a8b7a5b2a582a581a5) = box30498_7_gram71_run0 :=
  box30498_7_gram71_run0_eq

private def box30498_7_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram71_run0 0 0 2 10 (-73345692731867) false).map Grid.toRows)
private def box30498_7_gram71_left : Option (Grid 12) := box30498_7_gram71_leftRows.map Grid.ofRows
private theorem box30498_7_gram71_left_eq : splitChild? row30498Orientation.signs box30498_7_gram71_run0 0 0 2 10 (-73345692731867) false = box30498_7_gram71_left := by decide +kernel

private def box30498_7_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram71_run0 0 0 2 10 (-73345692731867) true).map Grid.toRows)
private def box30498_7_gram71_right : Option (Grid 12) := box30498_7_gram71_rightRows.map Grid.ofRows
private theorem box30498_7_gram71_right_eq : splitChild? row30498Orientation.signs box30498_7_gram71_run0 0 0 2 10 (-73345692731867) true = box30498_7_gram71_right := by decide +kernel

private def box30498_7_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram71_left.bind (run row30498Orientation.signs 32 0xa042405142a050a8a04240514280549742a640a684a5647560725471405171b07120541040ba95b754b7b49770a2ba62b762b052405165a75497b2a5807387a276a275a250a2a082a072))).map Grid.toRows)
private def box30498_7_gram72_run0 : Option (Grid 12) := box30498_7_gram72_run0Rows.map Grid.ofRows
private theorem box30498_7_gram72_run0_eq : (box30498_7_gram71_left.bind (run row30498Orientation.signs 32 0xa042405142a050a8a04240514280549742a640a684a5647560725471405171b07120541040ba95b754b7b49770a2ba62b762b052405165a75497b2a5807387a276a275a250a2a082a072)) = box30498_7_gram72_run0 := by decide +kernel

private def box30498_7_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram72_run0.bind (run row30498Orientation.signs 5 0xa042405142a050a8a042))).map Grid.toRows)
private def box30498_7_gram72_run32 : Option (Grid 12) := box30498_7_gram72_run32Rows.map Grid.ofRows
private theorem box30498_7_gram72_run32_eq : (box30498_7_gram72_run0.bind (run row30498Orientation.signs 5 0xa042405142a050a8a042)) = box30498_7_gram72_run32 := by decide +kernel

private theorem box30498_7_gram72_run : box30498_7_gram71_left.bind (run row30498Orientation.signs 37 0xa042405142a050a8a04240514280549742a640a684a5647560725471405171b07120541040ba95b754b7b49770a2ba62b762b052405165a75497b2a5807387a276a275a250a2a082a072) = box30498_7_gram72_run32 :=
  run_from_eq row30498Orientation.signs 32 5 0xa042405142a050a8a04240514280549742a640a684a5647560725471405171b07120541040ba95b754b7b49770a2ba62b762b052405165a75497b2a5807387a276a275a250a2a082a072 box30498_7_gram72_run0_eq (box30498_7_gram72_run32_eq)

def box30498_7_gram72 : Tree 12 := .close 37 0xa042405142a050a8a04240514280549742a640a684a5647560725471405171b07120541040ba95b754b7b49770a2ba62b762b052405165a75497b2a5807387a276a275a250a2a082a072
private theorem box30498_7_gram72_checked : box30498_7_gram72.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram71_left = true :=
  Tree.checkToFrom_close_eq box30498_7_gram72_run (by decide +kernel)

private def box30498_7_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram71_right.bind (run row30498Orientation.signs 32 0x40534082547140515041712043b953a850a85497b475b375a375437571942184978384a270a240829842a0425471405142808120712092ba53a850a8a375917571942184927484a270a2a942a042428092ba53a881a5a3759175718484a2a9424051a1b0428053a8549742a640a684a55471405171b06480541095b740a684a2b0a250a2a0826072b762b0524051648042807120421092ba549792b640a684a52185b265807387a286a265a270a250a2a082405195b765a7549782a5ba75a97596756475a375807387a276a275a265a250a2a072))).map Grid.toRows)
private def box30498_7_gram73_run0 : Option (Grid 12) := box30498_7_gram73_run0Rows.map Grid.ofRows
private theorem box30498_7_gram73_run0_eq : (box30498_7_gram71_right.bind (run row30498Orientation.signs 32 0x40534082547140515041712043b953a850a85497b475b375a375437571942184978384a270a240829842a0425471405142808120712092ba53a850a8a375917571942184927484a270a2a942a042428092ba53a881a5a3759175718484a2a9424051a1b0428053a8549742a640a684a55471405171b06480541095b740a684a2b0a250a2a0826072b762b0524051648042807120421092ba549792b640a684a52185b265807387a286a265a270a250a2a082405195b765a7549782a5ba75a97596756475a375807387a276a275a265a250a2a072)) = box30498_7_gram73_run0 := by decide +kernel

private def box30498_7_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram73_run0.bind (run row30498Orientation.signs 32 0x40534082547140515041712043b953a850a85497b475b375a375437571942184978384a270a240829842a0425471405142808120712092ba53a850a8a375917571942184927484a270a2a942a042428092ba53a881a5a3759175718484a2a9424051a1b0428053a8549742a640a684a55471405171b06480541095b740a684a2b0a250a2a0826072b762b0524051648042807120))).map Grid.toRows)
private def box30498_7_gram73_run32 : Option (Grid 12) := box30498_7_gram73_run32Rows.map Grid.ofRows
private theorem box30498_7_gram73_run32_eq : (box30498_7_gram73_run0.bind (run row30498Orientation.signs 32 0x40534082547140515041712043b953a850a85497b475b375a375437571942184978384a270a240829842a0425471405142808120712092ba53a850a8a375917571942184927484a270a2a942a042428092ba53a881a5a3759175718484a2a9424051a1b0428053a8549742a640a684a55471405171b06480541095b740a684a2b0a250a2a0826072b762b0524051648042807120)) = box30498_7_gram73_run32 := by decide +kernel

private def box30498_7_gram73_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram73_run32.bind (run row30498Orientation.signs 32 0x40534082547140515041712043b953a850a85497b475b375a375437571942184978384a270a240829842a0425471405142808120712092ba53a850a8a375917571942184927484a270a2a942a042428092ba53a8))).map Grid.toRows)
private def box30498_7_gram73_run64 : Option (Grid 12) := box30498_7_gram73_run64Rows.map Grid.ofRows
private theorem box30498_7_gram73_run64_eq : (box30498_7_gram73_run32.bind (run row30498Orientation.signs 32 0x40534082547140515041712043b953a850a85497b475b375a375437571942184978384a270a240829842a0425471405142808120712092ba53a850a8a375917571942184927484a270a2a942a042428092ba53a8)) = box30498_7_gram73_run64 := by decide +kernel

private def box30498_7_gram73_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram73_run64.bind (run row30498Orientation.signs 10 0x40534082547140515041712043b953a850a85497))).map Grid.toRows)
private def box30498_7_gram73_run96 : Option (Grid 12) := box30498_7_gram73_run96Rows.map Grid.ofRows
private theorem box30498_7_gram73_run96_eq : (box30498_7_gram73_run64.bind (run row30498Orientation.signs 10 0x40534082547140515041712043b953a850a85497)) = box30498_7_gram73_run96 := by decide +kernel

private theorem box30498_7_gram73_run : box30498_7_gram71_right.bind (run row30498Orientation.signs 106 0x40534082547140515041712043b953a850a85497b475b375a375437571942184978384a270a240829842a0425471405142808120712092ba53a850a8a375917571942184927484a270a2a942a042428092ba53a881a5a3759175718484a2a9424051a1b0428053a8549742a640a684a55471405171b06480541095b740a684a2b0a250a2a0826072b762b0524051648042807120421092ba549792b640a684a52185b265807387a286a265a270a250a2a082405195b765a7549782a5ba75a97596756475a375807387a276a275a265a250a2a072) = box30498_7_gram73_run96 :=
  run_from_eq row30498Orientation.signs 32 74 0x40534082547140515041712043b953a850a85497b475b375a375437571942184978384a270a240829842a0425471405142808120712092ba53a850a8a375917571942184927484a270a2a942a042428092ba53a881a5a3759175718484a2a9424051a1b0428053a8549742a640a684a55471405171b06480541095b740a684a2b0a250a2a0826072b762b0524051648042807120421092ba549792b640a684a52185b265807387a286a265a270a250a2a082405195b765a7549782a5ba75a97596756475a375807387a276a275a265a250a2a072 box30498_7_gram73_run0_eq (run_from_eq row30498Orientation.signs 32 42 0x40534082547140515041712043b953a850a85497b475b375a375437571942184978384a270a240829842a0425471405142808120712092ba53a850a8a375917571942184927484a270a2a942a042428092ba53a881a5a3759175718484a2a9424051a1b0428053a8549742a640a684a55471405171b06480541095b740a684a2b0a250a2a0826072b762b0524051648042807120 box30498_7_gram73_run32_eq (run_from_eq row30498Orientation.signs 32 10 0x40534082547140515041712043b953a850a85497b475b375a375437571942184978384a270a240829842a0425471405142808120712092ba53a850a8a375917571942184927484a270a2a942a042428092ba53a8 box30498_7_gram73_run64_eq (box30498_7_gram73_run96_eq)))

def box30498_7_gram73 : Tree 12 := .close 106 0x40534082547140515041712043b953a850a85497b475b375a375437571942184978384a270a240829842a0425471405142808120712092ba53a850a8a375917571942184927484a270a2a942a042428092ba53a881a5a3759175718484a2a9424051a1b0428053a8549742a640a684a55471405171b06480541095b740a684a2b0a250a2a0826072b762b0524051648042807120421092ba549792b640a684a52185b265807387a286a265a270a250a2a082405195b765a7549782a5ba75a97596756475a375807387a276a275a265a250a2a072
private theorem box30498_7_gram73_checked : box30498_7_gram73.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram71_right = true :=
  Tree.checkToFrom_close_eq box30498_7_gram73_run (by decide +kernel)

def box30498_7_gram71 : Tree 12 := .split 9 0x75a895b787a2b76250a8b7a5b2a582a581a5 2 10 (-73345692731867) box30498_7_gram72 box30498_7_gram73
private theorem box30498_7_gram71_checked : box30498_7_gram71.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram67_right = true :=
  Tree.checkToFrom_split_eq box30498_7_gram71_run box30498_7_gram71_left_eq box30498_7_gram71_right_eq box30498_7_gram72_checked box30498_7_gram73_checked

def box30498_7_gram67 : Tree 12 := .split 0 0x0 5 10 (108683177116661) box30498_7_gram68 box30498_7_gram71
private theorem box30498_7_gram67_checked : box30498_7_gram67.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram61_right = true :=
  Tree.checkToFrom_split_eq box30498_7_gram67_run box30498_7_gram67_left_eq box30498_7_gram67_right_eq box30498_7_gram68_checked box30498_7_gram71_checked

def box30498_7_gram61 : Tree 12 := .split 0 0x0 2 10 (-79145591760654) box30498_7_gram62 box30498_7_gram67
private theorem box30498_7_gram61_checked : box30498_7_gram61.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram60_left = true :=
  Tree.checkToFrom_split_eq box30498_7_gram61_run box30498_7_gram61_left_eq box30498_7_gram61_right_eq box30498_7_gram62_checked box30498_7_gram67_checked

private def box30498_7_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram60_right.bind (run row30498Orientation.signs 15 0x42a6a1b06480b49784a5ba62b762b052405153a854a7b8a5b2a5a37550a2))).map Grid.toRows)
private def box30498_7_gram74_run0 : Option (Grid 12) := box30498_7_gram74_run0Rows.map Grid.ofRows
private theorem box30498_7_gram74_run0_eq : (box30498_7_gram60_right.bind (run row30498Orientation.signs 15 0x42a6a1b06480b49784a5ba62b762b052405153a854a7b8a5b2a5a37550a2)) = box30498_7_gram74_run0 := by decide +kernel

private theorem box30498_7_gram74_run : box30498_7_gram60_right.bind (run row30498Orientation.signs 15 0x42a6a1b06480b49784a5ba62b762b052405153a854a7b8a5b2a5a37550a2) = box30498_7_gram74_run0 :=
  box30498_7_gram74_run0_eq

private def box30498_7_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram74_run0 0 0 2 10 (-79145591760654) false).map Grid.toRows)
private def box30498_7_gram74_left : Option (Grid 12) := box30498_7_gram74_leftRows.map Grid.ofRows
private theorem box30498_7_gram74_left_eq : splitChild? row30498Orientation.signs box30498_7_gram74_run0 0 0 2 10 (-79145591760654) false = box30498_7_gram74_left := by decide +kernel

private def box30498_7_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram74_run0 0 0 2 10 (-79145591760654) true).map Grid.toRows)
private def box30498_7_gram74_right : Option (Grid 12) := box30498_7_gram74_rightRows.map Grid.ofRows
private theorem box30498_7_gram74_right_eq : splitChild? row30498Orientation.signs box30498_7_gram74_run0 0 0 2 10 (-79145591760654) true = box30498_7_gram74_right := by decide +kernel

private def box30498_7_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram74_left.bind (run row30498Orientation.signs 20 0xa052a0424251405150412150541021ba40ba50a842a6647576a265a254a2b0a250a2a082a072ba52))).map Grid.toRows)
private def box30498_7_gram75_run0 : Option (Grid 12) := box30498_7_gram75_run0Rows.map Grid.ofRows
private theorem box30498_7_gram75_run0_eq : (box30498_7_gram74_left.bind (run row30498Orientation.signs 20 0xa052a0424251405150412150541021ba40ba50a842a6647576a265a254a2b0a250a2a082a072ba52)) = box30498_7_gram75_run0 := by decide +kernel

private theorem box30498_7_gram75_run : box30498_7_gram74_left.bind (run row30498Orientation.signs 20 0xa052a0424251405150412150541021ba40ba50a842a6647576a265a254a2b0a250a2a082a072ba52) = box30498_7_gram75_run0 :=
  box30498_7_gram75_run0_eq

def box30498_7_gram75 : Tree 12 := .close 20 0xa052a0424251405150412150541021ba40ba50a842a6647576a265a254a2b0a250a2a082a072ba52
private theorem box30498_7_gram75_checked : box30498_7_gram75.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram74_left = true :=
  Tree.checkToFrom_close_eq box30498_7_gram75_run (by decide +kernel)

private def box30498_7_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram74_right.bind (run row30498Orientation.signs 32 0x70537542704250424051541050a840a66052a042504164a042a0428040a684a5a0b4807387a2b052605254714051504171b0b4a0541040a654a270a2a0826082b052504164a0648042a640a682b5608284a06480b86084a5b05240515041541071ba40ba50a8807387a265a2b0a250a2a072ba62))).map Grid.toRows)
private def box30498_7_gram76_run0 : Option (Grid 12) := box30498_7_gram76_run0Rows.map Grid.ofRows
private theorem box30498_7_gram76_run0_eq : (box30498_7_gram74_right.bind (run row30498Orientation.signs 32 0x70537542704250424051541050a840a66052a042504164a042a0428040a684a5a0b4807387a2b052605254714051504171b0b4a0541040a654a270a2a0826082b052504164a0648042a640a682b5608284a06480b86084a5b05240515041541071ba40ba50a8807387a265a2b0a250a2a072ba62)) = box30498_7_gram76_run0 := by decide +kernel

private def box30498_7_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram76_run0.bind (run row30498Orientation.signs 26 0x70537542704250424051541050a840a66052a042504164a042a0428040a684a5a0b4807387a2b052605254714051504171b0b4a0))).map Grid.toRows)
private def box30498_7_gram76_run32 : Option (Grid 12) := box30498_7_gram76_run32Rows.map Grid.ofRows
private theorem box30498_7_gram76_run32_eq : (box30498_7_gram76_run0.bind (run row30498Orientation.signs 26 0x70537542704250424051541050a840a66052a042504164a042a0428040a684a5a0b4807387a2b052605254714051504171b0b4a0)) = box30498_7_gram76_run32 := by decide +kernel

private theorem box30498_7_gram76_run : box30498_7_gram74_right.bind (run row30498Orientation.signs 58 0x70537542704250424051541050a840a66052a042504164a042a0428040a684a5a0b4807387a2b052605254714051504171b0b4a0541040a654a270a2a0826082b052504164a0648042a640a682b5608284a06480b86084a5b05240515041541071ba40ba50a8807387a265a2b0a250a2a072ba62) = box30498_7_gram76_run32 :=
  run_from_eq row30498Orientation.signs 32 26 0x70537542704250424051541050a840a66052a042504164a042a0428040a684a5a0b4807387a2b052605254714051504171b0b4a0541040a654a270a2a0826082b052504164a0648042a640a682b5608284a06480b86084a5b05240515041541071ba40ba50a8807387a265a2b0a250a2a072ba62 box30498_7_gram76_run0_eq (box30498_7_gram76_run32_eq)

def box30498_7_gram76 : Tree 12 := .close 58 0x70537542704250424051541050a840a66052a042504164a042a0428040a684a5a0b4807387a2b052605254714051504171b0b4a0541040a654a270a2a0826082b052504164a0648042a640a682b5608284a06480b86084a5b05240515041541071ba40ba50a8807387a265a2b0a250a2a072ba62
private theorem box30498_7_gram76_checked : box30498_7_gram76.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram74_right = true :=
  Tree.checkToFrom_close_eq box30498_7_gram76_run (by decide +kernel)

def box30498_7_gram74 : Tree 12 := .split 15 0x42a6a1b06480b49784a5ba62b762b052405153a854a7b8a5b2a5a37550a2 2 10 (-79145591760654) box30498_7_gram75 box30498_7_gram76
private theorem box30498_7_gram74_checked : box30498_7_gram74.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram60_right = true :=
  Tree.checkToFrom_split_eq box30498_7_gram74_run box30498_7_gram74_left_eq box30498_7_gram74_right_eq box30498_7_gram75_checked box30498_7_gram76_checked

def box30498_7_gram60 : Tree 12 := .split 5 0xa072876270a676a2a072 5 10 (117413585203543) box30498_7_gram61 box30498_7_gram74
private theorem box30498_7_gram60_checked : box30498_7_gram60.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram58_right = true :=
  Tree.checkToFrom_split_eq box30498_7_gram60_run box30498_7_gram60_left_eq box30498_7_gram60_right_eq box30498_7_gram61_checked box30498_7_gram74_checked

def box30498_7_gram58 : Tree 12 := .split 1 0xb7a5 2 10 (-90745389818229) box30498_7_gram59 box30498_7_gram60
private theorem box30498_7_gram58_checked : box30498_7_gram58.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram57_left = true :=
  Tree.checkToFrom_split_eq box30498_7_gram58_run box30498_7_gram58_left_eq box30498_7_gram58_right_eq box30498_7_gram59_checked box30498_7_gram60_checked

private def box30498_7_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram57_right.bind (run row30498Orientation.signs 1 0xb2a5))).map Grid.toRows)
private def box30498_7_gram77_run0 : Option (Grid 12) := box30498_7_gram77_run0Rows.map Grid.ofRows
private theorem box30498_7_gram77_run0_eq : (box30498_7_gram57_right.bind (run row30498Orientation.signs 1 0xb2a5)) = box30498_7_gram77_run0 := by decide +kernel

private theorem box30498_7_gram77_run : box30498_7_gram57_right.bind (run row30498Orientation.signs 1 0xb2a5) = box30498_7_gram77_run0 :=
  box30498_7_gram77_run0_eq

def box30498_7_gram77 : Tree 12 := .close 1 0xb2a5
private theorem box30498_7_gram77_checked : box30498_7_gram77.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram57_right = true :=
  Tree.checkToFrom_close_eq box30498_7_gram77_run (by decide +kernel)

def box30498_7_gram57 : Tree 12 := .split 3 0x703232a7a082 5 10 (134874401377308) box30498_7_gram58 box30498_7_gram77
private theorem box30498_7_gram57_checked : box30498_7_gram57.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram56_left = true :=
  Tree.checkToFrom_split_eq box30498_7_gram57_run box30498_7_gram57_left_eq box30498_7_gram57_right_eq box30498_7_gram58_checked box30498_7_gram77_checked

private def box30498_7_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram56_right.bind (run row30498Orientation.signs 11 0xa27676a270a6a27676a2a082876242a7a27676a2a062))).map Grid.toRows)
private def box30498_7_gram78_run0 : Option (Grid 12) := box30498_7_gram78_run0Rows.map Grid.ofRows
private theorem box30498_7_gram78_run0_eq : (box30498_7_gram56_right.bind (run row30498Orientation.signs 11 0xa27676a270a6a27676a2a082876242a7a27676a2a062)) = box30498_7_gram78_run0 := by decide +kernel

private theorem box30498_7_gram78_run : box30498_7_gram56_right.bind (run row30498Orientation.signs 11 0xa27676a270a6a27676a2a082876242a7a27676a2a062) = box30498_7_gram78_run0 :=
  box30498_7_gram78_run0_eq

private def box30498_7_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram78_run0 0 0 5 10 (134179885854040) false).map Grid.toRows)
private def box30498_7_gram78_left : Option (Grid 12) := box30498_7_gram78_leftRows.map Grid.ofRows
private theorem box30498_7_gram78_left_eq : splitChild? row30498Orientation.signs box30498_7_gram78_run0 0 0 5 10 (134179885854040) false = box30498_7_gram78_left := by decide +kernel

private def box30498_7_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram78_run0 0 0 5 10 (134179885854040) true).map Grid.toRows)
private def box30498_7_gram78_right : Option (Grid 12) := box30498_7_gram78_rightRows.map Grid.ofRows
private theorem box30498_7_gram78_right_eq : splitChild? row30498Orientation.signs box30498_7_gram78_run0 0 0 5 10 (134179885854040) true = box30498_7_gram78_right := by decide +kernel

private def box30498_7_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram78_left.bind (run row30498Orientation.signs 15 0xa27676a2a27676a2b762a276b26576a2a27676a2a27676a265a2a27676a2))).map Grid.toRows)
private def box30498_7_gram79_run0 : Option (Grid 12) := box30498_7_gram79_run0Rows.map Grid.ofRows
private theorem box30498_7_gram79_run0_eq : (box30498_7_gram78_left.bind (run row30498Orientation.signs 15 0xa27676a2a27676a2b762a276b26576a2a27676a2a27676a265a2a27676a2)) = box30498_7_gram79_run0 := by decide +kernel

private theorem box30498_7_gram79_run : box30498_7_gram78_left.bind (run row30498Orientation.signs 15 0xa27676a2a27676a2b762a276b26576a2a27676a2a27676a265a2a27676a2) = box30498_7_gram79_run0 :=
  box30498_7_gram79_run0_eq

private def box30498_7_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram79_run0 0 0 5 10 (117066327441909) false).map Grid.toRows)
private def box30498_7_gram79_left : Option (Grid 12) := box30498_7_gram79_leftRows.map Grid.ofRows
private theorem box30498_7_gram79_left_eq : splitChild? row30498Orientation.signs box30498_7_gram79_run0 0 0 5 10 (117066327441909) false = box30498_7_gram79_left := by decide +kernel

private def box30498_7_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram79_run0 0 0 5 10 (117066327441909) true).map Grid.toRows)
private def box30498_7_gram79_right : Option (Grid 12) := box30498_7_gram79_rightRows.map Grid.ofRows
private theorem box30498_7_gram79_right_eq : splitChild? row30498Orientation.signs box30498_7_gram79_run0 0 0 5 10 (117066327441909) true = box30498_7_gram79_right := by decide +kernel

private def box30498_7_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram79_left.bind (run row30498Orientation.signs 32 0x4093908390a280a29842a0424051428092ba43b950a8b4754375927484a254a2a942a042405142a04280541050a8807370a2a0824082405184a050a8b375807384a270a2a0824051421040ba53a8549792b684a59675a3758073b0a270a250a2a082ba62b0524051215053a895b754b7b497a387b765b265807387a265a250a2a08265a782a575a2))).map Grid.toRows)
private def box30498_7_gram80_run0 : Option (Grid 12) := box30498_7_gram80_run0Rows.map Grid.ofRows
private theorem box30498_7_gram80_run0_eq : (box30498_7_gram79_left.bind (run row30498Orientation.signs 32 0x4093908390a280a29842a0424051428092ba43b950a8b4754375927484a254a2a942a042405142a04280541050a8807370a2a0824082405184a050a8b375807384a270a2a0824051421040ba53a8549792b684a59675a3758073b0a270a250a2a082ba62b0524051215053a895b754b7b497a387b765b265807387a265a250a2a08265a782a575a2)) = box30498_7_gram80_run0 := by decide +kernel

private def box30498_7_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram80_run0.bind (run row30498Orientation.signs 32 0x4093908390a280a29842a0424051428092ba43b950a8b4754375927484a254a2a942a042405142a04280541050a8807370a2a0824082405184a050a8b375807384a270a2a0824051))).map Grid.toRows)
private def box30498_7_gram80_run32 : Option (Grid 12) := box30498_7_gram80_run32Rows.map Grid.ofRows
private theorem box30498_7_gram80_run32_eq : (box30498_7_gram80_run0.bind (run row30498Orientation.signs 32 0x4093908390a280a29842a0424051428092ba43b950a8b4754375927484a254a2a942a042405142a04280541050a8807370a2a0824082405184a050a8b375807384a270a2a0824051)) = box30498_7_gram80_run32 := by decide +kernel

private def box30498_7_gram80_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram80_run32.bind (run row30498Orientation.signs 4 0x4093908390a280a2))).map Grid.toRows)
private def box30498_7_gram80_run64 : Option (Grid 12) := box30498_7_gram80_run64Rows.map Grid.ofRows
private theorem box30498_7_gram80_run64_eq : (box30498_7_gram80_run32.bind (run row30498Orientation.signs 4 0x4093908390a280a2)) = box30498_7_gram80_run64 := by decide +kernel

private theorem box30498_7_gram80_run : box30498_7_gram79_left.bind (run row30498Orientation.signs 68 0x4093908390a280a29842a0424051428092ba43b950a8b4754375927484a254a2a942a042405142a04280541050a8807370a2a0824082405184a050a8b375807384a270a2a0824051421040ba53a8549792b684a59675a3758073b0a270a250a2a082ba62b0524051215053a895b754b7b497a387b765b265807387a265a250a2a08265a782a575a2) = box30498_7_gram80_run64 :=
  run_from_eq row30498Orientation.signs 32 36 0x4093908390a280a29842a0424051428092ba43b950a8b4754375927484a254a2a942a042405142a04280541050a8807370a2a0824082405184a050a8b375807384a270a2a0824051421040ba53a8549792b684a59675a3758073b0a270a250a2a082ba62b0524051215053a895b754b7b497a387b765b265807387a265a250a2a08265a782a575a2 box30498_7_gram80_run0_eq (run_from_eq row30498Orientation.signs 32 4 0x4093908390a280a29842a0424051428092ba43b950a8b4754375927484a254a2a942a042405142a04280541050a8807370a2a0824082405184a050a8b375807384a270a2a0824051 box30498_7_gram80_run32_eq (box30498_7_gram80_run64_eq))

def box30498_7_gram80 : Tree 12 := .close 68 0x4093908390a280a29842a0424051428092ba43b950a8b4754375927484a254a2a942a042405142a04280541050a8807370a2a0824082405184a050a8b375807384a270a2a0824051421040ba53a8549792b684a59675a3758073b0a270a250a2a082ba62b0524051215053a895b754b7b497a387b765b265807387a265a250a2a08265a782a575a2
private theorem box30498_7_gram80_checked : box30498_7_gram80.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram79_left = true :=
  Tree.checkToFrom_close_eq box30498_7_gram80_run (by decide +kernel)

private def box30498_7_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram79_right.bind (run row30498Orientation.signs 20 0xa24042a640a6a0b4b0525041b4a064a0648040bab497b762ba52b052405150a884a5b2a554a250a2))).map Grid.toRows)
private def box30498_7_gram81_run0 : Option (Grid 12) := box30498_7_gram81_run0Rows.map Grid.ofRows
private theorem box30498_7_gram81_run0_eq : (box30498_7_gram79_right.bind (run row30498Orientation.signs 20 0xa24042a640a6a0b4b0525041b4a064a0648040bab497b762ba52b052405150a884a5b2a554a250a2)) = box30498_7_gram81_run0 := by decide +kernel

private theorem box30498_7_gram81_run : box30498_7_gram79_right.bind (run row30498Orientation.signs 20 0xa24042a640a6a0b4b0525041b4a064a0648040bab497b762ba52b052405150a884a5b2a554a250a2) = box30498_7_gram81_run0 :=
  box30498_7_gram81_run0_eq

def box30498_7_gram81 : Tree 12 := .close 20 0xa24042a640a6a0b4b0525041b4a064a0648040bab497b762ba52b052405150a884a5b2a554a250a2
private theorem box30498_7_gram81_checked : box30498_7_gram81.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram79_right = true :=
  Tree.checkToFrom_close_eq box30498_7_gram81_run (by decide +kernel)

def box30498_7_gram79 : Tree 12 := .split 15 0xa27676a2a27676a2b762a276b26576a2a27676a2a27676a265a2a27676a2 5 10 (117066327441909) box30498_7_gram80 box30498_7_gram81
private theorem box30498_7_gram79_checked : box30498_7_gram79.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram78_left = true :=
  Tree.checkToFrom_split_eq box30498_7_gram79_run box30498_7_gram79_left_eq box30498_7_gram79_right_eq box30498_7_gram80_checked box30498_7_gram81_checked

private def box30498_7_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram78_right.bind (run row30498Orientation.signs 1 0xba52))).map Grid.toRows)
private def box30498_7_gram82_run0 : Option (Grid 12) := box30498_7_gram82_run0Rows.map Grid.ofRows
private theorem box30498_7_gram82_run0_eq : (box30498_7_gram78_right.bind (run row30498Orientation.signs 1 0xba52)) = box30498_7_gram82_run0 := by decide +kernel

private theorem box30498_7_gram82_run : box30498_7_gram78_right.bind (run row30498Orientation.signs 1 0xba52) = box30498_7_gram82_run0 :=
  box30498_7_gram82_run0_eq

def box30498_7_gram82 : Tree 12 := .close 1 0xba52
private theorem box30498_7_gram82_checked : box30498_7_gram82.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram78_right = true :=
  Tree.checkToFrom_close_eq box30498_7_gram82_run (by decide +kernel)

def box30498_7_gram78 : Tree 12 := .split 11 0xa27676a270a6a27676a2a082876242a7a27676a2a062 5 10 (134179885854040) box30498_7_gram79 box30498_7_gram82
private theorem box30498_7_gram78_checked : box30498_7_gram78.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram56_right = true :=
  Tree.checkToFrom_split_eq box30498_7_gram78_run box30498_7_gram78_left_eq box30498_7_gram78_right_eq box30498_7_gram79_checked box30498_7_gram82_checked

def box30498_7_gram56 : Tree 12 := .split 1 0xa375 2 10 (-67545793703079) box30498_7_gram57 box30498_7_gram78
theorem box30498_7_gram56_checked : box30498_7_gram56.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box30498_7_gram56_run box30498_7_gram56_left_eq box30498_7_gram56_right_eq box30498_7_gram57_checked box30498_7_gram78_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
