module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box06.Bounds

/-! # Gram checks for row 30498 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram2_right.bind (run row30498Orientation.signs 1 0xa375))).map Grid.toRows)
private def box30498_6_gram52_run0 : Option (Grid 12) := box30498_6_gram52_run0Rows.map Grid.ofRows
private theorem box30498_6_gram52_run0_eq : (box30498_6_gram2_right.bind (run row30498Orientation.signs 1 0xa375)) = box30498_6_gram52_run0 := by decide +kernel

private theorem box30498_6_gram52_run : box30498_6_gram2_right.bind (run row30498Orientation.signs 1 0xa375) = box30498_6_gram52_run0 :=
  box30498_6_gram52_run0_eq

private def box30498_6_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram52_run0 0 0 2 10 (-66641564686245) false).map Grid.toRows)
private def box30498_6_gram52_left : Option (Grid 12) := box30498_6_gram52_leftRows.map Grid.ofRows
private theorem box30498_6_gram52_left_eq : splitChild? row30498Orientation.signs box30498_6_gram52_run0 0 0 2 10 (-66641564686245) false = box30498_6_gram52_left := by decide +kernel

private def box30498_6_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram52_run0 0 0 2 10 (-66641564686245) true).map Grid.toRows)
private def box30498_6_gram52_right : Option (Grid 12) := box30498_6_gram52_rightRows.map Grid.ofRows
private theorem box30498_6_gram52_right_eq : splitChild? row30498Orientation.signs box30498_6_gram52_run0 0 0 2 10 (-66641564686245) true = box30498_6_gram52_right := by decide +kernel

private def box30498_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram52_left.bind (run row30498Orientation.signs 3 0x703232a7a082))).map Grid.toRows)
private def box30498_6_gram53_run0 : Option (Grid 12) := box30498_6_gram53_run0Rows.map Grid.ofRows
private theorem box30498_6_gram53_run0_eq : (box30498_6_gram52_left.bind (run row30498Orientation.signs 3 0x703232a7a082)) = box30498_6_gram53_run0 := by decide +kernel

private theorem box30498_6_gram53_run : box30498_6_gram52_left.bind (run row30498Orientation.signs 3 0x703232a7a082) = box30498_6_gram53_run0 :=
  box30498_6_gram53_run0_eq

private def box30498_6_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram53_run0 0 0 5 10 (136239226615274) false).map Grid.toRows)
private def box30498_6_gram53_left : Option (Grid 12) := box30498_6_gram53_leftRows.map Grid.ofRows
private theorem box30498_6_gram53_left_eq : splitChild? row30498Orientation.signs box30498_6_gram53_run0 0 0 5 10 (136239226615274) false = box30498_6_gram53_left := by decide +kernel

private def box30498_6_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram53_run0 0 0 5 10 (136239226615274) true).map Grid.toRows)
private def box30498_6_gram53_right : Option (Grid 12) := box30498_6_gram53_rightRows.map Grid.ofRows
private theorem box30498_6_gram53_right_eq : splitChild? row30498Orientation.signs box30498_6_gram53_run0 0 0 5 10 (136239226615274) true = box30498_6_gram53_right := by decide +kernel

private def box30498_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram53_left.bind (run row30498Orientation.signs 1 0xb7a5))).map Grid.toRows)
private def box30498_6_gram54_run0 : Option (Grid 12) := box30498_6_gram54_run0Rows.map Grid.ofRows
private theorem box30498_6_gram54_run0_eq : (box30498_6_gram53_left.bind (run row30498Orientation.signs 1 0xb7a5)) = box30498_6_gram54_run0 := by decide +kernel

private theorem box30498_6_gram54_run : box30498_6_gram53_left.bind (run row30498Orientation.signs 1 0xb7a5) = box30498_6_gram54_run0 :=
  box30498_6_gram54_run0_eq

private def box30498_6_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram54_run0 0 0 2 10 (-89930292986378) false).map Grid.toRows)
private def box30498_6_gram54_left : Option (Grid 12) := box30498_6_gram54_leftRows.map Grid.ofRows
private theorem box30498_6_gram54_left_eq : splitChild? row30498Orientation.signs box30498_6_gram54_run0 0 0 2 10 (-89930292986378) false = box30498_6_gram54_left := by decide +kernel

private def box30498_6_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram54_run0 0 0 2 10 (-89930292986378) true).map Grid.toRows)
private def box30498_6_gram54_right : Option (Grid 12) := box30498_6_gram54_rightRows.map Grid.ofRows
private theorem box30498_6_gram54_right_eq : splitChild? row30498Orientation.signs box30498_6_gram54_run0 0 0 2 10 (-89930292986378) true = box30498_6_gram54_right := by decide +kernel

private def box30498_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram54_left.bind (run row30498Orientation.signs 25 0xb4606450b410541040bab0a4b0524051504140ba54b7b49750a2a0726072ba62b762b052b2a576a265a270a250a2a082a072))).map Grid.toRows)
private def box30498_6_gram55_run0 : Option (Grid 12) := box30498_6_gram55_run0Rows.map Grid.ofRows
private theorem box30498_6_gram55_run0_eq : (box30498_6_gram54_left.bind (run row30498Orientation.signs 25 0xb4606450b410541040bab0a4b0524051504140ba54b7b49750a2a0726072ba62b762b052b2a576a265a270a250a2a082a072)) = box30498_6_gram55_run0 := by decide +kernel

private theorem box30498_6_gram55_run : box30498_6_gram54_left.bind (run row30498Orientation.signs 25 0xb4606450b410541040bab0a4b0524051504140ba54b7b49750a2a0726072ba62b762b052b2a576a265a270a250a2a082a072) = box30498_6_gram55_run0 :=
  box30498_6_gram55_run0_eq

def box30498_6_gram55 : Tree 12 := .close 25 0xb4606450b410541040bab0a4b0524051504140ba54b7b49750a2a0726072ba62b762b052b2a576a265a270a250a2a082a072
private theorem box30498_6_gram55_checked : box30498_6_gram55.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram54_left = true :=
  Tree.checkToFrom_close_eq box30498_6_gram55_run (by decide +kernel)

private def box30498_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram54_right.bind (run row30498Orientation.signs 4 0x876270a676a2a072))).map Grid.toRows)
private def box30498_6_gram56_run0 : Option (Grid 12) := box30498_6_gram56_run0Rows.map Grid.ofRows
private theorem box30498_6_gram56_run0_eq : (box30498_6_gram54_right.bind (run row30498Orientation.signs 4 0x876270a676a2a072)) = box30498_6_gram56_run0 := by decide +kernel

private theorem box30498_6_gram56_run : box30498_6_gram54_right.bind (run row30498Orientation.signs 4 0x876270a676a2a072) = box30498_6_gram56_run0 :=
  box30498_6_gram56_run0_eq

private def box30498_6_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram56_run0 0 0 5 10 (118285665497138) false).map Grid.toRows)
private def box30498_6_gram56_left : Option (Grid 12) := box30498_6_gram56_leftRows.map Grid.ofRows
private theorem box30498_6_gram56_left_eq : splitChild? row30498Orientation.signs box30498_6_gram56_run0 0 0 5 10 (118285665497138) false = box30498_6_gram56_left := by decide +kernel

private def box30498_6_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram56_run0 0 0 5 10 (118285665497138) true).map Grid.toRows)
private def box30498_6_gram56_right : Option (Grid 12) := box30498_6_gram56_rightRows.map Grid.ofRows
private theorem box30498_6_gram56_right_eq : splitChild? row30498Orientation.signs box30498_6_gram56_run0 0 0 5 10 (118285665497138) true = box30498_6_gram56_right := by decide +kernel

private theorem box30498_6_gram57_run : box30498_6_gram56_left.bind (run row30498Orientation.signs 0 0x0) = box30498_6_gram56_left :=
  run_from_zero row30498Orientation.signs 0 box30498_6_gram56_left

private def box30498_6_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram56_left 0 0 2 10 (-78285928836312) false).map Grid.toRows)
private def box30498_6_gram57_left : Option (Grid 12) := box30498_6_gram57_leftRows.map Grid.ofRows
private theorem box30498_6_gram57_left_eq : splitChild? row30498Orientation.signs box30498_6_gram56_left 0 0 2 10 (-78285928836312) false = box30498_6_gram57_left := by decide +kernel

private def box30498_6_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram56_left 0 0 2 10 (-78285928836312) true).map Grid.toRows)
private def box30498_6_gram57_right : Option (Grid 12) := box30498_6_gram57_rightRows.map Grid.ofRows
private theorem box30498_6_gram57_right_eq : splitChild? row30498Orientation.signs box30498_6_gram56_left 0 0 2 10 (-78285928836312) true = box30498_6_gram57_right := by decide +kernel

private def box30498_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram57_left.bind (run row30498Orientation.signs 20 0x42a664755410405140ba5497b05250a895b7b49750a2a0726072ba62b762b2a576a265a270a2a082))).map Grid.toRows)
private def box30498_6_gram58_run0 : Option (Grid 12) := box30498_6_gram58_run0Rows.map Grid.ofRows
private theorem box30498_6_gram58_run0_eq : (box30498_6_gram57_left.bind (run row30498Orientation.signs 20 0x42a664755410405140ba5497b05250a895b7b49750a2a0726072ba62b762b2a576a265a270a2a082)) = box30498_6_gram58_run0 := by decide +kernel

private theorem box30498_6_gram58_run : box30498_6_gram57_left.bind (run row30498Orientation.signs 20 0x42a664755410405140ba5497b05250a895b7b49750a2a0726072ba62b762b2a576a265a270a2a082) = box30498_6_gram58_run0 :=
  box30498_6_gram58_run0_eq

private def box30498_6_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram58_run0 0 0 5 10 (109308884938070) false).map Grid.toRows)
private def box30498_6_gram58_left : Option (Grid 12) := box30498_6_gram58_leftRows.map Grid.ofRows
private theorem box30498_6_gram58_left_eq : splitChild? row30498Orientation.signs box30498_6_gram58_run0 0 0 5 10 (109308884938070) false = box30498_6_gram58_left := by decide +kernel

private def box30498_6_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram58_run0 0 0 5 10 (109308884938070) true).map Grid.toRows)
private def box30498_6_gram58_right : Option (Grid 12) := box30498_6_gram58_rightRows.map Grid.ofRows
private theorem box30498_6_gram58_right_eq : splitChild? row30498Orientation.signs box30498_6_gram58_run0 0 0 5 10 (109308884938070) true = box30498_6_gram58_right := by decide +kernel

private def box30498_6_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram58_left.bind (run row30498Orientation.signs 14 0x4051541040ba95b7b49754976082b762b05250a895b7b7a5b2a582a5))).map Grid.toRows)
private def box30498_6_gram59_run0 : Option (Grid 12) := box30498_6_gram59_run0Rows.map Grid.ofRows
private theorem box30498_6_gram59_run0_eq : (box30498_6_gram58_left.bind (run row30498Orientation.signs 14 0x4051541040ba95b7b49754976082b762b05250a895b7b7a5b2a582a5)) = box30498_6_gram59_run0 := by decide +kernel

private theorem box30498_6_gram59_run : box30498_6_gram58_left.bind (run row30498Orientation.signs 14 0x4051541040ba95b7b49754976082b762b05250a895b7b7a5b2a582a5) = box30498_6_gram59_run0 :=
  box30498_6_gram59_run0_eq

private def box30498_6_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram59_run0 0 0 2 10 (-84108110911345) false).map Grid.toRows)
private def box30498_6_gram59_left : Option (Grid 12) := box30498_6_gram59_leftRows.map Grid.ofRows
private theorem box30498_6_gram59_left_eq : splitChild? row30498Orientation.signs box30498_6_gram59_run0 0 0 2 10 (-84108110911345) false = box30498_6_gram59_left := by decide +kernel

private def box30498_6_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram59_run0 0 0 2 10 (-84108110911345) true).map Grid.toRows)
private def box30498_6_gram59_right : Option (Grid 12) := box30498_6_gram59_rightRows.map Grid.ofRows
private theorem box30498_6_gram59_right_eq : splitChild? row30498Orientation.signs box30498_6_gram59_run0 0 0 2 10 (-84108110911345) true = box30498_6_gram59_right := by decide +kernel

private def box30498_6_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram59_left.bind (run row30498Orientation.signs 13 0x60a4a05240515041549740a6647576a275a265a250a2a082a072))).map Grid.toRows)
private def box30498_6_gram60_run0 : Option (Grid 12) := box30498_6_gram60_run0Rows.map Grid.ofRows
private theorem box30498_6_gram60_run0_eq : (box30498_6_gram59_left.bind (run row30498Orientation.signs 13 0x60a4a05240515041549740a6647576a275a265a250a2a082a072)) = box30498_6_gram60_run0 := by decide +kernel

private theorem box30498_6_gram60_run : box30498_6_gram59_left.bind (run row30498Orientation.signs 13 0x60a4a05240515041549740a6647576a275a265a250a2a082a072) = box30498_6_gram60_run0 :=
  box30498_6_gram60_run0_eq

def box30498_6_gram60 : Tree 12 := .close 13 0x60a4a05240515041549740a6647576a275a265a250a2a082a072
private theorem box30498_6_gram60_checked : box30498_6_gram60.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram59_left = true :=
  Tree.checkToFrom_close_eq box30498_6_gram60_run (by decide +kernel)

private def box30498_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram59_right.bind (run row30498Orientation.signs 22 0x40a660b56475a0b4b0a450a465a26072b05240515041541050a865a7549740a6647576a275a265a250a2a072))).map Grid.toRows)
private def box30498_6_gram61_run0 : Option (Grid 12) := box30498_6_gram61_run0Rows.map Grid.ofRows
private theorem box30498_6_gram61_run0_eq : (box30498_6_gram59_right.bind (run row30498Orientation.signs 22 0x40a660b56475a0b4b0a450a465a26072b05240515041541050a865a7549740a6647576a275a265a250a2a072)) = box30498_6_gram61_run0 := by decide +kernel

private theorem box30498_6_gram61_run : box30498_6_gram59_right.bind (run row30498Orientation.signs 22 0x40a660b56475a0b4b0a450a465a26072b05240515041541050a865a7549740a6647576a275a265a250a2a072) = box30498_6_gram61_run0 :=
  box30498_6_gram61_run0_eq

def box30498_6_gram61 : Tree 12 := .close 22 0x40a660b56475a0b4b0a450a465a26072b05240515041541050a865a7549740a6647576a275a265a250a2a072
private theorem box30498_6_gram61_checked : box30498_6_gram61.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram59_right = true :=
  Tree.checkToFrom_close_eq box30498_6_gram61_run (by decide +kernel)

def box30498_6_gram59 : Tree 12 := .split 14 0x4051541040ba95b7b49754976082b762b05250a895b7b7a5b2a582a5 2 10 (-84108110911345) box30498_6_gram60 box30498_6_gram61
private theorem box30498_6_gram59_checked : box30498_6_gram59.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram58_left = true :=
  Tree.checkToFrom_split_eq box30498_6_gram59_run box30498_6_gram59_left_eq box30498_6_gram59_right_eq box30498_6_gram60_checked box30498_6_gram61_checked

private def box30498_6_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram58_right.bind (run row30498Orientation.signs 27 0xa24042a640a642a5a0b460a4b052a052405150416480541040bab49754a2ba62b762b052405150a842a684a5b2a5647565a254a250a2))).map Grid.toRows)
private def box30498_6_gram62_run0 : Option (Grid 12) := box30498_6_gram62_run0Rows.map Grid.ofRows
private theorem box30498_6_gram62_run0_eq : (box30498_6_gram58_right.bind (run row30498Orientation.signs 27 0xa24042a640a642a5a0b460a4b052a052405150416480541040bab49754a2ba62b762b052405150a842a684a5b2a5647565a254a250a2)) = box30498_6_gram62_run0 := by decide +kernel

private theorem box30498_6_gram62_run : box30498_6_gram58_right.bind (run row30498Orientation.signs 27 0xa24042a640a642a5a0b460a4b052a052405150416480541040bab49754a2ba62b762b052405150a842a684a5b2a5647565a254a250a2) = box30498_6_gram62_run0 :=
  box30498_6_gram62_run0_eq

def box30498_6_gram62 : Tree 12 := .close 27 0xa24042a640a642a5a0b460a4b052a052405150416480541040bab49754a2ba62b762b052405150a842a684a5b2a5647565a254a250a2
private theorem box30498_6_gram62_checked : box30498_6_gram62.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram58_right = true :=
  Tree.checkToFrom_close_eq box30498_6_gram62_run (by decide +kernel)

def box30498_6_gram58 : Tree 12 := .split 20 0x42a664755410405140ba5497b05250a895b7b49750a2a0726072ba62b762b2a576a265a270a2a082 5 10 (109308884938070) box30498_6_gram59 box30498_6_gram62
private theorem box30498_6_gram58_checked : box30498_6_gram58.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram57_left = true :=
  Tree.checkToFrom_split_eq box30498_6_gram58_run box30498_6_gram58_left_eq box30498_6_gram58_right_eq box30498_6_gram59_checked box30498_6_gram62_checked

private def box30498_6_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram57_right.bind (run row30498Orientation.signs 1 0xa072))).map Grid.toRows)
private def box30498_6_gram63_run0 : Option (Grid 12) := box30498_6_gram63_run0Rows.map Grid.ofRows
private theorem box30498_6_gram63_run0_eq : (box30498_6_gram57_right.bind (run row30498Orientation.signs 1 0xa072)) = box30498_6_gram63_run0 := by decide +kernel

private theorem box30498_6_gram63_run : box30498_6_gram57_right.bind (run row30498Orientation.signs 1 0xa072) = box30498_6_gram63_run0 :=
  box30498_6_gram63_run0_eq

private def box30498_6_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram63_run0 0 0 5 10 (109308884938070) false).map Grid.toRows)
private def box30498_6_gram63_left : Option (Grid 12) := box30498_6_gram63_leftRows.map Grid.ofRows
private theorem box30498_6_gram63_left_eq : splitChild? row30498Orientation.signs box30498_6_gram63_run0 0 0 5 10 (109308884938070) false = box30498_6_gram63_left := by decide +kernel

private def box30498_6_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram63_run0 0 0 5 10 (109308884938070) true).map Grid.toRows)
private def box30498_6_gram63_right : Option (Grid 12) := box30498_6_gram63_rightRows.map Grid.ofRows
private theorem box30498_6_gram63_right_eq : splitChild? row30498Orientation.signs box30498_6_gram63_run0 0 0 5 10 (109308884938070) true = box30498_6_gram63_right := by decide +kernel

private def box30498_6_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram63_left.bind (run row30498Orientation.signs 14 0x4051549795b7807370a2b762b05265a7b7a587a5b2a582a575a250a2))).map Grid.toRows)
private def box30498_6_gram64_run0 : Option (Grid 12) := box30498_6_gram64_run0Rows.map Grid.ofRows
private theorem box30498_6_gram64_run0_eq : (box30498_6_gram63_left.bind (run row30498Orientation.signs 14 0x4051549795b7807370a2b762b05265a7b7a587a5b2a582a575a250a2)) = box30498_6_gram64_run0 := by decide +kernel

private theorem box30498_6_gram64_run : box30498_6_gram63_left.bind (run row30498Orientation.signs 14 0x4051549795b7807370a2b762b05265a7b7a587a5b2a582a575a250a2) = box30498_6_gram64_run0 :=
  box30498_6_gram64_run0_eq

private def box30498_6_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram64_run0 0 0 2 10 (-72463746761279) false).map Grid.toRows)
private def box30498_6_gram64_left : Option (Grid 12) := box30498_6_gram64_leftRows.map Grid.ofRows
private theorem box30498_6_gram64_left_eq : splitChild? row30498Orientation.signs box30498_6_gram64_run0 0 0 2 10 (-72463746761279) false = box30498_6_gram64_left := by decide +kernel

private def box30498_6_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram64_run0 0 0 2 10 (-72463746761279) true).map Grid.toRows)
private def box30498_6_gram64_right : Option (Grid 12) := box30498_6_gram64_rightRows.map Grid.ofRows
private theorem box30498_6_gram64_right_eq : splitChild? row30498Orientation.signs box30498_6_gram64_run0 0 0 2 10 (-72463746761279) true = box30498_6_gram64_right := by decide +kernel

private def box30498_6_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram64_left.bind (run row30498Orientation.signs 32 0xa042405142a042505410421040ba50a8549742a66475a0b4b0a4807387a2a082b05240515041541040ba95b754b7b49782a5ba75b765b265807387a276a275a265a2b0a250a2a082a072ba62))).map Grid.toRows)
private def box30498_6_gram65_run0 : Option (Grid 12) := box30498_6_gram65_run0Rows.map Grid.ofRows
private theorem box30498_6_gram65_run0_eq : (box30498_6_gram64_left.bind (run row30498Orientation.signs 32 0xa042405142a042505410421040ba50a8549742a66475a0b4b0a4807387a2a082b05240515041541040ba95b754b7b49782a5ba75b765b265807387a276a275a265a2b0a250a2a082a072ba62)) = box30498_6_gram65_run0 := by decide +kernel

private def box30498_6_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram65_run0.bind (run row30498Orientation.signs 6 0xa042405142a0425054104210))).map Grid.toRows)
private def box30498_6_gram65_run32 : Option (Grid 12) := box30498_6_gram65_run32Rows.map Grid.ofRows
private theorem box30498_6_gram65_run32_eq : (box30498_6_gram65_run0.bind (run row30498Orientation.signs 6 0xa042405142a0425054104210)) = box30498_6_gram65_run32 := by decide +kernel

private theorem box30498_6_gram65_run : box30498_6_gram64_left.bind (run row30498Orientation.signs 38 0xa042405142a042505410421040ba50a8549742a66475a0b4b0a4807387a2a082b05240515041541040ba95b754b7b49782a5ba75b765b265807387a276a275a265a2b0a250a2a082a072ba62) = box30498_6_gram65_run32 :=
  run_from_eq row30498Orientation.signs 32 6 0xa042405142a042505410421040ba50a8549742a66475a0b4b0a4807387a2a082b05240515041541040ba95b754b7b49782a5ba75b765b265807387a276a275a265a2b0a250a2a082a072ba62 box30498_6_gram65_run0_eq (box30498_6_gram65_run32_eq)

def box30498_6_gram65 : Tree 12 := .close 38 0xa042405142a042505410421040ba50a8549742a66475a0b4b0a4807387a2a082b05240515041541040ba95b754b7b49782a5ba75b765b265807387a276a275a265a2b0a250a2a082a072ba62
private theorem box30498_6_gram65_checked : box30498_6_gram65.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram64_left = true :=
  Tree.checkToFrom_close_eq box30498_6_gram65_run (by decide +kernel)

private def box30498_6_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram64_right.bind (run row30498Orientation.signs 32 0xa042405142a042505410421040ba549750b6a0b4b0a4b0a2a082b05260524051504140ba95b754b742a7b49782a5ba75b765b265b065807387a275a265a250a2a082))).map Grid.toRows)
private def box30498_6_gram66_run0 : Option (Grid 12) := box30498_6_gram66_run0Rows.map Grid.ofRows
private theorem box30498_6_gram66_run0_eq : (box30498_6_gram64_right.bind (run row30498Orientation.signs 32 0xa042405142a042505410421040ba549750b6a0b4b0a4b0a2a082b05260524051504140ba95b754b742a7b49782a5ba75b765b265b065807387a275a265a250a2a082)) = box30498_6_gram66_run0 := by decide +kernel

private def box30498_6_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram66_run0.bind (run row30498Orientation.signs 1 0xa042))).map Grid.toRows)
private def box30498_6_gram66_run32 : Option (Grid 12) := box30498_6_gram66_run32Rows.map Grid.ofRows
private theorem box30498_6_gram66_run32_eq : (box30498_6_gram66_run0.bind (run row30498Orientation.signs 1 0xa042)) = box30498_6_gram66_run32 := by decide +kernel

private theorem box30498_6_gram66_run : box30498_6_gram64_right.bind (run row30498Orientation.signs 33 0xa042405142a042505410421040ba549750b6a0b4b0a4b0a2a082b05260524051504140ba95b754b742a7b49782a5ba75b765b265b065807387a275a265a250a2a082) = box30498_6_gram66_run32 :=
  run_from_eq row30498Orientation.signs 32 1 0xa042405142a042505410421040ba549750b6a0b4b0a4b0a2a082b05260524051504140ba95b754b742a7b49782a5ba75b765b265b065807387a275a265a250a2a082 box30498_6_gram66_run0_eq (box30498_6_gram66_run32_eq)

def box30498_6_gram66 : Tree 12 := .close 33 0xa042405142a042505410421040ba549750b6a0b4b0a4b0a2a082b05260524051504140ba95b754b742a7b49782a5ba75b765b265b065807387a275a265a250a2a082
private theorem box30498_6_gram66_checked : box30498_6_gram66.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram64_right = true :=
  Tree.checkToFrom_close_eq box30498_6_gram66_run (by decide +kernel)

def box30498_6_gram64 : Tree 12 := .split 14 0x4051549795b7807370a2b762b05265a7b7a587a5b2a582a575a250a2 2 10 (-72463746761279) box30498_6_gram65 box30498_6_gram66
private theorem box30498_6_gram64_checked : box30498_6_gram64.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram63_left = true :=
  Tree.checkToFrom_split_eq box30498_6_gram64_run box30498_6_gram64_left_eq box30498_6_gram64_right_eq box30498_6_gram65_checked box30498_6_gram66_checked

private def box30498_6_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram63_right.bind (run row30498Orientation.signs 4 0x95b7b762b7a5b2a5))).map Grid.toRows)
private def box30498_6_gram67_run0 : Option (Grid 12) := box30498_6_gram67_run0Rows.map Grid.ofRows
private theorem box30498_6_gram67_run0_eq : (box30498_6_gram63_right.bind (run row30498Orientation.signs 4 0x95b7b762b7a5b2a5)) = box30498_6_gram67_run0 := by decide +kernel

private theorem box30498_6_gram67_run : box30498_6_gram63_right.bind (run row30498Orientation.signs 4 0x95b7b762b7a5b2a5) = box30498_6_gram67_run0 :=
  box30498_6_gram67_run0_eq

private def box30498_6_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram67_run0 0 0 2 10 (-72463746761279) false).map Grid.toRows)
private def box30498_6_gram67_left : Option (Grid 12) := box30498_6_gram67_leftRows.map Grid.ofRows
private theorem box30498_6_gram67_left_eq : splitChild? row30498Orientation.signs box30498_6_gram67_run0 0 0 2 10 (-72463746761279) false = box30498_6_gram67_left := by decide +kernel

private def box30498_6_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram67_run0 0 0 2 10 (-72463746761279) true).map Grid.toRows)
private def box30498_6_gram67_right : Option (Grid 12) := box30498_6_gram67_rightRows.map Grid.ofRows
private theorem box30498_6_gram67_right_eq : splitChild? row30498Orientation.signs box30498_6_gram67_run0 0 0 2 10 (-72463746761279) true = box30498_6_gram67_right := by decide +kernel

private def box30498_6_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram67_left.bind (run row30498Orientation.signs 32 0xa042405142a04280549742a640a6a0b484a2b052605240515041b4a06480428040ba95b754b7b49765a2b0a2ba62b762405165a7549784a5b2a582a542a5807387a276a275a250a2a082a072))).map Grid.toRows)
private def box30498_6_gram68_run0 : Option (Grid 12) := box30498_6_gram68_run0Rows.map Grid.ofRows
private theorem box30498_6_gram68_run0_eq : (box30498_6_gram67_left.bind (run row30498Orientation.signs 32 0xa042405142a04280549742a640a6a0b484a2b052605240515041b4a06480428040ba95b754b7b49765a2b0a2ba62b762405165a7549784a5b2a582a542a5807387a276a275a250a2a082a072)) = box30498_6_gram68_run0 := by decide +kernel

private def box30498_6_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram68_run0.bind (run row30498Orientation.signs 6 0xa042405142a04280549742a6))).map Grid.toRows)
private def box30498_6_gram68_run32 : Option (Grid 12) := box30498_6_gram68_run32Rows.map Grid.ofRows
private theorem box30498_6_gram68_run32_eq : (box30498_6_gram68_run0.bind (run row30498Orientation.signs 6 0xa042405142a04280549742a6)) = box30498_6_gram68_run32 := by decide +kernel

private theorem box30498_6_gram68_run : box30498_6_gram67_left.bind (run row30498Orientation.signs 38 0xa042405142a04280549742a640a6a0b484a2b052605240515041b4a06480428040ba95b754b7b49765a2b0a2ba62b762405165a7549784a5b2a582a542a5807387a276a275a250a2a082a072) = box30498_6_gram68_run32 :=
  run_from_eq row30498Orientation.signs 32 6 0xa042405142a04280549742a640a6a0b484a2b052605240515041b4a06480428040ba95b754b7b49765a2b0a2ba62b762405165a7549784a5b2a582a542a5807387a276a275a250a2a082a072 box30498_6_gram68_run0_eq (box30498_6_gram68_run32_eq)

def box30498_6_gram68 : Tree 12 := .close 38 0xa042405142a04280549742a640a6a0b484a2b052605240515041b4a06480428040ba95b754b7b49765a2b0a2ba62b762405165a7549784a5b2a582a542a5807387a276a275a250a2a082a072
private theorem box30498_6_gram68_checked : box30498_6_gram68.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram67_left = true :=
  Tree.checkToFrom_close_eq box30498_6_gram68_run (by decide +kernel)

private def box30498_6_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram67_right.bind (run row30498Orientation.signs 32 0x504150a840a660a2a042405142a064804280549742a640a684a250a2a082405164804280423040ba95b732a7b497549784a5a3754375b765807387a265a270a2b052405153a895b765a7549782a5ba7576a275a250a2a072))).map Grid.toRows)
private def box30498_6_gram69_run0 : Option (Grid 12) := box30498_6_gram69_run0Rows.map Grid.ofRows
private theorem box30498_6_gram69_run0_eq : (box30498_6_gram67_right.bind (run row30498Orientation.signs 32 0x504150a840a660a2a042405142a064804280549742a640a684a250a2a082405164804280423040ba95b732a7b497549784a5a3754375b765807387a265a270a2b052405153a895b765a7549782a5ba7576a275a250a2a072)) = box30498_6_gram69_run0 := by decide +kernel

private def box30498_6_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram69_run0.bind (run row30498Orientation.signs 12 0x504150a840a660a2a042405142a064804280549742a640a6))).map Grid.toRows)
private def box30498_6_gram69_run32 : Option (Grid 12) := box30498_6_gram69_run32Rows.map Grid.ofRows
private theorem box30498_6_gram69_run32_eq : (box30498_6_gram69_run0.bind (run row30498Orientation.signs 12 0x504150a840a660a2a042405142a064804280549742a640a6)) = box30498_6_gram69_run32 := by decide +kernel

private theorem box30498_6_gram69_run : box30498_6_gram67_right.bind (run row30498Orientation.signs 44 0x504150a840a660a2a042405142a064804280549742a640a684a250a2a082405164804280423040ba95b732a7b497549784a5a3754375b765807387a265a270a2b052405153a895b765a7549782a5ba7576a275a250a2a072) = box30498_6_gram69_run32 :=
  run_from_eq row30498Orientation.signs 32 12 0x504150a840a660a2a042405142a064804280549742a640a684a250a2a082405164804280423040ba95b732a7b497549784a5a3754375b765807387a265a270a2b052405153a895b765a7549782a5ba7576a275a250a2a072 box30498_6_gram69_run0_eq (box30498_6_gram69_run32_eq)

def box30498_6_gram69 : Tree 12 := .close 44 0x504150a840a660a2a042405142a064804280549742a640a684a250a2a082405164804280423040ba95b732a7b497549784a5a3754375b765807387a265a270a2b052405153a895b765a7549782a5ba7576a275a250a2a072
private theorem box30498_6_gram69_checked : box30498_6_gram69.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram67_right = true :=
  Tree.checkToFrom_close_eq box30498_6_gram69_run (by decide +kernel)

def box30498_6_gram67 : Tree 12 := .split 4 0x95b7b762b7a5b2a5 2 10 (-72463746761279) box30498_6_gram68 box30498_6_gram69
private theorem box30498_6_gram67_checked : box30498_6_gram67.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram63_right = true :=
  Tree.checkToFrom_split_eq box30498_6_gram67_run box30498_6_gram67_left_eq box30498_6_gram67_right_eq box30498_6_gram68_checked box30498_6_gram69_checked

def box30498_6_gram63 : Tree 12 := .split 1 0xa072 5 10 (109308884938070) box30498_6_gram64 box30498_6_gram67
private theorem box30498_6_gram63_checked : box30498_6_gram63.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram57_right = true :=
  Tree.checkToFrom_split_eq box30498_6_gram63_run box30498_6_gram63_left_eq box30498_6_gram63_right_eq box30498_6_gram64_checked box30498_6_gram67_checked

def box30498_6_gram57 : Tree 12 := .split 0 0x0 2 10 (-78285928836312) box30498_6_gram58 box30498_6_gram63
private theorem box30498_6_gram57_checked : box30498_6_gram57.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram56_left = true :=
  Tree.checkToFrom_split_eq box30498_6_gram57_run box30498_6_gram57_left_eq box30498_6_gram57_right_eq box30498_6_gram58_checked box30498_6_gram63_checked

private def box30498_6_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram56_right.bind (run row30498Orientation.signs 22 0x42a682b5a1b071b06480b860b052405150a8b49784a550a2a072b762ba52703254a732a7b8a5b7a5b2a5a375))).map Grid.toRows)
private def box30498_6_gram70_run0 : Option (Grid 12) := box30498_6_gram70_run0Rows.map Grid.ofRows
private theorem box30498_6_gram70_run0_eq : (box30498_6_gram56_right.bind (run row30498Orientation.signs 22 0x42a682b5a1b071b06480b860b052405150a8b49784a550a2a072b762ba52703254a732a7b8a5b7a5b2a5a375)) = box30498_6_gram70_run0 := by decide +kernel

private theorem box30498_6_gram70_run : box30498_6_gram56_right.bind (run row30498Orientation.signs 22 0x42a682b5a1b071b06480b860b052405150a8b49784a550a2a072b762ba52703254a732a7b8a5b7a5b2a5a375) = box30498_6_gram70_run0 :=
  box30498_6_gram70_run0_eq

private def box30498_6_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram70_run0 0 0 2 10 (-78285928836312) false).map Grid.toRows)
private def box30498_6_gram70_left : Option (Grid 12) := box30498_6_gram70_leftRows.map Grid.ofRows
private theorem box30498_6_gram70_left_eq : splitChild? row30498Orientation.signs box30498_6_gram70_run0 0 0 2 10 (-78285928836312) false = box30498_6_gram70_left := by decide +kernel

private def box30498_6_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram70_run0 0 0 2 10 (-78285928836312) true).map Grid.toRows)
private def box30498_6_gram70_right : Option (Grid 12) := box30498_6_gram70_rightRows.map Grid.ofRows
private theorem box30498_6_gram70_right_eq : splitChild? row30498Orientation.signs box30498_6_gram70_run0 0 0 2 10 (-78285928836312) true = box30498_6_gram70_right := by decide +kernel

private def box30498_6_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram70_left.bind (run row30498Orientation.signs 7 0x504140ba54a250a2a082a072ba52))).map Grid.toRows)
private def box30498_6_gram71_run0 : Option (Grid 12) := box30498_6_gram71_run0Rows.map Grid.ofRows
private theorem box30498_6_gram71_run0_eq : (box30498_6_gram70_left.bind (run row30498Orientation.signs 7 0x504140ba54a250a2a082a072ba52)) = box30498_6_gram71_run0 := by decide +kernel

private theorem box30498_6_gram71_run : box30498_6_gram70_left.bind (run row30498Orientation.signs 7 0x504140ba54a250a2a082a072ba52) = box30498_6_gram71_run0 :=
  box30498_6_gram71_run0_eq

def box30498_6_gram71 : Tree 12 := .close 7 0x504140ba54a250a2a082a072ba52
private theorem box30498_6_gram71_checked : box30498_6_gram71.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram70_left = true :=
  Tree.checkToFrom_close_eq box30498_6_gram71_run (by decide +kernel)

private def box30498_6_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram70_right.bind (run row30498Orientation.signs 32 0x4072425140512150541050a840a6807387a26052a042405150416480428050a840a682b584a5a0b4807387a254a2b052605254714051504171b0b4a064a0b86042a640a682b5a0b454a26082b0525041b4a064a06480b860541040ba42a682b584a5a0b4b05240515041b4a06480b860541071ba40ba807387a265a2b0a250a2a072ba62))).map Grid.toRows)
private def box30498_6_gram72_run0 : Option (Grid 12) := box30498_6_gram72_run0Rows.map Grid.ofRows
private theorem box30498_6_gram72_run0_eq : (box30498_6_gram70_right.bind (run row30498Orientation.signs 32 0x4072425140512150541050a840a6807387a26052a042405150416480428050a840a682b584a5a0b4807387a254a2b052605254714051504171b0b4a064a0b86042a640a682b5a0b454a26082b0525041b4a064a06480b860541040ba42a682b584a5a0b4b05240515041b4a06480b860541071ba40ba807387a265a2b0a250a2a072ba62)) = box30498_6_gram72_run0 := by decide +kernel

private def box30498_6_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram72_run0.bind (run row30498Orientation.signs 32 0x4072425140512150541050a840a6807387a26052a042405150416480428050a840a682b584a5a0b4807387a254a2b052605254714051504171b0b4a064a0b86042a640a6))).map Grid.toRows)
private def box30498_6_gram72_run32 : Option (Grid 12) := box30498_6_gram72_run32Rows.map Grid.ofRows
private theorem box30498_6_gram72_run32_eq : (box30498_6_gram72_run0.bind (run row30498Orientation.signs 32 0x4072425140512150541050a840a6807387a26052a042405150416480428050a840a682b584a5a0b4807387a254a2b052605254714051504171b0b4a064a0b86042a640a6)) = box30498_6_gram72_run32 := by decide +kernel

private def box30498_6_gram72_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram72_run32.bind (run row30498Orientation.signs 2 0x40724251))).map Grid.toRows)
private def box30498_6_gram72_run64 : Option (Grid 12) := box30498_6_gram72_run64Rows.map Grid.ofRows
private theorem box30498_6_gram72_run64_eq : (box30498_6_gram72_run32.bind (run row30498Orientation.signs 2 0x40724251)) = box30498_6_gram72_run64 := by decide +kernel

private theorem box30498_6_gram72_run : box30498_6_gram70_right.bind (run row30498Orientation.signs 66 0x4072425140512150541050a840a6807387a26052a042405150416480428050a840a682b584a5a0b4807387a254a2b052605254714051504171b0b4a064a0b86042a640a682b5a0b454a26082b0525041b4a064a06480b860541040ba42a682b584a5a0b4b05240515041b4a06480b860541071ba40ba807387a265a2b0a250a2a072ba62) = box30498_6_gram72_run64 :=
  run_from_eq row30498Orientation.signs 32 34 0x4072425140512150541050a840a6807387a26052a042405150416480428050a840a682b584a5a0b4807387a254a2b052605254714051504171b0b4a064a0b86042a640a682b5a0b454a26082b0525041b4a064a06480b860541040ba42a682b584a5a0b4b05240515041b4a06480b860541071ba40ba807387a265a2b0a250a2a072ba62 box30498_6_gram72_run0_eq (run_from_eq row30498Orientation.signs 32 2 0x4072425140512150541050a840a6807387a26052a042405150416480428050a840a682b584a5a0b4807387a254a2b052605254714051504171b0b4a064a0b86042a640a6 box30498_6_gram72_run32_eq (box30498_6_gram72_run64_eq))

def box30498_6_gram72 : Tree 12 := .close 66 0x4072425140512150541050a840a6807387a26052a042405150416480428050a840a682b584a5a0b4807387a254a2b052605254714051504171b0b4a064a0b86042a640a682b5a0b454a26082b0525041b4a064a06480b860541040ba42a682b584a5a0b4b05240515041b4a06480b860541071ba40ba807387a265a2b0a250a2a072ba62
private theorem box30498_6_gram72_checked : box30498_6_gram72.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram70_right = true :=
  Tree.checkToFrom_close_eq box30498_6_gram72_run (by decide +kernel)

def box30498_6_gram70 : Tree 12 := .split 22 0x42a682b5a1b071b06480b860b052405150a8b49784a550a2a072b762ba52703254a732a7b8a5b7a5b2a5a375 2 10 (-78285928836312) box30498_6_gram71 box30498_6_gram72
private theorem box30498_6_gram70_checked : box30498_6_gram70.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram56_right = true :=
  Tree.checkToFrom_split_eq box30498_6_gram70_run box30498_6_gram70_left_eq box30498_6_gram70_right_eq box30498_6_gram71_checked box30498_6_gram72_checked

def box30498_6_gram56 : Tree 12 := .split 4 0x876270a676a2a072 5 10 (118285665497138) box30498_6_gram57 box30498_6_gram70
private theorem box30498_6_gram56_checked : box30498_6_gram56.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram54_right = true :=
  Tree.checkToFrom_split_eq box30498_6_gram56_run box30498_6_gram56_left_eq box30498_6_gram56_right_eq box30498_6_gram57_checked box30498_6_gram70_checked

def box30498_6_gram54 : Tree 12 := .split 1 0xb7a5 2 10 (-89930292986378) box30498_6_gram55 box30498_6_gram56
private theorem box30498_6_gram54_checked : box30498_6_gram54.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram53_left = true :=
  Tree.checkToFrom_split_eq box30498_6_gram54_run box30498_6_gram54_left_eq box30498_6_gram54_right_eq box30498_6_gram55_checked box30498_6_gram56_checked

private def box30498_6_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram53_right.bind (run row30498Orientation.signs 1 0xb2a5))).map Grid.toRows)
private def box30498_6_gram73_run0 : Option (Grid 12) := box30498_6_gram73_run0Rows.map Grid.ofRows
private theorem box30498_6_gram73_run0_eq : (box30498_6_gram53_right.bind (run row30498Orientation.signs 1 0xb2a5)) = box30498_6_gram73_run0 := by decide +kernel

private theorem box30498_6_gram73_run : box30498_6_gram53_right.bind (run row30498Orientation.signs 1 0xb2a5) = box30498_6_gram73_run0 :=
  box30498_6_gram73_run0_eq

def box30498_6_gram73 : Tree 12 := .close 1 0xb2a5
private theorem box30498_6_gram73_checked : box30498_6_gram73.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram53_right = true :=
  Tree.checkToFrom_close_eq box30498_6_gram73_run (by decide +kernel)

def box30498_6_gram53 : Tree 12 := .split 3 0x703232a7a082 5 10 (136239226615274) box30498_6_gram54 box30498_6_gram73
private theorem box30498_6_gram53_checked : box30498_6_gram53.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram52_left = true :=
  Tree.checkToFrom_split_eq box30498_6_gram53_run box30498_6_gram53_left_eq box30498_6_gram53_right_eq box30498_6_gram54_checked box30498_6_gram73_checked

private def box30498_6_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram52_right.bind (run row30498Orientation.signs 13 0xa27676a2a27676a270a6a27676a2a082876242a7a27676a2a062))).map Grid.toRows)
private def box30498_6_gram74_run0 : Option (Grid 12) := box30498_6_gram74_run0Rows.map Grid.ofRows
private theorem box30498_6_gram74_run0_eq : (box30498_6_gram52_right.bind (run row30498Orientation.signs 13 0xa27676a2a27676a270a6a27676a2a082876242a7a27676a2a062)) = box30498_6_gram74_run0 := by decide +kernel

private theorem box30498_6_gram74_run : box30498_6_gram52_right.bind (run row30498Orientation.signs 13 0xa27676a2a27676a270a6a27676a2a082876242a7a27676a2a062) = box30498_6_gram74_run0 :=
  box30498_6_gram74_run0_eq

private def box30498_6_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram74_run0 0 0 5 10 (135318740612502) false).map Grid.toRows)
private def box30498_6_gram74_left : Option (Grid 12) := box30498_6_gram74_leftRows.map Grid.ofRows
private theorem box30498_6_gram74_left_eq : splitChild? row30498Orientation.signs box30498_6_gram74_run0 0 0 5 10 (135318740612502) false = box30498_6_gram74_left := by decide +kernel

private def box30498_6_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram74_run0 0 0 5 10 (135318740612502) true).map Grid.toRows)
private def box30498_6_gram74_right : Option (Grid 12) := box30498_6_gram74_rightRows.map Grid.ofRows
private theorem box30498_6_gram74_right_eq : splitChild? row30498Orientation.signs box30498_6_gram74_run0 0 0 5 10 (135318740612502) true = box30498_6_gram74_right := by decide +kernel

private def box30498_6_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram74_left.bind (run row30498Orientation.signs 23 0xa276807387a276a2a387a27676a26072b762b052a276b26576a265a2a27676a270a2a082a27687a276a2a27676a2))).map Grid.toRows)
private def box30498_6_gram75_run0 : Option (Grid 12) := box30498_6_gram75_run0Rows.map Grid.ofRows
private theorem box30498_6_gram75_run0_eq : (box30498_6_gram74_left.bind (run row30498Orientation.signs 23 0xa276807387a276a2a387a27676a26072b762b052a276b26576a265a2a27676a270a2a082a27687a276a2a27676a2)) = box30498_6_gram75_run0 := by decide +kernel

private theorem box30498_6_gram75_run : box30498_6_gram74_left.bind (run row30498Orientation.signs 23 0xa276807387a276a2a387a27676a26072b762b052a276b26576a265a2a27676a270a2a082a27687a276a2a27676a2) = box30498_6_gram75_run0 :=
  box30498_6_gram75_run0_eq

private def box30498_6_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram75_run0 0 0 5 10 (117825422495752) false).map Grid.toRows)
private def box30498_6_gram75_left : Option (Grid 12) := box30498_6_gram75_leftRows.map Grid.ofRows
private theorem box30498_6_gram75_left_eq : splitChild? row30498Orientation.signs box30498_6_gram75_run0 0 0 5 10 (117825422495752) false = box30498_6_gram75_left := by decide +kernel

private def box30498_6_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram75_run0 0 0 5 10 (117825422495752) true).map Grid.toRows)
private def box30498_6_gram75_right : Option (Grid 12) := box30498_6_gram75_rightRows.map Grid.ofRows
private theorem box30498_6_gram75_right_eq : splitChild? row30498Orientation.signs box30498_6_gram75_run0 0 0 5 10 (117825422495752) true = box30498_6_gram75_right := by decide +kernel

private def box30498_6_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram75_left.bind (run row30498Orientation.signs 32 0xa042405142a0423050a840a664754375a0b4b05240515041541040ba53a850a832a754978073b0a270a2a082ba62405195b754b7b497a387b765b265807387a265a265a782a575a250a2))).map Grid.toRows)
private def box30498_6_gram76_run0 : Option (Grid 12) := box30498_6_gram76_run0Rows.map Grid.ofRows
private theorem box30498_6_gram76_run0_eq : (box30498_6_gram75_left.bind (run row30498Orientation.signs 32 0xa042405142a0423050a840a664754375a0b4b05240515041541040ba53a850a832a754978073b0a270a2a082ba62405195b754b7b497a387b765b265807387a265a265a782a575a250a2)) = box30498_6_gram76_run0 := by decide +kernel

private def box30498_6_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram76_run0.bind (run row30498Orientation.signs 5 0xa042405142a0423050a8))).map Grid.toRows)
private def box30498_6_gram76_run32 : Option (Grid 12) := box30498_6_gram76_run32Rows.map Grid.ofRows
private theorem box30498_6_gram76_run32_eq : (box30498_6_gram76_run0.bind (run row30498Orientation.signs 5 0xa042405142a0423050a8)) = box30498_6_gram76_run32 := by decide +kernel

private theorem box30498_6_gram76_run : box30498_6_gram75_left.bind (run row30498Orientation.signs 37 0xa042405142a0423050a840a664754375a0b4b05240515041541040ba53a850a832a754978073b0a270a2a082ba62405195b754b7b497a387b765b265807387a265a265a782a575a250a2) = box30498_6_gram76_run32 :=
  run_from_eq row30498Orientation.signs 32 5 0xa042405142a0423050a840a664754375a0b4b05240515041541040ba53a850a832a754978073b0a270a2a082ba62405195b754b7b497a387b765b265807387a265a265a782a575a250a2 box30498_6_gram76_run0_eq (box30498_6_gram76_run32_eq)

def box30498_6_gram76 : Tree 12 := .close 37 0xa042405142a0423050a840a664754375a0b4b05240515041541040ba53a850a832a754978073b0a270a2a082ba62405195b754b7b497a387b765b265807387a265a265a782a575a250a2
private theorem box30498_6_gram76_checked : box30498_6_gram76.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram75_left = true :=
  Tree.checkToFrom_close_eq box30498_6_gram76_run (by decide +kernel)

private def box30498_6_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram75_right.bind (run row30498Orientation.signs 32 0x541054a850a840a6a0b460a4807387a2b0a240a2a0424051a0415041a1b0b4a042808460ba40643040ba50a8b49782b543a5a0b4b0a4b8a2ba62b762b0524051504140ba53a863a7b497b8a5b7a584a5b2a542a5a375b06565a254a2b0a250a2ba52))).map Grid.toRows)
private def box30498_6_gram77_run0 : Option (Grid 12) := box30498_6_gram77_run0Rows.map Grid.ofRows
private theorem box30498_6_gram77_run0_eq : (box30498_6_gram75_right.bind (run row30498Orientation.signs 32 0x541054a850a840a6a0b460a4807387a2b0a240a2a0424051a0415041a1b0b4a042808460ba40643040ba50a8b49782b543a5a0b4b0a4b8a2ba62b762b0524051504140ba53a863a7b497b8a5b7a584a5b2a542a5a375b06565a254a2b0a250a2ba52)) = box30498_6_gram77_run0 := by decide +kernel

private def box30498_6_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram77_run0.bind (run row30498Orientation.signs 17 0x541054a850a840a6a0b460a4807387a2b0a240a2a0424051a0415041a1b0b4a04280))).map Grid.toRows)
private def box30498_6_gram77_run32 : Option (Grid 12) := box30498_6_gram77_run32Rows.map Grid.ofRows
private theorem box30498_6_gram77_run32_eq : (box30498_6_gram77_run0.bind (run row30498Orientation.signs 17 0x541054a850a840a6a0b460a4807387a2b0a240a2a0424051a0415041a1b0b4a04280)) = box30498_6_gram77_run32 := by decide +kernel

private theorem box30498_6_gram77_run : box30498_6_gram75_right.bind (run row30498Orientation.signs 49 0x541054a850a840a6a0b460a4807387a2b0a240a2a0424051a0415041a1b0b4a042808460ba40643040ba50a8b49782b543a5a0b4b0a4b8a2ba62b762b0524051504140ba53a863a7b497b8a5b7a584a5b2a542a5a375b06565a254a2b0a250a2ba52) = box30498_6_gram77_run32 :=
  run_from_eq row30498Orientation.signs 32 17 0x541054a850a840a6a0b460a4807387a2b0a240a2a0424051a0415041a1b0b4a042808460ba40643040ba50a8b49782b543a5a0b4b0a4b8a2ba62b762b0524051504140ba53a863a7b497b8a5b7a584a5b2a542a5a375b06565a254a2b0a250a2ba52 box30498_6_gram77_run0_eq (box30498_6_gram77_run32_eq)

def box30498_6_gram77 : Tree 12 := .close 49 0x541054a850a840a6a0b460a4807387a2b0a240a2a0424051a0415041a1b0b4a042808460ba40643040ba50a8b49782b543a5a0b4b0a4b8a2ba62b762b0524051504140ba53a863a7b497b8a5b7a584a5b2a542a5a375b06565a254a2b0a250a2ba52
private theorem box30498_6_gram77_checked : box30498_6_gram77.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram75_right = true :=
  Tree.checkToFrom_close_eq box30498_6_gram77_run (by decide +kernel)

def box30498_6_gram75 : Tree 12 := .split 23 0xa276807387a276a2a387a27676a26072b762b052a276b26576a265a2a27676a270a2a082a27687a276a2a27676a2 5 10 (117825422495752) box30498_6_gram76 box30498_6_gram77
private theorem box30498_6_gram75_checked : box30498_6_gram75.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram74_left = true :=
  Tree.checkToFrom_split_eq box30498_6_gram75_run box30498_6_gram75_left_eq box30498_6_gram75_right_eq box30498_6_gram76_checked box30498_6_gram77_checked

private def box30498_6_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram74_right.bind (run row30498Orientation.signs 1 0xba52))).map Grid.toRows)
private def box30498_6_gram78_run0 : Option (Grid 12) := box30498_6_gram78_run0Rows.map Grid.ofRows
private theorem box30498_6_gram78_run0_eq : (box30498_6_gram74_right.bind (run row30498Orientation.signs 1 0xba52)) = box30498_6_gram78_run0 := by decide +kernel

private theorem box30498_6_gram78_run : box30498_6_gram74_right.bind (run row30498Orientation.signs 1 0xba52) = box30498_6_gram78_run0 :=
  box30498_6_gram78_run0_eq

def box30498_6_gram78 : Tree 12 := .close 1 0xba52
private theorem box30498_6_gram78_checked : box30498_6_gram78.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram74_right = true :=
  Tree.checkToFrom_close_eq box30498_6_gram78_run (by decide +kernel)

def box30498_6_gram74 : Tree 12 := .split 13 0xa27676a2a27676a270a6a27676a2a082876242a7a27676a2a062 5 10 (135318740612502) box30498_6_gram75 box30498_6_gram78
private theorem box30498_6_gram74_checked : box30498_6_gram74.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram52_right = true :=
  Tree.checkToFrom_split_eq box30498_6_gram74_run box30498_6_gram74_left_eq box30498_6_gram74_right_eq box30498_6_gram75_checked box30498_6_gram78_checked

def box30498_6_gram52 : Tree 12 := .split 1 0xa375 2 10 (-66641564686245) box30498_6_gram53 box30498_6_gram74
theorem box30498_6_gram52_checked : box30498_6_gram52.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box30498_6_gram52_run box30498_6_gram52_left_eq box30498_6_gram52_right_eq box30498_6_gram53_checked box30498_6_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
