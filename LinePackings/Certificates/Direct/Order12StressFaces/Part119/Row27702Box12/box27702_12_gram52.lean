module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box12.Bounds

/-! # Gram checks for row 27702 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram51_left.bind (run row27702Orientation.signs 2 0xa3b8ba53))).map Grid.toRows)
private def box27702_12_gram52_run0 : Option (Grid 12) := box27702_12_gram52_run0Rows.map Grid.ofRows
private theorem box27702_12_gram52_run0_eq : (box27702_12_gram51_left.bind (run row27702Orientation.signs 2 0xa3b8ba53)) = box27702_12_gram52_run0 := by decide +kernel

private theorem box27702_12_gram52_run : box27702_12_gram51_left.bind (run row27702Orientation.signs 2 0xa3b8ba53) = box27702_12_gram52_run0 :=
  box27702_12_gram52_run0_eq

private def box27702_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram52_run0 0 0 1 11 (86712710491987) false).map Grid.toRows)
private def box27702_12_gram52_left : Option (Grid 12) := box27702_12_gram52_leftRows.map Grid.ofRows
private theorem box27702_12_gram52_left_eq : splitChild? row27702Orientation.signs box27702_12_gram52_run0 0 0 1 11 (86712710491987) false = box27702_12_gram52_left := by decide +kernel

private def box27702_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram52_run0 0 0 1 11 (86712710491987) true).map Grid.toRows)
private def box27702_12_gram52_right : Option (Grid 12) := box27702_12_gram52_rightRows.map Grid.ofRows
private theorem box27702_12_gram52_right_eq : splitChild? row27702Orientation.signs box27702_12_gram52_run0 0 0 1 11 (86712710491987) true = box27702_12_gram52_right := by decide +kernel

private theorem box27702_12_gram53_run : box27702_12_gram52_left.bind (run row27702Orientation.signs 0 0x0) = box27702_12_gram52_left :=
  run_from_zero row27702Orientation.signs 0 box27702_12_gram52_left

private def box27702_12_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram52_left 0 0 3 11 (-109372842547733) false).map Grid.toRows)
private def box27702_12_gram53_left : Option (Grid 12) := box27702_12_gram53_leftRows.map Grid.ofRows
private theorem box27702_12_gram53_left_eq : splitChild? row27702Orientation.signs box27702_12_gram52_left 0 0 3 11 (-109372842547733) false = box27702_12_gram53_left := by decide +kernel

private def box27702_12_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram52_left 0 0 3 11 (-109372842547733) true).map Grid.toRows)
private def box27702_12_gram53_right : Option (Grid 12) := box27702_12_gram53_rightRows.map Grid.ofRows
private theorem box27702_12_gram53_right_eq : splitChild? row27702Orientation.signs box27702_12_gram52_left 0 0 3 11 (-109372842547733) true = box27702_12_gram53_right := by decide +kernel

private def box27702_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram53_left.bind (run row27702Orientation.signs 8 0x809163b9a3b8a6b598b365b391b3ba53))).map Grid.toRows)
private def box27702_12_gram54_run0 : Option (Grid 12) := box27702_12_gram54_run0Rows.map Grid.ofRows
private theorem box27702_12_gram54_run0_eq : (box27702_12_gram53_left.bind (run row27702Orientation.signs 8 0x809163b9a3b8a6b598b365b391b3ba53)) = box27702_12_gram54_run0 := by decide +kernel

private theorem box27702_12_gram54_run : box27702_12_gram53_left.bind (run row27702Orientation.signs 8 0x809163b9a3b8a6b598b365b391b3ba53) = box27702_12_gram54_run0 :=
  box27702_12_gram54_run0_eq

private def box27702_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram54_run0 0 0 1 11 (76691952324065) false).map Grid.toRows)
private def box27702_12_gram54_left : Option (Grid 12) := box27702_12_gram54_leftRows.map Grid.ofRows
private theorem box27702_12_gram54_left_eq : splitChild? row27702Orientation.signs box27702_12_gram54_run0 0 0 1 11 (76691952324065) false = box27702_12_gram54_left := by decide +kernel

private def box27702_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram54_run0 0 0 1 11 (76691952324065) true).map Grid.toRows)
private def box27702_12_gram54_right : Option (Grid 12) := box27702_12_gram54_rightRows.map Grid.ofRows
private theorem box27702_12_gram54_right_eq : splitChild? row27702Orientation.signs box27702_12_gram54_run0 0 0 1 11 (76691952324065) true = box27702_12_gram54_right := by decide +kernel

private def box27702_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram54_left.bind (run row27702Orientation.signs 1 0x43b1))).map Grid.toRows)
private def box27702_12_gram55_run0 : Option (Grid 12) := box27702_12_gram55_run0Rows.map Grid.ofRows
private theorem box27702_12_gram55_run0_eq : (box27702_12_gram54_left.bind (run row27702Orientation.signs 1 0x43b1)) = box27702_12_gram55_run0 := by decide +kernel

private theorem box27702_12_gram55_run : box27702_12_gram54_left.bind (run row27702Orientation.signs 1 0x43b1) = box27702_12_gram55_run0 :=
  box27702_12_gram55_run0_eq

private def box27702_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram55_run0 0 0 3 11 (-119294613285824) false).map Grid.toRows)
private def box27702_12_gram55_left : Option (Grid 12) := box27702_12_gram55_leftRows.map Grid.ofRows
private theorem box27702_12_gram55_left_eq : splitChild? row27702Orientation.signs box27702_12_gram55_run0 0 0 3 11 (-119294613285824) false = box27702_12_gram55_left := by decide +kernel

private def box27702_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram55_run0 0 0 3 11 (-119294613285824) true).map Grid.toRows)
private def box27702_12_gram55_right : Option (Grid 12) := box27702_12_gram55_rightRows.map Grid.ofRows
private theorem box27702_12_gram55_right_eq : splitChild? row27702Orientation.signs box27702_12_gram55_run0 0 0 3 11 (-119294613285824) true = box27702_12_gram55_right := by decide +kernel

private def box27702_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram55_left.bind (run row27702Orientation.signs 32 0xb062b24042a7a263a653a253526352b03250a4b852b665b3ba5350b1b261534152b0216032106184b06254b1b49061b3849390836083549086b963b9a3b898b364b380b380b150b1b031))).map Grid.toRows)
private def box27702_12_gram56_run0 : Option (Grid 12) := box27702_12_gram56_run0Rows.map Grid.ofRows
private theorem box27702_12_gram56_run0_eq : (box27702_12_gram55_left.bind (run row27702Orientation.signs 32 0xb062b24042a7a263a653a253526352b03250a4b852b665b3ba5350b1b261534152b0216032106184b06254b1b49061b3849390836083549086b963b9a3b898b364b380b380b150b1b031)) = box27702_12_gram56_run0 := by decide +kernel

private def box27702_12_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram56_run0.bind (run row27702Orientation.signs 5 0xb062b24042a7a263a653))).map Grid.toRows)
private def box27702_12_gram56_run32 : Option (Grid 12) := box27702_12_gram56_run32Rows.map Grid.ofRows
private theorem box27702_12_gram56_run32_eq : (box27702_12_gram56_run0.bind (run row27702Orientation.signs 5 0xb062b24042a7a263a653)) = box27702_12_gram56_run32 := by decide +kernel

private theorem box27702_12_gram56_run : box27702_12_gram55_left.bind (run row27702Orientation.signs 37 0xb062b24042a7a263a653a253526352b03250a4b852b665b3ba5350b1b261534152b0216032106184b06254b1b49061b3849390836083549086b963b9a3b898b364b380b380b150b1b031) = box27702_12_gram56_run32 :=
  run_from_eq row27702Orientation.signs 32 5 0xb062b24042a7a263a653a253526352b03250a4b852b665b3ba5350b1b261534152b0216032106184b06254b1b49061b3849390836083549086b963b9a3b898b364b380b380b150b1b031 box27702_12_gram56_run0_eq (box27702_12_gram56_run32_eq)

def box27702_12_gram56 : Tree 12 := .close 37 0xb062b24042a7a263a653a253526352b03250a4b852b665b3ba5350b1b261534152b0216032106184b06254b1b49061b3849390836083549086b963b9a3b898b364b380b380b150b1b031
private theorem box27702_12_gram56_checked : box27702_12_gram56.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram55_left = true :=
  Tree.checkToFrom_close_eq box27702_12_gram56_run (by decide +kernel)

private def box27702_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram55_right.bind (run row27702Orientation.signs 27 0xb42042a7a2b1b26121b0a4b8a1b561b565b3b263ba5353b1b2615341321061b38493618354b121b0549086b963b998b381b350b1b031))).map Grid.toRows)
private def box27702_12_gram57_run0 : Option (Grid 12) := box27702_12_gram57_run0Rows.map Grid.ofRows
private theorem box27702_12_gram57_run0_eq : (box27702_12_gram55_right.bind (run row27702Orientation.signs 27 0xb42042a7a2b1b26121b0a4b8a1b561b565b3b263ba5353b1b2615341321061b38493618354b121b0549086b963b998b381b350b1b031)) = box27702_12_gram57_run0 := by decide +kernel

private theorem box27702_12_gram57_run : box27702_12_gram55_right.bind (run row27702Orientation.signs 27 0xb42042a7a2b1b26121b0a4b8a1b561b565b3b263ba5353b1b2615341321061b38493618354b121b0549086b963b998b381b350b1b031) = box27702_12_gram57_run0 :=
  box27702_12_gram57_run0_eq

def box27702_12_gram57 : Tree 12 := .close 27 0xb42042a7a2b1b26121b0a4b8a1b561b565b3b263ba5353b1b2615341321061b38493618354b121b0549086b963b998b381b350b1b031
private theorem box27702_12_gram57_checked : box27702_12_gram57.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram55_right = true :=
  Tree.checkToFrom_close_eq box27702_12_gram57_run (by decide +kernel)

def box27702_12_gram55 : Tree 12 := .split 1 0x43b1 3 11 (-119294613285824) box27702_12_gram56 box27702_12_gram57
private theorem box27702_12_gram55_checked : box27702_12_gram55.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram54_left = true :=
  Tree.checkToFrom_split_eq box27702_12_gram55_run box27702_12_gram55_left_eq box27702_12_gram55_right_eq box27702_12_gram56_checked box27702_12_gram57_checked

private def box27702_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram54_right.bind (run row27702Orientation.signs 9 0x534154b152b0549043b180b150b1b041b031))).map Grid.toRows)
private def box27702_12_gram58_run0 : Option (Grid 12) := box27702_12_gram58_run0Rows.map Grid.ofRows
private theorem box27702_12_gram58_run0_eq : (box27702_12_gram54_right.bind (run row27702Orientation.signs 9 0x534154b152b0549043b180b150b1b041b031)) = box27702_12_gram58_run0 := by decide +kernel

private theorem box27702_12_gram58_run : box27702_12_gram54_right.bind (run row27702Orientation.signs 9 0x534154b152b0549043b180b150b1b041b031) = box27702_12_gram58_run0 :=
  box27702_12_gram58_run0_eq

private def box27702_12_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram58_run0 0 0 3 11 (-119294613285824) false).map Grid.toRows)
private def box27702_12_gram58_left : Option (Grid 12) := box27702_12_gram58_leftRows.map Grid.ofRows
private theorem box27702_12_gram58_left_eq : splitChild? row27702Orientation.signs box27702_12_gram58_run0 0 0 3 11 (-119294613285824) false = box27702_12_gram58_left := by decide +kernel

private def box27702_12_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram58_run0 0 0 3 11 (-119294613285824) true).map Grid.toRows)
private def box27702_12_gram58_right : Option (Grid 12) := box27702_12_gram58_rightRows.map Grid.ofRows
private theorem box27702_12_gram58_right_eq : splitChild? row27702Orientation.signs box27702_12_gram58_run0 0 0 3 11 (-119294613285824) true = box27702_12_gram58_right := by decide +kernel

private def box27702_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram58_left.bind (run row27702Orientation.signs 15 0xb42042a7b263a263a653325063b9a4b8a3b852b665b38493ba5350b1b031))).map Grid.toRows)
private def box27702_12_gram59_run0 : Option (Grid 12) := box27702_12_gram59_run0Rows.map Grid.ofRows
private theorem box27702_12_gram59_run0_eq : (box27702_12_gram58_left.bind (run row27702Orientation.signs 15 0xb42042a7b263a263a653325063b9a4b8a3b852b665b38493ba5350b1b031)) = box27702_12_gram59_run0 := by decide +kernel

private theorem box27702_12_gram59_run : box27702_12_gram58_left.bind (run row27702Orientation.signs 15 0xb42042a7b263a263a653325063b9a4b8a3b852b665b38493ba5350b1b031) = box27702_12_gram59_run0 :=
  box27702_12_gram59_run0_eq

def box27702_12_gram59 : Tree 12 := .close 15 0xb42042a7b263a263a653325063b9a4b8a3b852b665b38493ba5350b1b031
private theorem box27702_12_gram59_checked : box27702_12_gram59.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram58_left = true :=
  Tree.checkToFrom_close_eq box27702_12_gram59_run (by decide +kernel)

private def box27702_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram58_right.bind (run row27702Orientation.signs 21 0x5263321052615341b490216052b6618465b361b384939083608354b186b963b998b364b380b3b493ba53))).map Grid.toRows)
private def box27702_12_gram60_run0 : Option (Grid 12) := box27702_12_gram60_run0Rows.map Grid.ofRows
private theorem box27702_12_gram60_run0_eq : (box27702_12_gram58_right.bind (run row27702Orientation.signs 21 0x5263321052615341b490216052b6618465b361b384939083608354b186b963b998b364b380b3b493ba53)) = box27702_12_gram60_run0 := by decide +kernel

private theorem box27702_12_gram60_run : box27702_12_gram58_right.bind (run row27702Orientation.signs 21 0x5263321052615341b490216052b6618465b361b384939083608354b186b963b998b364b380b3b493ba53) = box27702_12_gram60_run0 :=
  box27702_12_gram60_run0_eq

private def box27702_12_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram60_run0 0 0 1 11 (81702331408026) false).map Grid.toRows)
private def box27702_12_gram60_left : Option (Grid 12) := box27702_12_gram60_leftRows.map Grid.ofRows
private theorem box27702_12_gram60_left_eq : splitChild? row27702Orientation.signs box27702_12_gram60_run0 0 0 1 11 (81702331408026) false = box27702_12_gram60_left := by decide +kernel

private def box27702_12_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram60_run0 0 0 1 11 (81702331408026) true).map Grid.toRows)
private def box27702_12_gram60_right : Option (Grid 12) := box27702_12_gram60_rightRows.map Grid.ofRows
private theorem box27702_12_gram60_right_eq : splitChild? row27702Orientation.signs box27702_12_gram60_run0 0 0 1 11 (81702331408026) true = box27702_12_gram60_right := by decide +kernel

private def box27702_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram60_left.bind (run row27702Orientation.signs 19 0xb42042a7b263a253a2b152b1534121b03250a4b8a1b5b263ba5384b154b152b150b1b261b031))).map Grid.toRows)
private def box27702_12_gram61_run0 : Option (Grid 12) := box27702_12_gram61_run0Rows.map Grid.ofRows
private theorem box27702_12_gram61_run0_eq : (box27702_12_gram60_left.bind (run row27702Orientation.signs 19 0xb42042a7b263a253a2b152b1534121b03250a4b8a1b5b263ba5384b154b152b150b1b261b031)) = box27702_12_gram61_run0 := by decide +kernel

private theorem box27702_12_gram61_run : box27702_12_gram60_left.bind (run row27702Orientation.signs 19 0xb42042a7b263a253a2b152b1534121b03250a4b8a1b5b263ba5384b154b152b150b1b261b031) = box27702_12_gram61_run0 :=
  box27702_12_gram61_run0_eq

def box27702_12_gram61 : Tree 12 := .close 19 0xb42042a7b263a253a2b152b1534121b03250a4b8a1b5b263ba5384b154b152b150b1b261b031
private theorem box27702_12_gram61_checked : box27702_12_gram61.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram60_left = true :=
  Tree.checkToFrom_close_eq box27702_12_gram61_run (by decide +kernel)

private def box27702_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram60_right.bind (run row27702Orientation.signs 13 0xb42042a7b263a253534152603250a4b884b154b150b1b041b031))).map Grid.toRows)
private def box27702_12_gram62_run0 : Option (Grid 12) := box27702_12_gram62_run0Rows.map Grid.ofRows
private theorem box27702_12_gram62_run0_eq : (box27702_12_gram60_right.bind (run row27702Orientation.signs 13 0xb42042a7b263a253534152603250a4b884b154b150b1b041b031)) = box27702_12_gram62_run0 := by decide +kernel

private theorem box27702_12_gram62_run : box27702_12_gram60_right.bind (run row27702Orientation.signs 13 0xb42042a7b263a253534152603250a4b884b154b150b1b041b031) = box27702_12_gram62_run0 :=
  box27702_12_gram62_run0_eq

def box27702_12_gram62 : Tree 12 := .close 13 0xb42042a7b263a253534152603250a4b884b154b150b1b041b031
private theorem box27702_12_gram62_checked : box27702_12_gram62.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram60_right = true :=
  Tree.checkToFrom_close_eq box27702_12_gram62_run (by decide +kernel)

def box27702_12_gram60 : Tree 12 := .split 21 0x5263321052615341b490216052b6618465b361b384939083608354b186b963b998b364b380b3b493ba53 1 11 (81702331408026) box27702_12_gram61 box27702_12_gram62
private theorem box27702_12_gram60_checked : box27702_12_gram60.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram58_right = true :=
  Tree.checkToFrom_split_eq box27702_12_gram60_run box27702_12_gram60_left_eq box27702_12_gram60_right_eq box27702_12_gram61_checked box27702_12_gram62_checked

def box27702_12_gram58 : Tree 12 := .split 9 0x534154b152b0549043b180b150b1b041b031 3 11 (-119294613285824) box27702_12_gram59 box27702_12_gram60
private theorem box27702_12_gram58_checked : box27702_12_gram58.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram54_right = true :=
  Tree.checkToFrom_split_eq box27702_12_gram58_run box27702_12_gram58_left_eq box27702_12_gram58_right_eq box27702_12_gram59_checked box27702_12_gram60_checked

def box27702_12_gram54 : Tree 12 := .split 8 0x809163b9a3b8a6b598b365b391b3ba53 1 11 (76691952324065) box27702_12_gram55 box27702_12_gram58
private theorem box27702_12_gram54_checked : box27702_12_gram54.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram53_left = true :=
  Tree.checkToFrom_split_eq box27702_12_gram54_run box27702_12_gram54_left_eq box27702_12_gram54_right_eq box27702_12_gram55_checked box27702_12_gram58_checked

private def box27702_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram53_right.bind (run row27702Orientation.signs 4 0x61b3859363b998b3))).map Grid.toRows)
private def box27702_12_gram63_run0 : Option (Grid 12) := box27702_12_gram63_run0Rows.map Grid.ofRows
private theorem box27702_12_gram63_run0_eq : (box27702_12_gram53_right.bind (run row27702Orientation.signs 4 0x61b3859363b998b3)) = box27702_12_gram63_run0 := by decide +kernel

private theorem box27702_12_gram63_run : box27702_12_gram53_right.bind (run row27702Orientation.signs 4 0x61b3859363b998b3) = box27702_12_gram63_run0 :=
  box27702_12_gram63_run0_eq

private def box27702_12_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram63_run0 0 0 1 11 (76691952324065) false).map Grid.toRows)
private def box27702_12_gram63_left : Option (Grid 12) := box27702_12_gram63_leftRows.map Grid.ofRows
private theorem box27702_12_gram63_left_eq : splitChild? row27702Orientation.signs box27702_12_gram63_run0 0 0 1 11 (76691952324065) false = box27702_12_gram63_left := by decide +kernel

private def box27702_12_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram63_run0 0 0 1 11 (76691952324065) true).map Grid.toRows)
private def box27702_12_gram63_right : Option (Grid 12) := box27702_12_gram63_rightRows.map Grid.ofRows
private theorem box27702_12_gram63_right_eq : splitChild? row27702Orientation.signs box27702_12_gram63_run0 0 0 1 11 (76691952324065) true = box27702_12_gram63_right := by decide +kernel

private def box27702_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram63_left.bind (run row27702Orientation.signs 32 0xa9b8a4b8b26121b0ba85613285b184b1b2613261321021b0b26381636132a2b1326121b03210b263326121b03210a1b5b26121b061b3b2615261403121b061b595b365b353b143b1b031))).map Grid.toRows)
private def box27702_12_gram64_run0 : Option (Grid 12) := box27702_12_gram64_run0Rows.map Grid.ofRows
private theorem box27702_12_gram64_run0_eq : (box27702_12_gram63_left.bind (run row27702Orientation.signs 32 0xa9b8a4b8b26121b0ba85613285b184b1b2613261321021b0b26381636132a2b1326121b03210b263326121b03210a1b5b26121b061b3b2615261403121b061b595b365b353b143b1b031)) = box27702_12_gram64_run0 := by decide +kernel

private def box27702_12_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram64_run0.bind (run row27702Orientation.signs 5 0xa9b8a4b8b26121b0ba85))).map Grid.toRows)
private def box27702_12_gram64_run32 : Option (Grid 12) := box27702_12_gram64_run32Rows.map Grid.ofRows
private theorem box27702_12_gram64_run32_eq : (box27702_12_gram64_run0.bind (run row27702Orientation.signs 5 0xa9b8a4b8b26121b0ba85)) = box27702_12_gram64_run32 := by decide +kernel

private theorem box27702_12_gram64_run : box27702_12_gram63_left.bind (run row27702Orientation.signs 37 0xa9b8a4b8b26121b0ba85613285b184b1b2613261321021b0b26381636132a2b1326121b03210b263326121b03210a1b5b26121b061b3b2615261403121b061b595b365b353b143b1b031) = box27702_12_gram64_run32 :=
  run_from_eq row27702Orientation.signs 32 5 0xa9b8a4b8b26121b0ba85613285b184b1b2613261321021b0b26381636132a2b1326121b03210b263326121b03210a1b5b26121b061b3b2615261403121b061b595b365b353b143b1b031 box27702_12_gram64_run0_eq (box27702_12_gram64_run32_eq)

private def box27702_12_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram64_run32 0 0 3 11 (-99451071809642) false).map Grid.toRows)
private def box27702_12_gram64_left : Option (Grid 12) := box27702_12_gram64_leftRows.map Grid.ofRows
private theorem box27702_12_gram64_left_eq : splitChild? row27702Orientation.signs box27702_12_gram64_run32 0 0 3 11 (-99451071809642) false = box27702_12_gram64_left := by decide +kernel

private def box27702_12_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram64_run32 0 0 3 11 (-99451071809642) true).map Grid.toRows)
private def box27702_12_gram64_right : Option (Grid 12) := box27702_12_gram64_rightRows.map Grid.ofRows
private theorem box27702_12_gram64_right_eq : splitChild? row27702Orientation.signs box27702_12_gram64_run32 0 0 3 11 (-99451071809642) true = box27702_12_gram64_right := by decide +kernel

private def box27702_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram64_left.bind (run row27702Orientation.signs 32 0x32a5a274a253a472a2b152b142b1b261326121b0a490321063b9a9b8a3b842a7a1b5a0b5a09598b395b361b3b263ba53a253905353b152b150b1b2613261b03121b03210))).map Grid.toRows)
private def box27702_12_gram65_run0 : Option (Grid 12) := box27702_12_gram65_run0Rows.map Grid.ofRows
private theorem box27702_12_gram65_run0_eq : (box27702_12_gram64_left.bind (run row27702Orientation.signs 32 0x32a5a274a253a472a2b152b142b1b261326121b0a490321063b9a9b8a3b842a7a1b5a0b5a09598b395b361b3b263ba53a253905353b152b150b1b2613261b03121b03210)) = box27702_12_gram65_run0 := by decide +kernel

private def box27702_12_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram65_run0.bind (run row27702Orientation.signs 2 0x32a5a274))).map Grid.toRows)
private def box27702_12_gram65_run32 : Option (Grid 12) := box27702_12_gram65_run32Rows.map Grid.ofRows
private theorem box27702_12_gram65_run32_eq : (box27702_12_gram65_run0.bind (run row27702Orientation.signs 2 0x32a5a274)) = box27702_12_gram65_run32 := by decide +kernel

private theorem box27702_12_gram65_run : box27702_12_gram64_left.bind (run row27702Orientation.signs 34 0x32a5a274a253a472a2b152b142b1b261326121b0a490321063b9a9b8a3b842a7a1b5a0b5a09598b395b361b3b263ba53a253905353b152b150b1b2613261b03121b03210) = box27702_12_gram65_run32 :=
  run_from_eq row27702Orientation.signs 32 2 0x32a5a274a253a472a2b152b142b1b261326121b0a490321063b9a9b8a3b842a7a1b5a0b5a09598b395b361b3b263ba53a253905353b152b150b1b2613261b03121b03210 box27702_12_gram65_run0_eq (box27702_12_gram65_run32_eq)

def box27702_12_gram65 : Tree 12 := .close 34 0x32a5a274a253a472a2b152b142b1b261326121b0a490321063b9a9b8a3b842a7a1b5a0b5a09598b395b361b3b263ba53a253905353b152b150b1b2613261b03121b03210
private theorem box27702_12_gram65_checked : box27702_12_gram65.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram64_left = true :=
  Tree.checkToFrom_close_eq box27702_12_gram65_run (by decide +kernel)

private def box27702_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram64_right.bind (run row27702Orientation.signs 32 0x32a5a295a27492635263a472a2b1b26132614231432121b0a49063b9a9b8a3b842a7a0b5a095ba8598b395b385b365b361b3a253905353b143b152b150b1b031))).map Grid.toRows)
private def box27702_12_gram66_run0 : Option (Grid 12) := box27702_12_gram66_run0Rows.map Grid.ofRows
private theorem box27702_12_gram66_run0_eq : (box27702_12_gram64_right.bind (run row27702Orientation.signs 32 0x32a5a295a27492635263a472a2b1b26132614231432121b0a49063b9a9b8a3b842a7a0b5a095ba8598b395b385b365b361b3a253905353b143b152b150b1b031)) = box27702_12_gram66_run0 := by decide +kernel

private theorem box27702_12_gram66_run : box27702_12_gram64_right.bind (run row27702Orientation.signs 32 0x32a5a295a27492635263a472a2b1b26132614231432121b0a49063b9a9b8a3b842a7a0b5a095ba8598b395b385b365b361b3a253905353b143b152b150b1b031) = box27702_12_gram66_run0 :=
  box27702_12_gram66_run0_eq

def box27702_12_gram66 : Tree 12 := .close 32 0x32a5a295a27492635263a472a2b1b26132614231432121b0a49063b9a9b8a3b842a7a0b5a095ba8598b395b385b365b361b3a253905353b143b152b150b1b031
private theorem box27702_12_gram66_checked : box27702_12_gram66.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram64_right = true :=
  Tree.checkToFrom_close_eq box27702_12_gram66_run (by decide +kernel)

def box27702_12_gram64 : Tree 12 := .split 37 0xa9b8a4b8b26121b0ba85613285b184b1b2613261321021b0b26381636132a2b1326121b03210b263326121b03210a1b5b26121b061b3b2615261403121b061b595b365b353b143b1b031 3 11 (-99451071809642) box27702_12_gram65 box27702_12_gram66
private theorem box27702_12_gram64_checked : box27702_12_gram64.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram63_left = true :=
  Tree.checkToFrom_split_eq box27702_12_gram64_run box27702_12_gram64_left_eq box27702_12_gram64_right_eq box27702_12_gram65_checked box27702_12_gram66_checked

private def box27702_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram63_right.bind (run row27702Orientation.signs 25 0x21b0b2633210b26121b0b26121b0b26121b0b26121b09140b26161b565b353b1534154b121b0549061b384b143b150b1b031))).map Grid.toRows)
private def box27702_12_gram67_run0 : Option (Grid 12) := box27702_12_gram67_run0Rows.map Grid.ofRows
private theorem box27702_12_gram67_run0_eq : (box27702_12_gram63_right.bind (run row27702Orientation.signs 25 0x21b0b2633210b26121b0b26121b0b26121b0b26121b09140b26161b565b353b1534154b121b0549061b384b143b150b1b031)) = box27702_12_gram67_run0 := by decide +kernel

private theorem box27702_12_gram67_run : box27702_12_gram63_right.bind (run row27702Orientation.signs 25 0x21b0b2633210b26121b0b26121b0b26121b0b26121b09140b26161b565b353b1534154b121b0549061b384b143b150b1b031) = box27702_12_gram67_run0 :=
  box27702_12_gram67_run0_eq

private def box27702_12_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram67_run0 0 0 3 11 (-99451071809642) false).map Grid.toRows)
private def box27702_12_gram67_left : Option (Grid 12) := box27702_12_gram67_leftRows.map Grid.ofRows
private theorem box27702_12_gram67_left_eq : splitChild? row27702Orientation.signs box27702_12_gram67_run0 0 0 3 11 (-99451071809642) false = box27702_12_gram67_left := by decide +kernel

private def box27702_12_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram67_run0 0 0 3 11 (-99451071809642) true).map Grid.toRows)
private def box27702_12_gram67_right : Option (Grid 12) := box27702_12_gram67_rightRows.map Grid.ofRows
private theorem box27702_12_gram67_right_eq : splitChild? row27702Orientation.signs box27702_12_gram67_run0 0 0 3 11 (-99451071809642) true = box27702_12_gram67_right := by decide +kernel

private def box27702_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram67_left.bind (run row27702Orientation.signs 19 0xb42042a7a2b1b26121b0a4b8a1b561b38493b263ba53321063b9a3b898b3ba5353b143b1b031))).map Grid.toRows)
private def box27702_12_gram68_run0 : Option (Grid 12) := box27702_12_gram68_run0Rows.map Grid.ofRows
private theorem box27702_12_gram68_run0_eq : (box27702_12_gram67_left.bind (run row27702Orientation.signs 19 0xb42042a7a2b1b26121b0a4b8a1b561b38493b263ba53321063b9a3b898b3ba5353b143b1b031)) = box27702_12_gram68_run0 := by decide +kernel

private theorem box27702_12_gram68_run : box27702_12_gram67_left.bind (run row27702Orientation.signs 19 0xb42042a7a2b1b26121b0a4b8a1b561b38493b263ba53321063b9a3b898b3ba5353b143b1b031) = box27702_12_gram68_run0 :=
  box27702_12_gram68_run0_eq

def box27702_12_gram68 : Tree 12 := .close 19 0xb42042a7a2b1b26121b0a4b8a1b561b38493b263ba53321063b9a3b898b3ba5353b143b1b031
private theorem box27702_12_gram68_checked : box27702_12_gram68.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram67_left = true :=
  Tree.checkToFrom_close_eq box27702_12_gram68_run (by decide +kernel)

private def box27702_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram67_right.bind (run row27702Orientation.signs 32 0xa9729742a2b142b19241b42121b0b240a9b842a792b6ba8592b38563b26385b1a2818261403121b03210a4b8a1b5a29586b365b361b3849392838163ba5352b14391b26182615261326121b086b963b9a9b8a3b898b386b391b361b3b2638263ba5353b1b0313210))).map Grid.toRows)
private def box27702_12_gram69_run0 : Option (Grid 12) := box27702_12_gram69_run0Rows.map Grid.ofRows
private theorem box27702_12_gram69_run0_eq : (box27702_12_gram67_right.bind (run row27702Orientation.signs 32 0xa9729742a2b142b19241b42121b0b240a9b842a792b6ba8592b38563b26385b1a2818261403121b03210a4b8a1b5a29586b365b361b3849392838163ba5352b14391b26182615261326121b086b963b9a9b8a3b898b386b391b361b3b2638263ba5353b1b0313210)) = box27702_12_gram69_run0 := by decide +kernel

private def box27702_12_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram69_run0.bind (run row27702Orientation.signs 20 0xa9729742a2b142b19241b42121b0b240a9b842a792b6ba8592b38563b26385b1a2818261403121b0))).map Grid.toRows)
private def box27702_12_gram69_run32 : Option (Grid 12) := box27702_12_gram69_run32Rows.map Grid.ofRows
private theorem box27702_12_gram69_run32_eq : (box27702_12_gram69_run0.bind (run row27702Orientation.signs 20 0xa9729742a2b142b19241b42121b0b240a9b842a792b6ba8592b38563b26385b1a2818261403121b0)) = box27702_12_gram69_run32 := by decide +kernel

private theorem box27702_12_gram69_run : box27702_12_gram67_right.bind (run row27702Orientation.signs 52 0xa9729742a2b142b19241b42121b0b240a9b842a792b6ba8592b38563b26385b1a2818261403121b03210a4b8a1b5a29586b365b361b3849392838163ba5352b14391b26182615261326121b086b963b9a9b8a3b898b386b391b361b3b2638263ba5353b1b0313210) = box27702_12_gram69_run32 :=
  run_from_eq row27702Orientation.signs 32 20 0xa9729742a2b142b19241b42121b0b240a9b842a792b6ba8592b38563b26385b1a2818261403121b03210a4b8a1b5a29586b365b361b3849392838163ba5352b14391b26182615261326121b086b963b9a9b8a3b898b386b391b361b3b2638263ba5353b1b0313210 box27702_12_gram69_run0_eq (box27702_12_gram69_run32_eq)

def box27702_12_gram69 : Tree 12 := .close 52 0xa9729742a2b142b19241b42121b0b240a9b842a792b6ba8592b38563b26385b1a2818261403121b03210a4b8a1b5a29586b365b361b3849392838163ba5352b14391b26182615261326121b086b963b9a9b8a3b898b386b391b361b3b2638263ba5353b1b0313210
private theorem box27702_12_gram69_checked : box27702_12_gram69.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram67_right = true :=
  Tree.checkToFrom_close_eq box27702_12_gram69_run (by decide +kernel)

def box27702_12_gram67 : Tree 12 := .split 25 0x21b0b2633210b26121b0b26121b0b26121b0b26121b09140b26161b565b353b1534154b121b0549061b384b143b150b1b031 3 11 (-99451071809642) box27702_12_gram68 box27702_12_gram69
private theorem box27702_12_gram67_checked : box27702_12_gram67.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram63_right = true :=
  Tree.checkToFrom_split_eq box27702_12_gram67_run box27702_12_gram67_left_eq box27702_12_gram67_right_eq box27702_12_gram68_checked box27702_12_gram69_checked

def box27702_12_gram63 : Tree 12 := .split 4 0x61b3859363b998b3 1 11 (76691952324065) box27702_12_gram64 box27702_12_gram67
private theorem box27702_12_gram63_checked : box27702_12_gram63.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram53_right = true :=
  Tree.checkToFrom_split_eq box27702_12_gram63_run box27702_12_gram63_left_eq box27702_12_gram63_right_eq box27702_12_gram64_checked box27702_12_gram67_checked

def box27702_12_gram53 : Tree 12 := .split 0 0x0 3 11 (-109372842547733) box27702_12_gram54 box27702_12_gram63
private theorem box27702_12_gram53_checked : box27702_12_gram53.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram52_left = true :=
  Tree.checkToFrom_split_eq box27702_12_gram53_run box27702_12_gram53_left_eq box27702_12_gram53_right_eq box27702_12_gram54_checked box27702_12_gram63_checked

private def box27702_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram52_right.bind (run row27702Orientation.signs 12 0x65b161b9549091404031a1b591b361b343b150b1b041b031))).map Grid.toRows)
private def box27702_12_gram70_run0 : Option (Grid 12) := box27702_12_gram70_run0Rows.map Grid.ofRows
private theorem box27702_12_gram70_run0_eq : (box27702_12_gram52_right.bind (run row27702Orientation.signs 12 0x65b161b9549091404031a1b591b361b343b150b1b041b031)) = box27702_12_gram70_run0 := by decide +kernel

private theorem box27702_12_gram70_run : box27702_12_gram52_right.bind (run row27702Orientation.signs 12 0x65b161b9549091404031a1b591b361b343b150b1b041b031) = box27702_12_gram70_run0 :=
  box27702_12_gram70_run0_eq

private def box27702_12_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram70_run0 0 0 3 11 (-109372842547733) false).map Grid.toRows)
private def box27702_12_gram70_left : Option (Grid 12) := box27702_12_gram70_leftRows.map Grid.ofRows
private theorem box27702_12_gram70_left_eq : splitChild? row27702Orientation.signs box27702_12_gram70_run0 0 0 3 11 (-109372842547733) false = box27702_12_gram70_left := by decide +kernel

private def box27702_12_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram70_run0 0 0 3 11 (-109372842547733) true).map Grid.toRows)
private def box27702_12_gram70_right : Option (Grid 12) := box27702_12_gram70_rightRows.map Grid.ofRows
private theorem box27702_12_gram70_right_eq : splitChild? row27702Orientation.signs box27702_12_gram70_run0 0 0 3 11 (-109372842547733) true = box27702_12_gram70_right := by decide +kernel

private def box27702_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram70_left.bind (run row27702Orientation.signs 32 0xb42042a7a253a29132b05290219091403210a4b892b6b29695b092b0219092b6b29692b052b021b0b29692b092b652b6b29692b092b69083b2615341216080b465b36083b49080b4908354b1b49080b4618464b361b384939083403186b963b9a9b8a3b8a1b580b498b391b380b3b4938493ba5343b150b1b031))).map Grid.toRows)
private def box27702_12_gram71_run0 : Option (Grid 12) := box27702_12_gram71_run0Rows.map Grid.ofRows
private theorem box27702_12_gram71_run0_eq : (box27702_12_gram70_left.bind (run row27702Orientation.signs 32 0xb42042a7a253a29132b05290219091403210a4b892b6b29695b092b0219092b6b29692b052b021b0b29692b092b652b6b29692b092b69083b2615341216080b465b36083b49080b4908354b1b49080b4618464b361b384939083403186b963b9a9b8a3b8a1b580b498b391b380b3b4938493ba5343b150b1b031)) = box27702_12_gram71_run0 := by decide +kernel

private def box27702_12_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram71_run0.bind (run row27702Orientation.signs 29 0xb42042a7a253a29132b05290219091403210a4b892b6b29695b092b0219092b6b29692b052b021b0b29692b092b652b6b29692b092b69083b261))).map Grid.toRows)
private def box27702_12_gram71_run32 : Option (Grid 12) := box27702_12_gram71_run32Rows.map Grid.ofRows
private theorem box27702_12_gram71_run32_eq : (box27702_12_gram71_run0.bind (run row27702Orientation.signs 29 0xb42042a7a253a29132b05290219091403210a4b892b6b29695b092b0219092b6b29692b052b021b0b29692b092b652b6b29692b092b69083b261)) = box27702_12_gram71_run32 := by decide +kernel

private theorem box27702_12_gram71_run : box27702_12_gram70_left.bind (run row27702Orientation.signs 61 0xb42042a7a253a29132b05290219091403210a4b892b6b29695b092b0219092b6b29692b052b021b0b29692b092b652b6b29692b092b69083b2615341216080b465b36083b49080b4908354b1b49080b4618464b361b384939083403186b963b9a9b8a3b8a1b580b498b391b380b3b4938493ba5343b150b1b031) = box27702_12_gram71_run32 :=
  run_from_eq row27702Orientation.signs 32 29 0xb42042a7a253a29132b05290219091403210a4b892b6b29695b092b0219092b6b29692b052b021b0b29692b092b652b6b29692b092b69083b2615341216080b465b36083b49080b4908354b1b49080b4618464b361b384939083403186b963b9a9b8a3b8a1b580b498b391b380b3b4938493ba5343b150b1b031 box27702_12_gram71_run0_eq (box27702_12_gram71_run32_eq)

def box27702_12_gram71 : Tree 12 := .close 61 0xb42042a7a253a29132b05290219091403210a4b892b6b29695b092b0219092b6b29692b052b021b0b29692b092b652b6b29692b092b69083b2615341216080b465b36083b49080b4908354b1b49080b4618464b361b384939083403186b963b9a9b8a3b8a1b580b498b391b380b3b4938493ba5343b150b1b031
private theorem box27702_12_gram71_checked : box27702_12_gram71.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram70_left = true :=
  Tree.checkToFrom_close_eq box27702_12_gram71_run (by decide +kernel)

private def box27702_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram70_right.bind (run row27702Orientation.signs 2 0x65b363b9))).map Grid.toRows)
private def box27702_12_gram72_run0 : Option (Grid 12) := box27702_12_gram72_run0Rows.map Grid.ofRows
private theorem box27702_12_gram72_run0_eq : (box27702_12_gram70_right.bind (run row27702Orientation.signs 2 0x65b363b9)) = box27702_12_gram72_run0 := by decide +kernel

private theorem box27702_12_gram72_run : box27702_12_gram70_right.bind (run row27702Orientation.signs 2 0x65b363b9) = box27702_12_gram72_run0 :=
  box27702_12_gram72_run0_eq

private def box27702_12_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram72_run0 0 0 1 11 (96733468659908) false).map Grid.toRows)
private def box27702_12_gram72_left : Option (Grid 12) := box27702_12_gram72_leftRows.map Grid.ofRows
private theorem box27702_12_gram72_left_eq : splitChild? row27702Orientation.signs box27702_12_gram72_run0 0 0 1 11 (96733468659908) false = box27702_12_gram72_left := by decide +kernel

private def box27702_12_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram72_run0 0 0 1 11 (96733468659908) true).map Grid.toRows)
private def box27702_12_gram72_right : Option (Grid 12) := box27702_12_gram72_rightRows.map Grid.ofRows
private theorem box27702_12_gram72_right_eq : splitChild? row27702Orientation.signs box27702_12_gram72_run0 0 0 1 11 (96733468659908) true = box27702_12_gram72_right := by decide +kernel

private def box27702_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram72_left.bind (run row27702Orientation.signs 3 0x8230a6b584b1))).map Grid.toRows)
private def box27702_12_gram73_run0 : Option (Grid 12) := box27702_12_gram73_run0Rows.map Grid.ofRows
private theorem box27702_12_gram73_run0_eq : (box27702_12_gram72_left.bind (run row27702Orientation.signs 3 0x8230a6b584b1)) = box27702_12_gram73_run0 := by decide +kernel

private theorem box27702_12_gram73_run : box27702_12_gram72_left.bind (run row27702Orientation.signs 3 0x8230a6b584b1) = box27702_12_gram73_run0 :=
  box27702_12_gram73_run0_eq

private def box27702_12_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram73_run0 0 0 3 11 (-99451071809642) false).map Grid.toRows)
private def box27702_12_gram73_left : Option (Grid 12) := box27702_12_gram73_leftRows.map Grid.ofRows
private theorem box27702_12_gram73_left_eq : splitChild? row27702Orientation.signs box27702_12_gram73_run0 0 0 3 11 (-99451071809642) false = box27702_12_gram73_left := by decide +kernel

private def box27702_12_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram73_run0 0 0 3 11 (-99451071809642) true).map Grid.toRows)
private def box27702_12_gram73_right : Option (Grid 12) := box27702_12_gram73_rightRows.map Grid.ofRows
private theorem box27702_12_gram73_right_eq : splitChild? row27702Orientation.signs box27702_12_gram73_run0 0 0 3 11 (-99451071809642) true = box27702_12_gram73_right := by decide +kernel

private def box27702_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram73_left.bind (run row27702Orientation.signs 32 0xb42042a7b263a263a2b132b021b0b2633210a4b8ba53a6535341219092b665b3b263321054b1b2615341b4902160618461b384939083608354b1809186b963b9a3b8a1b598b364b391b380b3ba53b031))).map Grid.toRows)
private def box27702_12_gram74_run0 : Option (Grid 12) := box27702_12_gram74_run0Rows.map Grid.ofRows
private theorem box27702_12_gram74_run0_eq : (box27702_12_gram73_left.bind (run row27702Orientation.signs 32 0xb42042a7b263a263a2b132b021b0b2633210a4b8ba53a6535341219092b665b3b263321054b1b2615341b4902160618461b384939083608354b1809186b963b9a3b8a1b598b364b391b380b3ba53b031)) = box27702_12_gram74_run0 := by decide +kernel

private def box27702_12_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram74_run0.bind (run row27702Orientation.signs 8 0xb42042a7b263a263a2b132b021b0b263))).map Grid.toRows)
private def box27702_12_gram74_run32 : Option (Grid 12) := box27702_12_gram74_run32Rows.map Grid.ofRows
private theorem box27702_12_gram74_run32_eq : (box27702_12_gram74_run0.bind (run row27702Orientation.signs 8 0xb42042a7b263a263a2b132b021b0b263)) = box27702_12_gram74_run32 := by decide +kernel

private theorem box27702_12_gram74_run : box27702_12_gram73_left.bind (run row27702Orientation.signs 40 0xb42042a7b263a263a2b132b021b0b2633210a4b8ba53a6535341219092b665b3b263321054b1b2615341b4902160618461b384939083608354b1809186b963b9a3b8a1b598b364b391b380b3ba53b031) = box27702_12_gram74_run32 :=
  run_from_eq row27702Orientation.signs 32 8 0xb42042a7b263a263a2b132b021b0b2633210a4b8ba53a6535341219092b665b3b263321054b1b2615341b4902160618461b384939083608354b1809186b963b9a3b8a1b598b364b391b380b3ba53b031 box27702_12_gram74_run0_eq (box27702_12_gram74_run32_eq)

def box27702_12_gram74 : Tree 12 := .close 40 0xb42042a7b263a263a2b132b021b0b2633210a4b8ba53a6535341219092b665b3b263321054b1b2615341b4902160618461b384939083608354b1809186b963b9a3b8a1b598b364b391b380b3ba53b031
private theorem box27702_12_gram74_checked : box27702_12_gram74.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram73_left = true :=
  Tree.checkToFrom_close_eq box27702_12_gram74_run (by decide +kernel)

private def box27702_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram73_right.bind (run row27702Orientation.signs 32 0x95a2a952a2b152b1924121b0b24042a7a295a974a274a472b04252b1a2818261924142b021b09740b24052a742a797a5a274a47270627642b042a281b261826142b021b07590974042a7a274b26340b2a47270627642b04282b1a2818261326142b021b0321042a7a274a472974282b1a281b261826142b021b042a792b682b1a281b261826121b090836083a2b18091b26121b0a9b8a4b8ba8591b3856381636053b26121b091b686b365b361b38493b26121b063b961b598b395b365b364b361b380b353b150b1b031))).map Grid.toRows)
private def box27702_12_gram75_run0 : Option (Grid 12) := box27702_12_gram75_run0Rows.map Grid.ofRows
private theorem box27702_12_gram75_run0_eq : (box27702_12_gram73_right.bind (run row27702Orientation.signs 32 0x95a2a952a2b152b1924121b0b24042a7a295a974a274a472b04252b1a2818261924142b021b09740b24052a742a797a5a274a47270627642b042a281b261826142b021b07590974042a7a274b26340b2a47270627642b04282b1a2818261326142b021b0321042a7a274a472974282b1a281b261826142b021b042a792b682b1a281b261826121b090836083a2b18091b26121b0a9b8a4b8ba8591b3856381636053b26121b091b686b365b361b38493b26121b063b961b598b395b365b364b361b380b353b150b1b031)) = box27702_12_gram75_run0 := by decide +kernel

private def box27702_12_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram75_run0.bind (run row27702Orientation.signs 32 0x95a2a952a2b152b1924121b0b24042a7a295a974a274a472b04252b1a2818261924142b021b09740b24052a742a797a5a274a47270627642b042a281b261826142b021b07590974042a7a274b26340b2a47270627642b04282b1a2818261326142b021b0321042a7a274a472974282b1a281b261826142b021b042a792b682b1a281b261826121b09083))).map Grid.toRows)
private def box27702_12_gram75_run32 : Option (Grid 12) := box27702_12_gram75_run32Rows.map Grid.ofRows
private theorem box27702_12_gram75_run32_eq : (box27702_12_gram75_run0.bind (run row27702Orientation.signs 32 0x95a2a952a2b152b1924121b0b24042a7a295a974a274a472b04252b1a2818261924142b021b09740b24052a742a797a5a274a47270627642b042a281b261826142b021b07590974042a7a274b26340b2a47270627642b04282b1a2818261326142b021b0321042a7a274a472974282b1a281b261826142b021b042a792b682b1a281b261826121b09083)) = box27702_12_gram75_run32 := by decide +kernel

private def box27702_12_gram75_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram75_run32.bind (run row27702Orientation.signs 32 0x95a2a952a2b152b1924121b0b24042a7a295a974a274a472b04252b1a2818261924142b021b09740b24052a742a797a5a274a47270627642b042a281b261826142b021b07590974042a7))).map Grid.toRows)
private def box27702_12_gram75_run64 : Option (Grid 12) := box27702_12_gram75_run64Rows.map Grid.ofRows
private theorem box27702_12_gram75_run64_eq : (box27702_12_gram75_run32.bind (run row27702Orientation.signs 32 0x95a2a952a2b152b1924121b0b24042a7a295a974a274a472b04252b1a2818261924142b021b09740b24052a742a797a5a274a47270627642b042a281b261826142b021b07590974042a7)) = box27702_12_gram75_run64 := by decide +kernel

private def box27702_12_gram75_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram75_run64.bind (run row27702Orientation.signs 5 0x95a2a952a2b152b19241))).map Grid.toRows)
private def box27702_12_gram75_run96 : Option (Grid 12) := box27702_12_gram75_run96Rows.map Grid.ofRows
private theorem box27702_12_gram75_run96_eq : (box27702_12_gram75_run64.bind (run row27702Orientation.signs 5 0x95a2a952a2b152b19241)) = box27702_12_gram75_run96 := by decide +kernel

private theorem box27702_12_gram75_run : box27702_12_gram73_right.bind (run row27702Orientation.signs 101 0x95a2a952a2b152b1924121b0b24042a7a295a974a274a472b04252b1a2818261924142b021b09740b24052a742a797a5a274a47270627642b042a281b261826142b021b07590974042a7a274b26340b2a47270627642b04282b1a2818261326142b021b0321042a7a274a472974282b1a281b261826142b021b042a792b682b1a281b261826121b090836083a2b18091b26121b0a9b8a4b8ba8591b3856381636053b26121b091b686b365b361b38493b26121b063b961b598b395b365b364b361b380b353b150b1b031) = box27702_12_gram75_run96 :=
  run_from_eq row27702Orientation.signs 32 69 0x95a2a952a2b152b1924121b0b24042a7a295a974a274a472b04252b1a2818261924142b021b09740b24052a742a797a5a274a47270627642b042a281b261826142b021b07590974042a7a274b26340b2a47270627642b04282b1a2818261326142b021b0321042a7a274a472974282b1a281b261826142b021b042a792b682b1a281b261826121b090836083a2b18091b26121b0a9b8a4b8ba8591b3856381636053b26121b091b686b365b361b38493b26121b063b961b598b395b365b364b361b380b353b150b1b031 box27702_12_gram75_run0_eq (run_from_eq row27702Orientation.signs 32 37 0x95a2a952a2b152b1924121b0b24042a7a295a974a274a472b04252b1a2818261924142b021b09740b24052a742a797a5a274a47270627642b042a281b261826142b021b07590974042a7a274b26340b2a47270627642b04282b1a2818261326142b021b0321042a7a274a472974282b1a281b261826142b021b042a792b682b1a281b261826121b09083 box27702_12_gram75_run32_eq (run_from_eq row27702Orientation.signs 32 5 0x95a2a952a2b152b1924121b0b24042a7a295a974a274a472b04252b1a2818261924142b021b09740b24052a742a797a5a274a47270627642b042a281b261826142b021b07590974042a7 box27702_12_gram75_run64_eq (box27702_12_gram75_run96_eq)))

def box27702_12_gram75 : Tree 12 := .close 101 0x95a2a952a2b152b1924121b0b24042a7a295a974a274a472b04252b1a2818261924142b021b09740b24052a742a797a5a274a47270627642b042a281b261826142b021b07590974042a7a274b26340b2a47270627642b04282b1a2818261326142b021b0321042a7a274a472974282b1a281b261826142b021b042a792b682b1a281b261826121b090836083a2b18091b26121b0a9b8a4b8ba8591b3856381636053b26121b091b686b365b361b38493b26121b063b961b598b395b365b364b361b380b353b150b1b031
private theorem box27702_12_gram75_checked : box27702_12_gram75.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram73_right = true :=
  Tree.checkToFrom_close_eq box27702_12_gram75_run (by decide +kernel)

def box27702_12_gram73 : Tree 12 := .split 3 0x8230a6b584b1 3 11 (-99451071809642) box27702_12_gram74 box27702_12_gram75
private theorem box27702_12_gram73_checked : box27702_12_gram73.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram72_left = true :=
  Tree.checkToFrom_split_eq box27702_12_gram73_run box27702_12_gram73_left_eq box27702_12_gram73_right_eq box27702_12_gram74_checked box27702_12_gram75_checked

private def box27702_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram72_right.bind (run row27702Orientation.signs 14 0x8091534152b0321021b0a3b8a6b5a1b591b354b143b1ba81b041b031))).map Grid.toRows)
private def box27702_12_gram76_run0 : Option (Grid 12) := box27702_12_gram76_run0Rows.map Grid.ofRows
private theorem box27702_12_gram76_run0_eq : (box27702_12_gram72_right.bind (run row27702Orientation.signs 14 0x8091534152b0321021b0a3b8a6b5a1b591b354b143b1ba81b041b031)) = box27702_12_gram76_run0 := by decide +kernel

private theorem box27702_12_gram76_run : box27702_12_gram72_right.bind (run row27702Orientation.signs 14 0x8091534152b0321021b0a3b8a6b5a1b591b354b143b1ba81b041b031) = box27702_12_gram76_run0 :=
  box27702_12_gram76_run0_eq

private def box27702_12_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram76_run0 0 0 3 11 (-99451071809642) false).map Grid.toRows)
private def box27702_12_gram76_left : Option (Grid 12) := box27702_12_gram76_leftRows.map Grid.ofRows
private theorem box27702_12_gram76_left_eq : splitChild? row27702Orientation.signs box27702_12_gram76_run0 0 0 3 11 (-99451071809642) false = box27702_12_gram76_left := by decide +kernel

private def box27702_12_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram76_run0 0 0 3 11 (-99451071809642) true).map Grid.toRows)
private def box27702_12_gram76_right : Option (Grid 12) := box27702_12_gram76_rightRows.map Grid.ofRows
private theorem box27702_12_gram76_right_eq : splitChild? row27702Orientation.signs box27702_12_gram76_run0 0 0 3 11 (-99451071809642) true = box27702_12_gram76_right := by decide +kernel

private def box27702_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram76_left.bind (run row27702Orientation.signs 32 0x32a5a2745263a472a291534142b032b021b0b4909140a9b8a4b892b665b384939083b263ba5354b1b26153414031325063b9a3b852b6618498b365b364b391b361b380b3b493849354b143b150b1b431b031))).map Grid.toRows)
private def box27702_12_gram77_run0 : Option (Grid 12) := box27702_12_gram77_run0Rows.map Grid.ofRows
private theorem box27702_12_gram77_run0_eq : (box27702_12_gram76_left.bind (run row27702Orientation.signs 32 0x32a5a2745263a472a291534142b032b021b0b4909140a9b8a4b892b665b384939083b263ba5354b1b26153414031325063b9a3b852b6618498b365b364b391b361b380b3b493849354b143b150b1b431b031)) = box27702_12_gram77_run0 := by decide +kernel

private def box27702_12_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram77_run0.bind (run row27702Orientation.signs 9 0x32a5a2745263a472a291534142b032b021b0))).map Grid.toRows)
private def box27702_12_gram77_run32 : Option (Grid 12) := box27702_12_gram77_run32Rows.map Grid.ofRows
private theorem box27702_12_gram77_run32_eq : (box27702_12_gram77_run0.bind (run row27702Orientation.signs 9 0x32a5a2745263a472a291534142b032b021b0)) = box27702_12_gram77_run32 := by decide +kernel

private theorem box27702_12_gram77_run : box27702_12_gram76_left.bind (run row27702Orientation.signs 41 0x32a5a2745263a472a291534142b032b021b0b4909140a9b8a4b892b665b384939083b263ba5354b1b26153414031325063b9a3b852b6618498b365b364b391b361b380b3b493849354b143b150b1b431b031) = box27702_12_gram77_run32 :=
  run_from_eq row27702Orientation.signs 32 9 0x32a5a2745263a472a291534142b032b021b0b4909140a9b8a4b892b665b384939083b263ba5354b1b26153414031325063b9a3b852b6618498b365b364b391b361b380b3b493849354b143b150b1b431b031 box27702_12_gram77_run0_eq (box27702_12_gram77_run32_eq)

def box27702_12_gram77 : Tree 12 := .close 41 0x32a5a2745263a472a291534142b032b021b0b4909140a9b8a4b892b665b384939083b263ba5354b1b26153414031325063b9a3b852b6618498b365b364b391b361b380b3b493849354b143b150b1b431b031
private theorem box27702_12_gram77_checked : box27702_12_gram77.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram76_left = true :=
  Tree.checkToFrom_close_eq box27702_12_gram77_run (by decide +kernel)

private def box27702_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram76_right.bind (run row27702Orientation.signs 32 0xa295926552a4a274a472a2b152b142b021b0b24042a7a274b263a263a472a2b142b032b021b042a7a295b2635263a653a2b152b132b021b03210a9b8a4b892b695b365b3b263ba53b26153412160618461b38493608354b186b963b998b364b380b3b493))).map Grid.toRows)
private def box27702_12_gram78_run0 : Option (Grid 12) := box27702_12_gram78_run0Rows.map Grid.ofRows
private theorem box27702_12_gram78_run0_eq : (box27702_12_gram76_right.bind (run row27702Orientation.signs 32 0xa295926552a4a274a472a2b152b142b021b0b24042a7a274b263a263a472a2b142b032b021b042a7a295b2635263a653a2b152b132b021b03210a9b8a4b892b695b365b3b263ba53b26153412160618461b38493608354b186b963b998b364b380b3b493)) = box27702_12_gram78_run0 := by decide +kernel

private def box27702_12_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram78_run0.bind (run row27702Orientation.signs 18 0xa295926552a4a274a472a2b152b142b021b0b24042a7a274b263a263a472a2b142b032b0))).map Grid.toRows)
private def box27702_12_gram78_run32 : Option (Grid 12) := box27702_12_gram78_run32Rows.map Grid.ofRows
private theorem box27702_12_gram78_run32_eq : (box27702_12_gram78_run0.bind (run row27702Orientation.signs 18 0xa295926552a4a274a472a2b152b142b021b0b24042a7a274b263a263a472a2b142b032b0)) = box27702_12_gram78_run32 := by decide +kernel

private theorem box27702_12_gram78_run : box27702_12_gram76_right.bind (run row27702Orientation.signs 50 0xa295926552a4a274a472a2b152b142b021b0b24042a7a274b263a263a472a2b142b032b021b042a7a295b2635263a653a2b152b132b021b03210a9b8a4b892b695b365b3b263ba53b26153412160618461b38493608354b186b963b998b364b380b3b493) = box27702_12_gram78_run32 :=
  run_from_eq row27702Orientation.signs 32 18 0xa295926552a4a274a472a2b152b142b021b0b24042a7a274b263a263a472a2b142b032b021b042a7a295b2635263a653a2b152b132b021b03210a9b8a4b892b695b365b3b263ba53b26153412160618461b38493608354b186b963b998b364b380b3b493 box27702_12_gram78_run0_eq (box27702_12_gram78_run32_eq)

def box27702_12_gram78 : Tree 12 := .close 50 0xa295926552a4a274a472a2b152b142b021b0b24042a7a274b263a263a472a2b142b032b021b042a7a295b2635263a653a2b152b132b021b03210a9b8a4b892b695b365b3b263ba53b26153412160618461b38493608354b186b963b998b364b380b3b493
private theorem box27702_12_gram78_checked : box27702_12_gram78.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram76_right = true :=
  Tree.checkToFrom_close_eq box27702_12_gram78_run (by decide +kernel)

def box27702_12_gram76 : Tree 12 := .split 14 0x8091534152b0321021b0a3b8a6b5a1b591b354b143b1ba81b041b031 3 11 (-99451071809642) box27702_12_gram77 box27702_12_gram78
private theorem box27702_12_gram76_checked : box27702_12_gram76.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram72_right = true :=
  Tree.checkToFrom_split_eq box27702_12_gram76_run box27702_12_gram76_left_eq box27702_12_gram76_right_eq box27702_12_gram77_checked box27702_12_gram78_checked

def box27702_12_gram72 : Tree 12 := .split 2 0x65b363b9 1 11 (96733468659908) box27702_12_gram73 box27702_12_gram76
private theorem box27702_12_gram72_checked : box27702_12_gram72.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram70_right = true :=
  Tree.checkToFrom_split_eq box27702_12_gram72_run box27702_12_gram72_left_eq box27702_12_gram72_right_eq box27702_12_gram73_checked box27702_12_gram76_checked

def box27702_12_gram70 : Tree 12 := .split 12 0x65b161b9549091404031a1b591b361b343b150b1b041b031 3 11 (-109372842547733) box27702_12_gram71 box27702_12_gram72
private theorem box27702_12_gram70_checked : box27702_12_gram70.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram52_right = true :=
  Tree.checkToFrom_split_eq box27702_12_gram70_run box27702_12_gram70_left_eq box27702_12_gram70_right_eq box27702_12_gram71_checked box27702_12_gram72_checked

def box27702_12_gram52 : Tree 12 := .split 2 0xa3b8ba53 1 11 (86712710491987) box27702_12_gram53 box27702_12_gram70
theorem box27702_12_gram52_checked : box27702_12_gram52.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram51_left = true :=
  Tree.checkToFrom_split_eq box27702_12_gram52_run box27702_12_gram52_left_eq box27702_12_gram52_right_eq box27702_12_gram53_checked box27702_12_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
