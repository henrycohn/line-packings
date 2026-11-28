module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box15.Bounds

/-! # Gram checks for row 27702 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram32_right.bind (run row27702Orientation.signs 2 0x43b1b041))).map Grid.toRows)
private def box27702_15_gram54_run0 : Option (Grid 12) := box27702_15_gram54_run0Rows.map Grid.ofRows
private theorem box27702_15_gram54_run0_eq : (box27702_15_gram32_right.bind (run row27702Orientation.signs 2 0x43b1b041)) = box27702_15_gram54_run0 := by decide +kernel

private theorem box27702_15_gram54_run : box27702_15_gram32_right.bind (run row27702Orientation.signs 2 0x43b1b041) = box27702_15_gram54_run0 :=
  box27702_15_gram54_run0_eq

private def box27702_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram54_run0 0 0 3 11 (-111243979969190) false).map Grid.toRows)
private def box27702_15_gram54_left : Option (Grid 12) := box27702_15_gram54_leftRows.map Grid.ofRows
private theorem box27702_15_gram54_left_eq : splitChild? row27702Orientation.signs box27702_15_gram54_run0 0 0 3 11 (-111243979969190) false = box27702_15_gram54_left := by decide +kernel

private def box27702_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram54_run0 0 0 3 11 (-111243979969190) true).map Grid.toRows)
private def box27702_15_gram54_right : Option (Grid 12) := box27702_15_gram54_rightRows.map Grid.ofRows
private theorem box27702_15_gram54_right_eq : splitChild? row27702Orientation.signs box27702_15_gram54_run0 0 0 3 11 (-111243979969190) true = box27702_15_gram54_right := by decide +kernel

private def box27702_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram54_left.bind (run row27702Orientation.signs 6 0xa3b8a6b598b365b391b3ba53))).map Grid.toRows)
private def box27702_15_gram55_run0 : Option (Grid 12) := box27702_15_gram55_run0Rows.map Grid.ofRows
private theorem box27702_15_gram55_run0_eq : (box27702_15_gram54_left.bind (run row27702Orientation.signs 6 0xa3b8a6b598b365b391b3ba53)) = box27702_15_gram55_run0 := by decide +kernel

private theorem box27702_15_gram55_run : box27702_15_gram54_left.bind (run row27702Orientation.signs 6 0xa3b8a6b598b365b391b3ba53) = box27702_15_gram55_run0 :=
  box27702_15_gram55_run0_eq

private def box27702_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram55_run0 0 0 1 11 (87837195815569) false).map Grid.toRows)
private def box27702_15_gram55_left : Option (Grid 12) := box27702_15_gram55_leftRows.map Grid.ofRows
private theorem box27702_15_gram55_left_eq : splitChild? row27702Orientation.signs box27702_15_gram55_run0 0 0 1 11 (87837195815569) false = box27702_15_gram55_left := by decide +kernel

private def box27702_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram55_run0 0 0 1 11 (87837195815569) true).map Grid.toRows)
private def box27702_15_gram55_right : Option (Grid 12) := box27702_15_gram55_rightRows.map Grid.ofRows
private theorem box27702_15_gram55_right_eq : splitChild? row27702Orientation.signs box27702_15_gram55_run0 0 0 1 11 (87837195815569) true = box27702_15_gram55_right := by decide +kernel

private def box27702_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram55_left.bind (run row27702Orientation.signs 3 0x809150b1b031))).map Grid.toRows)
private def box27702_15_gram56_run0 : Option (Grid 12) := box27702_15_gram56_run0Rows.map Grid.ofRows
private theorem box27702_15_gram56_run0_eq : (box27702_15_gram55_left.bind (run row27702Orientation.signs 3 0x809150b1b031)) = box27702_15_gram56_run0 := by decide +kernel

private theorem box27702_15_gram56_run : box27702_15_gram55_left.bind (run row27702Orientation.signs 3 0x809150b1b031) = box27702_15_gram56_run0 :=
  box27702_15_gram56_run0_eq

private def box27702_15_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram56_run0 0 0 3 11 (-121089467737215) false).map Grid.toRows)
private def box27702_15_gram56_left : Option (Grid 12) := box27702_15_gram56_leftRows.map Grid.ofRows
private theorem box27702_15_gram56_left_eq : splitChild? row27702Orientation.signs box27702_15_gram56_run0 0 0 3 11 (-121089467737215) false = box27702_15_gram56_left := by decide +kernel

private def box27702_15_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram56_run0 0 0 3 11 (-121089467737215) true).map Grid.toRows)
private def box27702_15_gram56_right : Option (Grid 12) := box27702_15_gram56_rightRows.map Grid.ofRows
private theorem box27702_15_gram56_right_eq : splitChild? row27702Orientation.signs box27702_15_gram56_run0 0 0 3 11 (-121089467737215) true = box27702_15_gram56_right := by decide +kernel

private def box27702_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram56_left.bind (run row27702Orientation.signs 27 0x3250a3b852b665b35341521054b1b490549021609140618461b384939083608386b963b998b364b391b380b3ba5343b180b150b1b031))).map Grid.toRows)
private def box27702_15_gram57_run0 : Option (Grid 12) := box27702_15_gram57_run0Rows.map Grid.ofRows
private theorem box27702_15_gram57_run0_eq : (box27702_15_gram56_left.bind (run row27702Orientation.signs 27 0x3250a3b852b665b35341521054b1b490549021609140618461b384939083608386b963b998b364b391b380b3ba5343b180b150b1b031)) = box27702_15_gram57_run0 := by decide +kernel

private theorem box27702_15_gram57_run : box27702_15_gram56_left.bind (run row27702Orientation.signs 27 0x3250a3b852b665b35341521054b1b490549021609140618461b384939083608386b963b998b364b391b380b3ba5343b180b150b1b031) = box27702_15_gram57_run0 :=
  box27702_15_gram57_run0_eq

private def box27702_15_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram57_run0 0 0 1 11 (78177058505241) false).map Grid.toRows)
private def box27702_15_gram57_left : Option (Grid 12) := box27702_15_gram57_leftRows.map Grid.ofRows
private theorem box27702_15_gram57_left_eq : splitChild? row27702Orientation.signs box27702_15_gram57_run0 0 0 1 11 (78177058505241) false = box27702_15_gram57_left := by decide +kernel

private def box27702_15_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram57_run0 0 0 1 11 (78177058505241) true).map Grid.toRows)
private def box27702_15_gram57_right : Option (Grid 12) := box27702_15_gram57_rightRows.map Grid.ofRows
private theorem box27702_15_gram57_right_eq : splitChild? row27702Orientation.signs box27702_15_gram57_run0 0 0 1 11 (78177058505241) true = box27702_15_gram57_right := by decide +kernel

private def box27702_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram57_left.bind (run row27702Orientation.signs 19 0xb062b042b24042a7b263a25352b1534152b032b021903250a4b892b6b26354b150b1b261b031))).map Grid.toRows)
private def box27702_15_gram58_run0 : Option (Grid 12) := box27702_15_gram58_run0Rows.map Grid.ofRows
private theorem box27702_15_gram58_run0_eq : (box27702_15_gram57_left.bind (run row27702Orientation.signs 19 0xb062b042b24042a7b263a25352b1534152b032b021903250a4b892b6b26354b150b1b261b031)) = box27702_15_gram58_run0 := by decide +kernel

private theorem box27702_15_gram58_run : box27702_15_gram57_left.bind (run row27702Orientation.signs 19 0xb062b042b24042a7b263a25352b1534152b032b021903250a4b892b6b26354b150b1b261b031) = box27702_15_gram58_run0 :=
  box27702_15_gram58_run0_eq

def box27702_15_gram58 : Tree 12 := .close 19 0xb062b042b24042a7b263a25352b1534152b032b021903250a4b892b6b26354b150b1b261b031
private theorem box27702_15_gram58_checked : box27702_15_gram58.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram57_left = true :=
  Tree.checkToFrom_close_eq box27702_15_gram58_run (by decide +kernel)

private def box27702_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram57_right.bind (run row27702Orientation.signs 19 0xa274a26342b032b0b26060b9a4b8b49384939083a653804360b265b143b140b1b261b041b031))).map Grid.toRows)
private def box27702_15_gram59_run0 : Option (Grid 12) := box27702_15_gram59_run0Rows.map Grid.ofRows
private theorem box27702_15_gram59_run0_eq : (box27702_15_gram57_right.bind (run row27702Orientation.signs 19 0xa274a26342b032b0b26060b9a4b8b49384939083a653804360b265b143b140b1b261b041b031)) = box27702_15_gram59_run0 := by decide +kernel

private theorem box27702_15_gram59_run : box27702_15_gram57_right.bind (run row27702Orientation.signs 19 0xa274a26342b032b0b26060b9a4b8b49384939083a653804360b265b143b140b1b261b041b031) = box27702_15_gram59_run0 :=
  box27702_15_gram59_run0_eq

def box27702_15_gram59 : Tree 12 := .close 19 0xa274a26342b032b0b26060b9a4b8b49384939083a653804360b265b143b140b1b261b041b031
private theorem box27702_15_gram59_checked : box27702_15_gram59.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram57_right = true :=
  Tree.checkToFrom_close_eq box27702_15_gram59_run (by decide +kernel)

def box27702_15_gram57 : Tree 12 := .split 27 0x3250a3b852b665b35341521054b1b490549021609140618461b384939083608386b963b998b364b391b380b3ba5343b180b150b1b031 1 11 (78177058505241) box27702_15_gram58 box27702_15_gram59
private theorem box27702_15_gram57_checked : box27702_15_gram57.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram56_left = true :=
  Tree.checkToFrom_split_eq box27702_15_gram57_run box27702_15_gram57_left_eq box27702_15_gram57_right_eq box27702_15_gram58_checked box27702_15_gram59_checked

private def box27702_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram56_right.bind (run row27702Orientation.signs 8 0x549061b39083809186b963b998b391b3))).map Grid.toRows)
private def box27702_15_gram60_run0 : Option (Grid 12) := box27702_15_gram60_run0Rows.map Grid.ofRows
private theorem box27702_15_gram60_run0_eq : (box27702_15_gram56_right.bind (run row27702Orientation.signs 8 0x549061b39083809186b963b998b391b3)) = box27702_15_gram60_run0 := by decide +kernel

private theorem box27702_15_gram60_run : box27702_15_gram56_right.bind (run row27702Orientation.signs 8 0x549061b39083809186b963b998b391b3) = box27702_15_gram60_run0 :=
  box27702_15_gram60_run0_eq

private def box27702_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram60_run0 0 0 1 11 (78177058505241) false).map Grid.toRows)
private def box27702_15_gram60_left : Option (Grid 12) := box27702_15_gram60_leftRows.map Grid.ofRows
private theorem box27702_15_gram60_left_eq : splitChild? row27702Orientation.signs box27702_15_gram60_run0 0 0 1 11 (78177058505241) false = box27702_15_gram60_left := by decide +kernel

private def box27702_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram60_run0 0 0 1 11 (78177058505241) true).map Grid.toRows)
private def box27702_15_gram60_right : Option (Grid 12) := box27702_15_gram60_rightRows.map Grid.ofRows
private theorem box27702_15_gram60_right_eq : splitChild? row27702Orientation.signs box27702_15_gram60_run0 0 0 1 11 (78177058505241) true = box27702_15_gram60_right := by decide +kernel

private def box27702_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram60_left.bind (run row27702Orientation.signs 18 0x92b6b261216090836083a9535341403152b0b490618464b380b3849384b154b143b1b031))).map Grid.toRows)
private def box27702_15_gram61_run0 : Option (Grid 12) := box27702_15_gram61_run0Rows.map Grid.ofRows
private theorem box27702_15_gram61_run0_eq : (box27702_15_gram60_left.bind (run row27702Orientation.signs 18 0x92b6b261216090836083a9535341403152b0b490618464b380b3849384b154b143b1b031)) = box27702_15_gram61_run0 := by decide +kernel

private theorem box27702_15_gram61_run : box27702_15_gram60_left.bind (run row27702Orientation.signs 18 0x92b6b261216090836083a9535341403152b0b490618464b380b3849384b154b143b1b031) = box27702_15_gram61_run0 :=
  box27702_15_gram61_run0_eq

private def box27702_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram61_run0 0 0 3 11 (-116166723853203) false).map Grid.toRows)
private def box27702_15_gram61_left : Option (Grid 12) := box27702_15_gram61_leftRows.map Grid.ofRows
private theorem box27702_15_gram61_left_eq : splitChild? row27702Orientation.signs box27702_15_gram61_run0 0 0 3 11 (-116166723853203) false = box27702_15_gram61_left := by decide +kernel

private def box27702_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram61_run0 0 0 3 11 (-116166723853203) true).map Grid.toRows)
private def box27702_15_gram61_right : Option (Grid 12) := box27702_15_gram61_rightRows.map Grid.ofRows
private theorem box27702_15_gram61_right_eq : splitChild? row27702Orientation.signs box27702_15_gram61_run0 0 0 3 11 (-116166723853203) true = box27702_15_gram61_right := by decide +kernel

private def box27702_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram61_left.bind (run row27702Orientation.signs 32 0x42a7a274a26342b032b0b490a4b842a7a29584939083b2635263ba53a653b2615261b490325063b9a9b8a4b8a3b852b698b395b365b361b380b38493ba5343b150b1b031))).map Grid.toRows)
private def box27702_15_gram62_run0 : Option (Grid 12) := box27702_15_gram62_run0Rows.map Grid.ofRows
private theorem box27702_15_gram62_run0_eq : (box27702_15_gram61_left.bind (run row27702Orientation.signs 32 0x42a7a274a26342b032b0b490a4b842a7a29584939083b2635263ba53a653b2615261b490325063b9a9b8a4b8a3b852b698b395b365b361b380b38493ba5343b150b1b031)) = box27702_15_gram62_run0 := by decide +kernel

private def box27702_15_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram62_run0.bind (run row27702Orientation.signs 2 0x42a7a274))).map Grid.toRows)
private def box27702_15_gram62_run32 : Option (Grid 12) := box27702_15_gram62_run32Rows.map Grid.ofRows
private theorem box27702_15_gram62_run32_eq : (box27702_15_gram62_run0.bind (run row27702Orientation.signs 2 0x42a7a274)) = box27702_15_gram62_run32 := by decide +kernel

private theorem box27702_15_gram62_run : box27702_15_gram61_left.bind (run row27702Orientation.signs 34 0x42a7a274a26342b032b0b490a4b842a7a29584939083b2635263ba53a653b2615261b490325063b9a9b8a4b8a3b852b698b395b365b361b380b38493ba5343b150b1b031) = box27702_15_gram62_run32 :=
  run_from_eq row27702Orientation.signs 32 2 0x42a7a274a26342b032b0b490a4b842a7a29584939083b2635263ba53a653b2615261b490325063b9a9b8a4b8a3b852b698b395b365b361b380b38493ba5343b150b1b031 box27702_15_gram62_run0_eq (box27702_15_gram62_run32_eq)

def box27702_15_gram62 : Tree 12 := .close 34 0x42a7a274a26342b032b0b490a4b842a7a29584939083b2635263ba53a653b2615261b490325063b9a9b8a4b8a3b852b698b395b365b361b380b38493ba5343b150b1b031
private theorem box27702_15_gram62_checked : box27702_15_gram62.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram61_left = true :=
  Tree.checkToFrom_close_eq box27702_15_gram62_run (by decide +kernel)

private def box27702_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram61_right.bind (run row27702Orientation.signs 30 0xa274a472a2b1b26142b021b0b490a4b842a7a1b561b384939083ba53a2b1b26121b0b49063b9a4b8a3b8a1b561b598b365b361b380b3ba5353b1b031))).map Grid.toRows)
private def box27702_15_gram63_run0 : Option (Grid 12) := box27702_15_gram63_run0Rows.map Grid.ofRows
private theorem box27702_15_gram63_run0_eq : (box27702_15_gram61_right.bind (run row27702Orientation.signs 30 0xa274a472a2b1b26142b021b0b490a4b842a7a1b561b384939083ba53a2b1b26121b0b49063b9a4b8a3b8a1b561b598b365b361b380b3ba5353b1b031)) = box27702_15_gram63_run0 := by decide +kernel

private theorem box27702_15_gram63_run : box27702_15_gram61_right.bind (run row27702Orientation.signs 30 0xa274a472a2b1b26142b021b0b490a4b842a7a1b561b384939083ba53a2b1b26121b0b49063b9a4b8a3b8a1b561b598b365b361b380b3ba5353b1b031) = box27702_15_gram63_run0 :=
  box27702_15_gram63_run0_eq

def box27702_15_gram63 : Tree 12 := .close 30 0xa274a472a2b1b26142b021b0b490a4b842a7a1b561b384939083ba53a2b1b26121b0b49063b9a4b8a3b8a1b561b598b365b361b380b3ba5353b1b031
private theorem box27702_15_gram63_checked : box27702_15_gram63.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram61_right = true :=
  Tree.checkToFrom_close_eq box27702_15_gram63_run (by decide +kernel)

def box27702_15_gram61 : Tree 12 := .split 18 0x92b6b261216090836083a9535341403152b0b490618464b380b3849384b154b143b1b031 3 11 (-116166723853203) box27702_15_gram62 box27702_15_gram63
private theorem box27702_15_gram61_checked : box27702_15_gram61.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram60_left = true :=
  Tree.checkToFrom_split_eq box27702_15_gram61_run box27702_15_gram61_left_eq box27702_15_gram61_right_eq box27702_15_gram62_checked box27702_15_gram63_checked

private def box27702_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram60_right.bind (run row27702Orientation.signs 32 0x42a7a263a653534142b032b0a4b8b263ba5354b1b2615341b4902160325052b665b39083608354b153415210618464b380b3b493849354b143b150b140b1b041b031))).map Grid.toRows)
private def box27702_15_gram64_run0 : Option (Grid 12) := box27702_15_gram64_run0Rows.map Grid.ofRows
private theorem box27702_15_gram64_run0_eq : (box27702_15_gram60_right.bind (run row27702Orientation.signs 32 0x42a7a263a653534142b032b0a4b8b263ba5354b1b2615341b4902160325052b665b39083608354b153415210618464b380b3b493849354b143b150b140b1b041b031)) = box27702_15_gram64_run0 := by decide +kernel

private def box27702_15_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram64_run0.bind (run row27702Orientation.signs 1 0x42a7))).map Grid.toRows)
private def box27702_15_gram64_run32 : Option (Grid 12) := box27702_15_gram64_run32Rows.map Grid.ofRows
private theorem box27702_15_gram64_run32_eq : (box27702_15_gram64_run0.bind (run row27702Orientation.signs 1 0x42a7)) = box27702_15_gram64_run32 := by decide +kernel

private theorem box27702_15_gram64_run : box27702_15_gram60_right.bind (run row27702Orientation.signs 33 0x42a7a263a653534142b032b0a4b8b263ba5354b1b2615341b4902160325052b665b39083608354b153415210618464b380b3b493849354b143b150b140b1b041b031) = box27702_15_gram64_run32 :=
  run_from_eq row27702Orientation.signs 32 1 0x42a7a263a653534142b032b0a4b8b263ba5354b1b2615341b4902160325052b665b39083608354b153415210618464b380b3b493849354b143b150b140b1b041b031 box27702_15_gram64_run0_eq (box27702_15_gram64_run32_eq)

def box27702_15_gram64 : Tree 12 := .close 33 0x42a7a263a653534142b032b0a4b8b263ba5354b1b2615341b4902160325052b665b39083608354b153415210618464b380b3b493849354b143b150b140b1b041b031
private theorem box27702_15_gram64_checked : box27702_15_gram64.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram60_right = true :=
  Tree.checkToFrom_close_eq box27702_15_gram64_run (by decide +kernel)

def box27702_15_gram60 : Tree 12 := .split 8 0x549061b39083809186b963b998b391b3 1 11 (78177058505241) box27702_15_gram61 box27702_15_gram64
private theorem box27702_15_gram60_checked : box27702_15_gram60.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram56_right = true :=
  Tree.checkToFrom_split_eq box27702_15_gram60_run box27702_15_gram60_left_eq box27702_15_gram60_right_eq box27702_15_gram61_checked box27702_15_gram64_checked

def box27702_15_gram56 : Tree 12 := .split 3 0x809150b1b031 3 11 (-121089467737215) box27702_15_gram57 box27702_15_gram60
private theorem box27702_15_gram56_checked : box27702_15_gram56.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram55_left = true :=
  Tree.checkToFrom_split_eq box27702_15_gram56_run box27702_15_gram56_left_eq box27702_15_gram56_right_eq box27702_15_gram57_checked box27702_15_gram60_checked

private def box27702_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram55_right.bind (run row27702Orientation.signs 20 0x42a7a253534154b052b042b032b0b260b31060b9a4b8b4938493904360b243b150b140b1b041b031))).map Grid.toRows)
private def box27702_15_gram65_run0 : Option (Grid 12) := box27702_15_gram65_run0Rows.map Grid.ofRows
private theorem box27702_15_gram65_run0_eq : (box27702_15_gram55_right.bind (run row27702Orientation.signs 20 0x42a7a253534154b052b042b032b0b260b31060b9a4b8b4938493904360b243b150b140b1b041b031)) = box27702_15_gram65_run0 := by decide +kernel

private theorem box27702_15_gram65_run : box27702_15_gram55_right.bind (run row27702Orientation.signs 20 0x42a7a253534154b052b042b032b0b260b31060b9a4b8b4938493904360b243b150b140b1b041b031) = box27702_15_gram65_run0 :=
  box27702_15_gram65_run0_eq

def box27702_15_gram65 : Tree 12 := .close 20 0x42a7a253534154b052b042b032b0b260b31060b9a4b8b4938493904360b243b150b140b1b041b031
private theorem box27702_15_gram65_checked : box27702_15_gram65.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram55_right = true :=
  Tree.checkToFrom_close_eq box27702_15_gram65_run (by decide +kernel)

def box27702_15_gram55 : Tree 12 := .split 6 0xa3b8a6b598b365b391b3ba53 1 11 (87837195815569) box27702_15_gram56 box27702_15_gram65
private theorem box27702_15_gram55_checked : box27702_15_gram55.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram54_left = true :=
  Tree.checkToFrom_split_eq box27702_15_gram55_run box27702_15_gram55_left_eq box27702_15_gram55_right_eq box27702_15_gram56_checked box27702_15_gram65_checked

private def box27702_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram54_right.bind (run row27702Orientation.signs 6 0x618461b3849363b998b364b3))).map Grid.toRows)
private def box27702_15_gram66_run0 : Option (Grid 12) := box27702_15_gram66_run0Rows.map Grid.ofRows
private theorem box27702_15_gram66_run0_eq : (box27702_15_gram54_right.bind (run row27702Orientation.signs 6 0x618461b3849363b998b364b3)) = box27702_15_gram66_run0 := by decide +kernel

private theorem box27702_15_gram66_run : box27702_15_gram54_right.bind (run row27702Orientation.signs 6 0x618461b3849363b998b364b3) = box27702_15_gram66_run0 :=
  box27702_15_gram66_run0_eq

private def box27702_15_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram66_run0 0 0 1 11 (87837195815569) false).map Grid.toRows)
private def box27702_15_gram66_left : Option (Grid 12) := box27702_15_gram66_leftRows.map Grid.ofRows
private theorem box27702_15_gram66_left_eq : splitChild? row27702Orientation.signs box27702_15_gram66_run0 0 0 1 11 (87837195815569) false = box27702_15_gram66_left := by decide +kernel

private def box27702_15_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram66_run0 0 0 1 11 (87837195815569) true).map Grid.toRows)
private def box27702_15_gram66_right : Option (Grid 12) := box27702_15_gram66_rightRows.map Grid.ofRows
private theorem box27702_15_gram66_right_eq : splitChild? row27702Orientation.signs box27702_15_gram66_run0 0 0 1 11 (87837195815569) true = box27702_15_gram66_right := by decide +kernel

private def box27702_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram66_left.bind (run row27702Orientation.signs 1 0x65b1))).map Grid.toRows)
private def box27702_15_gram67_run0 : Option (Grid 12) := box27702_15_gram67_run0Rows.map Grid.ofRows
private theorem box27702_15_gram67_run0_eq : (box27702_15_gram66_left.bind (run row27702Orientation.signs 1 0x65b1)) = box27702_15_gram67_run0 := by decide +kernel

private theorem box27702_15_gram67_run : box27702_15_gram66_left.bind (run row27702Orientation.signs 1 0x65b1) = box27702_15_gram67_run0 :=
  box27702_15_gram67_run0_eq

private def box27702_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram67_run0 0 0 3 11 (-101398492201165) false).map Grid.toRows)
private def box27702_15_gram67_left : Option (Grid 12) := box27702_15_gram67_leftRows.map Grid.ofRows
private theorem box27702_15_gram67_left_eq : splitChild? row27702Orientation.signs box27702_15_gram67_run0 0 0 3 11 (-101398492201165) false = box27702_15_gram67_left := by decide +kernel

private def box27702_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram67_run0 0 0 3 11 (-101398492201165) true).map Grid.toRows)
private def box27702_15_gram67_right : Option (Grid 12) := box27702_15_gram67_rightRows.map Grid.ofRows
private theorem box27702_15_gram67_right_eq : splitChild? row27702Orientation.signs box27702_15_gram67_run0 0 0 3 11 (-101398492201165) true = box27702_15_gram67_right := by decide +kernel

private def box27702_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram67_left.bind (run row27702Orientation.signs 9 0x856386b361b363b9a3b8a6b598b365b3ba53))).map Grid.toRows)
private def box27702_15_gram68_run0 : Option (Grid 12) := box27702_15_gram68_run0Rows.map Grid.ofRows
private theorem box27702_15_gram68_run0_eq : (box27702_15_gram67_left.bind (run row27702Orientation.signs 9 0x856386b361b363b9a3b8a6b598b365b3ba53)) = box27702_15_gram68_run0 := by decide +kernel

private theorem box27702_15_gram68_run : box27702_15_gram67_left.bind (run row27702Orientation.signs 9 0x856386b361b363b9a3b8a6b598b365b3ba53) = box27702_15_gram68_run0 :=
  box27702_15_gram68_run0_eq

private def box27702_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram68_run0 0 0 1 11 (78177058505241) false).map Grid.toRows)
private def box27702_15_gram68_left : Option (Grid 12) := box27702_15_gram68_leftRows.map Grid.ofRows
private theorem box27702_15_gram68_left_eq : splitChild? row27702Orientation.signs box27702_15_gram68_run0 0 0 1 11 (78177058505241) false = box27702_15_gram68_left := by decide +kernel

private def box27702_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram68_run0 0 0 1 11 (78177058505241) true).map Grid.toRows)
private def box27702_15_gram68_right : Option (Grid 12) := box27702_15_gram68_rightRows.map Grid.ofRows
private theorem box27702_15_gram68_right_eq : splitChild? row27702Orientation.signs box27702_15_gram68_run0 0 0 1 11 (78177058505241) true = box27702_15_gram68_right := by decide +kernel

private def box27702_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram68_left.bind (run row27702Orientation.signs 32 0xa972974242b1924142b021b0b240a9b842a7ba53a25353b152b1b2613261534121b03210a4b854b1b26152b021b05490ba8591b361b3908385b180b1b26121b091b861b8618481b3849384b143b150b1b031))).map Grid.toRows)
private def box27702_15_gram69_run0 : Option (Grid 12) := box27702_15_gram69_run0Rows.map Grid.ofRows
private theorem box27702_15_gram69_run0_eq : (box27702_15_gram68_left.bind (run row27702Orientation.signs 32 0xa972974242b1924142b021b0b240a9b842a7ba53a25353b152b1b2613261534121b03210a4b854b1b26152b021b05490ba8591b361b3908385b180b1b26121b091b861b8618481b3849384b143b150b1b031)) = box27702_15_gram69_run0 := by decide +kernel

private def box27702_15_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram69_run0.bind (run row27702Orientation.signs 9 0xa972974242b1924142b021b0b240a9b842a7))).map Grid.toRows)
private def box27702_15_gram69_run32 : Option (Grid 12) := box27702_15_gram69_run32Rows.map Grid.ofRows
private theorem box27702_15_gram69_run32_eq : (box27702_15_gram69_run0.bind (run row27702Orientation.signs 9 0xa972974242b1924142b021b0b240a9b842a7)) = box27702_15_gram69_run32 := by decide +kernel

private theorem box27702_15_gram69_run : box27702_15_gram68_left.bind (run row27702Orientation.signs 41 0xa972974242b1924142b021b0b240a9b842a7ba53a25353b152b1b2613261534121b03210a4b854b1b26152b021b05490ba8591b361b3908385b180b1b26121b091b861b8618481b3849384b143b150b1b031) = box27702_15_gram69_run32 :=
  run_from_eq row27702Orientation.signs 32 9 0xa972974242b1924142b021b0b240a9b842a7ba53a25353b152b1b2613261534121b03210a4b854b1b26152b021b05490ba8591b361b3908385b180b1b26121b091b861b8618481b3849384b143b150b1b031 box27702_15_gram69_run0_eq (box27702_15_gram69_run32_eq)

def box27702_15_gram69 : Tree 12 := .close 41 0xa972974242b1924142b021b0b240a9b842a7ba53a25353b152b1b2613261534121b03210a4b854b1b26152b021b05490ba8591b361b3908385b180b1b26121b091b861b8618481b3849384b143b150b1b031
private theorem box27702_15_gram69_checked : box27702_15_gram69.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram68_left = true :=
  Tree.checkToFrom_close_eq box27702_15_gram69_run (by decide +kernel)

private def box27702_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram68_right.bind (run row27702Orientation.signs 32 0xb26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b261534121b054b1b0315410618464b361b3849384b143b150b1b041b031))).map Grid.toRows)
private def box27702_15_gram70_run0 : Option (Grid 12) := box27702_15_gram70_run0Rows.map Grid.ofRows
private theorem box27702_15_gram70_run0_eq : (box27702_15_gram68_right.bind (run row27702Orientation.signs 32 0xb26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b261534121b054b1b0315410618464b361b3849384b143b150b1b041b031)) = box27702_15_gram70_run0 := by decide +kernel

private def box27702_15_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram70_run0.bind (run row27702Orientation.signs 1 0xb261))).map Grid.toRows)
private def box27702_15_gram70_run32 : Option (Grid 12) := box27702_15_gram70_run32Rows.map Grid.ofRows
private theorem box27702_15_gram70_run32_eq : (box27702_15_gram70_run0.bind (run row27702Orientation.signs 1 0xb261)) = box27702_15_gram70_run32 := by decide +kernel

private theorem box27702_15_gram70_run : box27702_15_gram68_right.bind (run row27702Orientation.signs 33 0xb26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b261534121b054b1b0315410618464b361b3849384b143b150b1b041b031) = box27702_15_gram70_run32 :=
  run_from_eq row27702Orientation.signs 32 1 0xb26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b261534121b054b1b0315410618464b361b3849384b143b150b1b041b031 box27702_15_gram70_run0_eq (box27702_15_gram70_run32_eq)

private def box27702_15_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram70_run32 0 0 3 11 (-106321236085178) false).map Grid.toRows)
private def box27702_15_gram70_left : Option (Grid 12) := box27702_15_gram70_leftRows.map Grid.ofRows
private theorem box27702_15_gram70_left_eq : splitChild? row27702Orientation.signs box27702_15_gram70_run32 0 0 3 11 (-106321236085178) false = box27702_15_gram70_left := by decide +kernel

private def box27702_15_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram70_run32 0 0 3 11 (-106321236085178) true).map Grid.toRows)
private def box27702_15_gram70_right : Option (Grid 12) := box27702_15_gram70_rightRows.map Grid.ofRows
private theorem box27702_15_gram70_right_eq : splitChild? row27702Orientation.signs box27702_15_gram70_run32 0 0 3 11 (-106321236085178) true = box27702_15_gram70_right := by decide +kernel

private def box27702_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram70_left.bind (run row27702Orientation.signs 22 0xb42042a7b263a263a653a25352b132b0321052b021b0a4b8a3b865b3b493b263ba5343b1b261b03121b03210))).map Grid.toRows)
private def box27702_15_gram71_run0 : Option (Grid 12) := box27702_15_gram71_run0Rows.map Grid.ofRows
private theorem box27702_15_gram71_run0_eq : (box27702_15_gram70_left.bind (run row27702Orientation.signs 22 0xb42042a7b263a263a653a25352b132b0321052b021b0a4b8a3b865b3b493b263ba5343b1b261b03121b03210)) = box27702_15_gram71_run0 := by decide +kernel

private theorem box27702_15_gram71_run : box27702_15_gram70_left.bind (run row27702Orientation.signs 22 0xb42042a7b263a263a653a25352b132b0321052b021b0a4b8a3b865b3b493b263ba5343b1b261b03121b03210) = box27702_15_gram71_run0 :=
  box27702_15_gram71_run0_eq

def box27702_15_gram71 : Tree 12 := .close 22 0xb42042a7b263a263a653a25352b132b0321052b021b0a4b8a3b865b3b493b263ba5343b1b261b03121b03210
private theorem box27702_15_gram71_checked : box27702_15_gram71.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram70_left = true :=
  Tree.checkToFrom_close_eq box27702_15_gram71_run (by decide +kernel)

private def box27702_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram70_right.bind (run row27702Orientation.signs 16 0xb42042a7a263a653a2b132b021b063b9a4b8a1b565b3b263ba5353b1b0313210))).map Grid.toRows)
private def box27702_15_gram72_run0 : Option (Grid 12) := box27702_15_gram72_run0Rows.map Grid.ofRows
private theorem box27702_15_gram72_run0_eq : (box27702_15_gram70_right.bind (run row27702Orientation.signs 16 0xb42042a7a263a653a2b132b021b063b9a4b8a1b565b3b263ba5353b1b0313210)) = box27702_15_gram72_run0 := by decide +kernel

private theorem box27702_15_gram72_run : box27702_15_gram70_right.bind (run row27702Orientation.signs 16 0xb42042a7a263a653a2b132b021b063b9a4b8a1b565b3b263ba5353b1b0313210) = box27702_15_gram72_run0 :=
  box27702_15_gram72_run0_eq

def box27702_15_gram72 : Tree 12 := .close 16 0xb42042a7a263a653a2b132b021b063b9a4b8a1b565b3b263ba5353b1b0313210
private theorem box27702_15_gram72_checked : box27702_15_gram72.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram70_right = true :=
  Tree.checkToFrom_close_eq box27702_15_gram72_run (by decide +kernel)

def box27702_15_gram70 : Tree 12 := .split 33 0xb26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b261534121b054b1b0315410618464b361b3849384b143b150b1b041b031 3 11 (-106321236085178) box27702_15_gram71 box27702_15_gram72
private theorem box27702_15_gram70_checked : box27702_15_gram70.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram68_right = true :=
  Tree.checkToFrom_split_eq box27702_15_gram70_run box27702_15_gram70_left_eq box27702_15_gram70_right_eq box27702_15_gram71_checked box27702_15_gram72_checked

def box27702_15_gram68 : Tree 12 := .split 9 0x856386b361b363b9a3b8a6b598b365b3ba53 1 11 (78177058505241) box27702_15_gram69 box27702_15_gram70
private theorem box27702_15_gram68_checked : box27702_15_gram68.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram67_left = true :=
  Tree.checkToFrom_split_eq box27702_15_gram68_run box27702_15_gram68_left_eq box27702_15_gram68_right_eq box27702_15_gram69_checked box27702_15_gram70_checked

private def box27702_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram67_right.bind (run row27702Orientation.signs 24 0x21b0b2633261321021b0b2633261321052b021b0b26121b091b661b3823061b886b363b9618498b364b381b350b1b031))).map Grid.toRows)
private def box27702_15_gram73_run0 : Option (Grid 12) := box27702_15_gram73_run0Rows.map Grid.ofRows
private theorem box27702_15_gram73_run0_eq : (box27702_15_gram67_right.bind (run row27702Orientation.signs 24 0x21b0b2633261321021b0b2633261321052b021b0b26121b091b661b3823061b886b363b9618498b364b381b350b1b031)) = box27702_15_gram73_run0 := by decide +kernel

private theorem box27702_15_gram73_run : box27702_15_gram67_right.bind (run row27702Orientation.signs 24 0x21b0b2633261321021b0b2633261321052b021b0b26121b091b661b3823061b886b363b9618498b364b381b350b1b031) = box27702_15_gram73_run0 :=
  box27702_15_gram73_run0_eq

private def box27702_15_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram73_run0 0 0 1 11 (78177058505241) false).map Grid.toRows)
private def box27702_15_gram73_left : Option (Grid 12) := box27702_15_gram73_leftRows.map Grid.ofRows
private theorem box27702_15_gram73_left_eq : splitChild? row27702Orientation.signs box27702_15_gram73_run0 0 0 1 11 (78177058505241) false = box27702_15_gram73_left := by decide +kernel

private def box27702_15_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram73_run0 0 0 1 11 (78177058505241) true).map Grid.toRows)
private def box27702_15_gram73_right : Option (Grid 12) := box27702_15_gram73_rightRows.map Grid.ofRows
private theorem box27702_15_gram73_right_eq : splitChild? row27702Orientation.signs box27702_15_gram73_run0 0 0 1 11 (78177058505241) true = box27702_15_gram73_right := by decide +kernel

private def box27702_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram73_left.bind (run row27702Orientation.signs 32 0xa972974242b1b2419241b42121303210a9b842a7a2959283ba5352b142b1b2618261326121b03210a9b8a4b8a3b895b391b381b361b38493b263ba5384b153b143b132b1b031))).map Grid.toRows)
private def box27702_15_gram74_run0 : Option (Grid 12) := box27702_15_gram74_run0Rows.map Grid.ofRows
private theorem box27702_15_gram74_run0_eq : (box27702_15_gram73_left.bind (run row27702Orientation.signs 32 0xa972974242b1b2419241b42121303210a9b842a7a2959283ba5352b142b1b2618261326121b03210a9b8a4b8a3b895b391b381b361b38493b263ba5384b153b143b132b1b031)) = box27702_15_gram74_run0 := by decide +kernel

private def box27702_15_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram74_run0.bind (run row27702Orientation.signs 3 0xa972974242b1))).map Grid.toRows)
private def box27702_15_gram74_run32 : Option (Grid 12) := box27702_15_gram74_run32Rows.map Grid.ofRows
private theorem box27702_15_gram74_run32_eq : (box27702_15_gram74_run0.bind (run row27702Orientation.signs 3 0xa972974242b1)) = box27702_15_gram74_run32 := by decide +kernel

private theorem box27702_15_gram74_run : box27702_15_gram73_left.bind (run row27702Orientation.signs 35 0xa972974242b1b2419241b42121303210a9b842a7a2959283ba5352b142b1b2618261326121b03210a9b8a4b8a3b895b391b381b361b38493b263ba5384b153b143b132b1b031) = box27702_15_gram74_run32 :=
  run_from_eq row27702Orientation.signs 32 3 0xa972974242b1b2419241b42121303210a9b842a7a2959283ba5352b142b1b2618261326121b03210a9b8a4b8a3b895b391b381b361b38493b263ba5384b153b143b132b1b031 box27702_15_gram74_run0_eq (box27702_15_gram74_run32_eq)

def box27702_15_gram74 : Tree 12 := .close 35 0xa972974242b1b2419241b42121303210a9b842a7a2959283ba5352b142b1b2618261326121b03210a9b8a4b8a3b895b391b381b361b38493b263ba5384b153b143b132b1b031
private theorem box27702_15_gram74_checked : box27702_15_gram74.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram73_left = true :=
  Tree.checkToFrom_close_eq box27702_15_gram74_run (by decide +kernel)

private def box27702_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram73_right.bind (run row27702Orientation.signs 32 0xb962b240924042a7a295a27440b2a972a47292419740a4b842a7a295849370629742764252b1b26192414031432121b03210a9b842a7a295ba8585b152b16481b261924142b021b042a7a295856381639053605352b1b26121b0a9b8a4b892b695b365b391b361b38493b263ba5384b153b143b150b13261b0313210))).map Grid.toRows)
private def box27702_15_gram75_run0 : Option (Grid 12) := box27702_15_gram75_run0Rows.map Grid.ofRows
private theorem box27702_15_gram75_run0_eq : (box27702_15_gram73_right.bind (run row27702Orientation.signs 32 0xb962b240924042a7a295a27440b2a972a47292419740a4b842a7a295849370629742764252b1b26192414031432121b03210a9b842a7a295ba8585b152b16481b261924142b021b042a7a295856381639053605352b1b26121b0a9b8a4b892b695b365b391b361b38493b263ba5384b153b143b150b13261b0313210)) = box27702_15_gram75_run0 := by decide +kernel

private def box27702_15_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram75_run0.bind (run row27702Orientation.signs 30 0xb962b240924042a7a295a27440b2a972a47292419740a4b842a7a295849370629742764252b1b26192414031432121b03210a9b842a7a295ba8585b1))).map Grid.toRows)
private def box27702_15_gram75_run32 : Option (Grid 12) := box27702_15_gram75_run32Rows.map Grid.ofRows
private theorem box27702_15_gram75_run32_eq : (box27702_15_gram75_run0.bind (run row27702Orientation.signs 30 0xb962b240924042a7a295a27440b2a972a47292419740a4b842a7a295849370629742764252b1b26192414031432121b03210a9b842a7a295ba8585b1)) = box27702_15_gram75_run32 := by decide +kernel

private theorem box27702_15_gram75_run : box27702_15_gram73_right.bind (run row27702Orientation.signs 62 0xb962b240924042a7a295a27440b2a972a47292419740a4b842a7a295849370629742764252b1b26192414031432121b03210a9b842a7a295ba8585b152b16481b261924142b021b042a7a295856381639053605352b1b26121b0a9b8a4b892b695b365b391b361b38493b263ba5384b153b143b150b13261b0313210) = box27702_15_gram75_run32 :=
  run_from_eq row27702Orientation.signs 32 30 0xb962b240924042a7a295a27440b2a972a47292419740a4b842a7a295849370629742764252b1b26192414031432121b03210a9b842a7a295ba8585b152b16481b261924142b021b042a7a295856381639053605352b1b26121b0a9b8a4b892b695b365b391b361b38493b263ba5384b153b143b150b13261b0313210 box27702_15_gram75_run0_eq (box27702_15_gram75_run32_eq)

def box27702_15_gram75 : Tree 12 := .close 62 0xb962b240924042a7a295a27440b2a972a47292419740a4b842a7a295849370629742764252b1b26192414031432121b03210a9b842a7a295ba8585b152b16481b261924142b021b042a7a295856381639053605352b1b26121b0a9b8a4b892b695b365b391b361b38493b263ba5384b153b143b150b13261b0313210
private theorem box27702_15_gram75_checked : box27702_15_gram75.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram73_right = true :=
  Tree.checkToFrom_close_eq box27702_15_gram75_run (by decide +kernel)

def box27702_15_gram73 : Tree 12 := .split 24 0x21b0b2633261321021b0b2633261321052b021b0b26121b091b661b3823061b886b363b9618498b364b381b350b1b031 1 11 (78177058505241) box27702_15_gram74 box27702_15_gram75
private theorem box27702_15_gram73_checked : box27702_15_gram73.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram67_right = true :=
  Tree.checkToFrom_split_eq box27702_15_gram73_run box27702_15_gram73_left_eq box27702_15_gram73_right_eq box27702_15_gram74_checked box27702_15_gram75_checked

def box27702_15_gram67 : Tree 12 := .split 1 0x65b1 3 11 (-101398492201165) box27702_15_gram68 box27702_15_gram73
private theorem box27702_15_gram67_checked : box27702_15_gram67.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram66_left = true :=
  Tree.checkToFrom_split_eq box27702_15_gram67_run box27702_15_gram67_left_eq box27702_15_gram67_right_eq box27702_15_gram68_checked box27702_15_gram73_checked

private def box27702_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram66_right.bind (run row27702Orientation.signs 8 0xa6b565b365b184b143b150b1b041b031))).map Grid.toRows)
private def box27702_15_gram76_run0 : Option (Grid 12) := box27702_15_gram76_run0Rows.map Grid.ofRows
private theorem box27702_15_gram76_run0_eq : (box27702_15_gram66_right.bind (run row27702Orientation.signs 8 0xa6b565b365b184b143b150b1b041b031)) = box27702_15_gram76_run0 := by decide +kernel

private theorem box27702_15_gram76_run : box27702_15_gram66_right.bind (run row27702Orientation.signs 8 0xa6b565b365b184b143b150b1b041b031) = box27702_15_gram76_run0 :=
  box27702_15_gram76_run0_eq

private def box27702_15_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram76_run0 0 0 3 11 (-101398492201165) false).map Grid.toRows)
private def box27702_15_gram76_left : Option (Grid 12) := box27702_15_gram76_leftRows.map Grid.ofRows
private theorem box27702_15_gram76_left_eq : splitChild? row27702Orientation.signs box27702_15_gram76_run0 0 0 3 11 (-101398492201165) false = box27702_15_gram76_left := by decide +kernel

private def box27702_15_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram76_run0 0 0 3 11 (-101398492201165) true).map Grid.toRows)
private def box27702_15_gram76_right : Option (Grid 12) := box27702_15_gram76_rightRows.map Grid.ofRows
private theorem box27702_15_gram76_right_eq : splitChild? row27702Orientation.signs box27702_15_gram76_run0 0 0 3 11 (-101398492201165) true = box27702_15_gram76_right := by decide +kernel

private def box27702_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram76_left.bind (run row27702Orientation.signs 32 0xb25152b021b0b24052a9a9b852a742a7a274ba63a26340b2a472a63242a7a274a263a672a472764292b042b032b0759042a7a274b263a263a47270629742764242b032b042a792b6b263a263a2b132b021b0b26332b032109083b26321b03210b263a65321603210a4b895b365b36083ba5380916481b26153412160914081b4618464b361b38493608354b18091541086b963b9a3b8a1b598b391b380b3b493ba5343b150b1b031))).map Grid.toRows)
private def box27702_15_gram77_run0 : Option (Grid 12) := box27702_15_gram77_run0Rows.map Grid.ofRows
private theorem box27702_15_gram77_run0_eq : (box27702_15_gram76_left.bind (run row27702Orientation.signs 32 0xb25152b021b0b24052a9a9b852a742a7a274ba63a26340b2a472a63242a7a274a263a672a472764292b042b032b0759042a7a274b263a263a47270629742764242b032b042a792b6b263a263a2b132b021b0b26332b032109083b26321b03210b263a65321603210a4b895b365b36083ba5380916481b26153412160914081b4618464b361b38493608354b18091541086b963b9a3b8a1b598b391b380b3b493ba5343b150b1b031)) = box27702_15_gram77_run0 := by decide +kernel

private def box27702_15_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram77_run0.bind (run row27702Orientation.signs 32 0xb25152b021b0b24052a9a9b852a742a7a274ba63a26340b2a472a63242a7a274a263a672a472764292b042b032b0759042a7a274b263a263a47270629742764242b032b042a792b6b263a263a2b132b021b0b26332b032109083b26321b03210b263a65321603210))).map Grid.toRows)
private def box27702_15_gram77_run32 : Option (Grid 12) := box27702_15_gram77_run32Rows.map Grid.ofRows
private theorem box27702_15_gram77_run32_eq : (box27702_15_gram77_run0.bind (run row27702Orientation.signs 32 0xb25152b021b0b24052a9a9b852a742a7a274ba63a26340b2a472a63242a7a274a263a672a472764292b042b032b0759042a7a274b263a263a47270629742764242b032b042a792b6b263a263a2b132b021b0b26332b032109083b26321b03210b263a65321603210)) = box27702_15_gram77_run32 := by decide +kernel

private def box27702_15_gram77_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram77_run32.bind (run row27702Orientation.signs 20 0xb25152b021b0b24052a9a9b852a742a7a274ba63a26340b2a472a63242a7a274a263a672a4727642))).map Grid.toRows)
private def box27702_15_gram77_run64 : Option (Grid 12) := box27702_15_gram77_run64Rows.map Grid.ofRows
private theorem box27702_15_gram77_run64_eq : (box27702_15_gram77_run32.bind (run row27702Orientation.signs 20 0xb25152b021b0b24052a9a9b852a742a7a274ba63a26340b2a472a63242a7a274a263a672a4727642)) = box27702_15_gram77_run64 := by decide +kernel

private theorem box27702_15_gram77_run : box27702_15_gram76_left.bind (run row27702Orientation.signs 84 0xb25152b021b0b24052a9a9b852a742a7a274ba63a26340b2a472a63242a7a274a263a672a472764292b042b032b0759042a7a274b263a263a47270629742764242b032b042a792b6b263a263a2b132b021b0b26332b032109083b26321b03210b263a65321603210a4b895b365b36083ba5380916481b26153412160914081b4618464b361b38493608354b18091541086b963b9a3b8a1b598b391b380b3b493ba5343b150b1b031) = box27702_15_gram77_run64 :=
  run_from_eq row27702Orientation.signs 32 52 0xb25152b021b0b24052a9a9b852a742a7a274ba63a26340b2a472a63242a7a274a263a672a472764292b042b032b0759042a7a274b263a263a47270629742764242b032b042a792b6b263a263a2b132b021b0b26332b032109083b26321b03210b263a65321603210a4b895b365b36083ba5380916481b26153412160914081b4618464b361b38493608354b18091541086b963b9a3b8a1b598b391b380b3b493ba5343b150b1b031 box27702_15_gram77_run0_eq (run_from_eq row27702Orientation.signs 32 20 0xb25152b021b0b24052a9a9b852a742a7a274ba63a26340b2a472a63242a7a274a263a672a472764292b042b032b0759042a7a274b263a263a47270629742764242b032b042a792b6b263a263a2b132b021b0b26332b032109083b26321b03210b263a65321603210 box27702_15_gram77_run32_eq (box27702_15_gram77_run64_eq))

def box27702_15_gram77 : Tree 12 := .close 84 0xb25152b021b0b24052a9a9b852a742a7a274ba63a26340b2a472a63242a7a274a263a672a472764292b042b032b0759042a7a274b263a263a47270629742764242b032b042a792b6b263a263a2b132b021b0b26332b032109083b26321b03210b263a65321603210a4b895b365b36083ba5380916481b26153412160914081b4618464b361b38493608354b18091541086b963b9a3b8a1b598b391b380b3b493ba5343b150b1b031
private theorem box27702_15_gram77_checked : box27702_15_gram77.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram76_left = true :=
  Tree.checkToFrom_close_eq box27702_15_gram77_run (by decide +kernel)

private def box27702_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram76_right.bind (run row27702Orientation.signs 9 0x549061b384939083809163b998b391b380b3))).map Grid.toRows)
private def box27702_15_gram78_run0 : Option (Grid 12) := box27702_15_gram78_run0Rows.map Grid.ofRows
private theorem box27702_15_gram78_run0_eq : (box27702_15_gram76_right.bind (run row27702Orientation.signs 9 0x549061b384939083809163b998b391b380b3)) = box27702_15_gram78_run0 := by decide +kernel

private theorem box27702_15_gram78_run : box27702_15_gram76_right.bind (run row27702Orientation.signs 9 0x549061b384939083809163b998b391b380b3) = box27702_15_gram78_run0 :=
  box27702_15_gram78_run0_eq

private def box27702_15_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram78_run0 0 0 1 11 (97497333125897) false).map Grid.toRows)
private def box27702_15_gram78_left : Option (Grid 12) := box27702_15_gram78_leftRows.map Grid.ofRows
private theorem box27702_15_gram78_left_eq : splitChild? row27702Orientation.signs box27702_15_gram78_run0 0 0 1 11 (97497333125897) false = box27702_15_gram78_left := by decide +kernel

private def box27702_15_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram78_run0 0 0 1 11 (97497333125897) true).map Grid.toRows)
private def box27702_15_gram78_right : Option (Grid 12) := box27702_15_gram78_rightRows.map Grid.ofRows
private theorem box27702_15_gram78_right_eq : splitChild? row27702Orientation.signs box27702_15_gram78_run0 0 0 1 11 (97497333125897) true = box27702_15_gram78_right := by decide +kernel

private def box27702_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram78_left.bind (run row27702Orientation.signs 22 0x92b6b263321021b0b2633210b26121b0b26121b0b261526121b0b26121b09140a9b861b565b3534154b1b031))).map Grid.toRows)
private def box27702_15_gram79_run0 : Option (Grid 12) := box27702_15_gram79_run0Rows.map Grid.ofRows
private theorem box27702_15_gram79_run0_eq : (box27702_15_gram78_left.bind (run row27702Orientation.signs 22 0x92b6b263321021b0b2633210b26121b0b26121b0b261526121b0b26121b09140a9b861b565b3534154b1b031)) = box27702_15_gram79_run0 := by decide +kernel

private theorem box27702_15_gram79_run : box27702_15_gram78_left.bind (run row27702Orientation.signs 22 0x92b6b263321021b0b2633210b26121b0b26121b0b261526121b0b26121b09140a9b861b565b3534154b1b031) = box27702_15_gram79_run0 :=
  box27702_15_gram79_run0_eq

private def box27702_15_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram79_run0 0 0 3 11 (-96475748317153) false).map Grid.toRows)
private def box27702_15_gram79_left : Option (Grid 12) := box27702_15_gram79_leftRows.map Grid.ofRows
private theorem box27702_15_gram79_left_eq : splitChild? row27702Orientation.signs box27702_15_gram79_run0 0 0 3 11 (-96475748317153) false = box27702_15_gram79_left := by decide +kernel

private def box27702_15_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram79_run0 0 0 3 11 (-96475748317153) true).map Grid.toRows)
private def box27702_15_gram79_right : Option (Grid 12) := box27702_15_gram79_rightRows.map Grid.ofRows
private theorem box27702_15_gram79_right_eq : splitChild? row27702Orientation.signs box27702_15_gram79_run0 0 0 3 11 (-96475748317153) true = box27702_15_gram79_right := by decide +kernel

private def box27702_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram79_left.bind (run row27702Orientation.signs 25 0xb42042a7b263a263a653534132b0a4b865b38493b263ba5354b163b9a3b8a29598b395b3b493ba5353b143b152b1b03121b0))).map Grid.toRows)
private def box27702_15_gram80_run0 : Option (Grid 12) := box27702_15_gram80_run0Rows.map Grid.ofRows
private theorem box27702_15_gram80_run0_eq : (box27702_15_gram79_left.bind (run row27702Orientation.signs 25 0xb42042a7b263a263a653534132b0a4b865b38493b263ba5354b163b9a3b8a29598b395b3b493ba5353b143b152b1b03121b0)) = box27702_15_gram80_run0 := by decide +kernel

private theorem box27702_15_gram80_run : box27702_15_gram79_left.bind (run row27702Orientation.signs 25 0xb42042a7b263a263a653534132b0a4b865b38493b263ba5354b163b9a3b8a29598b395b3b493ba5353b143b152b1b03121b0) = box27702_15_gram80_run0 :=
  box27702_15_gram80_run0_eq

def box27702_15_gram80 : Tree 12 := .close 25 0xb42042a7b263a263a653534132b0a4b865b38493b263ba5354b163b9a3b8a29598b395b3b493ba5353b143b152b1b03121b0
private theorem box27702_15_gram80_checked : box27702_15_gram80.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram79_left = true :=
  Tree.checkToFrom_close_eq box27702_15_gram80_run (by decide +kernel)

private def box27702_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram79_right.bind (run row27702Orientation.signs 32 0xa29552a4a274a972a4729742a2b152b1924142b021b0b240a9b8a4b842a7a1b58493ba53a281a261826121b0a4b8a3b8a1b5ba8598b386b395b385b391b381b361b3b4938563b2638263a65353b1b03132b0))).map Grid.toRows)
private def box27702_15_gram81_run0 : Option (Grid 12) := box27702_15_gram81_run0Rows.map Grid.ofRows
private theorem box27702_15_gram81_run0_eq : (box27702_15_gram79_right.bind (run row27702Orientation.signs 32 0xa29552a4a274a972a4729742a2b152b1924142b021b0b240a9b8a4b842a7a1b58493ba53a281a261826121b0a4b8a3b8a1b5ba8598b386b395b385b391b381b361b3b4938563b2638263a65353b1b03132b0)) = box27702_15_gram81_run0 := by decide +kernel

private def box27702_15_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram81_run0.bind (run row27702Orientation.signs 9 0xa29552a4a274a972a4729742a2b152b19241))).map Grid.toRows)
private def box27702_15_gram81_run32 : Option (Grid 12) := box27702_15_gram81_run32Rows.map Grid.ofRows
private theorem box27702_15_gram81_run32_eq : (box27702_15_gram81_run0.bind (run row27702Orientation.signs 9 0xa29552a4a274a972a4729742a2b152b19241)) = box27702_15_gram81_run32 := by decide +kernel

private theorem box27702_15_gram81_run : box27702_15_gram79_right.bind (run row27702Orientation.signs 41 0xa29552a4a274a972a4729742a2b152b1924142b021b0b240a9b8a4b842a7a1b58493ba53a281a261826121b0a4b8a3b8a1b5ba8598b386b395b385b391b381b361b3b4938563b2638263a65353b1b03132b0) = box27702_15_gram81_run32 :=
  run_from_eq row27702Orientation.signs 32 9 0xa29552a4a274a972a4729742a2b152b1924142b021b0b240a9b8a4b842a7a1b58493ba53a281a261826121b0a4b8a3b8a1b5ba8598b386b395b385b391b381b361b3b4938563b2638263a65353b1b03132b0 box27702_15_gram81_run0_eq (box27702_15_gram81_run32_eq)

def box27702_15_gram81 : Tree 12 := .close 41 0xa29552a4a274a972a4729742a2b152b1924142b021b0b240a9b8a4b842a7a1b58493ba53a281a261826121b0a4b8a3b8a1b5ba8598b386b395b385b391b381b361b3b4938563b2638263a65353b1b03132b0
private theorem box27702_15_gram81_checked : box27702_15_gram81.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram79_right = true :=
  Tree.checkToFrom_close_eq box27702_15_gram81_run (by decide +kernel)

def box27702_15_gram79 : Tree 12 := .split 22 0x92b6b263321021b0b2633210b26121b0b26121b0b261526121b0b26121b09140a9b861b565b3534154b1b031 3 11 (-96475748317153) box27702_15_gram80 box27702_15_gram81
private theorem box27702_15_gram79_checked : box27702_15_gram79.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram78_left = true :=
  Tree.checkToFrom_split_eq box27702_15_gram79_run box27702_15_gram79_left_eq box27702_15_gram79_right_eq box27702_15_gram80_checked box27702_15_gram81_checked

private def box27702_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram78_right.bind (run row27702Orientation.signs 28 0xb42042a7a263a653a2b132b021b065b3b263534132b0321054b1b26121b0a4b8a3b8a1b5618464b361b3b493849384b143b1ba81b041b031))).map Grid.toRows)
private def box27702_15_gram82_run0 : Option (Grid 12) := box27702_15_gram82_run0Rows.map Grid.ofRows
private theorem box27702_15_gram82_run0_eq : (box27702_15_gram78_right.bind (run row27702Orientation.signs 28 0xb42042a7a263a653a2b132b021b065b3b263534132b0321054b1b26121b0a4b8a3b8a1b5618464b361b3b493849384b143b1ba81b041b031)) = box27702_15_gram82_run0 := by decide +kernel

private theorem box27702_15_gram82_run : box27702_15_gram78_right.bind (run row27702Orientation.signs 28 0xb42042a7a263a653a2b132b021b065b3b263534132b0321054b1b26121b0a4b8a3b8a1b5618464b361b3b493849384b143b1ba81b041b031) = box27702_15_gram82_run0 :=
  box27702_15_gram82_run0_eq

def box27702_15_gram82 : Tree 12 := .close 28 0xb42042a7a263a653a2b132b021b065b3b263534132b0321054b1b26121b0a4b8a3b8a1b5618464b361b3b493849384b143b1ba81b041b031
private theorem box27702_15_gram82_checked : box27702_15_gram82.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram78_right = true :=
  Tree.checkToFrom_close_eq box27702_15_gram82_run (by decide +kernel)

def box27702_15_gram78 : Tree 12 := .split 9 0x549061b384939083809163b998b391b380b3 1 11 (97497333125897) box27702_15_gram79 box27702_15_gram82
private theorem box27702_15_gram78_checked : box27702_15_gram78.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram76_right = true :=
  Tree.checkToFrom_split_eq box27702_15_gram78_run box27702_15_gram78_left_eq box27702_15_gram78_right_eq box27702_15_gram79_checked box27702_15_gram82_checked

def box27702_15_gram76 : Tree 12 := .split 8 0xa6b565b365b184b143b150b1b041b031 3 11 (-101398492201165) box27702_15_gram77 box27702_15_gram78
private theorem box27702_15_gram76_checked : box27702_15_gram76.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram66_right = true :=
  Tree.checkToFrom_split_eq box27702_15_gram76_run box27702_15_gram76_left_eq box27702_15_gram76_right_eq box27702_15_gram77_checked box27702_15_gram78_checked

def box27702_15_gram66 : Tree 12 := .split 6 0x618461b3849363b998b364b3 1 11 (87837195815569) box27702_15_gram67 box27702_15_gram76
private theorem box27702_15_gram66_checked : box27702_15_gram66.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram54_right = true :=
  Tree.checkToFrom_split_eq box27702_15_gram66_run box27702_15_gram66_left_eq box27702_15_gram66_right_eq box27702_15_gram67_checked box27702_15_gram76_checked

def box27702_15_gram54 : Tree 12 := .split 2 0x43b1b041 3 11 (-111243979969190) box27702_15_gram55 box27702_15_gram66
theorem box27702_15_gram54_checked : box27702_15_gram54.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram32_right = true :=
  Tree.checkToFrom_split_eq box27702_15_gram54_run box27702_15_gram54_left_eq box27702_15_gram54_right_eq box27702_15_gram55_checked box27702_15_gram66_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
