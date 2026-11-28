module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box11.Bounds

/-! # Gram checks for row 27702 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram47_left.bind (run row27702Orientation.signs 2 0xa3b8ba53))).map Grid.toRows)
private def box27702_11_gram48_run0 : Option (Grid 12) := box27702_11_gram48_run0Rows.map Grid.ofRows
private theorem box27702_11_gram48_run0_eq : (box27702_11_gram47_left.bind (run row27702Orientation.signs 2 0xa3b8ba53)) = box27702_11_gram48_run0 := by decide +kernel

private theorem box27702_11_gram48_run : box27702_11_gram47_left.bind (run row27702Orientation.signs 2 0xa3b8ba53) = box27702_11_gram48_run0 :=
  box27702_11_gram48_run0_eq

private def box27702_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram48_run0 0 0 1 11 (86329924782289) false).map Grid.toRows)
private def box27702_11_gram48_left : Option (Grid 12) := box27702_11_gram48_leftRows.map Grid.ofRows
private theorem box27702_11_gram48_left_eq : splitChild? row27702Orientation.signs box27702_11_gram48_run0 0 0 1 11 (86329924782289) false = box27702_11_gram48_left := by decide +kernel

private def box27702_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram48_run0 0 0 1 11 (86329924782289) true).map Grid.toRows)
private def box27702_11_gram48_right : Option (Grid 12) := box27702_11_gram48_rightRows.map Grid.ofRows
private theorem box27702_11_gram48_right_eq : splitChild? row27702Orientation.signs box27702_11_gram48_run0 0 0 1 11 (86329924782289) true = box27702_11_gram48_right := by decide +kernel

private theorem box27702_11_gram49_run : box27702_11_gram48_left.bind (run row27702Orientation.signs 0 0x0) = box27702_11_gram48_left :=
  run_from_zero row27702Orientation.signs 0 box27702_11_gram48_left

private def box27702_11_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram48_left 0 0 3 11 (-108752539047624) false).map Grid.toRows)
private def box27702_11_gram49_left : Option (Grid 12) := box27702_11_gram49_leftRows.map Grid.ofRows
private theorem box27702_11_gram49_left_eq : splitChild? row27702Orientation.signs box27702_11_gram48_left 0 0 3 11 (-108752539047624) false = box27702_11_gram49_left := by decide +kernel

private def box27702_11_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram48_left 0 0 3 11 (-108752539047624) true).map Grid.toRows)
private def box27702_11_gram49_right : Option (Grid 12) := box27702_11_gram49_rightRows.map Grid.ofRows
private theorem box27702_11_gram49_right_eq : splitChild? row27702Orientation.signs box27702_11_gram48_left 0 0 3 11 (-108752539047624) true = box27702_11_gram49_right := by decide +kernel

private def box27702_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram49_left.bind (run row27702Orientation.signs 5 0x65b363b9a3b898b3ba53))).map Grid.toRows)
private def box27702_11_gram50_run0 : Option (Grid 12) := box27702_11_gram50_run0Rows.map Grid.ofRows
private theorem box27702_11_gram50_run0_eq : (box27702_11_gram49_left.bind (run row27702Orientation.signs 5 0x65b363b9a3b898b3ba53)) = box27702_11_gram50_run0 := by decide +kernel

private theorem box27702_11_gram50_run : box27702_11_gram49_left.bind (run row27702Orientation.signs 5 0x65b363b9a3b898b3ba53) = box27702_11_gram50_run0 :=
  box27702_11_gram50_run0_eq

private def box27702_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram50_run0 0 0 1 11 (76190932386090) false).map Grid.toRows)
private def box27702_11_gram50_left : Option (Grid 12) := box27702_11_gram50_leftRows.map Grid.ofRows
private theorem box27702_11_gram50_left_eq : splitChild? row27702Orientation.signs box27702_11_gram50_run0 0 0 1 11 (76190932386090) false = box27702_11_gram50_left := by decide +kernel

private def box27702_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram50_run0 0 0 1 11 (76190932386090) true).map Grid.toRows)
private def box27702_11_gram50_right : Option (Grid 12) := box27702_11_gram50_rightRows.map Grid.ofRows
private theorem box27702_11_gram50_right_eq : splitChild? row27702Orientation.signs box27702_11_gram50_run0 0 0 1 11 (76190932386090) true = box27702_11_gram50_right := by decide +kernel

private def box27702_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram50_left.bind (run row27702Orientation.signs 2 0xa6b543b1))).map Grid.toRows)
private def box27702_11_gram51_run0 : Option (Grid 12) := box27702_11_gram51_run0Rows.map Grid.ofRows
private theorem box27702_11_gram51_run0_eq : (box27702_11_gram50_left.bind (run row27702Orientation.signs 2 0xa6b543b1)) = box27702_11_gram51_run0 := by decide +kernel

private theorem box27702_11_gram51_run : box27702_11_gram50_left.bind (run row27702Orientation.signs 2 0xa6b543b1) = box27702_11_gram51_run0 :=
  box27702_11_gram51_run0_eq

private def box27702_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram51_run0 0 0 3 11 (-118699396545032) false).map Grid.toRows)
private def box27702_11_gram51_left : Option (Grid 12) := box27702_11_gram51_leftRows.map Grid.ofRows
private theorem box27702_11_gram51_left_eq : splitChild? row27702Orientation.signs box27702_11_gram51_run0 0 0 3 11 (-118699396545032) false = box27702_11_gram51_left := by decide +kernel

private def box27702_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram51_run0 0 0 3 11 (-118699396545032) true).map Grid.toRows)
private def box27702_11_gram51_right : Option (Grid 12) := box27702_11_gram51_rightRows.map Grid.ofRows
private theorem box27702_11_gram51_right_eq : splitChild? row27702Orientation.signs box27702_11_gram51_run0 0 0 3 11 (-118699396545032) true = box27702_11_gram51_right := by decide +kernel

private def box27702_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram51_left.bind (run row27702Orientation.signs 26 0x526165b35341216054b1b49052b6618465b361b384939083608380915490914086b963b9a3b898b364b391b3ba5343b150b1b031))).map Grid.toRows)
private def box27702_11_gram52_run0 : Option (Grid 12) := box27702_11_gram52_run0Rows.map Grid.ofRows
private theorem box27702_11_gram52_run0_eq : (box27702_11_gram51_left.bind (run row27702Orientation.signs 26 0x526165b35341216054b1b49052b6618465b361b384939083608380915490914086b963b9a3b898b364b391b3ba5343b150b1b031)) = box27702_11_gram52_run0 := by decide +kernel

private theorem box27702_11_gram52_run : box27702_11_gram51_left.bind (run row27702Orientation.signs 26 0x526165b35341216054b1b49052b6618465b361b384939083608380915490914086b963b9a3b898b364b391b3ba5343b150b1b031) = box27702_11_gram52_run0 :=
  box27702_11_gram52_run0_eq

private def box27702_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram52_run0 0 0 1 11 (71121436187991) false).map Grid.toRows)
private def box27702_11_gram52_left : Option (Grid 12) := box27702_11_gram52_leftRows.map Grid.ofRows
private theorem box27702_11_gram52_left_eq : splitChild? row27702Orientation.signs box27702_11_gram52_run0 0 0 1 11 (71121436187991) false = box27702_11_gram52_left := by decide +kernel

private def box27702_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram52_run0 0 0 1 11 (71121436187991) true).map Grid.toRows)
private def box27702_11_gram52_right : Option (Grid 12) := box27702_11_gram52_rightRows.map Grid.ofRows
private theorem box27702_11_gram52_right_eq : splitChild? row27702Orientation.signs box27702_11_gram52_run0 0 0 1 11 (71121436187991) true = box27702_11_gram52_right := by decide +kernel

private def box27702_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram52_left.bind (run row27702Orientation.signs 16 0xb42042a7a263a653a2b1b26121b03250a4b852b6a1b561b5ba5350b1b261b031))).map Grid.toRows)
private def box27702_11_gram53_run0 : Option (Grid 12) := box27702_11_gram53_run0Rows.map Grid.ofRows
private theorem box27702_11_gram53_run0_eq : (box27702_11_gram52_left.bind (run row27702Orientation.signs 16 0xb42042a7a263a653a2b1b26121b03250a4b852b6a1b561b5ba5350b1b261b031)) = box27702_11_gram53_run0 := by decide +kernel

private theorem box27702_11_gram53_run : box27702_11_gram52_left.bind (run row27702Orientation.signs 16 0xb42042a7a263a653a2b1b26121b03250a4b852b6a1b561b5ba5350b1b261b031) = box27702_11_gram53_run0 :=
  box27702_11_gram53_run0_eq

def box27702_11_gram53 : Tree 12 := .close 16 0xb42042a7a263a653a2b1b26121b03250a4b852b6a1b561b5ba5350b1b261b031
private theorem box27702_11_gram53_checked : box27702_11_gram53.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram52_left = true :=
  Tree.checkToFrom_close_eq box27702_11_gram53_run (by decide +kernel)

private def box27702_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram52_right.bind (run row27702Orientation.signs 13 0xb42042a7b263a263a653b26153413250a4b884b154b150b1b031))).map Grid.toRows)
private def box27702_11_gram54_run0 : Option (Grid 12) := box27702_11_gram54_run0Rows.map Grid.ofRows
private theorem box27702_11_gram54_run0_eq : (box27702_11_gram52_right.bind (run row27702Orientation.signs 13 0xb42042a7b263a263a653b26153413250a4b884b154b150b1b031)) = box27702_11_gram54_run0 := by decide +kernel

private theorem box27702_11_gram54_run : box27702_11_gram52_right.bind (run row27702Orientation.signs 13 0xb42042a7b263a263a653b26153413250a4b884b154b150b1b031) = box27702_11_gram54_run0 :=
  box27702_11_gram54_run0_eq

def box27702_11_gram54 : Tree 12 := .close 13 0xb42042a7b263a263a653b26153413250a4b884b154b150b1b031
private theorem box27702_11_gram54_checked : box27702_11_gram54.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram52_right = true :=
  Tree.checkToFrom_close_eq box27702_11_gram54_run (by decide +kernel)

def box27702_11_gram52 : Tree 12 := .split 26 0x526165b35341216054b1b49052b6618465b361b384939083608380915490914086b963b9a3b898b364b391b3ba5343b150b1b031 1 11 (71121436187991) box27702_11_gram53 box27702_11_gram54
private theorem box27702_11_gram52_checked : box27702_11_gram52.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram51_left = true :=
  Tree.checkToFrom_split_eq box27702_11_gram52_run box27702_11_gram52_left_eq box27702_11_gram52_right_eq box27702_11_gram53_checked box27702_11_gram54_checked

private def box27702_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram51_right.bind (run row27702Orientation.signs 29 0x42a7a472a2b142b1b26142b021b0a4b8a1b561b3b263ba5353b1b2615341321061b991b361b3849354b121b0549063b991b898b381b350b1b031))).map Grid.toRows)
private def box27702_11_gram55_run0 : Option (Grid 12) := box27702_11_gram55_run0Rows.map Grid.ofRows
private theorem box27702_11_gram55_run0_eq : (box27702_11_gram51_right.bind (run row27702Orientation.signs 29 0x42a7a472a2b142b1b26142b021b0a4b8a1b561b3b263ba5353b1b2615341321061b991b361b3849354b121b0549063b991b898b381b350b1b031)) = box27702_11_gram55_run0 := by decide +kernel

private theorem box27702_11_gram55_run : box27702_11_gram51_right.bind (run row27702Orientation.signs 29 0x42a7a472a2b142b1b26142b021b0a4b8a1b561b3b263ba5353b1b2615341321061b991b361b3849354b121b0549063b991b898b381b350b1b031) = box27702_11_gram55_run0 :=
  box27702_11_gram55_run0_eq

def box27702_11_gram55 : Tree 12 := .close 29 0x42a7a472a2b142b1b26142b021b0a4b8a1b561b3b263ba5353b1b2615341321061b991b361b3849354b121b0549063b991b898b381b350b1b031
private theorem box27702_11_gram55_checked : box27702_11_gram55.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram51_right = true :=
  Tree.checkToFrom_close_eq box27702_11_gram55_run (by decide +kernel)

def box27702_11_gram51 : Tree 12 := .split 2 0xa6b543b1 3 11 (-118699396545032) box27702_11_gram52 box27702_11_gram55
private theorem box27702_11_gram51_checked : box27702_11_gram51.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram50_left = true :=
  Tree.checkToFrom_split_eq box27702_11_gram51_run box27702_11_gram51_left_eq box27702_11_gram51_right_eq box27702_11_gram52_checked box27702_11_gram55_checked

private def box27702_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram50_right.bind (run row27702Orientation.signs 13 0x8091534154b152b054909140a6b591b384b143b150b1b041b031))).map Grid.toRows)
private def box27702_11_gram56_run0 : Option (Grid 12) := box27702_11_gram56_run0Rows.map Grid.ofRows
private theorem box27702_11_gram56_run0_eq : (box27702_11_gram50_right.bind (run row27702Orientation.signs 13 0x8091534154b152b054909140a6b591b384b143b150b1b041b031)) = box27702_11_gram56_run0 := by decide +kernel

private theorem box27702_11_gram56_run : box27702_11_gram50_right.bind (run row27702Orientation.signs 13 0x8091534154b152b054909140a6b591b384b143b150b1b041b031) = box27702_11_gram56_run0 :=
  box27702_11_gram56_run0_eq

private def box27702_11_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram56_run0 0 0 3 11 (-118699396545032) false).map Grid.toRows)
private def box27702_11_gram56_left : Option (Grid 12) := box27702_11_gram56_leftRows.map Grid.ofRows
private theorem box27702_11_gram56_left_eq : splitChild? row27702Orientation.signs box27702_11_gram56_run0 0 0 3 11 (-118699396545032) false = box27702_11_gram56_left := by decide +kernel

private def box27702_11_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram56_run0 0 0 3 11 (-118699396545032) true).map Grid.toRows)
private def box27702_11_gram56_right : Option (Grid 12) := box27702_11_gram56_rightRows.map Grid.ofRows
private theorem box27702_11_gram56_right_eq : splitChild? row27702Orientation.signs box27702_11_gram56_run0 0 0 3 11 (-118699396545032) true = box27702_11_gram56_right := by decide +kernel

private def box27702_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram56_left.bind (run row27702Orientation.signs 13 0xb42042a7b263a263a6533250a4b852b665b38493ba5350b1b031))).map Grid.toRows)
private def box27702_11_gram57_run0 : Option (Grid 12) := box27702_11_gram57_run0Rows.map Grid.ofRows
private theorem box27702_11_gram57_run0_eq : (box27702_11_gram56_left.bind (run row27702Orientation.signs 13 0xb42042a7b263a263a6533250a4b852b665b38493ba5350b1b031)) = box27702_11_gram57_run0 := by decide +kernel

private theorem box27702_11_gram57_run : box27702_11_gram56_left.bind (run row27702Orientation.signs 13 0xb42042a7b263a263a6533250a4b852b665b38493ba5350b1b031) = box27702_11_gram57_run0 :=
  box27702_11_gram57_run0_eq

def box27702_11_gram57 : Tree 12 := .close 13 0xb42042a7b263a263a6533250a4b852b665b38493ba5350b1b031
private theorem box27702_11_gram57_checked : box27702_11_gram57.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram56_left = true :=
  Tree.checkToFrom_close_eq box27702_11_gram57_run (by decide +kernel)

private def box27702_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram56_right.bind (run row27702Orientation.signs 20 0xba5353413210526354b15261b490216052b6618465b361b384939083608386b963b998b364b380b3))).map Grid.toRows)
private def box27702_11_gram58_run0 : Option (Grid 12) := box27702_11_gram58_run0Rows.map Grid.ofRows
private theorem box27702_11_gram58_run0_eq : (box27702_11_gram56_right.bind (run row27702Orientation.signs 20 0xba5353413210526354b15261b490216052b6618465b361b384939083608386b963b998b364b380b3)) = box27702_11_gram58_run0 := by decide +kernel

private theorem box27702_11_gram58_run : box27702_11_gram56_right.bind (run row27702Orientation.signs 20 0xba5353413210526354b15261b490216052b6618465b361b384939083608386b963b998b364b380b3) = box27702_11_gram58_run0 :=
  box27702_11_gram58_run0_eq

private def box27702_11_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram58_run0 0 0 1 11 (81260428584189) false).map Grid.toRows)
private def box27702_11_gram58_left : Option (Grid 12) := box27702_11_gram58_leftRows.map Grid.ofRows
private theorem box27702_11_gram58_left_eq : splitChild? row27702Orientation.signs box27702_11_gram58_run0 0 0 1 11 (81260428584189) false = box27702_11_gram58_left := by decide +kernel

private def box27702_11_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram58_run0 0 0 1 11 (81260428584189) true).map Grid.toRows)
private def box27702_11_gram58_right : Option (Grid 12) := box27702_11_gram58_rightRows.map Grid.ofRows
private theorem box27702_11_gram58_right_eq : splitChild? row27702Orientation.signs box27702_11_gram58_run0 0 0 1 11 (81260428584189) true = box27702_11_gram58_right := by decide +kernel

private def box27702_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram58_left.bind (run row27702Orientation.signs 14 0x42a7a2b1b26142b021b0a4b8a1b561b565b3b263ba5353b1b261b031))).map Grid.toRows)
private def box27702_11_gram59_run0 : Option (Grid 12) := box27702_11_gram59_run0Rows.map Grid.ofRows
private theorem box27702_11_gram59_run0_eq : (box27702_11_gram58_left.bind (run row27702Orientation.signs 14 0x42a7a2b1b26142b021b0a4b8a1b561b565b3b263ba5353b1b261b031)) = box27702_11_gram59_run0 := by decide +kernel

private theorem box27702_11_gram59_run : box27702_11_gram58_left.bind (run row27702Orientation.signs 14 0x42a7a2b1b26142b021b0a4b8a1b561b565b3b263ba5353b1b261b031) = box27702_11_gram59_run0 :=
  box27702_11_gram59_run0_eq

def box27702_11_gram59 : Tree 12 := .close 14 0x42a7a2b1b26142b021b0a4b8a1b561b565b3b263ba5353b1b261b031
private theorem box27702_11_gram59_checked : box27702_11_gram59.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram58_left = true :=
  Tree.checkToFrom_close_eq box27702_11_gram59_run (by decide +kernel)

private def box27702_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram58_right.bind (run row27702Orientation.signs 21 0xb42042a7a263a653a253a2b1b2615341526021603250a4b8a1b5618464b361b354b143b150b1b041b031))).map Grid.toRows)
private def box27702_11_gram60_run0 : Option (Grid 12) := box27702_11_gram60_run0Rows.map Grid.ofRows
private theorem box27702_11_gram60_run0_eq : (box27702_11_gram58_right.bind (run row27702Orientation.signs 21 0xb42042a7a263a653a253a2b1b2615341526021603250a4b8a1b5618464b361b354b143b150b1b041b031)) = box27702_11_gram60_run0 := by decide +kernel

private theorem box27702_11_gram60_run : box27702_11_gram58_right.bind (run row27702Orientation.signs 21 0xb42042a7a263a653a253a2b1b2615341526021603250a4b8a1b5618464b361b354b143b150b1b041b031) = box27702_11_gram60_run0 :=
  box27702_11_gram60_run0_eq

def box27702_11_gram60 : Tree 12 := .close 21 0xb42042a7a263a653a253a2b1b2615341526021603250a4b8a1b5618464b361b354b143b150b1b041b031
private theorem box27702_11_gram60_checked : box27702_11_gram60.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram58_right = true :=
  Tree.checkToFrom_close_eq box27702_11_gram60_run (by decide +kernel)

def box27702_11_gram58 : Tree 12 := .split 20 0xba5353413210526354b15261b490216052b6618465b361b384939083608386b963b998b364b380b3 1 11 (81260428584189) box27702_11_gram59 box27702_11_gram60
private theorem box27702_11_gram58_checked : box27702_11_gram58.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram56_right = true :=
  Tree.checkToFrom_split_eq box27702_11_gram58_run box27702_11_gram58_left_eq box27702_11_gram58_right_eq box27702_11_gram59_checked box27702_11_gram60_checked

def box27702_11_gram56 : Tree 12 := .split 13 0x8091534154b152b054909140a6b591b384b143b150b1b041b031 3 11 (-118699396545032) box27702_11_gram57 box27702_11_gram58
private theorem box27702_11_gram56_checked : box27702_11_gram56.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram50_right = true :=
  Tree.checkToFrom_split_eq box27702_11_gram56_run box27702_11_gram56_left_eq box27702_11_gram56_right_eq box27702_11_gram57_checked box27702_11_gram58_checked

def box27702_11_gram50 : Tree 12 := .split 5 0x65b363b9a3b898b3ba53 1 11 (76190932386090) box27702_11_gram51 box27702_11_gram56
private theorem box27702_11_gram50_checked : box27702_11_gram50.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram49_left = true :=
  Tree.checkToFrom_split_eq box27702_11_gram50_run box27702_11_gram50_left_eq box27702_11_gram50_right_eq box27702_11_gram51_checked box27702_11_gram56_checked

private def box27702_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram49_right.bind (run row27702Orientation.signs 6 0x86b361b3859363b998b3b031))).map Grid.toRows)
private def box27702_11_gram61_run0 : Option (Grid 12) := box27702_11_gram61_run0Rows.map Grid.ofRows
private theorem box27702_11_gram61_run0_eq : (box27702_11_gram49_right.bind (run row27702Orientation.signs 6 0x86b361b3859363b998b3b031)) = box27702_11_gram61_run0 := by decide +kernel

private theorem box27702_11_gram61_run : box27702_11_gram49_right.bind (run row27702Orientation.signs 6 0x86b361b3859363b998b3b031) = box27702_11_gram61_run0 :=
  box27702_11_gram61_run0_eq

private def box27702_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram61_run0 0 0 1 11 (76190932386090) false).map Grid.toRows)
private def box27702_11_gram61_left : Option (Grid 12) := box27702_11_gram61_leftRows.map Grid.ofRows
private theorem box27702_11_gram61_left_eq : splitChild? row27702Orientation.signs box27702_11_gram61_run0 0 0 1 11 (76190932386090) false = box27702_11_gram61_left := by decide +kernel

private def box27702_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram61_run0 0 0 1 11 (76190932386090) true).map Grid.toRows)
private def box27702_11_gram61_right : Option (Grid 12) := box27702_11_gram61_rightRows.map Grid.ofRows
private theorem box27702_11_gram61_right_eq : splitChild? row27702Orientation.signs box27702_11_gram61_run0 0 0 1 11 (76190932386090) true = box27702_11_gram61_right := by decide +kernel

private def box27702_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram61_left.bind (run row27702Orientation.signs 32 0x95a2a9729241524121b09740b24042a7a295a274a972a47270629742764254b1a2b152b142b16481b261924160314031b42121303210a9b8a4b842a792b6a1b5a2748493ba53a472613284b1a2b142b1b2613261432121b03210a4b8a3b842a7ba85b2638163ba53613285b184b1a2b1b261326121b03210a4b8a3b8a1b5ba85b2638163613286b185b184b1326121b032108163b26121b091b361b3b263b261526121b05490321091b861b595b365b381b3905353b143b150b1b03121b0))).map Grid.toRows)
private def box27702_11_gram62_run0 : Option (Grid 12) := box27702_11_gram62_run0Rows.map Grid.ofRows
private theorem box27702_11_gram62_run0_eq : (box27702_11_gram61_left.bind (run row27702Orientation.signs 32 0x95a2a9729241524121b09740b24042a7a295a274a972a47270629742764254b1a2b152b142b16481b261924160314031b42121303210a9b8a4b842a792b6a1b5a2748493ba53a472613284b1a2b142b1b2613261432121b03210a4b8a3b842a7ba85b2638163ba53613285b184b1a2b1b261326121b03210a4b8a3b8a1b5ba85b2638163613286b185b184b1326121b032108163b26121b091b361b3b263b261526121b05490321091b861b595b365b381b3905353b143b150b1b03121b0)) = box27702_11_gram62_run0 := by decide +kernel

private def box27702_11_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram62_run0.bind (run row27702Orientation.signs 32 0x95a2a9729241524121b09740b24042a7a295a274a972a47270629742764254b1a2b152b142b16481b261924160314031b42121303210a9b8a4b842a792b6a1b5a2748493ba53a472613284b1a2b142b1b2613261432121b03210a4b8a3b842a7ba85b2638163ba53613285b184b1a2b1b261326121b03210a4b8a3b8a1b5))).map Grid.toRows)
private def box27702_11_gram62_run32 : Option (Grid 12) := box27702_11_gram62_run32Rows.map Grid.ofRows
private theorem box27702_11_gram62_run32_eq : (box27702_11_gram62_run0.bind (run row27702Orientation.signs 32 0x95a2a9729241524121b09740b24042a7a295a274a972a47270629742764254b1a2b152b142b16481b261924160314031b42121303210a9b8a4b842a792b6a1b5a2748493ba53a472613284b1a2b142b1b2613261432121b03210a4b8a3b842a7ba85b2638163ba53613285b184b1a2b1b261326121b03210a4b8a3b8a1b5)) = box27702_11_gram62_run32 := by decide +kernel

private def box27702_11_gram62_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram62_run32.bind (run row27702Orientation.signs 31 0x95a2a9729241524121b09740b24042a7a295a274a972a47270629742764254b1a2b152b142b16481b261924160314031b42121303210a9b8a4b842a792b6))).map Grid.toRows)
private def box27702_11_gram62_run64 : Option (Grid 12) := box27702_11_gram62_run64Rows.map Grid.ofRows
private theorem box27702_11_gram62_run64_eq : (box27702_11_gram62_run32.bind (run row27702Orientation.signs 31 0x95a2a9729241524121b09740b24042a7a295a274a972a47270629742764254b1a2b152b142b16481b261924160314031b42121303210a9b8a4b842a792b6)) = box27702_11_gram62_run64 := by decide +kernel

private theorem box27702_11_gram62_run : box27702_11_gram61_left.bind (run row27702Orientation.signs 95 0x95a2a9729241524121b09740b24042a7a295a274a972a47270629742764254b1a2b152b142b16481b261924160314031b42121303210a9b8a4b842a792b6a1b5a2748493ba53a472613284b1a2b142b1b2613261432121b03210a4b8a3b842a7ba85b2638163ba53613285b184b1a2b1b261326121b03210a4b8a3b8a1b5ba85b2638163613286b185b184b1326121b032108163b26121b091b361b3b263b261526121b05490321091b861b595b365b381b3905353b143b150b1b03121b0) = box27702_11_gram62_run64 :=
  run_from_eq row27702Orientation.signs 32 63 0x95a2a9729241524121b09740b24042a7a295a274a972a47270629742764254b1a2b152b142b16481b261924160314031b42121303210a9b8a4b842a792b6a1b5a2748493ba53a472613284b1a2b142b1b2613261432121b03210a4b8a3b842a7ba85b2638163ba53613285b184b1a2b1b261326121b03210a4b8a3b8a1b5ba85b2638163613286b185b184b1326121b032108163b26121b091b361b3b263b261526121b05490321091b861b595b365b381b3905353b143b150b1b03121b0 box27702_11_gram62_run0_eq (run_from_eq row27702Orientation.signs 32 31 0x95a2a9729241524121b09740b24042a7a295a274a972a47270629742764254b1a2b152b142b16481b261924160314031b42121303210a9b8a4b842a792b6a1b5a2748493ba53a472613284b1a2b142b1b2613261432121b03210a4b8a3b842a7ba85b2638163ba53613285b184b1a2b1b261326121b03210a4b8a3b8a1b5 box27702_11_gram62_run32_eq (box27702_11_gram62_run64_eq))

def box27702_11_gram62 : Tree 12 := .close 95 0x95a2a9729241524121b09740b24042a7a295a274a972a47270629742764254b1a2b152b142b16481b261924160314031b42121303210a9b8a4b842a792b6a1b5a2748493ba53a472613284b1a2b142b1b2613261432121b03210a4b8a3b842a7ba85b2638163ba53613285b184b1a2b1b261326121b03210a4b8a3b8a1b5ba85b2638163613286b185b184b1326121b032108163b26121b091b361b3b263b261526121b05490321091b861b595b365b381b3905353b143b150b1b03121b0
private theorem box27702_11_gram62_checked : box27702_11_gram62.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram61_left = true :=
  Tree.checkToFrom_close_eq box27702_11_gram62_run (by decide +kernel)

private def box27702_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram61_right.bind (run row27702Orientation.signs 25 0x321021b0b263321021b0b2633210b26152619140a9b861b595b365b3ba5353b1534154b121b0549061b384b143b150b1b031))).map Grid.toRows)
private def box27702_11_gram63_run0 : Option (Grid 12) := box27702_11_gram63_run0Rows.map Grid.ofRows
private theorem box27702_11_gram63_run0_eq : (box27702_11_gram61_right.bind (run row27702Orientation.signs 25 0x321021b0b263321021b0b2633210b26152619140a9b861b595b365b3ba5353b1534154b121b0549061b384b143b150b1b031)) = box27702_11_gram63_run0 := by decide +kernel

private theorem box27702_11_gram63_run : box27702_11_gram61_right.bind (run row27702Orientation.signs 25 0x321021b0b263321021b0b2633210b26152619140a9b861b595b365b3ba5353b1534154b121b0549061b384b143b150b1b031) = box27702_11_gram63_run0 :=
  box27702_11_gram63_run0_eq

private def box27702_11_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram63_run0 0 0 3 11 (-98805681550216) false).map Grid.toRows)
private def box27702_11_gram63_left : Option (Grid 12) := box27702_11_gram63_leftRows.map Grid.ofRows
private theorem box27702_11_gram63_left_eq : splitChild? row27702Orientation.signs box27702_11_gram63_run0 0 0 3 11 (-98805681550216) false = box27702_11_gram63_left := by decide +kernel

private def box27702_11_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram63_run0 0 0 3 11 (-98805681550216) true).map Grid.toRows)
private def box27702_11_gram63_right : Option (Grid 12) := box27702_11_gram63_rightRows.map Grid.ofRows
private theorem box27702_11_gram63_right_eq : splitChild? row27702Orientation.signs box27702_11_gram63_run0 0 0 3 11 (-98805681550216) true = box27702_11_gram63_right := by decide +kernel

private def box27702_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram63_left.bind (run row27702Orientation.signs 31 0x32a5a274a253a472a2b152b1b261326142b021b03210a4b842a78493ba53a253a2b152b1b26121b0a4b8a3b8a1b598b361b38493b263ba5353b143b1b031))).map Grid.toRows)
private def box27702_11_gram64_run0 : Option (Grid 12) := box27702_11_gram64_run0Rows.map Grid.ofRows
private theorem box27702_11_gram64_run0_eq : (box27702_11_gram63_left.bind (run row27702Orientation.signs 31 0x32a5a274a253a472a2b152b1b261326142b021b03210a4b842a78493ba53a253a2b152b1b26121b0a4b8a3b8a1b598b361b38493b263ba5353b143b1b031)) = box27702_11_gram64_run0 := by decide +kernel

private theorem box27702_11_gram64_run : box27702_11_gram63_left.bind (run row27702Orientation.signs 31 0x32a5a274a253a472a2b152b1b261326142b021b03210a4b842a78493ba53a253a2b152b1b26121b0a4b8a3b8a1b598b361b38493b263ba5353b143b1b031) = box27702_11_gram64_run0 :=
  box27702_11_gram64_run0_eq

def box27702_11_gram64 : Tree 12 := .close 31 0x32a5a274a253a472a2b152b1b261326142b021b03210a4b842a78493ba53a253a2b152b1b26121b0a4b8a3b8a1b598b361b38493b263ba5353b143b1b031
private theorem box27702_11_gram64_checked : box27702_11_gram64.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram63_left = true :=
  Tree.checkToFrom_close_eq box27702_11_gram64_run (by decide +kernel)

private def box27702_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram63_right.bind (run row27702Orientation.signs 32 0x42a7a295a274a972a472974252b142b1a281b26182619241423121303210a9b8a4b842a7a1b5a295ba8586b361b384939283856392638163ba5352b14391b2618261326121b0a49086b963b9a9b8a3b8a0b5a095ba8598b386b395b385b365b391b381b361b3b2638263905353b132b150b1b031))).map Grid.toRows)
private def box27702_11_gram65_run0 : Option (Grid 12) := box27702_11_gram65_run0Rows.map Grid.ofRows
private theorem box27702_11_gram65_run0_eq : (box27702_11_gram63_right.bind (run row27702Orientation.signs 32 0x42a7a295a274a972a472974252b142b1a281b26182619241423121303210a9b8a4b842a7a1b5a295ba8586b361b384939283856392638163ba5352b14391b2618261326121b0a49086b963b9a9b8a3b8a0b5a095ba8598b386b395b385b365b391b381b361b3b2638263905353b132b150b1b031)) = box27702_11_gram65_run0 := by decide +kernel

private def box27702_11_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram65_run0.bind (run row27702Orientation.signs 26 0x42a7a295a274a972a472974252b142b1a281b26182619241423121303210a9b8a4b842a7a1b5a295ba8586b361b3849392838563))).map Grid.toRows)
private def box27702_11_gram65_run32 : Option (Grid 12) := box27702_11_gram65_run32Rows.map Grid.ofRows
private theorem box27702_11_gram65_run32_eq : (box27702_11_gram65_run0.bind (run row27702Orientation.signs 26 0x42a7a295a274a972a472974252b142b1a281b26182619241423121303210a9b8a4b842a7a1b5a295ba8586b361b3849392838563)) = box27702_11_gram65_run32 := by decide +kernel

private theorem box27702_11_gram65_run : box27702_11_gram63_right.bind (run row27702Orientation.signs 58 0x42a7a295a274a972a472974252b142b1a281b26182619241423121303210a9b8a4b842a7a1b5a295ba8586b361b384939283856392638163ba5352b14391b2618261326121b0a49086b963b9a9b8a3b8a0b5a095ba8598b386b395b385b365b391b381b361b3b2638263905353b132b150b1b031) = box27702_11_gram65_run32 :=
  run_from_eq row27702Orientation.signs 32 26 0x42a7a295a274a972a472974252b142b1a281b26182619241423121303210a9b8a4b842a7a1b5a295ba8586b361b384939283856392638163ba5352b14391b2618261326121b0a49086b963b9a9b8a3b8a0b5a095ba8598b386b395b385b365b391b381b361b3b2638263905353b132b150b1b031 box27702_11_gram65_run0_eq (box27702_11_gram65_run32_eq)

def box27702_11_gram65 : Tree 12 := .close 58 0x42a7a295a274a972a472974252b142b1a281b26182619241423121303210a9b8a4b842a7a1b5a295ba8586b361b384939283856392638163ba5352b14391b2618261326121b0a49086b963b9a9b8a3b8a0b5a095ba8598b386b395b385b365b391b381b361b3b2638263905353b132b150b1b031
private theorem box27702_11_gram65_checked : box27702_11_gram65.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram63_right = true :=
  Tree.checkToFrom_close_eq box27702_11_gram65_run (by decide +kernel)

def box27702_11_gram63 : Tree 12 := .split 25 0x321021b0b263321021b0b2633210b26152619140a9b861b595b365b3ba5353b1534154b121b0549061b384b143b150b1b031 3 11 (-98805681550216) box27702_11_gram64 box27702_11_gram65
private theorem box27702_11_gram63_checked : box27702_11_gram63.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram61_right = true :=
  Tree.checkToFrom_split_eq box27702_11_gram63_run box27702_11_gram63_left_eq box27702_11_gram63_right_eq box27702_11_gram64_checked box27702_11_gram65_checked

def box27702_11_gram61 : Tree 12 := .split 6 0x86b361b3859363b998b3b031 1 11 (76190932386090) box27702_11_gram62 box27702_11_gram63
private theorem box27702_11_gram61_checked : box27702_11_gram61.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram49_right = true :=
  Tree.checkToFrom_split_eq box27702_11_gram61_run box27702_11_gram61_left_eq box27702_11_gram61_right_eq box27702_11_gram62_checked box27702_11_gram63_checked

def box27702_11_gram49 : Tree 12 := .split 0 0x0 3 11 (-108752539047624) box27702_11_gram50 box27702_11_gram61
private theorem box27702_11_gram49_checked : box27702_11_gram49.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram48_left = true :=
  Tree.checkToFrom_split_eq box27702_11_gram49_run box27702_11_gram49_left_eq box27702_11_gram49_right_eq box27702_11_gram50_checked box27702_11_gram61_checked

private def box27702_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram48_right.bind (run row27702Orientation.signs 5 0x5490a1b550b1b041b031))).map Grid.toRows)
private def box27702_11_gram66_run0 : Option (Grid 12) := box27702_11_gram66_run0Rows.map Grid.ofRows
private theorem box27702_11_gram66_run0_eq : (box27702_11_gram48_right.bind (run row27702Orientation.signs 5 0x5490a1b550b1b041b031)) = box27702_11_gram66_run0 := by decide +kernel

private theorem box27702_11_gram66_run : box27702_11_gram48_right.bind (run row27702Orientation.signs 5 0x5490a1b550b1b041b031) = box27702_11_gram66_run0 :=
  box27702_11_gram66_run0_eq

private def box27702_11_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram66_run0 0 0 3 11 (-108752539047624) false).map Grid.toRows)
private def box27702_11_gram66_left : Option (Grid 12) := box27702_11_gram66_leftRows.map Grid.ofRows
private theorem box27702_11_gram66_left_eq : splitChild? row27702Orientation.signs box27702_11_gram66_run0 0 0 3 11 (-108752539047624) false = box27702_11_gram66_left := by decide +kernel

private def box27702_11_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram66_run0 0 0 3 11 (-108752539047624) true).map Grid.toRows)
private def box27702_11_gram66_right : Option (Grid 12) := box27702_11_gram66_rightRows.map Grid.ofRows
private theorem box27702_11_gram66_right_eq : splitChild? row27702Orientation.signs box27702_11_gram66_run0 0 0 3 11 (-108752539047624) true = box27702_11_gram66_right := by decide +kernel

private def box27702_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram66_left.bind (run row27702Orientation.signs 25 0x52b665b36083534180b46184b49064b361b38493908354b18091403154b086b963b9a3b898b391b3b493ba53914343b1b031))).map Grid.toRows)
private def box27702_11_gram67_run0 : Option (Grid 12) := box27702_11_gram67_run0Rows.map Grid.ofRows
private theorem box27702_11_gram67_run0_eq : (box27702_11_gram66_left.bind (run row27702Orientation.signs 25 0x52b665b36083534180b46184b49064b361b38493908354b18091403154b086b963b9a3b898b391b3b493ba53914343b1b031)) = box27702_11_gram67_run0 := by decide +kernel

private theorem box27702_11_gram67_run : box27702_11_gram66_left.bind (run row27702Orientation.signs 25 0x52b665b36083534180b46184b49064b361b38493908354b18091403154b086b963b9a3b898b391b3b493ba53914343b1b031) = box27702_11_gram67_run0 :=
  box27702_11_gram67_run0_eq

private def box27702_11_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram67_run0 0 0 1 11 (96468917178487) false).map Grid.toRows)
private def box27702_11_gram67_left : Option (Grid 12) := box27702_11_gram67_leftRows.map Grid.ofRows
private theorem box27702_11_gram67_left_eq : splitChild? row27702Orientation.signs box27702_11_gram67_run0 0 0 1 11 (96468917178487) false = box27702_11_gram67_left := by decide +kernel

private def box27702_11_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram67_run0 0 0 1 11 (96468917178487) true).map Grid.toRows)
private def box27702_11_gram67_right : Option (Grid 12) := box27702_11_gram67_rightRows.map Grid.ofRows
private theorem box27702_11_gram67_right_eq : splitChild? row27702Orientation.signs box27702_11_gram67_run0 0 0 1 11 (96468917178487) true = box27702_11_gram67_right := by decide +kernel

private def box27702_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram67_left.bind (run row27702Orientation.signs 26 0x42a7a25342b032b05290a4b892b652b665b39083b263b261534195b052b021b0b4903250618484b154b150b1b261b03152b02160))).map Grid.toRows)
private def box27702_11_gram68_run0 : Option (Grid 12) := box27702_11_gram68_run0Rows.map Grid.ofRows
private theorem box27702_11_gram68_run0_eq : (box27702_11_gram67_left.bind (run row27702Orientation.signs 26 0x42a7a25342b032b05290a4b892b652b665b39083b263b261534195b052b021b0b4903250618484b154b150b1b261b03152b02160)) = box27702_11_gram68_run0 := by decide +kernel

private theorem box27702_11_gram68_run : box27702_11_gram67_left.bind (run row27702Orientation.signs 26 0x42a7a25342b032b05290a4b892b652b665b39083b263b261534195b052b021b0b4903250618484b154b150b1b261b03152b02160) = box27702_11_gram68_run0 :=
  box27702_11_gram68_run0_eq

def box27702_11_gram68 : Tree 12 := .close 26 0x42a7a25342b032b05290a4b892b652b665b39083b263b261534195b052b021b0b4903250618484b154b150b1b261b03152b02160
private theorem box27702_11_gram68_checked : box27702_11_gram68.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram67_left = true :=
  Tree.checkToFrom_close_eq box27702_11_gram68_run (by decide +kernel)

private def box27702_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram67_right.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_11_gram69_run0 : Option (Grid 12) := box27702_11_gram69_run0Rows.map Grid.ofRows
private theorem box27702_11_gram69_run0_eq : (box27702_11_gram67_right.bind (run row27702Orientation.signs 1 0xb031)) = box27702_11_gram69_run0 := by decide +kernel

private theorem box27702_11_gram69_run : box27702_11_gram67_right.bind (run row27702Orientation.signs 1 0xb031) = box27702_11_gram69_run0 :=
  box27702_11_gram69_run0_eq

def box27702_11_gram69 : Tree 12 := .close 1 0xb031
private theorem box27702_11_gram69_checked : box27702_11_gram69.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram67_right = true :=
  Tree.checkToFrom_close_eq box27702_11_gram69_run (by decide +kernel)

def box27702_11_gram67 : Tree 12 := .split 25 0x52b665b36083534180b46184b49064b361b38493908354b18091403154b086b963b9a3b898b391b3b493ba53914343b1b031 1 11 (96468917178487) box27702_11_gram68 box27702_11_gram69
private theorem box27702_11_gram67_checked : box27702_11_gram67.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram66_left = true :=
  Tree.checkToFrom_split_eq box27702_11_gram67_run box27702_11_gram67_left_eq box27702_11_gram67_right_eq box27702_11_gram68_checked box27702_11_gram69_checked

private def box27702_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram66_right.bind (run row27702Orientation.signs 3 0x65b363b998b3))).map Grid.toRows)
private def box27702_11_gram70_run0 : Option (Grid 12) := box27702_11_gram70_run0Rows.map Grid.ofRows
private theorem box27702_11_gram70_run0_eq : (box27702_11_gram66_right.bind (run row27702Orientation.signs 3 0x65b363b998b3)) = box27702_11_gram70_run0 := by decide +kernel

private theorem box27702_11_gram70_run : box27702_11_gram66_right.bind (run row27702Orientation.signs 3 0x65b363b998b3) = box27702_11_gram70_run0 :=
  box27702_11_gram70_run0_eq

private def box27702_11_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram70_run0 0 0 1 11 (96468917178487) false).map Grid.toRows)
private def box27702_11_gram70_left : Option (Grid 12) := box27702_11_gram70_leftRows.map Grid.ofRows
private theorem box27702_11_gram70_left_eq : splitChild? row27702Orientation.signs box27702_11_gram70_run0 0 0 1 11 (96468917178487) false = box27702_11_gram70_left := by decide +kernel

private def box27702_11_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram70_run0 0 0 1 11 (96468917178487) true).map Grid.toRows)
private def box27702_11_gram70_right : Option (Grid 12) := box27702_11_gram70_rightRows.map Grid.ofRows
private theorem box27702_11_gram70_right_eq : splitChild? row27702Orientation.signs box27702_11_gram70_run0 0 0 1 11 (96468917178487) true = box27702_11_gram70_right := by decide +kernel

private def box27702_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram70_left.bind (run row27702Orientation.signs 5 0x8230a6b5403184b143b1))).map Grid.toRows)
private def box27702_11_gram71_run0 : Option (Grid 12) := box27702_11_gram71_run0Rows.map Grid.ofRows
private theorem box27702_11_gram71_run0_eq : (box27702_11_gram70_left.bind (run row27702Orientation.signs 5 0x8230a6b5403184b143b1)) = box27702_11_gram71_run0 := by decide +kernel

private theorem box27702_11_gram71_run : box27702_11_gram70_left.bind (run row27702Orientation.signs 5 0x8230a6b5403184b143b1) = box27702_11_gram71_run0 :=
  box27702_11_gram71_run0_eq

private def box27702_11_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram71_run0 0 0 3 11 (-98805681550216) false).map Grid.toRows)
private def box27702_11_gram71_left : Option (Grid 12) := box27702_11_gram71_leftRows.map Grid.ofRows
private theorem box27702_11_gram71_left_eq : splitChild? row27702Orientation.signs box27702_11_gram71_run0 0 0 3 11 (-98805681550216) false = box27702_11_gram71_left := by decide +kernel

private def box27702_11_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram71_run0 0 0 3 11 (-98805681550216) true).map Grid.toRows)
private def box27702_11_gram71_right : Option (Grid 12) := box27702_11_gram71_rightRows.map Grid.ofRows
private theorem box27702_11_gram71_right_eq : splitChild? row27702Orientation.signs box27702_11_gram71_run0 0 0 3 11 (-98805681550216) true = box27702_11_gram71_right := by decide +kernel

private def box27702_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram71_left.bind (run row27702Orientation.signs 32 0xb42042a7b263a263a2b132b021b0b263a65332b03210a4b865b3b2632190321092b6b263ba53b2615341b490216091403210908360832160618461b380b38493608354b18091914086b963b9a3b898b364b391b380b3b493ba5343b1b031))).map Grid.toRows)
private def box27702_11_gram72_run0 : Option (Grid 12) := box27702_11_gram72_run0Rows.map Grid.ofRows
private theorem box27702_11_gram72_run0_eq : (box27702_11_gram71_left.bind (run row27702Orientation.signs 32 0xb42042a7b263a263a2b132b021b0b263a65332b03210a4b865b3b2632190321092b6b263ba53b2615341b490216091403210908360832160618461b380b38493608354b18091914086b963b9a3b898b364b391b380b3b493ba5343b1b031)) = box27702_11_gram72_run0 := by decide +kernel

private def box27702_11_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram72_run0.bind (run row27702Orientation.signs 15 0xb42042a7b263a263a2b132b021b0b263a65332b03210a4b865b3b2632190))).map Grid.toRows)
private def box27702_11_gram72_run32 : Option (Grid 12) := box27702_11_gram72_run32Rows.map Grid.ofRows
private theorem box27702_11_gram72_run32_eq : (box27702_11_gram72_run0.bind (run row27702Orientation.signs 15 0xb42042a7b263a263a2b132b021b0b263a65332b03210a4b865b3b2632190)) = box27702_11_gram72_run32 := by decide +kernel

private theorem box27702_11_gram72_run : box27702_11_gram71_left.bind (run row27702Orientation.signs 47 0xb42042a7b263a263a2b132b021b0b263a65332b03210a4b865b3b2632190321092b6b263ba53b2615341b490216091403210908360832160618461b380b38493608354b18091914086b963b9a3b898b364b391b380b3b493ba5343b1b031) = box27702_11_gram72_run32 :=
  run_from_eq row27702Orientation.signs 32 15 0xb42042a7b263a263a2b132b021b0b263a65332b03210a4b865b3b2632190321092b6b263ba53b2615341b490216091403210908360832160618461b380b38493608354b18091914086b963b9a3b898b364b391b380b3b493ba5343b1b031 box27702_11_gram72_run0_eq (box27702_11_gram72_run32_eq)

def box27702_11_gram72 : Tree 12 := .close 47 0xb42042a7b263a263a2b132b021b0b263a65332b03210a4b865b3b2632190321092b6b263ba53b2615341b490216091403210908360832160618461b380b38493608354b18091914086b963b9a3b898b364b391b380b3b493ba5343b1b031
private theorem box27702_11_gram72_checked : box27702_11_gram72.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram71_left = true :=
  Tree.checkToFrom_close_eq box27702_11_gram72_run (by decide +kernel)

private def box27702_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram71_right.bind (run row27702Orientation.signs 32 0x42a7a29797a592a5a295a274a972a47252b1a281924121b075909740b24042a7a274a472706297427642a28142b021b042a782b16481a281b2618261526121b081636053a2b1b26121b0a9b8a4b892b6ba8586b365b391b361b384938563b26121b0914086b963b961b598b386b395b365b364b361b3905353b150b1b031))).map Grid.toRows)
private def box27702_11_gram73_run0 : Option (Grid 12) := box27702_11_gram73_run0Rows.map Grid.ofRows
private theorem box27702_11_gram73_run0_eq : (box27702_11_gram71_right.bind (run row27702Orientation.signs 32 0x42a7a29797a592a5a295a274a972a47252b1a281924121b075909740b24042a7a274a472706297427642a28142b021b042a782b16481a281b2618261526121b081636053a2b1b26121b0a9b8a4b892b6ba8586b365b391b361b384938563b26121b0914086b963b961b598b386b395b365b364b361b3905353b150b1b031)) = box27702_11_gram73_run0 := by decide +kernel

private def box27702_11_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram73_run0.bind (run row27702Orientation.signs 31 0x42a7a29797a592a5a295a274a972a47252b1a281924121b075909740b24042a7a274a472706297427642a28142b021b042a782b16481a281b26182615261))).map Grid.toRows)
private def box27702_11_gram73_run32 : Option (Grid 12) := box27702_11_gram73_run32Rows.map Grid.ofRows
private theorem box27702_11_gram73_run32_eq : (box27702_11_gram73_run0.bind (run row27702Orientation.signs 31 0x42a7a29797a592a5a295a274a972a47252b1a281924121b075909740b24042a7a274a472706297427642a28142b021b042a782b16481a281b26182615261)) = box27702_11_gram73_run32 := by decide +kernel

private theorem box27702_11_gram73_run : box27702_11_gram71_right.bind (run row27702Orientation.signs 63 0x42a7a29797a592a5a295a274a972a47252b1a281924121b075909740b24042a7a274a472706297427642a28142b021b042a782b16481a281b2618261526121b081636053a2b1b26121b0a9b8a4b892b6ba8586b365b391b361b384938563b26121b0914086b963b961b598b386b395b365b364b361b3905353b150b1b031) = box27702_11_gram73_run32 :=
  run_from_eq row27702Orientation.signs 32 31 0x42a7a29797a592a5a295a274a972a47252b1a281924121b075909740b24042a7a274a472706297427642a28142b021b042a782b16481a281b2618261526121b081636053a2b1b26121b0a9b8a4b892b6ba8586b365b391b361b384938563b26121b0914086b963b961b598b386b395b365b364b361b3905353b150b1b031 box27702_11_gram73_run0_eq (box27702_11_gram73_run32_eq)

def box27702_11_gram73 : Tree 12 := .close 63 0x42a7a29797a592a5a295a274a972a47252b1a281924121b075909740b24042a7a274a472706297427642a28142b021b042a782b16481a281b2618261526121b081636053a2b1b26121b0a9b8a4b892b6ba8586b365b391b361b384938563b26121b0914086b963b961b598b386b395b365b364b361b3905353b150b1b031
private theorem box27702_11_gram73_checked : box27702_11_gram73.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram71_right = true :=
  Tree.checkToFrom_close_eq box27702_11_gram73_run (by decide +kernel)

def box27702_11_gram71 : Tree 12 := .split 5 0x8230a6b5403184b143b1 3 11 (-98805681550216) box27702_11_gram72 box27702_11_gram73
private theorem box27702_11_gram71_checked : box27702_11_gram71.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram70_left = true :=
  Tree.checkToFrom_split_eq box27702_11_gram71_run box27702_11_gram71_left_eq box27702_11_gram71_right_eq box27702_11_gram72_checked box27702_11_gram73_checked

private def box27702_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram70_right.bind (run row27702Orientation.signs 10 0xa3b8a6b5a1b580b4849384b143b1ba81b041b031))).map Grid.toRows)
private def box27702_11_gram74_run0 : Option (Grid 12) := box27702_11_gram74_run0Rows.map Grid.ofRows
private theorem box27702_11_gram74_run0_eq : (box27702_11_gram70_right.bind (run row27702Orientation.signs 10 0xa3b8a6b5a1b580b4849384b143b1ba81b041b031)) = box27702_11_gram74_run0 := by decide +kernel

private theorem box27702_11_gram74_run : box27702_11_gram70_right.bind (run row27702Orientation.signs 10 0xa3b8a6b5a1b580b4849384b143b1ba81b041b031) = box27702_11_gram74_run0 :=
  box27702_11_gram74_run0_eq

private def box27702_11_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram74_run0 0 0 3 11 (-98805681550216) false).map Grid.toRows)
private def box27702_11_gram74_left : Option (Grid 12) := box27702_11_gram74_leftRows.map Grid.ofRows
private theorem box27702_11_gram74_left_eq : splitChild? row27702Orientation.signs box27702_11_gram74_run0 0 0 3 11 (-98805681550216) false = box27702_11_gram74_left := by decide +kernel

private def box27702_11_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram74_run0 0 0 3 11 (-98805681550216) true).map Grid.toRows)
private def box27702_11_gram74_right : Option (Grid 12) := box27702_11_gram74_rightRows.map Grid.ofRows
private theorem box27702_11_gram74_right_eq : splitChild? row27702Orientation.signs box27702_11_gram74_run0 0 0 3 11 (-98805681550216) true = box27702_11_gram74_right := by decide +kernel

private def box27702_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram74_left.bind (run row27702Orientation.signs 32 0x42a7a263a653a2b1b261534142b032b021603210a4b8618465b384936083ba5354b1b261534121b0a3b8618498b386b364b361b380b3b49354b143b1b431b031))).map Grid.toRows)
private def box27702_11_gram75_run0 : Option (Grid 12) := box27702_11_gram75_run0Rows.map Grid.ofRows
private theorem box27702_11_gram75_run0_eq : (box27702_11_gram74_left.bind (run row27702Orientation.signs 32 0x42a7a263a653a2b1b261534142b032b021603210a4b8618465b384936083ba5354b1b261534121b0a3b8618498b386b364b361b380b3b49354b143b1b431b031)) = box27702_11_gram75_run0 := by decide +kernel

private theorem box27702_11_gram75_run : box27702_11_gram74_left.bind (run row27702Orientation.signs 32 0x42a7a263a653a2b1b261534142b032b021603210a4b8618465b384936083ba5354b1b261534121b0a3b8618498b386b364b361b380b3b49354b143b1b431b031) = box27702_11_gram75_run0 :=
  box27702_11_gram75_run0_eq

def box27702_11_gram75 : Tree 12 := .close 32 0x42a7a263a653a2b1b261534142b032b021603210a4b8618465b384936083ba5354b1b261534121b0a3b8618498b386b364b361b380b3b49354b143b1b431b031
private theorem box27702_11_gram75_checked : box27702_11_gram75.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram74_left = true :=
  Tree.checkToFrom_close_eq box27702_11_gram75_run (by decide +kernel)

private def box27702_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram74_right.bind (run row27702Orientation.signs 32 0xba84a472a2b1ba2142b021b0b24042a7a274a263a672a4727642a2b142b032b021b042a7a274b263a472a2b142b032b021b042a7a295b2635263a2b152b1526132b021b0321092b6b263a653645121b03210a9b8a4b895b365b3ba53b26153412160618461b38493608354b186b963b998b364b380b3b493))).map Grid.toRows)
private def box27702_11_gram76_run0 : Option (Grid 12) := box27702_11_gram76_run0Rows.map Grid.ofRows
private theorem box27702_11_gram76_run0_eq : (box27702_11_gram74_right.bind (run row27702Orientation.signs 32 0xba84a472a2b1ba2142b021b0b24042a7a274a263a672a4727642a2b142b032b021b042a7a274b263a472a2b142b032b021b042a7a295b2635263a2b152b1526132b021b0321092b6b263a653645121b03210a9b8a4b895b365b3ba53b26153412160618461b38493608354b186b963b998b364b380b3b493)) = box27702_11_gram76_run0 := by decide +kernel

private def box27702_11_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram76_run0.bind (run row27702Orientation.signs 28 0xba84a472a2b1ba2142b021b0b24042a7a274a263a672a4727642a2b142b032b021b042a7a274b263a472a2b142b032b021b042a7a295b263))).map Grid.toRows)
private def box27702_11_gram76_run32 : Option (Grid 12) := box27702_11_gram76_run32Rows.map Grid.ofRows
private theorem box27702_11_gram76_run32_eq : (box27702_11_gram76_run0.bind (run row27702Orientation.signs 28 0xba84a472a2b1ba2142b021b0b24042a7a274a263a672a4727642a2b142b032b021b042a7a274b263a472a2b142b032b021b042a7a295b263)) = box27702_11_gram76_run32 := by decide +kernel

private theorem box27702_11_gram76_run : box27702_11_gram74_right.bind (run row27702Orientation.signs 60 0xba84a472a2b1ba2142b021b0b24042a7a274a263a672a4727642a2b142b032b021b042a7a274b263a472a2b142b032b021b042a7a295b2635263a2b152b1526132b021b0321092b6b263a653645121b03210a9b8a4b895b365b3ba53b26153412160618461b38493608354b186b963b998b364b380b3b493) = box27702_11_gram76_run32 :=
  run_from_eq row27702Orientation.signs 32 28 0xba84a472a2b1ba2142b021b0b24042a7a274a263a672a4727642a2b142b032b021b042a7a274b263a472a2b142b032b021b042a7a295b2635263a2b152b1526132b021b0321092b6b263a653645121b03210a9b8a4b895b365b3ba53b26153412160618461b38493608354b186b963b998b364b380b3b493 box27702_11_gram76_run0_eq (box27702_11_gram76_run32_eq)

def box27702_11_gram76 : Tree 12 := .close 60 0xba84a472a2b1ba2142b021b0b24042a7a274a263a672a4727642a2b142b032b021b042a7a274b263a472a2b142b032b021b042a7a295b2635263a2b152b1526132b021b0321092b6b263a653645121b03210a9b8a4b895b365b3ba53b26153412160618461b38493608354b186b963b998b364b380b3b493
private theorem box27702_11_gram76_checked : box27702_11_gram76.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram74_right = true :=
  Tree.checkToFrom_close_eq box27702_11_gram76_run (by decide +kernel)

def box27702_11_gram74 : Tree 12 := .split 10 0xa3b8a6b5a1b580b4849384b143b1ba81b041b031 3 11 (-98805681550216) box27702_11_gram75 box27702_11_gram76
private theorem box27702_11_gram74_checked : box27702_11_gram74.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram70_right = true :=
  Tree.checkToFrom_split_eq box27702_11_gram74_run box27702_11_gram74_left_eq box27702_11_gram74_right_eq box27702_11_gram75_checked box27702_11_gram76_checked

def box27702_11_gram70 : Tree 12 := .split 3 0x65b363b998b3 1 11 (96468917178487) box27702_11_gram71 box27702_11_gram74
private theorem box27702_11_gram70_checked : box27702_11_gram70.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram66_right = true :=
  Tree.checkToFrom_split_eq box27702_11_gram70_run box27702_11_gram70_left_eq box27702_11_gram70_right_eq box27702_11_gram71_checked box27702_11_gram74_checked

def box27702_11_gram66 : Tree 12 := .split 5 0x5490a1b550b1b041b031 3 11 (-108752539047624) box27702_11_gram67 box27702_11_gram70
private theorem box27702_11_gram66_checked : box27702_11_gram66.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram48_right = true :=
  Tree.checkToFrom_split_eq box27702_11_gram66_run box27702_11_gram66_left_eq box27702_11_gram66_right_eq box27702_11_gram67_checked box27702_11_gram70_checked

def box27702_11_gram48 : Tree 12 := .split 2 0xa3b8ba53 1 11 (86329924782289) box27702_11_gram49 box27702_11_gram66
theorem box27702_11_gram48_checked : box27702_11_gram48.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram47_left = true :=
  Tree.checkToFrom_split_eq box27702_11_gram48_run box27702_11_gram48_left_eq box27702_11_gram48_right_eq box27702_11_gram49_checked box27702_11_gram66_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
