module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box10.Bounds

/-! # Gram checks for row 27702 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram49_left.bind (run row27702Orientation.signs 2 0xa3b8ba53))).map Grid.toRows)
private def box27702_10_gram50_run0 : Option (Grid 12) := box27702_10_gram50_run0Rows.map Grid.ofRows
private theorem box27702_10_gram50_run0_eq : (box27702_10_gram49_left.bind (run row27702Orientation.signs 2 0xa3b8ba53)) = box27702_10_gram50_run0 := by decide +kernel

private theorem box27702_10_gram50_run : box27702_10_gram49_left.bind (run row27702Orientation.signs 2 0xa3b8ba53) = box27702_10_gram50_run0 :=
  box27702_10_gram50_run0_eq

private def box27702_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram50_run0 0 0 1 11 (85943371418467) false).map Grid.toRows)
private def box27702_10_gram50_left : Option (Grid 12) := box27702_10_gram50_leftRows.map Grid.ofRows
private theorem box27702_10_gram50_left_eq : splitChild? row27702Orientation.signs box27702_10_gram50_run0 0 0 1 11 (85943371418467) false = box27702_10_gram50_left := by decide +kernel

private def box27702_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram50_run0 0 0 1 11 (85943371418467) true).map Grid.toRows)
private def box27702_10_gram50_right : Option (Grid 12) := box27702_10_gram50_rightRows.map Grid.ofRows
private theorem box27702_10_gram50_right_eq : splitChild? row27702Orientation.signs box27702_10_gram50_run0 0 0 1 11 (85943371418467) true = box27702_10_gram50_right := by decide +kernel

private theorem box27702_10_gram51_run : box27702_10_gram50_left.bind (run row27702Orientation.signs 0 0x0) = box27702_10_gram50_left :=
  run_from_zero row27702Orientation.signs 0 box27702_10_gram50_left

private def box27702_10_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram50_left 0 0 3 11 (-108133919378904) false).map Grid.toRows)
private def box27702_10_gram51_left : Option (Grid 12) := box27702_10_gram51_leftRows.map Grid.ofRows
private theorem box27702_10_gram51_left_eq : splitChild? row27702Orientation.signs box27702_10_gram50_left 0 0 3 11 (-108133919378904) false = box27702_10_gram51_left := by decide +kernel

private def box27702_10_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram50_left 0 0 3 11 (-108133919378904) true).map Grid.toRows)
private def box27702_10_gram51_right : Option (Grid 12) := box27702_10_gram51_rightRows.map Grid.ofRows
private theorem box27702_10_gram51_right_eq : splitChild? row27702Orientation.signs box27702_10_gram50_left 0 0 3 11 (-108133919378904) true = box27702_10_gram51_right := by decide +kernel

private def box27702_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram51_left.bind (run row27702Orientation.signs 5 0x65b363b9a3b898b3ba53))).map Grid.toRows)
private def box27702_10_gram52_run0 : Option (Grid 12) := box27702_10_gram52_run0Rows.map Grid.ofRows
private theorem box27702_10_gram52_run0_eq : (box27702_10_gram51_left.bind (run row27702Orientation.signs 5 0x65b363b9a3b898b3ba53)) = box27702_10_gram52_run0 := by decide +kernel

private theorem box27702_10_gram52_run : box27702_10_gram51_left.bind (run row27702Orientation.signs 5 0x65b363b9a3b898b3ba53) = box27702_10_gram52_run0 :=
  box27702_10_gram52_run0_eq

private def box27702_10_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram52_run0 0 0 1 11 (75687095992764) false).map Grid.toRows)
private def box27702_10_gram52_left : Option (Grid 12) := box27702_10_gram52_leftRows.map Grid.ofRows
private theorem box27702_10_gram52_left_eq : splitChild? row27702Orientation.signs box27702_10_gram52_run0 0 0 1 11 (75687095992764) false = box27702_10_gram52_left := by decide +kernel

private def box27702_10_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram52_run0 0 0 1 11 (75687095992764) true).map Grid.toRows)
private def box27702_10_gram52_right : Option (Grid 12) := box27702_10_gram52_rightRows.map Grid.ofRows
private theorem box27702_10_gram52_right_eq : splitChild? row27702Orientation.signs box27702_10_gram52_run0 0 0 1 11 (75687095992764) true = box27702_10_gram52_right := by decide +kernel

private def box27702_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram52_left.bind (run row27702Orientation.signs 5 0xa6b54031849384b143b1))).map Grid.toRows)
private def box27702_10_gram53_run0 : Option (Grid 12) := box27702_10_gram53_run0Rows.map Grid.ofRows
private theorem box27702_10_gram53_run0_eq : (box27702_10_gram52_left.bind (run row27702Orientation.signs 5 0xa6b54031849384b143b1)) = box27702_10_gram53_run0 := by decide +kernel

private theorem box27702_10_gram53_run : box27702_10_gram52_left.bind (run row27702Orientation.signs 5 0xa6b54031849384b143b1) = box27702_10_gram53_run0 :=
  box27702_10_gram53_run0_eq

private def box27702_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram53_run0 0 0 3 11 (-118105695252491) false).map Grid.toRows)
private def box27702_10_gram53_left : Option (Grid 12) := box27702_10_gram53_leftRows.map Grid.ofRows
private theorem box27702_10_gram53_left_eq : splitChild? row27702Orientation.signs box27702_10_gram53_run0 0 0 3 11 (-118105695252491) false = box27702_10_gram53_left := by decide +kernel

private def box27702_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram53_run0 0 0 3 11 (-118105695252491) true).map Grid.toRows)
private def box27702_10_gram53_right : Option (Grid 12) := box27702_10_gram53_rightRows.map Grid.ofRows
private theorem box27702_10_gram53_right_eq : splitChild? row27702Orientation.signs box27702_10_gram53_run0 0 0 3 11 (-118105695252491) true = box27702_10_gram53_right := by decide +kernel

private def box27702_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram53_left.bind (run row27702Orientation.signs 30 0x61b565b3534152b06083b06254b1b490216052b6618465b361b380b38493b0839083608380915490914086b963b9a3b898b364b391b3ba5350b1b031))).map Grid.toRows)
private def box27702_10_gram54_run0 : Option (Grid 12) := box27702_10_gram54_run0Rows.map Grid.ofRows
private theorem box27702_10_gram54_run0_eq : (box27702_10_gram53_left.bind (run row27702Orientation.signs 30 0x61b565b3534152b06083b06254b1b490216052b6618465b361b380b38493b0839083608380915490914086b963b9a3b898b364b391b3ba5350b1b031)) = box27702_10_gram54_run0 := by decide +kernel

private theorem box27702_10_gram54_run : box27702_10_gram53_left.bind (run row27702Orientation.signs 30 0x61b565b3534152b06083b06254b1b490216052b6618465b361b380b38493b0839083608380915490914086b963b9a3b898b364b391b3ba5350b1b031) = box27702_10_gram54_run0 :=
  box27702_10_gram54_run0_eq

private def box27702_10_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram54_run0 0 0 1 11 (70558958279912) false).map Grid.toRows)
private def box27702_10_gram54_left : Option (Grid 12) := box27702_10_gram54_leftRows.map Grid.ofRows
private theorem box27702_10_gram54_left_eq : splitChild? row27702Orientation.signs box27702_10_gram54_run0 0 0 1 11 (70558958279912) false = box27702_10_gram54_left := by decide +kernel

private def box27702_10_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram54_run0 0 0 1 11 (70558958279912) true).map Grid.toRows)
private def box27702_10_gram54_right : Option (Grid 12) := box27702_10_gram54_rightRows.map Grid.ofRows
private theorem box27702_10_gram54_right_eq : splitChild? row27702Orientation.signs box27702_10_gram54_run0 0 0 1 11 (70558958279912) true = box27702_10_gram54_right := by decide +kernel

private def box27702_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram54_left.bind (run row27702Orientation.signs 16 0xb42042a7a263a2b1b2613250a4b852b6a1b561b565b3ba53a65353b150b1b031))).map Grid.toRows)
private def box27702_10_gram55_run0 : Option (Grid 12) := box27702_10_gram55_run0Rows.map Grid.ofRows
private theorem box27702_10_gram55_run0_eq : (box27702_10_gram54_left.bind (run row27702Orientation.signs 16 0xb42042a7a263a2b1b2613250a4b852b6a1b561b565b3ba53a65353b150b1b031)) = box27702_10_gram55_run0 := by decide +kernel

private theorem box27702_10_gram55_run : box27702_10_gram54_left.bind (run row27702Orientation.signs 16 0xb42042a7a263a2b1b2613250a4b852b6a1b561b565b3ba53a65353b150b1b031) = box27702_10_gram55_run0 :=
  box27702_10_gram55_run0_eq

def box27702_10_gram55 : Tree 12 := .close 16 0xb42042a7a263a2b1b2613250a4b852b6a1b561b565b3ba53a65353b150b1b031
private theorem box27702_10_gram55_checked : box27702_10_gram55.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram54_left = true :=
  Tree.checkToFrom_close_eq box27702_10_gram55_run (by decide +kernel)

private def box27702_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram54_right.bind (run row27702Orientation.signs 17 0xb42042a7b263a263a653a2535261534121603250a4b861b360b254b150b1b261b031))).map Grid.toRows)
private def box27702_10_gram56_run0 : Option (Grid 12) := box27702_10_gram56_run0Rows.map Grid.ofRows
private theorem box27702_10_gram56_run0_eq : (box27702_10_gram54_right.bind (run row27702Orientation.signs 17 0xb42042a7b263a263a653a2535261534121603250a4b861b360b254b150b1b261b031)) = box27702_10_gram56_run0 := by decide +kernel

private theorem box27702_10_gram56_run : box27702_10_gram54_right.bind (run row27702Orientation.signs 17 0xb42042a7b263a263a653a2535261534121603250a4b861b360b254b150b1b261b031) = box27702_10_gram56_run0 :=
  box27702_10_gram56_run0_eq

def box27702_10_gram56 : Tree 12 := .close 17 0xb42042a7b263a263a653a2535261534121603250a4b861b360b254b150b1b261b031
private theorem box27702_10_gram56_checked : box27702_10_gram56.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram54_right = true :=
  Tree.checkToFrom_close_eq box27702_10_gram56_run (by decide +kernel)

def box27702_10_gram54 : Tree 12 := .split 30 0x61b565b3534152b06083b06254b1b490216052b6618465b361b380b38493b0839083608380915490914086b963b9a3b898b364b391b3ba5350b1b031 1 11 (70558958279912) box27702_10_gram55 box27702_10_gram56
private theorem box27702_10_gram54_checked : box27702_10_gram54.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram53_left = true :=
  Tree.checkToFrom_split_eq box27702_10_gram54_run box27702_10_gram54_left_eq box27702_10_gram54_right_eq box27702_10_gram55_checked box27702_10_gram56_checked

private def box27702_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram53_right.bind (run row27702Orientation.signs 32 0xa274a253a472a2b152b142b1b261326121b03210a4b842a7a1b5a4b361b38493b263ba53a25353b143b152b1b261534152b021b0b490321061b991b361b3908354b180b1b26121b0549063b991b8618498b386b364b381b361b350b1b031))).map Grid.toRows)
private def box27702_10_gram57_run0 : Option (Grid 12) := box27702_10_gram57_run0Rows.map Grid.ofRows
private theorem box27702_10_gram57_run0_eq : (box27702_10_gram53_right.bind (run row27702Orientation.signs 32 0xa274a253a472a2b152b142b1b261326121b03210a4b842a7a1b5a4b361b38493b263ba53a25353b143b152b1b261534152b021b0b490321061b991b361b3908354b180b1b26121b0549063b991b8618498b386b364b381b361b350b1b031)) = box27702_10_gram57_run0 := by decide +kernel

private def box27702_10_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram57_run0.bind (run row27702Orientation.signs 15 0xa274a253a472a2b152b142b1b261326121b03210a4b842a7a1b5a4b361b3))).map Grid.toRows)
private def box27702_10_gram57_run32 : Option (Grid 12) := box27702_10_gram57_run32Rows.map Grid.ofRows
private theorem box27702_10_gram57_run32_eq : (box27702_10_gram57_run0.bind (run row27702Orientation.signs 15 0xa274a253a472a2b152b142b1b261326121b03210a4b842a7a1b5a4b361b3)) = box27702_10_gram57_run32 := by decide +kernel

private theorem box27702_10_gram57_run : box27702_10_gram53_right.bind (run row27702Orientation.signs 47 0xa274a253a472a2b152b142b1b261326121b03210a4b842a7a1b5a4b361b38493b263ba53a25353b143b152b1b261534152b021b0b490321061b991b361b3908354b180b1b26121b0549063b991b8618498b386b364b381b361b350b1b031) = box27702_10_gram57_run32 :=
  run_from_eq row27702Orientation.signs 32 15 0xa274a253a472a2b152b142b1b261326121b03210a4b842a7a1b5a4b361b38493b263ba53a25353b143b152b1b261534152b021b0b490321061b991b361b3908354b180b1b26121b0549063b991b8618498b386b364b381b361b350b1b031 box27702_10_gram57_run0_eq (box27702_10_gram57_run32_eq)

def box27702_10_gram57 : Tree 12 := .close 47 0xa274a253a472a2b152b142b1b261326121b03210a4b842a7a1b5a4b361b38493b263ba53a25353b143b152b1b261534152b021b0b490321061b991b361b3908354b180b1b26121b0549063b991b8618498b386b364b381b361b350b1b031
private theorem box27702_10_gram57_checked : box27702_10_gram57.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram53_right = true :=
  Tree.checkToFrom_close_eq box27702_10_gram57_run (by decide +kernel)

def box27702_10_gram53 : Tree 12 := .split 5 0xa6b54031849384b143b1 3 11 (-118105695252491) box27702_10_gram54 box27702_10_gram57
private theorem box27702_10_gram53_checked : box27702_10_gram53.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram52_left = true :=
  Tree.checkToFrom_split_eq box27702_10_gram53_run box27702_10_gram53_left_eq box27702_10_gram53_right_eq box27702_10_gram54_checked box27702_10_gram57_checked

private def box27702_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram52_right.bind (run row27702Orientation.signs 10 0x534154b1403152b05490a6b543b150b1b041b031))).map Grid.toRows)
private def box27702_10_gram58_run0 : Option (Grid 12) := box27702_10_gram58_run0Rows.map Grid.ofRows
private theorem box27702_10_gram58_run0_eq : (box27702_10_gram52_right.bind (run row27702Orientation.signs 10 0x534154b1403152b05490a6b543b150b1b041b031)) = box27702_10_gram58_run0 := by decide +kernel

private theorem box27702_10_gram58_run : box27702_10_gram52_right.bind (run row27702Orientation.signs 10 0x534154b1403152b05490a6b543b150b1b041b031) = box27702_10_gram58_run0 :=
  box27702_10_gram58_run0_eq

private def box27702_10_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram58_run0 0 0 3 11 (-118105695252491) false).map Grid.toRows)
private def box27702_10_gram58_left : Option (Grid 12) := box27702_10_gram58_leftRows.map Grid.ofRows
private theorem box27702_10_gram58_left_eq : splitChild? row27702Orientation.signs box27702_10_gram58_run0 0 0 3 11 (-118105695252491) false = box27702_10_gram58_left := by decide +kernel

private def box27702_10_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram58_run0 0 0 3 11 (-118105695252491) true).map Grid.toRows)
private def box27702_10_gram58_right : Option (Grid 12) := box27702_10_gram58_rightRows.map Grid.ofRows
private theorem box27702_10_gram58_right_eq : splitChild? row27702Orientation.signs box27702_10_gram58_run0 0 0 3 11 (-118105695252491) true = box27702_10_gram58_right := by decide +kernel

private def box27702_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram58_left.bind (run row27702Orientation.signs 15 0xb42042a7b263a263a653325063b9a4b8a3b852b665b38493ba5350b1b031))).map Grid.toRows)
private def box27702_10_gram59_run0 : Option (Grid 12) := box27702_10_gram59_run0Rows.map Grid.ofRows
private theorem box27702_10_gram59_run0_eq : (box27702_10_gram58_left.bind (run row27702Orientation.signs 15 0xb42042a7b263a263a653325063b9a4b8a3b852b665b38493ba5350b1b031)) = box27702_10_gram59_run0 := by decide +kernel

private theorem box27702_10_gram59_run : box27702_10_gram58_left.bind (run row27702Orientation.signs 15 0xb42042a7b263a263a653325063b9a4b8a3b852b665b38493ba5350b1b031) = box27702_10_gram59_run0 :=
  box27702_10_gram59_run0_eq

def box27702_10_gram59 : Tree 12 := .close 15 0xb42042a7b263a263a653325063b9a4b8a3b852b665b38493ba5350b1b031
private theorem box27702_10_gram59_checked : box27702_10_gram59.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram58_left = true :=
  Tree.checkToFrom_close_eq box27702_10_gram59_run (by decide +kernel)

private def box27702_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram58_right.bind (run row27702Orientation.signs 32 0xb42042a7a2633210a2b1219092b6b263a653b26121603210a4b8a1b561b565b3ba535341216061b565b354b15341b490b06254b1b4909083608361b380b38493809186b963b998b391b3))).map Grid.toRows)
private def box27702_10_gram60_run0 : Option (Grid 12) := box27702_10_gram60_run0Rows.map Grid.ofRows
private theorem box27702_10_gram60_run0_eq : (box27702_10_gram58_right.bind (run row27702Orientation.signs 32 0xb42042a7a2633210a2b1219092b6b263a653b26121603210a4b8a1b561b565b3ba535341216061b565b354b15341b490b06254b1b4909083608361b380b38493809186b963b998b391b3)) = box27702_10_gram60_run0 := by decide +kernel

private def box27702_10_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram60_run0.bind (run row27702Orientation.signs 5 0xb42042a7a2633210a2b1))).map Grid.toRows)
private def box27702_10_gram60_run32 : Option (Grid 12) := box27702_10_gram60_run32Rows.map Grid.ofRows
private theorem box27702_10_gram60_run32_eq : (box27702_10_gram60_run0.bind (run row27702Orientation.signs 5 0xb42042a7a2633210a2b1)) = box27702_10_gram60_run32 := by decide +kernel

private theorem box27702_10_gram60_run : box27702_10_gram58_right.bind (run row27702Orientation.signs 37 0xb42042a7a2633210a2b1219092b6b263a653b26121603210a4b8a1b561b565b3ba535341216061b565b354b15341b490b06254b1b4909083608361b380b38493809186b963b998b391b3) = box27702_10_gram60_run32 :=
  run_from_eq row27702Orientation.signs 32 5 0xb42042a7a2633210a2b1219092b6b263a653b26121603210a4b8a1b561b565b3ba535341216061b565b354b15341b490b06254b1b4909083608361b380b38493809186b963b998b391b3 box27702_10_gram60_run0_eq (box27702_10_gram60_run32_eq)

def box27702_10_gram60 : Tree 12 := .close 37 0xb42042a7a2633210a2b1219092b6b263a653b26121603210a4b8a1b561b565b3ba535341216061b565b354b15341b490b06254b1b4909083608361b380b38493809186b963b998b391b3
private theorem box27702_10_gram60_checked : box27702_10_gram60.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram58_right = true :=
  Tree.checkToFrom_close_eq box27702_10_gram60_run (by decide +kernel)

def box27702_10_gram58 : Tree 12 := .split 10 0x534154b1403152b05490a6b543b150b1b041b031 3 11 (-118105695252491) box27702_10_gram59 box27702_10_gram60
private theorem box27702_10_gram58_checked : box27702_10_gram58.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram52_right = true :=
  Tree.checkToFrom_split_eq box27702_10_gram58_run box27702_10_gram58_left_eq box27702_10_gram58_right_eq box27702_10_gram59_checked box27702_10_gram60_checked

def box27702_10_gram52 : Tree 12 := .split 5 0x65b363b9a3b898b3ba53 1 11 (75687095992764) box27702_10_gram53 box27702_10_gram58
private theorem box27702_10_gram52_checked : box27702_10_gram52.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram51_left = true :=
  Tree.checkToFrom_split_eq box27702_10_gram52_run box27702_10_gram52_left_eq box27702_10_gram52_right_eq box27702_10_gram53_checked box27702_10_gram58_checked

private def box27702_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram51_right.bind (run row27702Orientation.signs 6 0x856386b365b363b998b3b031))).map Grid.toRows)
private def box27702_10_gram61_run0 : Option (Grid 12) := box27702_10_gram61_run0Rows.map Grid.ofRows
private theorem box27702_10_gram61_run0_eq : (box27702_10_gram51_right.bind (run row27702Orientation.signs 6 0x856386b365b363b998b3b031)) = box27702_10_gram61_run0 := by decide +kernel

private theorem box27702_10_gram61_run : box27702_10_gram51_right.bind (run row27702Orientation.signs 6 0x856386b365b363b998b3b031) = box27702_10_gram61_run0 :=
  box27702_10_gram61_run0_eq

private def box27702_10_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram61_run0 0 0 1 11 (75687095992764) false).map Grid.toRows)
private def box27702_10_gram61_left : Option (Grid 12) := box27702_10_gram61_leftRows.map Grid.ofRows
private theorem box27702_10_gram61_left_eq : splitChild? row27702Orientation.signs box27702_10_gram61_run0 0 0 1 11 (75687095992764) false = box27702_10_gram61_left := by decide +kernel

private def box27702_10_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram61_run0 0 0 1 11 (75687095992764) true).map Grid.toRows)
private def box27702_10_gram61_right : Option (Grid 12) := box27702_10_gram61_rightRows.map Grid.ofRows
private theorem box27702_10_gram61_right_eq : splitChild? row27702Orientation.signs box27702_10_gram61_run0 0 0 1 11 (75687095992764) true = box27702_10_gram61_right := by decide +kernel

private def box27702_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram61_left.bind (run row27702Orientation.signs 32 0xb962b2419241213042a7a274a472a2b142b1b261326121303210a4b842a7a1b5ba85a253613285b184b152b1b2613261213032108163a2b1b261326121b0a4b8ba8591b361b3b26385b1b261526121b0321091b8a1b561b565b381b3849384b153b143b1b03121b0))).map Grid.toRows)
private def box27702_10_gram62_run0 : Option (Grid 12) := box27702_10_gram62_run0Rows.map Grid.ofRows
private theorem box27702_10_gram62_run0_eq : (box27702_10_gram61_left.bind (run row27702Orientation.signs 32 0xb962b2419241213042a7a274a472a2b142b1b261326121303210a4b842a7a1b5ba85a253613285b184b152b1b2613261213032108163a2b1b261326121b0a4b8ba8591b361b3b26385b1b261526121b0321091b8a1b561b565b381b3849384b153b143b1b03121b0)) = box27702_10_gram62_run0 := by decide +kernel

private def box27702_10_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram62_run0.bind (run row27702Orientation.signs 20 0xb962b2419241213042a7a274a472a2b142b1b261326121303210a4b842a7a1b5ba85a253613285b1))).map Grid.toRows)
private def box27702_10_gram62_run32 : Option (Grid 12) := box27702_10_gram62_run32Rows.map Grid.ofRows
private theorem box27702_10_gram62_run32_eq : (box27702_10_gram62_run0.bind (run row27702Orientation.signs 20 0xb962b2419241213042a7a274a472a2b142b1b261326121303210a4b842a7a1b5ba85a253613285b1)) = box27702_10_gram62_run32 := by decide +kernel

private theorem box27702_10_gram62_run : box27702_10_gram61_left.bind (run row27702Orientation.signs 52 0xb962b2419241213042a7a274a472a2b142b1b261326121303210a4b842a7a1b5ba85a253613285b184b152b1b2613261213032108163a2b1b261326121b0a4b8ba8591b361b3b26385b1b261526121b0321091b8a1b561b565b381b3849384b153b143b1b03121b0) = box27702_10_gram62_run32 :=
  run_from_eq row27702Orientation.signs 32 20 0xb962b2419241213042a7a274a472a2b142b1b261326121303210a4b842a7a1b5ba85a253613285b184b152b1b2613261213032108163a2b1b261326121b0a4b8ba8591b361b3b26385b1b261526121b0321091b8a1b561b565b381b3849384b153b143b1b03121b0 box27702_10_gram62_run0_eq (box27702_10_gram62_run32_eq)

def box27702_10_gram62 : Tree 12 := .close 52 0xb962b2419241213042a7a274a472a2b142b1b261326121303210a4b842a7a1b5ba85a253613285b184b152b1b2613261213032108163a2b1b261326121b0a4b8ba8591b361b3b26385b1b261526121b0321091b8a1b561b565b381b3849384b153b143b1b03121b0
private theorem box27702_10_gram62_checked : box27702_10_gram62.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram61_left = true :=
  Tree.checkToFrom_close_eq box27702_10_gram62_run (by decide +kernel)

private def box27702_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram61_right.bind (run row27702Orientation.signs 20 0x21b0a9b8a2b1b26121b0b26182b691b661b3526121b0a1b561b595b365b361b3ba5384b153b1b031))).map Grid.toRows)
private def box27702_10_gram63_run0 : Option (Grid 12) := box27702_10_gram63_run0Rows.map Grid.ofRows
private theorem box27702_10_gram63_run0_eq : (box27702_10_gram61_right.bind (run row27702Orientation.signs 20 0x21b0a9b8a2b1b26121b0b26182b691b661b3526121b0a1b561b595b365b361b3ba5384b153b1b031)) = box27702_10_gram63_run0 := by decide +kernel

private theorem box27702_10_gram63_run : box27702_10_gram61_right.bind (run row27702Orientation.signs 20 0x21b0a9b8a2b1b26121b0b26182b691b661b3526121b0a1b561b595b365b361b3ba5384b153b1b031) = box27702_10_gram63_run0 :=
  box27702_10_gram63_run0_eq

private def box27702_10_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram63_run0 0 0 3 11 (-98162143505317) false).map Grid.toRows)
private def box27702_10_gram63_left : Option (Grid 12) := box27702_10_gram63_leftRows.map Grid.ofRows
private theorem box27702_10_gram63_left_eq : splitChild? row27702Orientation.signs box27702_10_gram63_run0 0 0 3 11 (-98162143505317) false = box27702_10_gram63_left := by decide +kernel

private def box27702_10_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram63_run0 0 0 3 11 (-98162143505317) true).map Grid.toRows)
private def box27702_10_gram63_right : Option (Grid 12) := box27702_10_gram63_rightRows.map Grid.ofRows
private theorem box27702_10_gram63_right_eq : splitChild? row27702Orientation.signs box27702_10_gram63_run0 0 0 3 11 (-98162143505317) true = box27702_10_gram63_right := by decide +kernel

private def box27702_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram63_left.bind (run row27702Orientation.signs 32 0xa094a07440b2a0927092a972a47270629742a2b1924142b021b0b240a9b8a4b842a7a1b5a0958493908360839263ba53a25352b180b1b261326121b063b9a9b8a4b8a3b8ba8598b385b391b381b361b380b38493b263ba5353b143b150b13261b0313210))).map Grid.toRows)
private def box27702_10_gram64_run0 : Option (Grid 12) := box27702_10_gram64_run0Rows.map Grid.ofRows
private theorem box27702_10_gram64_run0_eq : (box27702_10_gram63_left.bind (run row27702Orientation.signs 32 0xa094a07440b2a0927092a972a47270629742a2b1924142b021b0b240a9b8a4b842a7a1b5a0958493908360839263ba53a25352b180b1b261326121b063b9a9b8a4b8a3b8ba8598b385b391b381b361b380b38493b263ba5353b143b150b13261b0313210)) = box27702_10_gram64_run0 := by decide +kernel

private def box27702_10_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram64_run0.bind (run row27702Orientation.signs 18 0xa094a07440b2a0927092a972a47270629742a2b1924142b021b0b240a9b8a4b842a7a1b5))).map Grid.toRows)
private def box27702_10_gram64_run32 : Option (Grid 12) := box27702_10_gram64_run32Rows.map Grid.ofRows
private theorem box27702_10_gram64_run32_eq : (box27702_10_gram64_run0.bind (run row27702Orientation.signs 18 0xa094a07440b2a0927092a972a47270629742a2b1924142b021b0b240a9b8a4b842a7a1b5)) = box27702_10_gram64_run32 := by decide +kernel

private theorem box27702_10_gram64_run : box27702_10_gram63_left.bind (run row27702Orientation.signs 50 0xa094a07440b2a0927092a972a47270629742a2b1924142b021b0b240a9b8a4b842a7a1b5a0958493908360839263ba53a25352b180b1b261326121b063b9a9b8a4b8a3b8ba8598b385b391b381b361b380b38493b263ba5353b143b150b13261b0313210) = box27702_10_gram64_run32 :=
  run_from_eq row27702Orientation.signs 32 18 0xa094a07440b2a0927092a972a47270629742a2b1924142b021b0b240a9b8a4b842a7a1b5a0958493908360839263ba53a25352b180b1b261326121b063b9a9b8a4b8a3b8ba8598b385b391b381b361b380b38493b263ba5353b143b150b13261b0313210 box27702_10_gram64_run0_eq (box27702_10_gram64_run32_eq)

def box27702_10_gram64 : Tree 12 := .close 50 0xa094a07440b2a0927092a972a47270629742a2b1924142b021b0b240a9b8a4b842a7a1b5a0958493908360839263ba53a25352b180b1b261326121b063b9a9b8a4b8a3b8ba8598b385b391b381b361b380b38493b263ba5353b143b150b13261b0313210
private theorem box27702_10_gram64_checked : box27702_10_gram64.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram63_left = true :=
  Tree.checkToFrom_close_eq box27702_10_gram64_run (by decide +kernel)

private def box27702_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram63_right.bind (run row27702Orientation.signs 32 0xa972974242b1a28182619241b42121303210a9b842a7a1b5a295ba8586b392b361b392838563b26352638163ba5352b142b18261326121b0a49086b963b9a9b8a3b8a0b5a095ba8598b386b395b385b365b391b381b361b3b263905353b150b13261b0313210))).map Grid.toRows)
private def box27702_10_gram65_run0 : Option (Grid 12) := box27702_10_gram65_run0Rows.map Grid.ofRows
private theorem box27702_10_gram65_run0_eq : (box27702_10_gram63_right.bind (run row27702Orientation.signs 32 0xa972974242b1a28182619241b42121303210a9b842a7a1b5a295ba8586b392b361b392838563b26352638163ba5352b142b18261326121b0a49086b963b9a9b8a3b8a0b5a095ba8598b386b395b385b365b391b381b361b3b263905353b150b13261b0313210)) = box27702_10_gram65_run0 := by decide +kernel

private def box27702_10_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram65_run0.bind (run row27702Orientation.signs 19 0xa972974242b1a28182619241b42121303210a9b842a7a1b5a295ba8586b392b361b392838563))).map Grid.toRows)
private def box27702_10_gram65_run32 : Option (Grid 12) := box27702_10_gram65_run32Rows.map Grid.ofRows
private theorem box27702_10_gram65_run32_eq : (box27702_10_gram65_run0.bind (run row27702Orientation.signs 19 0xa972974242b1a28182619241b42121303210a9b842a7a1b5a295ba8586b392b361b392838563)) = box27702_10_gram65_run32 := by decide +kernel

private theorem box27702_10_gram65_run : box27702_10_gram63_right.bind (run row27702Orientation.signs 51 0xa972974242b1a28182619241b42121303210a9b842a7a1b5a295ba8586b392b361b392838563b26352638163ba5352b142b18261326121b0a49086b963b9a9b8a3b8a0b5a095ba8598b386b395b385b365b391b381b361b3b263905353b150b13261b0313210) = box27702_10_gram65_run32 :=
  run_from_eq row27702Orientation.signs 32 19 0xa972974242b1a28182619241b42121303210a9b842a7a1b5a295ba8586b392b361b392838563b26352638163ba5352b142b18261326121b0a49086b963b9a9b8a3b8a0b5a095ba8598b386b395b385b365b391b381b361b3b263905353b150b13261b0313210 box27702_10_gram65_run0_eq (box27702_10_gram65_run32_eq)

def box27702_10_gram65 : Tree 12 := .close 51 0xa972974242b1a28182619241b42121303210a9b842a7a1b5a295ba8586b392b361b392838563b26352638163ba5352b142b18261326121b0a49086b963b9a9b8a3b8a0b5a095ba8598b386b395b385b365b391b381b361b3b263905353b150b13261b0313210
private theorem box27702_10_gram65_checked : box27702_10_gram65.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram63_right = true :=
  Tree.checkToFrom_close_eq box27702_10_gram65_run (by decide +kernel)

def box27702_10_gram63 : Tree 12 := .split 20 0x21b0a9b8a2b1b26121b0b26182b691b661b3526121b0a1b561b595b365b361b3ba5384b153b1b031 3 11 (-98162143505317) box27702_10_gram64 box27702_10_gram65
private theorem box27702_10_gram63_checked : box27702_10_gram63.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram61_right = true :=
  Tree.checkToFrom_split_eq box27702_10_gram63_run box27702_10_gram63_left_eq box27702_10_gram63_right_eq box27702_10_gram64_checked box27702_10_gram65_checked

def box27702_10_gram61 : Tree 12 := .split 6 0x856386b365b363b998b3b031 1 11 (75687095992764) box27702_10_gram62 box27702_10_gram63
private theorem box27702_10_gram61_checked : box27702_10_gram61.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram51_right = true :=
  Tree.checkToFrom_split_eq box27702_10_gram61_run box27702_10_gram61_left_eq box27702_10_gram61_right_eq box27702_10_gram62_checked box27702_10_gram63_checked

def box27702_10_gram51 : Tree 12 := .split 0 0x0 3 11 (-108133919378904) box27702_10_gram52 box27702_10_gram61
private theorem box27702_10_gram51_checked : box27702_10_gram51.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram50_left = true :=
  Tree.checkToFrom_split_eq box27702_10_gram51_run box27702_10_gram51_left_eq box27702_10_gram51_right_eq box27702_10_gram52_checked box27702_10_gram61_checked

private def box27702_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram50_right.bind (run row27702Orientation.signs 4 0x549050b1b041b031))).map Grid.toRows)
private def box27702_10_gram66_run0 : Option (Grid 12) := box27702_10_gram66_run0Rows.map Grid.ofRows
private theorem box27702_10_gram66_run0_eq : (box27702_10_gram50_right.bind (run row27702Orientation.signs 4 0x549050b1b041b031)) = box27702_10_gram66_run0 := by decide +kernel

private theorem box27702_10_gram66_run : box27702_10_gram50_right.bind (run row27702Orientation.signs 4 0x549050b1b041b031) = box27702_10_gram66_run0 :=
  box27702_10_gram66_run0_eq

private def box27702_10_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram66_run0 0 0 3 11 (-108133919378904) false).map Grid.toRows)
private def box27702_10_gram66_left : Option (Grid 12) := box27702_10_gram66_leftRows.map Grid.ofRows
private theorem box27702_10_gram66_left_eq : splitChild? row27702Orientation.signs box27702_10_gram66_run0 0 0 3 11 (-108133919378904) false = box27702_10_gram66_left := by decide +kernel

private def box27702_10_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram66_run0 0 0 3 11 (-108133919378904) true).map Grid.toRows)
private def box27702_10_gram66_right : Option (Grid 12) := box27702_10_gram66_rightRows.map Grid.ofRows
private theorem box27702_10_gram66_right_eq : splitChild? row27702Orientation.signs box27702_10_gram66_run0 0 0 3 11 (-108133919378904) true = box27702_10_gram66_right := by decide +kernel

private def box27702_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram66_left.bind (run row27702Orientation.signs 15 0xb4903210a6b565b3849390838091403163b9a3b898b391b3ba5343b1b031))).map Grid.toRows)
private def box27702_10_gram67_run0 : Option (Grid 12) := box27702_10_gram67_run0Rows.map Grid.ofRows
private theorem box27702_10_gram67_run0_eq : (box27702_10_gram66_left.bind (run row27702Orientation.signs 15 0xb4903210a6b565b3849390838091403163b9a3b898b391b3ba5343b1b031)) = box27702_10_gram67_run0 := by decide +kernel

private theorem box27702_10_gram67_run : box27702_10_gram66_left.bind (run row27702Orientation.signs 15 0xb4903210a6b565b3849390838091403163b9a3b898b391b3ba5343b1b031) = box27702_10_gram67_run0 :=
  box27702_10_gram67_run0_eq

private def box27702_10_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram67_run0 0 0 1 11 (96199646844170) false).map Grid.toRows)
private def box27702_10_gram67_left : Option (Grid 12) := box27702_10_gram67_leftRows.map Grid.ofRows
private theorem box27702_10_gram67_left_eq : splitChild? row27702Orientation.signs box27702_10_gram67_run0 0 0 1 11 (96199646844170) false = box27702_10_gram67_left := by decide +kernel

private def box27702_10_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram67_run0 0 0 1 11 (96199646844170) true).map Grid.toRows)
private def box27702_10_gram67_right : Option (Grid 12) := box27702_10_gram67_rightRows.map Grid.ofRows
private theorem box27702_10_gram67_right_eq : splitChild? row27702Orientation.signs box27702_10_gram67_run0 0 0 1 11 (96199646844170) true = box27702_10_gram67_right := by decide +kernel

private def box27702_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram67_left.bind (run row27702Orientation.signs 11 0x80b490835341504152b0b49080b484b154b150b1b031))).map Grid.toRows)
private def box27702_10_gram68_run0 : Option (Grid 12) := box27702_10_gram68_run0Rows.map Grid.ofRows
private theorem box27702_10_gram68_run0_eq : (box27702_10_gram67_left.bind (run row27702Orientation.signs 11 0x80b490835341504152b0b49080b484b154b150b1b031)) = box27702_10_gram68_run0 := by decide +kernel

private theorem box27702_10_gram68_run : box27702_10_gram67_left.bind (run row27702Orientation.signs 11 0x80b490835341504152b0b49080b484b154b150b1b031) = box27702_10_gram68_run0 :=
  box27702_10_gram68_run0_eq

private def box27702_10_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram68_run0 0 0 3 11 (-118105695252491) false).map Grid.toRows)
private def box27702_10_gram68_left : Option (Grid 12) := box27702_10_gram68_leftRows.map Grid.ofRows
private theorem box27702_10_gram68_left_eq : splitChild? row27702Orientation.signs box27702_10_gram68_run0 0 0 3 11 (-118105695252491) false = box27702_10_gram68_left := by decide +kernel

private def box27702_10_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram68_run0 0 0 3 11 (-118105695252491) true).map Grid.toRows)
private def box27702_10_gram68_right : Option (Grid 12) := box27702_10_gram68_rightRows.map Grid.ofRows
private theorem box27702_10_gram68_right_eq : splitChild? row27702Orientation.signs box27702_10_gram68_run0 0 0 3 11 (-118105695252491) true = box27702_10_gram68_right := by decide +kernel

private def box27702_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram68_left.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_10_gram69_run0 : Option (Grid 12) := box27702_10_gram69_run0Rows.map Grid.ofRows
private theorem box27702_10_gram69_run0_eq : (box27702_10_gram68_left.bind (run row27702Orientation.signs 1 0xb031)) = box27702_10_gram69_run0 := by decide +kernel

private theorem box27702_10_gram69_run : box27702_10_gram68_left.bind (run row27702Orientation.signs 1 0xb031) = box27702_10_gram69_run0 :=
  box27702_10_gram69_run0_eq

def box27702_10_gram69 : Tree 12 := .close 1 0xb031
private theorem box27702_10_gram69_checked : box27702_10_gram69.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram68_left = true :=
  Tree.checkToFrom_close_eq box27702_10_gram69_run (by decide +kernel)

private def box27702_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram68_right.bind (run row27702Orientation.signs 32 0xa274a263a653a472a2b142b032b0b49021909140a4b842a792b665b3a2b384939083b263b261b4902160325063b9a4b852b6a1b5618498b365b364b391b361b380b390836083ba53b490))).map Grid.toRows)
private def box27702_10_gram70_run0 : Option (Grid 12) := box27702_10_gram70_run0Rows.map Grid.ofRows
private theorem box27702_10_gram70_run0_eq : (box27702_10_gram68_right.bind (run row27702Orientation.signs 32 0xa274a263a653a472a2b142b032b0b49021909140a4b842a792b665b3a2b384939083b263b261b4902160325063b9a4b852b6a1b5618498b365b364b391b361b380b390836083ba53b490)) = box27702_10_gram70_run0 := by decide +kernel

private def box27702_10_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram70_run0.bind (run row27702Orientation.signs 5 0xa274a263a653a472a2b1))).map Grid.toRows)
private def box27702_10_gram70_run32 : Option (Grid 12) := box27702_10_gram70_run32Rows.map Grid.ofRows
private theorem box27702_10_gram70_run32_eq : (box27702_10_gram70_run0.bind (run row27702Orientation.signs 5 0xa274a263a653a472a2b1)) = box27702_10_gram70_run32 := by decide +kernel

private theorem box27702_10_gram70_run : box27702_10_gram68_right.bind (run row27702Orientation.signs 37 0xa274a263a653a472a2b142b032b0b49021909140a4b842a792b665b3a2b384939083b263b261b4902160325063b9a4b852b6a1b5618498b365b364b391b361b380b390836083ba53b490) = box27702_10_gram70_run32 :=
  run_from_eq row27702Orientation.signs 32 5 0xa274a263a653a472a2b142b032b0b49021909140a4b842a792b665b3a2b384939083b263b261b4902160325063b9a4b852b6a1b5618498b365b364b391b361b380b390836083ba53b490 box27702_10_gram70_run0_eq (box27702_10_gram70_run32_eq)

def box27702_10_gram70 : Tree 12 := .close 37 0xa274a263a653a472a2b142b032b0b49021909140a4b842a792b665b3a2b384939083b263b261b4902160325063b9a4b852b6a1b5618498b365b364b391b361b380b390836083ba53b490
private theorem box27702_10_gram70_checked : box27702_10_gram70.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram68_right = true :=
  Tree.checkToFrom_close_eq box27702_10_gram70_run (by decide +kernel)

def box27702_10_gram68 : Tree 12 := .split 11 0x80b490835341504152b0b49080b484b154b150b1b031 3 11 (-118105695252491) box27702_10_gram69 box27702_10_gram70
private theorem box27702_10_gram68_checked : box27702_10_gram68.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram67_left = true :=
  Tree.checkToFrom_split_eq box27702_10_gram68_run box27702_10_gram68_left_eq box27702_10_gram68_right_eq box27702_10_gram69_checked box27702_10_gram70_checked

private def box27702_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram67_right.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_10_gram71_run0 : Option (Grid 12) := box27702_10_gram71_run0Rows.map Grid.ofRows
private theorem box27702_10_gram71_run0_eq : (box27702_10_gram67_right.bind (run row27702Orientation.signs 1 0xb031)) = box27702_10_gram71_run0 := by decide +kernel

private theorem box27702_10_gram71_run : box27702_10_gram67_right.bind (run row27702Orientation.signs 1 0xb031) = box27702_10_gram71_run0 :=
  box27702_10_gram71_run0_eq

def box27702_10_gram71 : Tree 12 := .close 1 0xb031
private theorem box27702_10_gram71_checked : box27702_10_gram71.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram67_right = true :=
  Tree.checkToFrom_close_eq box27702_10_gram71_run (by decide +kernel)

def box27702_10_gram67 : Tree 12 := .split 15 0xb4903210a6b565b3849390838091403163b9a3b898b391b3ba5343b1b031 1 11 (96199646844170) box27702_10_gram68 box27702_10_gram71
private theorem box27702_10_gram67_checked : box27702_10_gram67.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram66_left = true :=
  Tree.checkToFrom_split_eq box27702_10_gram67_run box27702_10_gram67_left_eq box27702_10_gram67_right_eq box27702_10_gram68_checked box27702_10_gram71_checked

private def box27702_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram66_right.bind (run row27702Orientation.signs 3 0x65b363b998b3))).map Grid.toRows)
private def box27702_10_gram72_run0 : Option (Grid 12) := box27702_10_gram72_run0Rows.map Grid.ofRows
private theorem box27702_10_gram72_run0_eq : (box27702_10_gram66_right.bind (run row27702Orientation.signs 3 0x65b363b998b3)) = box27702_10_gram72_run0 := by decide +kernel

private theorem box27702_10_gram72_run : box27702_10_gram66_right.bind (run row27702Orientation.signs 3 0x65b363b998b3) = box27702_10_gram72_run0 :=
  box27702_10_gram72_run0_eq

private def box27702_10_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram72_run0 0 0 1 11 (96199646844170) false).map Grid.toRows)
private def box27702_10_gram72_left : Option (Grid 12) := box27702_10_gram72_leftRows.map Grid.ofRows
private theorem box27702_10_gram72_left_eq : splitChild? row27702Orientation.signs box27702_10_gram72_run0 0 0 1 11 (96199646844170) false = box27702_10_gram72_left := by decide +kernel

private def box27702_10_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram72_run0 0 0 1 11 (96199646844170) true).map Grid.toRows)
private def box27702_10_gram72_right : Option (Grid 12) := box27702_10_gram72_rightRows.map Grid.ofRows
private theorem box27702_10_gram72_right_eq : splitChild? row27702Orientation.signs box27702_10_gram72_run0 0 0 1 11 (96199646844170) true = box27702_10_gram72_right := by decide +kernel

private def box27702_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram72_left.bind (run row27702Orientation.signs 4 0x8230a6b584b143b1))).map Grid.toRows)
private def box27702_10_gram73_run0 : Option (Grid 12) := box27702_10_gram73_run0Rows.map Grid.ofRows
private theorem box27702_10_gram73_run0_eq : (box27702_10_gram72_left.bind (run row27702Orientation.signs 4 0x8230a6b584b143b1)) = box27702_10_gram73_run0 := by decide +kernel

private theorem box27702_10_gram73_run : box27702_10_gram72_left.bind (run row27702Orientation.signs 4 0x8230a6b584b143b1) = box27702_10_gram73_run0 :=
  box27702_10_gram73_run0_eq

private def box27702_10_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram73_run0 0 0 3 11 (-98162143505317) false).map Grid.toRows)
private def box27702_10_gram73_left : Option (Grid 12) := box27702_10_gram73_leftRows.map Grid.ofRows
private theorem box27702_10_gram73_left_eq : splitChild? row27702Orientation.signs box27702_10_gram73_run0 0 0 3 11 (-98162143505317) false = box27702_10_gram73_left := by decide +kernel

private def box27702_10_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram73_run0 0 0 3 11 (-98162143505317) true).map Grid.toRows)
private def box27702_10_gram73_right : Option (Grid 12) := box27702_10_gram73_rightRows.map Grid.ofRows
private theorem box27702_10_gram73_right_eq : splitChild? row27702Orientation.signs box27702_10_gram73_run0 0 0 3 11 (-98162143505317) true = box27702_10_gram73_right := by decide +kernel

private def box27702_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram73_left.bind (run row27702Orientation.signs 32 0xa472a2b1ba2142b021b0b24042a7a274a263a253a47252b142b032b0219042a792b6b263a253a2b152b132b0219092b6b263526332b0b263a6533210a4b865b3ba535341219092b6b26354b1b261b490216091403210908360832160618461b380b3849360838091403152b0914086b963b9a3b8a1b598b364b391b3ba5343b150b1b031))).map Grid.toRows)
private def box27702_10_gram74_run0 : Option (Grid 12) := box27702_10_gram74_run0Rows.map Grid.ofRows
private theorem box27702_10_gram74_run0_eq : (box27702_10_gram73_left.bind (run row27702Orientation.signs 32 0xa472a2b1ba2142b021b0b24042a7a274a263a253a47252b142b032b0219042a792b6b263a253a2b152b132b0219092b6b263526332b0b263a6533210a4b865b3ba535341219092b6b26354b1b261b490216091403210908360832160618461b380b3849360838091403152b0914086b963b9a3b8a1b598b364b391b3ba5343b150b1b031)) = box27702_10_gram74_run0 := by decide +kernel

private def box27702_10_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram74_run0.bind (run row27702Orientation.signs 32 0xa472a2b1ba2142b021b0b24042a7a274a263a253a47252b142b032b0219042a792b6b263a253a2b152b132b0219092b6b263526332b0b263a6533210a4b865b3ba535341))).map Grid.toRows)
private def box27702_10_gram74_run32 : Option (Grid 12) := box27702_10_gram74_run32Rows.map Grid.ofRows
private theorem box27702_10_gram74_run32_eq : (box27702_10_gram74_run0.bind (run row27702Orientation.signs 32 0xa472a2b1ba2142b021b0b24042a7a274a263a253a47252b142b032b0219042a792b6b263a253a2b152b132b0219092b6b263526332b0b263a6533210a4b865b3ba535341)) = box27702_10_gram74_run32 := by decide +kernel

private def box27702_10_gram74_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram74_run32.bind (run row27702Orientation.signs 2 0xa472a2b1))).map Grid.toRows)
private def box27702_10_gram74_run64 : Option (Grid 12) := box27702_10_gram74_run64Rows.map Grid.ofRows
private theorem box27702_10_gram74_run64_eq : (box27702_10_gram74_run32.bind (run row27702Orientation.signs 2 0xa472a2b1)) = box27702_10_gram74_run64 := by decide +kernel

private theorem box27702_10_gram74_run : box27702_10_gram73_left.bind (run row27702Orientation.signs 66 0xa472a2b1ba2142b021b0b24042a7a274a263a253a47252b142b032b0219042a792b6b263a253a2b152b132b0219092b6b263526332b0b263a6533210a4b865b3ba535341219092b6b26354b1b261b490216091403210908360832160618461b380b3849360838091403152b0914086b963b9a3b8a1b598b364b391b3ba5343b150b1b031) = box27702_10_gram74_run64 :=
  run_from_eq row27702Orientation.signs 32 34 0xa472a2b1ba2142b021b0b24042a7a274a263a253a47252b142b032b0219042a792b6b263a253a2b152b132b0219092b6b263526332b0b263a6533210a4b865b3ba535341219092b6b26354b1b261b490216091403210908360832160618461b380b3849360838091403152b0914086b963b9a3b8a1b598b364b391b3ba5343b150b1b031 box27702_10_gram74_run0_eq (run_from_eq row27702Orientation.signs 32 2 0xa472a2b1ba2142b021b0b24042a7a274a263a253a47252b142b032b0219042a792b6b263a253a2b152b132b0219092b6b263526332b0b263a6533210a4b865b3ba535341 box27702_10_gram74_run32_eq (box27702_10_gram74_run64_eq))

def box27702_10_gram74 : Tree 12 := .close 66 0xa472a2b1ba2142b021b0b24042a7a274a263a253a47252b142b032b0219042a792b6b263a253a2b152b132b0219092b6b263526332b0b263a6533210a4b865b3ba535341219092b6b26354b1b261b490216091403210908360832160618461b380b3849360838091403152b0914086b963b9a3b8a1b598b364b391b3ba5343b150b1b031
private theorem box27702_10_gram74_checked : box27702_10_gram74.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram73_left = true :=
  Tree.checkToFrom_close_eq box27702_10_gram74_run (by decide +kernel)

private def box27702_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram73_right.bind (run row27702Orientation.signs 32 0x208682a5a295a274a972a4729742a2b152b1924121b0b240a9b842a7a274a472a2818261526142b021b0a4b842a792b6a1b58163ba53a2b1b26121b0a4b8a3b8a1b5ba8586b391b361b384938563b26121b086b963b991b861b598b386b395b365b381b361b353b1b031))).map Grid.toRows)
private def box27702_10_gram75_run0 : Option (Grid 12) := box27702_10_gram75_run0Rows.map Grid.ofRows
private theorem box27702_10_gram75_run0_eq : (box27702_10_gram73_right.bind (run row27702Orientation.signs 32 0x208682a5a295a274a972a4729742a2b152b1924121b0b240a9b842a7a274a472a2818261526142b021b0a4b842a792b6a1b58163ba53a2b1b26121b0a4b8a3b8a1b5ba8586b391b361b384938563b26121b086b963b991b861b598b386b395b365b381b361b353b1b031)) = box27702_10_gram75_run0 := by decide +kernel

private def box27702_10_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram75_run0.bind (run row27702Orientation.signs 21 0x208682a5a295a274a972a4729742a2b152b1924121b0b240a9b842a7a274a472a2818261526142b021b0))).map Grid.toRows)
private def box27702_10_gram75_run32 : Option (Grid 12) := box27702_10_gram75_run32Rows.map Grid.ofRows
private theorem box27702_10_gram75_run32_eq : (box27702_10_gram75_run0.bind (run row27702Orientation.signs 21 0x208682a5a295a274a972a4729742a2b152b1924121b0b240a9b842a7a274a472a2818261526142b021b0)) = box27702_10_gram75_run32 := by decide +kernel

private theorem box27702_10_gram75_run : box27702_10_gram73_right.bind (run row27702Orientation.signs 53 0x208682a5a295a274a972a4729742a2b152b1924121b0b240a9b842a7a274a472a2818261526142b021b0a4b842a792b6a1b58163ba53a2b1b26121b0a4b8a3b8a1b5ba8586b391b361b384938563b26121b086b963b991b861b598b386b395b365b381b361b353b1b031) = box27702_10_gram75_run32 :=
  run_from_eq row27702Orientation.signs 32 21 0x208682a5a295a274a972a4729742a2b152b1924121b0b240a9b842a7a274a472a2818261526142b021b0a4b842a792b6a1b58163ba53a2b1b26121b0a4b8a3b8a1b5ba8586b391b361b384938563b26121b086b963b991b861b598b386b395b365b381b361b353b1b031 box27702_10_gram75_run0_eq (box27702_10_gram75_run32_eq)

def box27702_10_gram75 : Tree 12 := .close 53 0x208682a5a295a274a972a4729742a2b152b1924121b0b240a9b842a7a274a472a2818261526142b021b0a4b842a792b6a1b58163ba53a2b1b26121b0a4b8a3b8a1b5ba8586b391b361b384938563b26121b086b963b991b861b598b386b395b365b381b361b353b1b031
private theorem box27702_10_gram75_checked : box27702_10_gram75.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram73_right = true :=
  Tree.checkToFrom_close_eq box27702_10_gram75_run (by decide +kernel)

def box27702_10_gram73 : Tree 12 := .split 4 0x8230a6b584b143b1 3 11 (-98162143505317) box27702_10_gram74 box27702_10_gram75
private theorem box27702_10_gram73_checked : box27702_10_gram73.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram72_left = true :=
  Tree.checkToFrom_split_eq box27702_10_gram73_run box27702_10_gram73_left_eq box27702_10_gram73_right_eq box27702_10_gram74_checked box27702_10_gram75_checked

private def box27702_10_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram72_right.bind (run row27702Orientation.signs 15 0x321080915341403121b0a3b8a6b5a1b591b384b154b143b1ba81b041b031))).map Grid.toRows)
private def box27702_10_gram76_run0 : Option (Grid 12) := box27702_10_gram76_run0Rows.map Grid.ofRows
private theorem box27702_10_gram76_run0_eq : (box27702_10_gram72_right.bind (run row27702Orientation.signs 15 0x321080915341403121b0a3b8a6b5a1b591b384b154b143b1ba81b041b031)) = box27702_10_gram76_run0 := by decide +kernel

private theorem box27702_10_gram76_run : box27702_10_gram72_right.bind (run row27702Orientation.signs 15 0x321080915341403121b0a3b8a6b5a1b591b384b154b143b1ba81b041b031) = box27702_10_gram76_run0 :=
  box27702_10_gram76_run0_eq

private def box27702_10_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram76_run0 0 0 3 11 (-98162143505317) false).map Grid.toRows)
private def box27702_10_gram76_left : Option (Grid 12) := box27702_10_gram76_leftRows.map Grid.ofRows
private theorem box27702_10_gram76_left_eq : splitChild? row27702Orientation.signs box27702_10_gram76_run0 0 0 3 11 (-98162143505317) false = box27702_10_gram76_left := by decide +kernel

private def box27702_10_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram76_run0 0 0 3 11 (-98162143505317) true).map Grid.toRows)
private def box27702_10_gram76_right : Option (Grid 12) := box27702_10_gram76_rightRows.map Grid.ofRows
private theorem box27702_10_gram76_right_eq : splitChild? row27702Orientation.signs box27702_10_gram76_run0 0 0 3 11 (-98162143505317) true = box27702_10_gram76_right := by decide +kernel

private def box27702_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram76_left.bind (run row27702Orientation.signs 27 0x42a7a263a653a2b142b032b0b4902190a4b892b665b384939083b263ba53b26121b063b9a3b8618498b364b361b380b3b4938493b031))).map Grid.toRows)
private def box27702_10_gram77_run0 : Option (Grid 12) := box27702_10_gram77_run0Rows.map Grid.ofRows
private theorem box27702_10_gram77_run0_eq : (box27702_10_gram76_left.bind (run row27702Orientation.signs 27 0x42a7a263a653a2b142b032b0b4902190a4b892b665b384939083b263ba53b26121b063b9a3b8618498b364b361b380b3b4938493b031)) = box27702_10_gram77_run0 := by decide +kernel

private theorem box27702_10_gram77_run : box27702_10_gram76_left.bind (run row27702Orientation.signs 27 0x42a7a263a653a2b142b032b0b4902190a4b892b665b384939083b263ba53b26121b063b9a3b8618498b364b361b380b3b4938493b031) = box27702_10_gram77_run0 :=
  box27702_10_gram77_run0_eq

def box27702_10_gram77 : Tree 12 := .close 27 0x42a7a263a653a2b142b032b0b4902190a4b892b665b384939083b263ba53b26121b063b9a3b8618498b364b361b380b3b4938493b031
private theorem box27702_10_gram77_checked : box27702_10_gram77.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram76_left = true :=
  Tree.checkToFrom_close_eq box27702_10_gram77_run (by decide +kernel)

private def box27702_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram76_right.bind (run row27702Orientation.signs 32 0x208682a552a4a274a472a2b152b1ba2152b042b021b0b24042a7a263a6727642a2b142b021b0321042a7a274b263a472a2b142b021b0321042a7a274b2638263a472a2b142b021b0321042a7b263a2b132b021b0b26332b03210a65321b065b3b263ba53b2618261645153412160a4b8618465b361b384936083856354b1823086b963b998b364b380b3b493ba53))).map Grid.toRows)
private def box27702_10_gram78_run0 : Option (Grid 12) := box27702_10_gram78_run0Rows.map Grid.ofRows
private theorem box27702_10_gram78_run0_eq : (box27702_10_gram76_right.bind (run row27702Orientation.signs 32 0x208682a552a4a274a472a2b152b1ba2152b042b021b0b24042a7a263a6727642a2b142b021b0321042a7a274b263a472a2b142b021b0321042a7a274b2638263a472a2b142b021b0321042a7b263a2b132b021b0b26332b03210a65321b065b3b263ba53b2618261645153412160a4b8618465b361b384936083856354b1823086b963b998b364b380b3b493ba53)) = box27702_10_gram78_run0 := by decide +kernel

private def box27702_10_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram78_run0.bind (run row27702Orientation.signs 32 0x208682a552a4a274a472a2b152b1ba2152b042b021b0b24042a7a263a6727642a2b142b021b0321042a7a274b263a472a2b142b021b0321042a7a274b2638263a472a2b142b021b0321042a7b263))).map Grid.toRows)
private def box27702_10_gram78_run32 : Option (Grid 12) := box27702_10_gram78_run32Rows.map Grid.ofRows
private theorem box27702_10_gram78_run32_eq : (box27702_10_gram78_run0.bind (run row27702Orientation.signs 32 0x208682a552a4a274a472a2b152b1ba2152b042b021b0b24042a7a263a6727642a2b142b021b0321042a7a274b263a472a2b142b021b0321042a7a274b2638263a472a2b142b021b0321042a7b263)) = box27702_10_gram78_run32 := by decide +kernel

private def box27702_10_gram78_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram78_run32.bind (run row27702Orientation.signs 7 0x208682a552a4a274a472a2b152b1))).map Grid.toRows)
private def box27702_10_gram78_run64 : Option (Grid 12) := box27702_10_gram78_run64Rows.map Grid.ofRows
private theorem box27702_10_gram78_run64_eq : (box27702_10_gram78_run32.bind (run row27702Orientation.signs 7 0x208682a552a4a274a472a2b152b1)) = box27702_10_gram78_run64 := by decide +kernel

private theorem box27702_10_gram78_run : box27702_10_gram76_right.bind (run row27702Orientation.signs 71 0x208682a552a4a274a472a2b152b1ba2152b042b021b0b24042a7a263a6727642a2b142b021b0321042a7a274b263a472a2b142b021b0321042a7a274b2638263a472a2b142b021b0321042a7b263a2b132b021b0b26332b03210a65321b065b3b263ba53b2618261645153412160a4b8618465b361b384936083856354b1823086b963b998b364b380b3b493ba53) = box27702_10_gram78_run64 :=
  run_from_eq row27702Orientation.signs 32 39 0x208682a552a4a274a472a2b152b1ba2152b042b021b0b24042a7a263a6727642a2b142b021b0321042a7a274b263a472a2b142b021b0321042a7a274b2638263a472a2b142b021b0321042a7b263a2b132b021b0b26332b03210a65321b065b3b263ba53b2618261645153412160a4b8618465b361b384936083856354b1823086b963b998b364b380b3b493ba53 box27702_10_gram78_run0_eq (run_from_eq row27702Orientation.signs 32 7 0x208682a552a4a274a472a2b152b1ba2152b042b021b0b24042a7a263a6727642a2b142b021b0321042a7a274b263a472a2b142b021b0321042a7a274b2638263a472a2b142b021b0321042a7b263 box27702_10_gram78_run32_eq (box27702_10_gram78_run64_eq))

def box27702_10_gram78 : Tree 12 := .close 71 0x208682a552a4a274a472a2b152b1ba2152b042b021b0b24042a7a263a6727642a2b142b021b0321042a7a274b263a472a2b142b021b0321042a7a274b2638263a472a2b142b021b0321042a7b263a2b132b021b0b26332b03210a65321b065b3b263ba53b2618261645153412160a4b8618465b361b384936083856354b1823086b963b998b364b380b3b493ba53
private theorem box27702_10_gram78_checked : box27702_10_gram78.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram76_right = true :=
  Tree.checkToFrom_close_eq box27702_10_gram78_run (by decide +kernel)

def box27702_10_gram76 : Tree 12 := .split 15 0x321080915341403121b0a3b8a6b5a1b591b384b154b143b1ba81b041b031 3 11 (-98162143505317) box27702_10_gram77 box27702_10_gram78
private theorem box27702_10_gram76_checked : box27702_10_gram76.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram72_right = true :=
  Tree.checkToFrom_split_eq box27702_10_gram76_run box27702_10_gram76_left_eq box27702_10_gram76_right_eq box27702_10_gram77_checked box27702_10_gram78_checked

def box27702_10_gram72 : Tree 12 := .split 3 0x65b363b998b3 1 11 (96199646844170) box27702_10_gram73 box27702_10_gram76
private theorem box27702_10_gram72_checked : box27702_10_gram72.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram66_right = true :=
  Tree.checkToFrom_split_eq box27702_10_gram72_run box27702_10_gram72_left_eq box27702_10_gram72_right_eq box27702_10_gram73_checked box27702_10_gram76_checked

def box27702_10_gram66 : Tree 12 := .split 4 0x549050b1b041b031 3 11 (-108133919378904) box27702_10_gram67 box27702_10_gram72
private theorem box27702_10_gram66_checked : box27702_10_gram66.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram50_right = true :=
  Tree.checkToFrom_split_eq box27702_10_gram66_run box27702_10_gram66_left_eq box27702_10_gram66_right_eq box27702_10_gram67_checked box27702_10_gram72_checked

def box27702_10_gram50 : Tree 12 := .split 2 0xa3b8ba53 1 11 (85943371418467) box27702_10_gram51 box27702_10_gram66
theorem box27702_10_gram50_checked : box27702_10_gram50.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram49_left = true :=
  Tree.checkToFrom_split_eq box27702_10_gram50_run box27702_10_gram50_left_eq box27702_10_gram50_right_eq box27702_10_gram51_checked box27702_10_gram66_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
