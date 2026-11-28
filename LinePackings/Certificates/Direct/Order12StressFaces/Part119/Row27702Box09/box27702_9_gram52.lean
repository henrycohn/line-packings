module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box09.Bounds

/-! # Gram checks for row 27702 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram51_left.bind (run row27702Orientation.signs 2 0xa3b8ba53))).map Grid.toRows)
private def box27702_9_gram52_run0 : Option (Grid 12) := box27702_9_gram52_run0Rows.map Grid.ofRows
private theorem box27702_9_gram52_run0_eq : (box27702_9_gram51_left.bind (run row27702Orientation.signs 2 0xa3b8ba53)) = box27702_9_gram52_run0 := by decide +kernel

private theorem box27702_9_gram52_run : box27702_9_gram51_left.bind (run row27702Orientation.signs 2 0xa3b8ba53) = box27702_9_gram52_run0 :=
  box27702_9_gram52_run0_eq

private def box27702_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram52_run0 0 0 1 11 (85553168844910) false).map Grid.toRows)
private def box27702_9_gram52_left : Option (Grid 12) := box27702_9_gram52_leftRows.map Grid.ofRows
private theorem box27702_9_gram52_left_eq : splitChild? row27702Orientation.signs box27702_9_gram52_run0 0 0 1 11 (85553168844910) false = box27702_9_gram52_left := by decide +kernel

private def box27702_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram52_run0 0 0 1 11 (85553168844910) true).map Grid.toRows)
private def box27702_9_gram52_right : Option (Grid 12) := box27702_9_gram52_rightRows.map Grid.ofRows
private theorem box27702_9_gram52_right_eq : splitChild? row27702Orientation.signs box27702_9_gram52_run0 0 0 1 11 (85553168844910) true = box27702_9_gram52_right := by decide +kernel

private theorem box27702_9_gram53_run : box27702_9_gram52_left.bind (run row27702Orientation.signs 0 0x0) = box27702_9_gram52_left :=
  run_from_zero row27702Orientation.signs 0 box27702_9_gram52_left

private def box27702_9_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram52_left 0 0 3 11 (-107516971090035) false).map Grid.toRows)
private def box27702_9_gram53_left : Option (Grid 12) := box27702_9_gram53_leftRows.map Grid.ofRows
private theorem box27702_9_gram53_left_eq : splitChild? row27702Orientation.signs box27702_9_gram52_left 0 0 3 11 (-107516971090035) false = box27702_9_gram53_left := by decide +kernel

private def box27702_9_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram52_left 0 0 3 11 (-107516971090035) true).map Grid.toRows)
private def box27702_9_gram53_right : Option (Grid 12) := box27702_9_gram53_rightRows.map Grid.ofRows
private theorem box27702_9_gram53_right_eq : splitChild? row27702Orientation.signs box27702_9_gram52_left 0 0 3 11 (-107516971090035) true = box27702_9_gram53_right := by decide +kernel

private def box27702_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram53_left.bind (run row27702Orientation.signs 6 0x63b9a3b898b365b361b3ba53))).map Grid.toRows)
private def box27702_9_gram54_run0 : Option (Grid 12) := box27702_9_gram54_run0Rows.map Grid.ofRows
private theorem box27702_9_gram54_run0_eq : (box27702_9_gram53_left.bind (run row27702Orientation.signs 6 0x63b9a3b898b365b361b3ba53)) = box27702_9_gram54_run0 := by decide +kernel

private theorem box27702_9_gram54_run : box27702_9_gram53_left.bind (run row27702Orientation.signs 6 0x63b9a3b898b365b361b3ba53) = box27702_9_gram54_run0 :=
  box27702_9_gram54_run0_eq

private def box27702_9_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram54_run0 0 0 1 11 (75180541847744) false).map Grid.toRows)
private def box27702_9_gram54_left : Option (Grid 12) := box27702_9_gram54_leftRows.map Grid.ofRows
private theorem box27702_9_gram54_left_eq : splitChild? row27702Orientation.signs box27702_9_gram54_run0 0 0 1 11 (75180541847744) false = box27702_9_gram54_left := by decide +kernel

private def box27702_9_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram54_run0 0 0 1 11 (75180541847744) true).map Grid.toRows)
private def box27702_9_gram54_right : Option (Grid 12) := box27702_9_gram54_rightRows.map Grid.ofRows
private theorem box27702_9_gram54_right_eq : splitChild? row27702Orientation.signs box27702_9_gram54_run0 0 0 1 11 (75180541847744) true = box27702_9_gram54_right := by decide +kernel

private def box27702_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram54_left.bind (run row27702Orientation.signs 11 0x5341a6b565b154b15490618464b3849343b150b1b031))).map Grid.toRows)
private def box27702_9_gram55_run0 : Option (Grid 12) := box27702_9_gram55_run0Rows.map Grid.ofRows
private theorem box27702_9_gram55_run0_eq : (box27702_9_gram54_left.bind (run row27702Orientation.signs 11 0x5341a6b565b154b15490618464b3849343b150b1b031)) = box27702_9_gram55_run0 := by decide +kernel

private theorem box27702_9_gram55_run : box27702_9_gram54_left.bind (run row27702Orientation.signs 11 0x5341a6b565b154b15490618464b3849343b150b1b031) = box27702_9_gram55_run0 :=
  box27702_9_gram55_run0_eq

private def box27702_9_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram55_run0 0 0 3 11 (-117513498201816) false).map Grid.toRows)
private def box27702_9_gram55_left : Option (Grid 12) := box27702_9_gram55_leftRows.map Grid.ofRows
private theorem box27702_9_gram55_left_eq : splitChild? row27702Orientation.signs box27702_9_gram55_run0 0 0 3 11 (-117513498201816) false = box27702_9_gram55_left := by decide +kernel

private def box27702_9_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram55_run0 0 0 3 11 (-117513498201816) true).map Grid.toRows)
private def box27702_9_gram55_right : Option (Grid 12) := box27702_9_gram55_rightRows.map Grid.ofRows
private theorem box27702_9_gram55_right_eq : splitChild? row27702Orientation.signs box27702_9_gram55_run0 0 0 3 11 (-117513498201816) true = box27702_9_gram55_right := by decide +kernel

private def box27702_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram55_left.bind (run row27702Orientation.signs 27 0x216052b661b565b3b0626083534180b3b06254b15261b49061b3b083908360838091914086b963b9a3b861b598b365b391b3ba53b031))).map Grid.toRows)
private def box27702_9_gram56_run0 : Option (Grid 12) := box27702_9_gram56_run0Rows.map Grid.ofRows
private theorem box27702_9_gram56_run0_eq : (box27702_9_gram55_left.bind (run row27702Orientation.signs 27 0x216052b661b565b3b0626083534180b3b06254b15261b49061b3b083908360838091914086b963b9a3b861b598b365b391b3ba53b031)) = box27702_9_gram56_run0 := by decide +kernel

private theorem box27702_9_gram56_run : box27702_9_gram55_left.bind (run row27702Orientation.signs 27 0x216052b661b565b3b0626083534180b3b06254b15261b49061b3b083908360838091914086b963b9a3b861b598b365b391b3ba53b031) = box27702_9_gram56_run0 :=
  box27702_9_gram56_run0_eq

private def box27702_9_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram56_run0 0 0 1 11 (69994228349161) false).map Grid.toRows)
private def box27702_9_gram56_left : Option (Grid 12) := box27702_9_gram56_leftRows.map Grid.ofRows
private theorem box27702_9_gram56_left_eq : splitChild? row27702Orientation.signs box27702_9_gram56_run0 0 0 1 11 (69994228349161) false = box27702_9_gram56_left := by decide +kernel

private def box27702_9_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram56_run0 0 0 1 11 (69994228349161) true).map Grid.toRows)
private def box27702_9_gram56_right : Option (Grid 12) := box27702_9_gram56_rightRows.map Grid.ofRows
private theorem box27702_9_gram56_right_eq : splitChild? row27702Orientation.signs box27702_9_gram56_run0 0 0 1 11 (69994228349161) true = box27702_9_gram56_right := by decide +kernel

private def box27702_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram56_left.bind (run row27702Orientation.signs 14 0xb42042a7a263a653a2b1b26121603210a4b8a1b561b565b3ba5353b1))).map Grid.toRows)
private def box27702_9_gram57_run0 : Option (Grid 12) := box27702_9_gram57_run0Rows.map Grid.ofRows
private theorem box27702_9_gram57_run0_eq : (box27702_9_gram56_left.bind (run row27702Orientation.signs 14 0xb42042a7a263a653a2b1b26121603210a4b8a1b561b565b3ba5353b1)) = box27702_9_gram57_run0 := by decide +kernel

private theorem box27702_9_gram57_run : box27702_9_gram56_left.bind (run row27702Orientation.signs 14 0xb42042a7a263a653a2b1b26121603210a4b8a1b561b565b3ba5353b1) = box27702_9_gram57_run0 :=
  box27702_9_gram57_run0_eq

def box27702_9_gram57 : Tree 12 := .close 14 0xb42042a7a263a653a2b1b26121603210a4b8a1b561b565b3ba5353b1
private theorem box27702_9_gram57_checked : box27702_9_gram57.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram56_left = true :=
  Tree.checkToFrom_close_eq box27702_9_gram57_run (by decide +kernel)

private def box27702_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram56_right.bind (run row27702Orientation.signs 15 0xb42042a7b263a263a653a253534152b03250a4b884b154b150b1b261b031))).map Grid.toRows)
private def box27702_9_gram58_run0 : Option (Grid 12) := box27702_9_gram58_run0Rows.map Grid.ofRows
private theorem box27702_9_gram58_run0_eq : (box27702_9_gram56_right.bind (run row27702Orientation.signs 15 0xb42042a7b263a263a653a253534152b03250a4b884b154b150b1b261b031)) = box27702_9_gram58_run0 := by decide +kernel

private theorem box27702_9_gram58_run : box27702_9_gram56_right.bind (run row27702Orientation.signs 15 0xb42042a7b263a263a653a253534152b03250a4b884b154b150b1b261b031) = box27702_9_gram58_run0 :=
  box27702_9_gram58_run0_eq

def box27702_9_gram58 : Tree 12 := .close 15 0xb42042a7b263a263a653a253534152b03250a4b884b154b150b1b261b031
private theorem box27702_9_gram58_checked : box27702_9_gram58.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram56_right = true :=
  Tree.checkToFrom_close_eq box27702_9_gram58_run (by decide +kernel)

def box27702_9_gram56 : Tree 12 := .split 27 0x216052b661b565b3b0626083534180b3b06254b15261b49061b3b083908360838091914086b963b9a3b861b598b365b391b3ba53b031 1 11 (69994228349161) box27702_9_gram57 box27702_9_gram58
private theorem box27702_9_gram56_checked : box27702_9_gram56.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram55_left = true :=
  Tree.checkToFrom_split_eq box27702_9_gram56_run box27702_9_gram56_left_eq box27702_9_gram56_right_eq box27702_9_gram57_checked box27702_9_gram58_checked

private def box27702_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram55_right.bind (run row27702Orientation.signs 32 0xa274a472a2b142b1b26121b0b490a4b842a7a1b561b384939083ba53a2b180b1b26121b063b9a4b8a3b8a1b561b598b365b381b361b38493ba5353b143b1b031))).map Grid.toRows)
private def box27702_9_gram59_run0 : Option (Grid 12) := box27702_9_gram59_run0Rows.map Grid.ofRows
private theorem box27702_9_gram59_run0_eq : (box27702_9_gram55_right.bind (run row27702Orientation.signs 32 0xa274a472a2b142b1b26121b0b490a4b842a7a1b561b384939083ba53a2b180b1b26121b063b9a4b8a3b8a1b561b598b365b381b361b38493ba5353b143b1b031)) = box27702_9_gram59_run0 := by decide +kernel

private theorem box27702_9_gram59_run : box27702_9_gram55_right.bind (run row27702Orientation.signs 32 0xa274a472a2b142b1b26121b0b490a4b842a7a1b561b384939083ba53a2b180b1b26121b063b9a4b8a3b8a1b561b598b365b381b361b38493ba5353b143b1b031) = box27702_9_gram59_run0 :=
  box27702_9_gram59_run0_eq

def box27702_9_gram59 : Tree 12 := .close 32 0xa274a472a2b142b1b26121b0b490a4b842a7a1b561b384939083ba53a2b180b1b26121b063b9a4b8a3b8a1b561b598b365b381b361b38493ba5353b143b1b031
private theorem box27702_9_gram59_checked : box27702_9_gram59.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram55_right = true :=
  Tree.checkToFrom_close_eq box27702_9_gram59_run (by decide +kernel)

def box27702_9_gram55 : Tree 12 := .split 11 0x5341a6b565b154b15490618464b3849343b150b1b031 3 11 (-117513498201816) box27702_9_gram56 box27702_9_gram59
private theorem box27702_9_gram55_checked : box27702_9_gram55.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram54_left = true :=
  Tree.checkToFrom_split_eq box27702_9_gram55_run box27702_9_gram55_left_eq box27702_9_gram55_right_eq box27702_9_gram56_checked box27702_9_gram59_checked

private def box27702_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram54_right.bind (run row27702Orientation.signs 12 0x5341914054b1809152b0549091b384b143b150b1b041b031))).map Grid.toRows)
private def box27702_9_gram60_run0 : Option (Grid 12) := box27702_9_gram60_run0Rows.map Grid.ofRows
private theorem box27702_9_gram60_run0_eq : (box27702_9_gram54_right.bind (run row27702Orientation.signs 12 0x5341914054b1809152b0549091b384b143b150b1b041b031)) = box27702_9_gram60_run0 := by decide +kernel

private theorem box27702_9_gram60_run : box27702_9_gram54_right.bind (run row27702Orientation.signs 12 0x5341914054b1809152b0549091b384b143b150b1b041b031) = box27702_9_gram60_run0 :=
  box27702_9_gram60_run0_eq

private def box27702_9_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram60_run0 0 0 3 11 (-117513498201816) false).map Grid.toRows)
private def box27702_9_gram60_left : Option (Grid 12) := box27702_9_gram60_leftRows.map Grid.ofRows
private theorem box27702_9_gram60_left_eq : splitChild? row27702Orientation.signs box27702_9_gram60_run0 0 0 3 11 (-117513498201816) false = box27702_9_gram60_left := by decide +kernel

private def box27702_9_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram60_run0 0 0 3 11 (-117513498201816) true).map Grid.toRows)
private def box27702_9_gram60_right : Option (Grid 12) := box27702_9_gram60_rightRows.map Grid.ofRows
private theorem box27702_9_gram60_right_eq : splitChild? row27702Orientation.signs box27702_9_gram60_run0 0 0 3 11 (-117513498201816) true = box27702_9_gram60_right := by decide +kernel

private def box27702_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram60_left.bind (run row27702Orientation.signs 32 0xa274a263a653a472a632a2b142b032b0b490213032b9a4b842a792b6a2b384939083b263ba53a653b261b4902160325063b9a4b8a3b852b6a1b5618498b365b364b361b380b3b493849390836083ba5360b243b180b150b1b031))).map Grid.toRows)
private def box27702_9_gram61_run0 : Option (Grid 12) := box27702_9_gram61_run0Rows.map Grid.ofRows
private theorem box27702_9_gram61_run0_eq : (box27702_9_gram60_left.bind (run row27702Orientation.signs 32 0xa274a263a653a472a632a2b142b032b0b490213032b9a4b842a792b6a2b384939083b263ba53a653b261b4902160325063b9a4b8a3b852b6a1b5618498b365b364b361b380b3b493849390836083ba5360b243b180b150b1b031)) = box27702_9_gram61_run0 := by decide +kernel

private def box27702_9_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram61_run0.bind (run row27702Orientation.signs 13 0xa274a263a653a472a632a2b142b032b0b490213032b9a4b842a7))).map Grid.toRows)
private def box27702_9_gram61_run32 : Option (Grid 12) := box27702_9_gram61_run32Rows.map Grid.ofRows
private theorem box27702_9_gram61_run32_eq : (box27702_9_gram61_run0.bind (run row27702Orientation.signs 13 0xa274a263a653a472a632a2b142b032b0b490213032b9a4b842a7)) = box27702_9_gram61_run32 := by decide +kernel

private theorem box27702_9_gram61_run : box27702_9_gram60_left.bind (run row27702Orientation.signs 45 0xa274a263a653a472a632a2b142b032b0b490213032b9a4b842a792b6a2b384939083b263ba53a653b261b4902160325063b9a4b8a3b852b6a1b5618498b365b364b361b380b3b493849390836083ba5360b243b180b150b1b031) = box27702_9_gram61_run32 :=
  run_from_eq row27702Orientation.signs 32 13 0xa274a263a653a472a632a2b142b032b0b490213032b9a4b842a792b6a2b384939083b263ba53a653b261b4902160325063b9a4b8a3b852b6a1b5618498b365b364b361b380b3b493849390836083ba5360b243b180b150b1b031 box27702_9_gram61_run0_eq (box27702_9_gram61_run32_eq)

def box27702_9_gram61 : Tree 12 := .close 45 0xa274a263a653a472a632a2b142b032b0b490213032b9a4b842a792b6a2b384939083b263ba53a653b261b4902160325063b9a4b8a3b852b6a1b5618498b365b364b361b380b3b493849390836083ba5360b243b180b150b1b031
private theorem box27702_9_gram61_checked : box27702_9_gram61.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram60_left = true :=
  Tree.checkToFrom_close_eq box27702_9_gram61_run (by decide +kernel)

private def box27702_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram60_right.bind (run row27702Orientation.signs 32 0xb042b041b240b42042a7a253a2b152b152902190a4b892b6a1b595b3b2635263ba5350b1b2615341b031b4903210b06254b1b4902160908360835261216061b380b384936083809186b963b961b598b365b391b3))).map Grid.toRows)
private def box27702_9_gram62_run0 : Option (Grid 12) := box27702_9_gram62_run0Rows.map Grid.ofRows
private theorem box27702_9_gram62_run0_eq : (box27702_9_gram60_right.bind (run row27702Orientation.signs 32 0xb042b041b240b42042a7a253a2b152b152902190a4b892b6a1b595b3b2635263ba5350b1b2615341b031b4903210b06254b1b4902160908360835261216061b380b384936083809186b963b961b598b365b391b3)) = box27702_9_gram62_run0 := by decide +kernel

private def box27702_9_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram62_run0.bind (run row27702Orientation.signs 10 0xb042b041b240b42042a7a253a2b152b152902190))).map Grid.toRows)
private def box27702_9_gram62_run32 : Option (Grid 12) := box27702_9_gram62_run32Rows.map Grid.ofRows
private theorem box27702_9_gram62_run32_eq : (box27702_9_gram62_run0.bind (run row27702Orientation.signs 10 0xb042b041b240b42042a7a253a2b152b152902190)) = box27702_9_gram62_run32 := by decide +kernel

private theorem box27702_9_gram62_run : box27702_9_gram60_right.bind (run row27702Orientation.signs 42 0xb042b041b240b42042a7a253a2b152b152902190a4b892b6a1b595b3b2635263ba5350b1b2615341b031b4903210b06254b1b4902160908360835261216061b380b384936083809186b963b961b598b365b391b3) = box27702_9_gram62_run32 :=
  run_from_eq row27702Orientation.signs 32 10 0xb042b041b240b42042a7a253a2b152b152902190a4b892b6a1b595b3b2635263ba5350b1b2615341b031b4903210b06254b1b4902160908360835261216061b380b384936083809186b963b961b598b365b391b3 box27702_9_gram62_run0_eq (box27702_9_gram62_run32_eq)

def box27702_9_gram62 : Tree 12 := .close 42 0xb042b041b240b42042a7a253a2b152b152902190a4b892b6a1b595b3b2635263ba5350b1b2615341b031b4903210b06254b1b4902160908360835261216061b380b384936083809186b963b961b598b365b391b3
private theorem box27702_9_gram62_checked : box27702_9_gram62.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram60_right = true :=
  Tree.checkToFrom_close_eq box27702_9_gram62_run (by decide +kernel)

def box27702_9_gram60 : Tree 12 := .split 12 0x5341914054b1809152b0549091b384b143b150b1b041b031 3 11 (-117513498201816) box27702_9_gram61 box27702_9_gram62
private theorem box27702_9_gram60_checked : box27702_9_gram60.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram54_right = true :=
  Tree.checkToFrom_split_eq box27702_9_gram60_run box27702_9_gram60_left_eq box27702_9_gram60_right_eq box27702_9_gram61_checked box27702_9_gram62_checked

def box27702_9_gram54 : Tree 12 := .split 6 0x63b9a3b898b365b361b3ba53 1 11 (75180541847744) box27702_9_gram55 box27702_9_gram60
private theorem box27702_9_gram54_checked : box27702_9_gram54.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram53_left = true :=
  Tree.checkToFrom_split_eq box27702_9_gram54_run box27702_9_gram54_left_eq box27702_9_gram54_right_eq box27702_9_gram55_checked box27702_9_gram60_checked

private def box27702_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram53_right.bind (run row27702Orientation.signs 4 0x856365b363b998b3))).map Grid.toRows)
private def box27702_9_gram63_run0 : Option (Grid 12) := box27702_9_gram63_run0Rows.map Grid.ofRows
private theorem box27702_9_gram63_run0_eq : (box27702_9_gram53_right.bind (run row27702Orientation.signs 4 0x856365b363b998b3)) = box27702_9_gram63_run0 := by decide +kernel

private theorem box27702_9_gram63_run : box27702_9_gram53_right.bind (run row27702Orientation.signs 4 0x856365b363b998b3) = box27702_9_gram63_run0 :=
  box27702_9_gram63_run0_eq

private def box27702_9_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram63_run0 0 0 1 11 (75180541847744) false).map Grid.toRows)
private def box27702_9_gram63_left : Option (Grid 12) := box27702_9_gram63_leftRows.map Grid.ofRows
private theorem box27702_9_gram63_left_eq : splitChild? row27702Orientation.signs box27702_9_gram63_run0 0 0 1 11 (75180541847744) false = box27702_9_gram63_left := by decide +kernel

private def box27702_9_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram63_run0 0 0 1 11 (75180541847744) true).map Grid.toRows)
private def box27702_9_gram63_right : Option (Grid 12) := box27702_9_gram63_rightRows.map Grid.ofRows
private theorem box27702_9_gram63_right_eq : splitChild? row27702Orientation.signs box27702_9_gram63_run0 0 0 1 11 (75180541847744) true = box27702_9_gram63_right := by decide +kernel

private def box27702_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram63_left.bind (run row27702Orientation.signs 32 0x42a7a274a472a2b142b1b26121303210a4b842a7ba85a253613285b184b152b13261213032108163a2b1b261326121b0a4b8a1b5ba8561b385b1b261526121b061b565b381b3849384b153b143b1b031))).map Grid.toRows)
private def box27702_9_gram64_run0 : Option (Grid 12) := box27702_9_gram64_run0Rows.map Grid.ofRows
private theorem box27702_9_gram64_run0_eq : (box27702_9_gram63_left.bind (run row27702Orientation.signs 32 0x42a7a274a472a2b142b1b26121303210a4b842a7ba85a253613285b184b152b13261213032108163a2b1b261326121b0a4b8a1b5ba8561b385b1b261526121b061b565b381b3849384b153b143b1b031)) = box27702_9_gram64_run0 := by decide +kernel

private def box27702_9_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram64_run0.bind (run row27702Orientation.signs 8 0x42a7a274a472a2b142b1b26121303210))).map Grid.toRows)
private def box27702_9_gram64_run32 : Option (Grid 12) := box27702_9_gram64_run32Rows.map Grid.ofRows
private theorem box27702_9_gram64_run32_eq : (box27702_9_gram64_run0.bind (run row27702Orientation.signs 8 0x42a7a274a472a2b142b1b26121303210)) = box27702_9_gram64_run32 := by decide +kernel

private theorem box27702_9_gram64_run : box27702_9_gram63_left.bind (run row27702Orientation.signs 40 0x42a7a274a472a2b142b1b26121303210a4b842a7ba85a253613285b184b152b13261213032108163a2b1b261326121b0a4b8a1b5ba8561b385b1b261526121b061b565b381b3849384b153b143b1b031) = box27702_9_gram64_run32 :=
  run_from_eq row27702Orientation.signs 32 8 0x42a7a274a472a2b142b1b26121303210a4b842a7ba85a253613285b184b152b13261213032108163a2b1b261326121b0a4b8a1b5ba8561b385b1b261526121b061b565b381b3849384b153b143b1b031 box27702_9_gram64_run0_eq (box27702_9_gram64_run32_eq)

def box27702_9_gram64 : Tree 12 := .close 40 0x42a7a274a472a2b142b1b26121303210a4b842a7ba85a253613285b184b152b13261213032108163a2b1b261326121b0a4b8a1b5ba8561b385b1b261526121b061b565b381b3849384b153b143b1b031
private theorem box27702_9_gram64_checked : box27702_9_gram64.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram63_left = true :=
  Tree.checkToFrom_close_eq box27702_9_gram64_run (by decide +kernel)

private def box27702_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram63_right.bind (run row27702Orientation.signs 21 0xa2b121b0a9b8ba85b26385b132108163326182b691b661b3526121b0a1b561b565b361b384b153b1b031))).map Grid.toRows)
private def box27702_9_gram65_run0 : Option (Grid 12) := box27702_9_gram65_run0Rows.map Grid.ofRows
private theorem box27702_9_gram65_run0_eq : (box27702_9_gram63_right.bind (run row27702Orientation.signs 21 0xa2b121b0a9b8ba85b26385b132108163326182b691b661b3526121b0a1b561b565b361b384b153b1b031)) = box27702_9_gram65_run0 := by decide +kernel

private theorem box27702_9_gram65_run : box27702_9_gram63_right.bind (run row27702Orientation.signs 21 0xa2b121b0a9b8ba85b26385b132108163326182b691b661b3526121b0a1b561b565b361b384b153b1b031) = box27702_9_gram65_run0 :=
  box27702_9_gram65_run0_eq

private def box27702_9_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram65_run0 0 0 3 11 (-97520443978254) false).map Grid.toRows)
private def box27702_9_gram65_left : Option (Grid 12) := box27702_9_gram65_leftRows.map Grid.ofRows
private theorem box27702_9_gram65_left_eq : splitChild? row27702Orientation.signs box27702_9_gram65_run0 0 0 3 11 (-97520443978254) false = box27702_9_gram65_left := by decide +kernel

private def box27702_9_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram65_run0 0 0 3 11 (-97520443978254) true).map Grid.toRows)
private def box27702_9_gram65_right : Option (Grid 12) := box27702_9_gram65_rightRows.map Grid.ofRows
private theorem box27702_9_gram65_right_eq : splitChild? row27702Orientation.signs box27702_9_gram65_run0 0 0 3 11 (-97520443978254) true = box27702_9_gram65_right := by decide +kernel

private def box27702_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram65_left.bind (run row27702Orientation.signs 32 0xa9729742a2b142b1924121b0b240a9b842a7ba53a253a47252b1a281b2618261326142b021b063b9a4b8a3b8a1b598b392b391b381b361b38493b263ba53a25353b143b182b152b13261b0313210))).map Grid.toRows)
private def box27702_9_gram66_run0 : Option (Grid 12) := box27702_9_gram66_run0Rows.map Grid.ofRows
private theorem box27702_9_gram66_run0_eq : (box27702_9_gram65_left.bind (run row27702Orientation.signs 32 0xa9729742a2b142b1924121b0b240a9b842a7ba53a253a47252b1a281b2618261326142b021b063b9a4b8a3b8a1b598b392b391b381b361b38493b263ba53a25353b143b182b152b13261b0313210)) = box27702_9_gram66_run0 := by decide +kernel

private def box27702_9_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram66_run0.bind (run row27702Orientation.signs 7 0xa9729742a2b142b1924121b0b240))).map Grid.toRows)
private def box27702_9_gram66_run32 : Option (Grid 12) := box27702_9_gram66_run32Rows.map Grid.ofRows
private theorem box27702_9_gram66_run32_eq : (box27702_9_gram66_run0.bind (run row27702Orientation.signs 7 0xa9729742a2b142b1924121b0b240)) = box27702_9_gram66_run32 := by decide +kernel

private theorem box27702_9_gram66_run : box27702_9_gram65_left.bind (run row27702Orientation.signs 39 0xa9729742a2b142b1924121b0b240a9b842a7ba53a253a47252b1a281b2618261326142b021b063b9a4b8a3b8a1b598b392b391b381b361b38493b263ba53a25353b143b182b152b13261b0313210) = box27702_9_gram66_run32 :=
  run_from_eq row27702Orientation.signs 32 7 0xa9729742a2b142b1924121b0b240a9b842a7ba53a253a47252b1a281b2618261326142b021b063b9a4b8a3b8a1b598b392b391b381b361b38493b263ba53a25353b143b182b152b13261b0313210 box27702_9_gram66_run0_eq (box27702_9_gram66_run32_eq)

def box27702_9_gram66 : Tree 12 := .close 39 0xa9729742a2b142b1924121b0b240a9b842a7ba53a253a47252b1a281b2618261326142b021b063b9a4b8a3b8a1b598b392b391b381b361b38493b263ba53a25353b143b182b152b13261b0313210
private theorem box27702_9_gram66_checked : box27702_9_gram66.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram65_left = true :=
  Tree.checkToFrom_close_eq box27702_9_gram66_run (by decide +kernel)

private def box27702_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram65_right.bind (run row27702Orientation.signs 32 0x4290924042a792b6a29592b39283b2635263a47242b1a281b261826132619031403121b0a49086b963b9a9b8a0b5a095ba8598b395b385b365b391b381b361b3a253905353b143b152b150b1b0313210))).map Grid.toRows)
private def box27702_9_gram67_run0 : Option (Grid 12) := box27702_9_gram67_run0Rows.map Grid.ofRows
private theorem box27702_9_gram67_run0_eq : (box27702_9_gram65_right.bind (run row27702Orientation.signs 32 0x4290924042a792b6a29592b39283b2635263a47242b1a281b261826132619031403121b0a49086b963b9a9b8a0b5a095ba8598b395b385b365b391b381b361b3a253905353b143b152b150b1b0313210)) = box27702_9_gram67_run0 := by decide +kernel

private def box27702_9_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram67_run0.bind (run row27702Orientation.signs 8 0x4290924042a792b6a29592b39283b263))).map Grid.toRows)
private def box27702_9_gram67_run32 : Option (Grid 12) := box27702_9_gram67_run32Rows.map Grid.ofRows
private theorem box27702_9_gram67_run32_eq : (box27702_9_gram67_run0.bind (run row27702Orientation.signs 8 0x4290924042a792b6a29592b39283b263)) = box27702_9_gram67_run32 := by decide +kernel

private theorem box27702_9_gram67_run : box27702_9_gram65_right.bind (run row27702Orientation.signs 40 0x4290924042a792b6a29592b39283b2635263a47242b1a281b261826132619031403121b0a49086b963b9a9b8a0b5a095ba8598b395b385b365b391b381b361b3a253905353b143b152b150b1b0313210) = box27702_9_gram67_run32 :=
  run_from_eq row27702Orientation.signs 32 8 0x4290924042a792b6a29592b39283b2635263a47242b1a281b261826132619031403121b0a49086b963b9a9b8a0b5a095ba8598b395b385b365b391b381b361b3a253905353b143b152b150b1b0313210 box27702_9_gram67_run0_eq (box27702_9_gram67_run32_eq)

def box27702_9_gram67 : Tree 12 := .close 40 0x4290924042a792b6a29592b39283b2635263a47242b1a281b261826132619031403121b0a49086b963b9a9b8a0b5a095ba8598b395b385b365b391b381b361b3a253905353b143b152b150b1b0313210
private theorem box27702_9_gram67_checked : box27702_9_gram67.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram65_right = true :=
  Tree.checkToFrom_close_eq box27702_9_gram67_run (by decide +kernel)

def box27702_9_gram65 : Tree 12 := .split 21 0xa2b121b0a9b8ba85b26385b132108163326182b691b661b3526121b0a1b561b565b361b384b153b1b031 3 11 (-97520443978254) box27702_9_gram66 box27702_9_gram67
private theorem box27702_9_gram65_checked : box27702_9_gram65.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram63_right = true :=
  Tree.checkToFrom_split_eq box27702_9_gram65_run box27702_9_gram65_left_eq box27702_9_gram65_right_eq box27702_9_gram66_checked box27702_9_gram67_checked

def box27702_9_gram63 : Tree 12 := .split 4 0x856365b363b998b3 1 11 (75180541847744) box27702_9_gram64 box27702_9_gram65
private theorem box27702_9_gram63_checked : box27702_9_gram63.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram53_right = true :=
  Tree.checkToFrom_split_eq box27702_9_gram63_run box27702_9_gram63_left_eq box27702_9_gram63_right_eq box27702_9_gram64_checked box27702_9_gram65_checked

def box27702_9_gram53 : Tree 12 := .split 0 0x0 3 11 (-107516971090035) box27702_9_gram54 box27702_9_gram63
private theorem box27702_9_gram53_checked : box27702_9_gram53.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram52_left = true :=
  Tree.checkToFrom_split_eq box27702_9_gram53_run box27702_9_gram53_left_eq box27702_9_gram53_right_eq box27702_9_gram54_checked box27702_9_gram63_checked

private def box27702_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram52_right.bind (run row27702Orientation.signs 5 0x5490a1b550b1b041b031))).map Grid.toRows)
private def box27702_9_gram68_run0 : Option (Grid 12) := box27702_9_gram68_run0Rows.map Grid.ofRows
private theorem box27702_9_gram68_run0_eq : (box27702_9_gram52_right.bind (run row27702Orientation.signs 5 0x5490a1b550b1b041b031)) = box27702_9_gram68_run0 := by decide +kernel

private theorem box27702_9_gram68_run : box27702_9_gram52_right.bind (run row27702Orientation.signs 5 0x5490a1b550b1b041b031) = box27702_9_gram68_run0 :=
  box27702_9_gram68_run0_eq

private def box27702_9_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram68_run0 0 0 3 11 (-107516971090035) false).map Grid.toRows)
private def box27702_9_gram68_left : Option (Grid 12) := box27702_9_gram68_leftRows.map Grid.ofRows
private theorem box27702_9_gram68_left_eq : splitChild? row27702Orientation.signs box27702_9_gram68_run0 0 0 3 11 (-107516971090035) false = box27702_9_gram68_left := by decide +kernel

private def box27702_9_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram68_run0 0 0 3 11 (-107516971090035) true).map Grid.toRows)
private def box27702_9_gram68_right : Option (Grid 12) := box27702_9_gram68_rightRows.map Grid.ofRows
private theorem box27702_9_gram68_right_eq : splitChild? row27702Orientation.signs box27702_9_gram68_run0 0 0 3 11 (-107516971090035) true = box27702_9_gram68_right := by decide +kernel

private def box27702_9_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram68_left.bind (run row27702Orientation.signs 8 0xa6b565b3849386b963b9a3b898b343b1))).map Grid.toRows)
private def box27702_9_gram69_run0 : Option (Grid 12) := box27702_9_gram69_run0Rows.map Grid.ofRows
private theorem box27702_9_gram69_run0_eq : (box27702_9_gram68_left.bind (run row27702Orientation.signs 8 0xa6b565b3849386b963b9a3b898b343b1)) = box27702_9_gram69_run0 := by decide +kernel

private theorem box27702_9_gram69_run : box27702_9_gram68_left.bind (run row27702Orientation.signs 8 0xa6b565b3849386b963b9a3b898b343b1) = box27702_9_gram69_run0 :=
  box27702_9_gram69_run0_eq

private def box27702_9_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram69_run0 0 0 1 11 (95925795842076) false).map Grid.toRows)
private def box27702_9_gram69_left : Option (Grid 12) := box27702_9_gram69_leftRows.map Grid.ofRows
private theorem box27702_9_gram69_left_eq : splitChild? row27702Orientation.signs box27702_9_gram69_run0 0 0 1 11 (95925795842076) false = box27702_9_gram69_left := by decide +kernel

private def box27702_9_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram69_run0 0 0 1 11 (95925795842076) true).map Grid.toRows)
private def box27702_9_gram69_right : Option (Grid 12) := box27702_9_gram69_rightRows.map Grid.ofRows
private theorem box27702_9_gram69_right_eq : splitChild? row27702Orientation.signs box27702_9_gram69_run0 0 0 1 11 (95925795842076) true = box27702_9_gram69_right := by decide +kernel

private def box27702_9_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram69_left.bind (run row27702Orientation.signs 7 0x534152b080b484b154b150b1b031))).map Grid.toRows)
private def box27702_9_gram70_run0 : Option (Grid 12) := box27702_9_gram70_run0Rows.map Grid.ofRows
private theorem box27702_9_gram70_run0_eq : (box27702_9_gram69_left.bind (run row27702Orientation.signs 7 0x534152b080b484b154b150b1b031)) = box27702_9_gram70_run0 := by decide +kernel

private theorem box27702_9_gram70_run : box27702_9_gram69_left.bind (run row27702Orientation.signs 7 0x534152b080b484b154b150b1b031) = box27702_9_gram70_run0 :=
  box27702_9_gram70_run0_eq

private def box27702_9_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram70_run0 0 0 3 11 (-117513498201816) false).map Grid.toRows)
private def box27702_9_gram70_left : Option (Grid 12) := box27702_9_gram70_leftRows.map Grid.ofRows
private theorem box27702_9_gram70_left_eq : splitChild? row27702Orientation.signs box27702_9_gram70_run0 0 0 3 11 (-117513498201816) false = box27702_9_gram70_left := by decide +kernel

private def box27702_9_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram70_run0 0 0 3 11 (-117513498201816) true).map Grid.toRows)
private def box27702_9_gram70_right : Option (Grid 12) := box27702_9_gram70_rightRows.map Grid.ofRows
private theorem box27702_9_gram70_right_eq : splitChild? row27702Orientation.signs box27702_9_gram70_run0 0 0 3 11 (-117513498201816) true = box27702_9_gram70_right := by decide +kernel

private def box27702_9_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram70_left.bind (run row27702Orientation.signs 6 0xb36063b960b990b360b2b031))).map Grid.toRows)
private def box27702_9_gram71_run0 : Option (Grid 12) := box27702_9_gram71_run0Rows.map Grid.ofRows
private theorem box27702_9_gram71_run0_eq : (box27702_9_gram70_left.bind (run row27702Orientation.signs 6 0xb36063b960b990b360b2b031)) = box27702_9_gram71_run0 := by decide +kernel

private theorem box27702_9_gram71_run : box27702_9_gram70_left.bind (run row27702Orientation.signs 6 0xb36063b960b990b360b2b031) = box27702_9_gram71_run0 :=
  box27702_9_gram71_run0_eq

def box27702_9_gram71 : Tree 12 := .close 6 0xb36063b960b990b360b2b031
private theorem box27702_9_gram71_checked : box27702_9_gram71.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram70_left = true :=
  Tree.checkToFrom_close_eq box27702_9_gram71_run (by decide +kernel)

private def box27702_9_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram70_right.bind (run row27702Orientation.signs 29 0x42a7a263a653a2b142b032b0b4902160a4b865b3849390836083b263b2612160325086b963b952b6a1b5618498b365b364b361b380b36083ba53))).map Grid.toRows)
private def box27702_9_gram72_run0 : Option (Grid 12) := box27702_9_gram72_run0Rows.map Grid.ofRows
private theorem box27702_9_gram72_run0_eq : (box27702_9_gram70_right.bind (run row27702Orientation.signs 29 0x42a7a263a653a2b142b032b0b4902160a4b865b3849390836083b263b2612160325086b963b952b6a1b5618498b365b364b361b380b36083ba53)) = box27702_9_gram72_run0 := by decide +kernel

private theorem box27702_9_gram72_run : box27702_9_gram70_right.bind (run row27702Orientation.signs 29 0x42a7a263a653a2b142b032b0b4902160a4b865b3849390836083b263b2612160325086b963b952b6a1b5618498b365b364b361b380b36083ba53) = box27702_9_gram72_run0 :=
  box27702_9_gram72_run0_eq

def box27702_9_gram72 : Tree 12 := .close 29 0x42a7a263a653a2b142b032b0b4902160a4b865b3849390836083b263b2612160325086b963b952b6a1b5618498b365b364b361b380b36083ba53
private theorem box27702_9_gram72_checked : box27702_9_gram72.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram70_right = true :=
  Tree.checkToFrom_close_eq box27702_9_gram72_run (by decide +kernel)

def box27702_9_gram70 : Tree 12 := .split 7 0x534152b080b484b154b150b1b031 3 11 (-117513498201816) box27702_9_gram71 box27702_9_gram72
private theorem box27702_9_gram70_checked : box27702_9_gram70.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram69_left = true :=
  Tree.checkToFrom_split_eq box27702_9_gram70_run box27702_9_gram70_left_eq box27702_9_gram70_right_eq box27702_9_gram71_checked box27702_9_gram72_checked

private def box27702_9_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram69_right.bind (run row27702Orientation.signs 17 0xa472a2b142b021b0b26060b9a4b8a1b58463ba53904360b243b140b1b041b431b031))).map Grid.toRows)
private def box27702_9_gram73_run0 : Option (Grid 12) := box27702_9_gram73_run0Rows.map Grid.ofRows
private theorem box27702_9_gram73_run0_eq : (box27702_9_gram69_right.bind (run row27702Orientation.signs 17 0xa472a2b142b021b0b26060b9a4b8a1b58463ba53904360b243b140b1b041b431b031)) = box27702_9_gram73_run0 := by decide +kernel

private theorem box27702_9_gram73_run : box27702_9_gram69_right.bind (run row27702Orientation.signs 17 0xa472a2b142b021b0b26060b9a4b8a1b58463ba53904360b243b140b1b041b431b031) = box27702_9_gram73_run0 :=
  box27702_9_gram73_run0_eq

def box27702_9_gram73 : Tree 12 := .close 17 0xa472a2b142b021b0b26060b9a4b8a1b58463ba53904360b243b140b1b041b431b031
private theorem box27702_9_gram73_checked : box27702_9_gram73.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram69_right = true :=
  Tree.checkToFrom_close_eq box27702_9_gram73_run (by decide +kernel)

def box27702_9_gram69 : Tree 12 := .split 8 0xa6b565b3849386b963b9a3b898b343b1 1 11 (95925795842076) box27702_9_gram70 box27702_9_gram73
private theorem box27702_9_gram69_checked : box27702_9_gram69.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram68_left = true :=
  Tree.checkToFrom_split_eq box27702_9_gram69_run box27702_9_gram69_left_eq box27702_9_gram69_right_eq box27702_9_gram70_checked box27702_9_gram73_checked

private def box27702_9_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram68_right.bind (run row27702Orientation.signs 3 0x65b363b998b3))).map Grid.toRows)
private def box27702_9_gram74_run0 : Option (Grid 12) := box27702_9_gram74_run0Rows.map Grid.ofRows
private theorem box27702_9_gram74_run0_eq : (box27702_9_gram68_right.bind (run row27702Orientation.signs 3 0x65b363b998b3)) = box27702_9_gram74_run0 := by decide +kernel

private theorem box27702_9_gram74_run : box27702_9_gram68_right.bind (run row27702Orientation.signs 3 0x65b363b998b3) = box27702_9_gram74_run0 :=
  box27702_9_gram74_run0_eq

private def box27702_9_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram74_run0 0 0 1 11 (95925795842076) false).map Grid.toRows)
private def box27702_9_gram74_left : Option (Grid 12) := box27702_9_gram74_leftRows.map Grid.ofRows
private theorem box27702_9_gram74_left_eq : splitChild? row27702Orientation.signs box27702_9_gram74_run0 0 0 1 11 (95925795842076) false = box27702_9_gram74_left := by decide +kernel

private def box27702_9_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram74_run0 0 0 1 11 (95925795842076) true).map Grid.toRows)
private def box27702_9_gram74_right : Option (Grid 12) := box27702_9_gram74_rightRows.map Grid.ofRows
private theorem box27702_9_gram74_right_eq : splitChild? row27702Orientation.signs box27702_9_gram74_run0 0 0 1 11 (95925795842076) true = box27702_9_gram74_right := by decide +kernel

private def box27702_9_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram74_left.bind (run row27702Orientation.signs 8 0x82309140a6b55341403184b154b143b1))).map Grid.toRows)
private def box27702_9_gram75_run0 : Option (Grid 12) := box27702_9_gram75_run0Rows.map Grid.ofRows
private theorem box27702_9_gram75_run0_eq : (box27702_9_gram74_left.bind (run row27702Orientation.signs 8 0x82309140a6b55341403184b154b143b1)) = box27702_9_gram75_run0 := by decide +kernel

private theorem box27702_9_gram75_run : box27702_9_gram74_left.bind (run row27702Orientation.signs 8 0x82309140a6b55341403184b154b143b1) = box27702_9_gram75_run0 :=
  box27702_9_gram75_run0_eq

private def box27702_9_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram75_run0 0 0 3 11 (-97520443978254) false).map Grid.toRows)
private def box27702_9_gram75_left : Option (Grid 12) := box27702_9_gram75_leftRows.map Grid.ofRows
private theorem box27702_9_gram75_left_eq : splitChild? row27702Orientation.signs box27702_9_gram75_run0 0 0 3 11 (-97520443978254) false = box27702_9_gram75_left := by decide +kernel

private def box27702_9_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram75_run0 0 0 3 11 (-97520443978254) true).map Grid.toRows)
private def box27702_9_gram75_right : Option (Grid 12) := box27702_9_gram75_rightRows.map Grid.ofRows
private theorem box27702_9_gram75_right_eq : splitChild? row27702Orientation.signs box27702_9_gram75_run0 0 0 3 11 (-97520443978254) true = box27702_9_gram75_right := by decide +kernel

private def box27702_9_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram75_left.bind (run row27702Orientation.signs 32 0xa472a2b1ba2142b021b0b24042a7a274a263a253a472a2b152b142b021b0321042a7b263a2b121b03210b263a65321903210a4b892b6b263ba5353412190321092b6b26354b1b261b490216091403210908360835261216086b365b361b380b3849360838091403186b963b9a3b8a1b561b598b365b391b380b3ba5343b1b031))).map Grid.toRows)
private def box27702_9_gram76_run0 : Option (Grid 12) := box27702_9_gram76_run0Rows.map Grid.ofRows
private theorem box27702_9_gram76_run0_eq : (box27702_9_gram75_left.bind (run row27702Orientation.signs 32 0xa472a2b1ba2142b021b0b24042a7a274a263a253a472a2b152b142b021b0321042a7b263a2b121b03210b263a65321903210a4b892b6b263ba5353412190321092b6b26354b1b261b490216091403210908360835261216086b365b361b380b3849360838091403186b963b9a3b8a1b561b598b365b391b380b3ba5343b1b031)) = box27702_9_gram76_run0 := by decide +kernel

private def box27702_9_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram76_run0.bind (run row27702Orientation.signs 32 0xa472a2b1ba2142b021b0b24042a7a274a263a253a472a2b152b142b021b0321042a7b263a2b121b03210b263a65321903210a4b892b6b263ba53534121903210))).map Grid.toRows)
private def box27702_9_gram76_run32 : Option (Grid 12) := box27702_9_gram76_run32Rows.map Grid.ofRows
private theorem box27702_9_gram76_run32_eq : (box27702_9_gram76_run0.bind (run row27702Orientation.signs 32 0xa472a2b1ba2142b021b0b24042a7a274a263a253a472a2b152b142b021b0321042a7b263a2b121b03210b263a65321903210a4b892b6b263ba53534121903210)) = box27702_9_gram76_run32 := by decide +kernel

private theorem box27702_9_gram76_run : box27702_9_gram75_left.bind (run row27702Orientation.signs 64 0xa472a2b1ba2142b021b0b24042a7a274a263a253a472a2b152b142b021b0321042a7b263a2b121b03210b263a65321903210a4b892b6b263ba5353412190321092b6b26354b1b261b490216091403210908360835261216086b365b361b380b3849360838091403186b963b9a3b8a1b561b598b365b391b380b3ba5343b1b031) = box27702_9_gram76_run32 :=
  run_from_eq row27702Orientation.signs 32 32 0xa472a2b1ba2142b021b0b24042a7a274a263a253a472a2b152b142b021b0321042a7b263a2b121b03210b263a65321903210a4b892b6b263ba5353412190321092b6b26354b1b261b490216091403210908360835261216086b365b361b380b3849360838091403186b963b9a3b8a1b561b598b365b391b380b3ba5343b1b031 box27702_9_gram76_run0_eq (box27702_9_gram76_run32_eq)

def box27702_9_gram76 : Tree 12 := .close 64 0xa472a2b1ba2142b021b0b24042a7a274a263a253a472a2b152b142b021b0321042a7b263a2b121b03210b263a65321903210a4b892b6b263ba5353412190321092b6b26354b1b261b490216091403210908360835261216086b365b361b380b3849360838091403186b963b9a3b8a1b561b598b365b391b380b3ba5343b1b031
private theorem box27702_9_gram76_checked : box27702_9_gram76.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram75_left = true :=
  Tree.checkToFrom_close_eq box27702_9_gram76_run (by decide +kernel)

private def box27702_9_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram75_right.bind (run row27702Orientation.signs 32 0xa952a94252b1924121b0b24052a842a7a274a472a281826142b021b0a4b842a7a1b58163ba53a281b261a261826121b0a9b8a4b8a3b8ba8586b361b3849381938563a653a2b1b26121b086b963b961b5ba8598b386b385b365b391b361b3856353b1b031))).map Grid.toRows)
private def box27702_9_gram77_run0 : Option (Grid 12) := box27702_9_gram77_run0Rows.map Grid.ofRows
private theorem box27702_9_gram77_run0_eq : (box27702_9_gram75_right.bind (run row27702Orientation.signs 32 0xa952a94252b1924121b0b24052a842a7a274a472a281826142b021b0a4b842a7a1b58163ba53a281b261a261826121b0a9b8a4b8a3b8ba8586b361b3849381938563a653a2b1b26121b086b963b961b5ba8598b386b385b365b391b361b3856353b1b031)) = box27702_9_gram77_run0 := by decide +kernel

private def box27702_9_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram77_run0.bind (run row27702Orientation.signs 18 0xa952a94252b1924121b0b24052a842a7a274a472a281826142b021b0a4b842a7a1b58163))).map Grid.toRows)
private def box27702_9_gram77_run32 : Option (Grid 12) := box27702_9_gram77_run32Rows.map Grid.ofRows
private theorem box27702_9_gram77_run32_eq : (box27702_9_gram77_run0.bind (run row27702Orientation.signs 18 0xa952a94252b1924121b0b24052a842a7a274a472a281826142b021b0a4b842a7a1b58163)) = box27702_9_gram77_run32 := by decide +kernel

private theorem box27702_9_gram77_run : box27702_9_gram75_right.bind (run row27702Orientation.signs 50 0xa952a94252b1924121b0b24052a842a7a274a472a281826142b021b0a4b842a7a1b58163ba53a281b261a261826121b0a9b8a4b8a3b8ba8586b361b3849381938563a653a2b1b26121b086b963b961b5ba8598b386b385b365b391b361b3856353b1b031) = box27702_9_gram77_run32 :=
  run_from_eq row27702Orientation.signs 32 18 0xa952a94252b1924121b0b24052a842a7a274a472a281826142b021b0a4b842a7a1b58163ba53a281b261a261826121b0a9b8a4b8a3b8ba8586b361b3849381938563a653a2b1b26121b086b963b961b5ba8598b386b385b365b391b361b3856353b1b031 box27702_9_gram77_run0_eq (box27702_9_gram77_run32_eq)

def box27702_9_gram77 : Tree 12 := .close 50 0xa952a94252b1924121b0b24052a842a7a274a472a281826142b021b0a4b842a7a1b58163ba53a281b261a261826121b0a9b8a4b8a3b8ba8586b361b3849381938563a653a2b1b26121b086b963b961b5ba8598b386b385b365b391b361b3856353b1b031
private theorem box27702_9_gram77_checked : box27702_9_gram77.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram75_right = true :=
  Tree.checkToFrom_close_eq box27702_9_gram77_run (by decide +kernel)

def box27702_9_gram75 : Tree 12 := .split 8 0x82309140a6b55341403184b154b143b1 3 11 (-97520443978254) box27702_9_gram76 box27702_9_gram77
private theorem box27702_9_gram75_checked : box27702_9_gram75.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram74_left = true :=
  Tree.checkToFrom_split_eq box27702_9_gram75_run box27702_9_gram75_left_eq box27702_9_gram75_right_eq box27702_9_gram76_checked box27702_9_gram77_checked

private def box27702_9_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram74_right.bind (run row27702Orientation.signs 16 0x321080915341403121b0a3b8a6b5a1b591b384b154b143b150b1ba81b041b031))).map Grid.toRows)
private def box27702_9_gram78_run0 : Option (Grid 12) := box27702_9_gram78_run0Rows.map Grid.ofRows
private theorem box27702_9_gram78_run0_eq : (box27702_9_gram74_right.bind (run row27702Orientation.signs 16 0x321080915341403121b0a3b8a6b5a1b591b384b154b143b150b1ba81b041b031)) = box27702_9_gram78_run0 := by decide +kernel

private theorem box27702_9_gram78_run : box27702_9_gram74_right.bind (run row27702Orientation.signs 16 0x321080915341403121b0a3b8a6b5a1b591b384b154b143b150b1ba81b041b031) = box27702_9_gram78_run0 :=
  box27702_9_gram78_run0_eq

private def box27702_9_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram78_run0 0 0 3 11 (-97520443978254) false).map Grid.toRows)
private def box27702_9_gram78_left : Option (Grid 12) := box27702_9_gram78_leftRows.map Grid.ofRows
private theorem box27702_9_gram78_left_eq : splitChild? row27702Orientation.signs box27702_9_gram78_run0 0 0 3 11 (-97520443978254) false = box27702_9_gram78_left := by decide +kernel

private def box27702_9_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram78_run0 0 0 3 11 (-97520443978254) true).map Grid.toRows)
private def box27702_9_gram78_right : Option (Grid 12) := box27702_9_gram78_rightRows.map Grid.ofRows
private theorem box27702_9_gram78_right_eq : splitChild? row27702Orientation.signs box27702_9_gram78_run0 0 0 3 11 (-97520443978254) true = box27702_9_gram78_right := by decide +kernel

private def box27702_9_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram78_left.bind (run row27702Orientation.signs 32 0x42a7a263a653a29142b032b021909140a9b8a4b892b684939083b263b26121b063b9a3b8a1b5618498b365b364b391b361b380b3b4938493ba5343b140b1b031))).map Grid.toRows)
private def box27702_9_gram79_run0 : Option (Grid 12) := box27702_9_gram79_run0Rows.map Grid.ofRows
private theorem box27702_9_gram79_run0_eq : (box27702_9_gram78_left.bind (run row27702Orientation.signs 32 0x42a7a263a653a29142b032b021909140a9b8a4b892b684939083b263b26121b063b9a3b8a1b5618498b365b364b391b361b380b3b4938493ba5343b140b1b031)) = box27702_9_gram79_run0 := by decide +kernel

private theorem box27702_9_gram79_run : box27702_9_gram78_left.bind (run row27702Orientation.signs 32 0x42a7a263a653a29142b032b021909140a9b8a4b892b684939083b263b26121b063b9a3b8a1b5618498b365b364b391b361b380b3b4938493ba5343b140b1b031) = box27702_9_gram79_run0 :=
  box27702_9_gram79_run0_eq

def box27702_9_gram79 : Tree 12 := .close 32 0x42a7a263a653a29142b032b021909140a9b8a4b892b684939083b263b26121b063b9a3b8a1b5618498b365b364b391b361b380b3b4938493ba5343b140b1b031
private theorem box27702_9_gram79_checked : box27702_9_gram79.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram78_left = true :=
  Tree.checkToFrom_close_eq box27702_9_gram79_run (by decide +kernel)

private def box27702_9_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram78_right.bind (run row27702Orientation.signs 32 0x21a8a1b582a582b452a4a274a472a2b182b152b1ba2142b021b0b24042a7a274b263a263a672a4727642a2b142b021b0321042a7a274b263a472a2b121b0321042a7a274b263a472a2b142b021b0321042a7b2638263a2b121b03210b26321b03210b26321b03210b263526121b032108563b263a653b26164512160a4b861b3849360836053809186b963b961b598b386b365b364b391b3ba53))).map Grid.toRows)
private def box27702_9_gram80_run0 : Option (Grid 12) := box27702_9_gram80_run0Rows.map Grid.ofRows
private theorem box27702_9_gram80_run0_eq : (box27702_9_gram78_right.bind (run row27702Orientation.signs 32 0x21a8a1b582a582b452a4a274a472a2b182b152b1ba2142b021b0b24042a7a274b263a263a672a4727642a2b142b021b0321042a7a274b263a472a2b121b0321042a7a274b263a472a2b142b021b0321042a7b2638263a2b121b03210b26321b03210b26321b03210b263526121b032108563b263a653b26164512160a4b861b3849360836053809186b963b961b598b386b365b364b391b3ba53)) = box27702_9_gram80_run0 := by decide +kernel

private def box27702_9_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram80_run0.bind (run row27702Orientation.signs 32 0x21a8a1b582a582b452a4a274a472a2b182b152b1ba2142b021b0b24042a7a274b263a263a672a4727642a2b142b021b0321042a7a274b263a472a2b121b0321042a7a274b263a472a2b142b021b0321042a7b2638263a2b121b0))).map Grid.toRows)
private def box27702_9_gram80_run32 : Option (Grid 12) := box27702_9_gram80_run32Rows.map Grid.ofRows
private theorem box27702_9_gram80_run32_eq : (box27702_9_gram80_run0.bind (run row27702Orientation.signs 32 0x21a8a1b582a582b452a4a274a472a2b182b152b1ba2142b021b0b24042a7a274b263a263a672a4727642a2b142b021b0321042a7a274b263a472a2b121b0321042a7a274b263a472a2b142b021b0321042a7b2638263a2b121b0)) = box27702_9_gram80_run32 := by decide +kernel

private def box27702_9_gram80_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram80_run32.bind (run row27702Orientation.signs 13 0x21a8a1b582a582b452a4a274a472a2b182b152b1ba2142b021b0))).map Grid.toRows)
private def box27702_9_gram80_run64 : Option (Grid 12) := box27702_9_gram80_run64Rows.map Grid.ofRows
private theorem box27702_9_gram80_run64_eq : (box27702_9_gram80_run32.bind (run row27702Orientation.signs 13 0x21a8a1b582a582b452a4a274a472a2b182b152b1ba2142b021b0)) = box27702_9_gram80_run64 := by decide +kernel

private theorem box27702_9_gram80_run : box27702_9_gram78_right.bind (run row27702Orientation.signs 77 0x21a8a1b582a582b452a4a274a472a2b182b152b1ba2142b021b0b24042a7a274b263a263a672a4727642a2b142b021b0321042a7a274b263a472a2b121b0321042a7a274b263a472a2b142b021b0321042a7b2638263a2b121b03210b26321b03210b26321b03210b263526121b032108563b263a653b26164512160a4b861b3849360836053809186b963b961b598b386b365b364b391b3ba53) = box27702_9_gram80_run64 :=
  run_from_eq row27702Orientation.signs 32 45 0x21a8a1b582a582b452a4a274a472a2b182b152b1ba2142b021b0b24042a7a274b263a263a672a4727642a2b142b021b0321042a7a274b263a472a2b121b0321042a7a274b263a472a2b142b021b0321042a7b2638263a2b121b03210b26321b03210b26321b03210b263526121b032108563b263a653b26164512160a4b861b3849360836053809186b963b961b598b386b365b364b391b3ba53 box27702_9_gram80_run0_eq (run_from_eq row27702Orientation.signs 32 13 0x21a8a1b582a582b452a4a274a472a2b182b152b1ba2142b021b0b24042a7a274b263a263a672a4727642a2b142b021b0321042a7a274b263a472a2b121b0321042a7a274b263a472a2b142b021b0321042a7b2638263a2b121b0 box27702_9_gram80_run32_eq (box27702_9_gram80_run64_eq))

def box27702_9_gram80 : Tree 12 := .close 77 0x21a8a1b582a582b452a4a274a472a2b182b152b1ba2142b021b0b24042a7a274b263a263a672a4727642a2b142b021b0321042a7a274b263a472a2b121b0321042a7a274b263a472a2b142b021b0321042a7b2638263a2b121b03210b26321b03210b26321b03210b263526121b032108563b263a653b26164512160a4b861b3849360836053809186b963b961b598b386b365b364b391b3ba53
private theorem box27702_9_gram80_checked : box27702_9_gram80.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram78_right = true :=
  Tree.checkToFrom_close_eq box27702_9_gram80_run (by decide +kernel)

def box27702_9_gram78 : Tree 12 := .split 16 0x321080915341403121b0a3b8a6b5a1b591b384b154b143b150b1ba81b041b031 3 11 (-97520443978254) box27702_9_gram79 box27702_9_gram80
private theorem box27702_9_gram78_checked : box27702_9_gram78.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram74_right = true :=
  Tree.checkToFrom_split_eq box27702_9_gram78_run box27702_9_gram78_left_eq box27702_9_gram78_right_eq box27702_9_gram79_checked box27702_9_gram80_checked

def box27702_9_gram74 : Tree 12 := .split 3 0x65b363b998b3 1 11 (95925795842076) box27702_9_gram75 box27702_9_gram78
private theorem box27702_9_gram74_checked : box27702_9_gram74.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram68_right = true :=
  Tree.checkToFrom_split_eq box27702_9_gram74_run box27702_9_gram74_left_eq box27702_9_gram74_right_eq box27702_9_gram75_checked box27702_9_gram78_checked

def box27702_9_gram68 : Tree 12 := .split 5 0x5490a1b550b1b041b031 3 11 (-107516971090035) box27702_9_gram69 box27702_9_gram74
private theorem box27702_9_gram68_checked : box27702_9_gram68.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram52_right = true :=
  Tree.checkToFrom_split_eq box27702_9_gram68_run box27702_9_gram68_left_eq box27702_9_gram68_right_eq box27702_9_gram69_checked box27702_9_gram74_checked

def box27702_9_gram52 : Tree 12 := .split 2 0xa3b8ba53 1 11 (85553168844910) box27702_9_gram53 box27702_9_gram68
theorem box27702_9_gram52_checked : box27702_9_gram52.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram51_left = true :=
  Tree.checkToFrom_split_eq box27702_9_gram52_run box27702_9_gram52_left_eq box27702_9_gram52_right_eq box27702_9_gram53_checked box27702_9_gram68_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
