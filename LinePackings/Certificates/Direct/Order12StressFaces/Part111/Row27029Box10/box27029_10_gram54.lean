module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box10.Bounds

/-! # Gram checks for row 27029 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram0_right.bind (run row27029Orientation.signs 3 0x61b5b781b351))).map Grid.toRows)
private def box27029_10_gram54_run0 : Option (Grid 12) := box27029_10_gram54_run0Rows.map Grid.ofRows
private theorem box27029_10_gram54_run0_eq : (box27029_10_gram0_right.bind (run row27029Orientation.signs 3 0x61b5b781b351)) = box27029_10_gram54_run0 := by decide +kernel

private theorem box27029_10_gram54_run : box27029_10_gram0_right.bind (run row27029Orientation.signs 3 0x61b5b781b351) = box27029_10_gram54_run0 :=
  box27029_10_gram54_run0_eq

private def box27029_10_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram54_run0 0 0 3 11 (-76292507995764) false).map Grid.toRows)
private def box27029_10_gram54_left : Option (Grid 12) := box27029_10_gram54_leftRows.map Grid.ofRows
private theorem box27029_10_gram54_left_eq : splitChild? row27029Orientation.signs box27029_10_gram54_run0 0 0 3 11 (-76292507995764) false = box27029_10_gram54_left := by decide +kernel

private def box27029_10_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram54_run0 0 0 3 11 (-76292507995764) true).map Grid.toRows)
private def box27029_10_gram54_right : Option (Grid 12) := box27029_10_gram54_rightRows.map Grid.ofRows
private theorem box27029_10_gram54_right_eq : splitChild? row27029Orientation.signs box27029_10_gram54_run0 0 0 3 11 (-76292507995764) true = box27029_10_gram54_right := by decide +kernel

private def box27029_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram54_left.bind (run row27029Orientation.signs 27 0xa210a143a341a140a0b4a153b043a341b431a4b0b143b043b431b4a0a0b4b143b043b051a051b431a175a153a053a3b871b5b483b153))).map Grid.toRows)
private def box27029_10_gram55_run0 : Option (Grid 12) := box27029_10_gram55_run0Rows.map Grid.ofRows
private theorem box27029_10_gram55_run0_eq : (box27029_10_gram54_left.bind (run row27029Orientation.signs 27 0xa210a143a341a140a0b4a153b043a341b431a4b0b143b043b431b4a0a0b4b143b043b051a051b431a175a153a053a3b871b5b483b153)) = box27029_10_gram55_run0 := by decide +kernel

private theorem box27029_10_gram55_run : box27029_10_gram54_left.bind (run row27029Orientation.signs 27 0xa210a143a341a140a0b4a153b043a341b431a4b0b143b043b431b4a0a0b4b143b043b051a051b431a175a153a053a3b871b5b483b153) = box27029_10_gram55_run0 :=
  box27029_10_gram55_run0_eq

def box27029_10_gram55 : Tree 12 := .close 27 0xa210a143a341a140a0b4a153b043a341b431a4b0b143b043b431b4a0a0b4b143b043b051a051b431a175a153a053a3b871b5b483b153
private theorem box27029_10_gram55_checked : box27029_10_gram55.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram54_left = true :=
  Tree.checkToFrom_close_eq box27029_10_gram55_run (by decide +kernel)

private theorem box27029_10_gram56_run : box27029_10_gram54_right.bind (run row27029Orientation.signs 0 0x0) = box27029_10_gram54_right :=
  run_from_zero row27029Orientation.signs 0 box27029_10_gram54_right

private def box27029_10_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram54_right 0 0 1 11 (165207202168275) false).map Grid.toRows)
private def box27029_10_gram56_left : Option (Grid 12) := box27029_10_gram56_leftRows.map Grid.ofRows
private theorem box27029_10_gram56_left_eq : splitChild? row27029Orientation.signs box27029_10_gram54_right 0 0 1 11 (165207202168275) false = box27029_10_gram56_left := by decide +kernel

private def box27029_10_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram54_right 0 0 1 11 (165207202168275) true).map Grid.toRows)
private def box27029_10_gram56_right : Option (Grid 12) := box27029_10_gram56_rightRows.map Grid.ofRows
private theorem box27029_10_gram56_right_eq : splitChild? row27029Orientation.signs box27029_10_gram54_right 0 0 1 11 (165207202168275) true = box27029_10_gram56_right := by decide +kernel

private def box27029_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram56_left.bind (run row27029Orientation.signs 3 0xa17571b5b051))).map Grid.toRows)
private def box27029_10_gram57_run0 : Option (Grid 12) := box27029_10_gram57_run0Rows.map Grid.ofRows
private theorem box27029_10_gram57_run0_eq : (box27029_10_gram56_left.bind (run row27029Orientation.signs 3 0xa17571b5b051)) = box27029_10_gram57_run0 := by decide +kernel

private theorem box27029_10_gram57_run : box27029_10_gram56_left.bind (run row27029Orientation.signs 3 0xa17571b5b051) = box27029_10_gram57_run0 :=
  box27029_10_gram57_run0_eq

private def box27029_10_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram57_run0 0 0 3 11 (-50349113430007) false).map Grid.toRows)
private def box27029_10_gram57_left : Option (Grid 12) := box27029_10_gram57_leftRows.map Grid.ofRows
private theorem box27029_10_gram57_left_eq : splitChild? row27029Orientation.signs box27029_10_gram57_run0 0 0 3 11 (-50349113430007) false = box27029_10_gram57_left := by decide +kernel

private def box27029_10_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram57_run0 0 0 3 11 (-50349113430007) true).map Grid.toRows)
private def box27029_10_gram57_right : Option (Grid 12) := box27029_10_gram57_rightRows.map Grid.ofRows
private theorem box27029_10_gram57_right_eq : splitChild? row27029Orientation.signs box27029_10_gram57_run0 0 0 3 11 (-50349113430007) true = box27029_10_gram57_right := by decide +kernel

private def box27029_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram57_left.bind (run row27029Orientation.signs 4 0xa053a3b873b8a3b5))).map Grid.toRows)
private def box27029_10_gram58_run0 : Option (Grid 12) := box27029_10_gram58_run0Rows.map Grid.ofRows
private theorem box27029_10_gram58_run0_eq : (box27029_10_gram57_left.bind (run row27029Orientation.signs 4 0xa053a3b873b8a3b5)) = box27029_10_gram58_run0 := by decide +kernel

private theorem box27029_10_gram58_run : box27029_10_gram57_left.bind (run row27029Orientation.signs 4 0xa053a3b873b8a3b5) = box27029_10_gram58_run0 :=
  box27029_10_gram58_run0_eq

private def box27029_10_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram58_run0 0 0 1 11 (143884964195025) false).map Grid.toRows)
private def box27029_10_gram58_left : Option (Grid 12) := box27029_10_gram58_leftRows.map Grid.ofRows
private theorem box27029_10_gram58_left_eq : splitChild? row27029Orientation.signs box27029_10_gram58_run0 0 0 1 11 (143884964195025) false = box27029_10_gram58_left := by decide +kernel

private def box27029_10_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram58_run0 0 0 1 11 (143884964195025) true).map Grid.toRows)
private def box27029_10_gram58_right : Option (Grid 12) := box27029_10_gram58_rightRows.map Grid.ofRows
private theorem box27029_10_gram58_right_eq : splitChild? row27029Orientation.signs box27029_10_gram58_run0 0 0 1 11 (143884964195025) true = box27029_10_gram58_right := by decide +kernel

private def box27029_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram58_left.bind (run row27029Orientation.signs 2 0xa051a1b5))).map Grid.toRows)
private def box27029_10_gram59_run0 : Option (Grid 12) := box27029_10_gram59_run0Rows.map Grid.ofRows
private theorem box27029_10_gram59_run0_eq : (box27029_10_gram58_left.bind (run row27029Orientation.signs 2 0xa051a1b5)) = box27029_10_gram59_run0 := by decide +kernel

private theorem box27029_10_gram59_run : box27029_10_gram58_left.bind (run row27029Orientation.signs 2 0xa051a1b5) = box27029_10_gram59_run0 :=
  box27029_10_gram59_run0_eq

private def box27029_10_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram59_run0 0 0 3 11 (-63320810712886) false).map Grid.toRows)
private def box27029_10_gram59_left : Option (Grid 12) := box27029_10_gram59_leftRows.map Grid.ofRows
private theorem box27029_10_gram59_left_eq : splitChild? row27029Orientation.signs box27029_10_gram59_run0 0 0 3 11 (-63320810712886) false = box27029_10_gram59_left := by decide +kernel

private def box27029_10_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram59_run0 0 0 3 11 (-63320810712886) true).map Grid.toRows)
private def box27029_10_gram59_right : Option (Grid 12) := box27029_10_gram59_rightRows.map Grid.ofRows
private theorem box27029_10_gram59_right_eq : splitChild? row27029Orientation.signs box27029_10_gram59_run0 0 0 3 11 (-63320810712886) true = box27029_10_gram59_right := by decide +kernel

private def box27029_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram59_left.bind (run row27029Orientation.signs 9 0xa341a4b3b451541050b1a4b0a3b8b043b431))).map Grid.toRows)
private def box27029_10_gram60_run0 : Option (Grid 12) := box27029_10_gram60_run0Rows.map Grid.ofRows
private theorem box27029_10_gram60_run0_eq : (box27029_10_gram59_left.bind (run row27029Orientation.signs 9 0xa341a4b3b451541050b1a4b0a3b8b043b431)) = box27029_10_gram60_run0 := by decide +kernel

private theorem box27029_10_gram60_run : box27029_10_gram59_left.bind (run row27029Orientation.signs 9 0xa341a4b3b451541050b1a4b0a3b8b043b431) = box27029_10_gram60_run0 :=
  box27029_10_gram60_run0_eq

private def box27029_10_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram60_run0 0 0 1 11 (133223845208400) false).map Grid.toRows)
private def box27029_10_gram60_left : Option (Grid 12) := box27029_10_gram60_leftRows.map Grid.ofRows
private theorem box27029_10_gram60_left_eq : splitChild? row27029Orientation.signs box27029_10_gram60_run0 0 0 1 11 (133223845208400) false = box27029_10_gram60_left := by decide +kernel

private def box27029_10_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram60_run0 0 0 1 11 (133223845208400) true).map Grid.toRows)
private def box27029_10_gram60_right : Option (Grid 12) := box27029_10_gram60_rightRows.map Grid.ofRows
private theorem box27029_10_gram60_right_eq : splitChild? row27029Orientation.signs box27029_10_gram60_run0 0 0 1 11 (133223845208400) true = box27029_10_gram60_right := by decide +kernel

private def box27029_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram60_left.bind (run row27029Orientation.signs 9 0xba83ba43b4515410a3b4a4b350b1b451b431))).map Grid.toRows)
private def box27029_10_gram61_run0 : Option (Grid 12) := box27029_10_gram61_run0Rows.map Grid.ofRows
private theorem box27029_10_gram61_run0_eq : (box27029_10_gram60_left.bind (run row27029Orientation.signs 9 0xba83ba43b4515410a3b4a4b350b1b451b431)) = box27029_10_gram61_run0 := by decide +kernel

private theorem box27029_10_gram61_run : box27029_10_gram60_left.bind (run row27029Orientation.signs 9 0xba83ba43b4515410a3b4a4b350b1b451b431) = box27029_10_gram61_run0 :=
  box27029_10_gram61_run0_eq

def box27029_10_gram61 : Tree 12 := .close 9 0xba83ba43b4515410a3b4a4b350b1b451b431
private theorem box27029_10_gram61_checked : box27029_10_gram61.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram60_left = true :=
  Tree.checkToFrom_close_eq box27029_10_gram61_run (by decide +kernel)

private def box27029_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram60_right.bind (run row27029Orientation.signs 6 0xba43b451a3b454b1b451b431))).map Grid.toRows)
private def box27029_10_gram62_run0 : Option (Grid 12) := box27029_10_gram62_run0Rows.map Grid.ofRows
private theorem box27029_10_gram62_run0_eq : (box27029_10_gram60_right.bind (run row27029Orientation.signs 6 0xba43b451a3b454b1b451b431)) = box27029_10_gram62_run0 := by decide +kernel

private theorem box27029_10_gram62_run : box27029_10_gram60_right.bind (run row27029Orientation.signs 6 0xba43b451a3b454b1b451b431) = box27029_10_gram62_run0 :=
  box27029_10_gram62_run0_eq

def box27029_10_gram62 : Tree 12 := .close 6 0xba43b451a3b454b1b451b431
private theorem box27029_10_gram62_checked : box27029_10_gram62.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram60_right = true :=
  Tree.checkToFrom_close_eq box27029_10_gram62_run (by decide +kernel)

def box27029_10_gram60 : Tree 12 := .split 9 0xa341a4b3b451541050b1a4b0a3b8b043b431 1 11 (133223845208400) box27029_10_gram61 box27029_10_gram62
private theorem box27029_10_gram60_checked : box27029_10_gram60.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram59_left = true :=
  Tree.checkToFrom_split_eq box27029_10_gram60_run box27029_10_gram60_left_eq box27029_10_gram60_right_eq box27029_10_gram61_checked box27029_10_gram62_checked

private def box27029_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram59_right.bind (run row27029Orientation.signs 14 0x541050b1b05350b1a4b0b05350b1b4515410b05350b1a3b8b043b431))).map Grid.toRows)
private def box27029_10_gram63_run0 : Option (Grid 12) := box27029_10_gram63_run0Rows.map Grid.ofRows
private theorem box27029_10_gram63_run0_eq : (box27029_10_gram59_right.bind (run row27029Orientation.signs 14 0x541050b1b05350b1a4b0b05350b1b4515410b05350b1a3b8b043b431)) = box27029_10_gram63_run0 := by decide +kernel

private theorem box27029_10_gram63_run : box27029_10_gram59_right.bind (run row27029Orientation.signs 14 0x541050b1b05350b1a4b0b05350b1b4515410b05350b1a3b8b043b431) = box27029_10_gram63_run0 :=
  box27029_10_gram63_run0_eq

private def box27029_10_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram63_run0 0 0 1 11 (133223845208400) false).map Grid.toRows)
private def box27029_10_gram63_left : Option (Grid 12) := box27029_10_gram63_leftRows.map Grid.ofRows
private theorem box27029_10_gram63_left_eq : splitChild? row27029Orientation.signs box27029_10_gram63_run0 0 0 1 11 (133223845208400) false = box27029_10_gram63_left := by decide +kernel

private def box27029_10_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram63_run0 0 0 1 11 (133223845208400) true).map Grid.toRows)
private def box27029_10_gram63_right : Option (Grid 12) := box27029_10_gram63_rightRows.map Grid.ofRows
private theorem box27029_10_gram63_right_eq : splitChild? row27029Orientation.signs box27029_10_gram63_run0 0 0 1 11 (133223845208400) true = box27029_10_gram63_right := by decide +kernel

private def box27029_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram63_left.bind (run row27029Orientation.signs 32 0x542052a742b6b253a25353415041423154a0218064a942a9a0b4a6b3a4b380a3a25380436372a07276b170b1704174ba52a771b5ba75a3b463b4a4b374b3b7838273ba53a25364a973a5a3b4a4b384b354b1a341b43132505410a4b353b150b1b451b031))).map Grid.toRows)
private def box27029_10_gram64_run0 : Option (Grid 12) := box27029_10_gram64_run0Rows.map Grid.ofRows
private theorem box27029_10_gram64_run0_eq : (box27029_10_gram63_left.bind (run row27029Orientation.signs 32 0x542052a742b6b253a25353415041423154a0218064a942a9a0b4a6b3a4b380a3a25380436372a07276b170b1704174ba52a771b5ba75a3b463b4a4b374b3b7838273ba53a25364a973a5a3b4a4b384b354b1a341b43132505410a4b353b150b1b451b031)) = box27029_10_gram64_run0 := by decide +kernel

private def box27029_10_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram64_run0.bind (run row27029Orientation.signs 18 0x542052a742b6b253a25353415041423154a0218064a942a9a0b4a6b3a4b380a3a2538043))).map Grid.toRows)
private def box27029_10_gram64_run32 : Option (Grid 12) := box27029_10_gram64_run32Rows.map Grid.ofRows
private theorem box27029_10_gram64_run32_eq : (box27029_10_gram64_run0.bind (run row27029Orientation.signs 18 0x542052a742b6b253a25353415041423154a0218064a942a9a0b4a6b3a4b380a3a2538043)) = box27029_10_gram64_run32 := by decide +kernel

private theorem box27029_10_gram64_run : box27029_10_gram63_left.bind (run row27029Orientation.signs 50 0x542052a742b6b253a25353415041423154a0218064a942a9a0b4a6b3a4b380a3a25380436372a07276b170b1704174ba52a771b5ba75a3b463b4a4b374b3b7838273ba53a25364a973a5a3b4a4b384b354b1a341b43132505410a4b353b150b1b451b031) = box27029_10_gram64_run32 :=
  run_from_eq row27029Orientation.signs 32 18 0x542052a742b6b253a25353415041423154a0218064a942a9a0b4a6b3a4b380a3a25380436372a07276b170b1704174ba52a771b5ba75a3b463b4a4b374b3b7838273ba53a25364a973a5a3b4a4b384b354b1a341b43132505410a4b353b150b1b451b031 box27029_10_gram64_run0_eq (box27029_10_gram64_run32_eq)

def box27029_10_gram64 : Tree 12 := .close 50 0x542052a742b6b253a25353415041423154a0218064a942a9a0b4a6b3a4b380a3a25380436372a07276b170b1704174ba52a771b5ba75a3b463b4a4b374b3b7838273ba53a25364a973a5a3b4a4b384b354b1a341b43132505410a4b353b150b1b451b031
private theorem box27029_10_gram64_checked : box27029_10_gram64.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram63_left = true :=
  Tree.checkToFrom_close_eq box27029_10_gram64_run (by decide +kernel)

private def box27029_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram63_right.bind (run row27029Orientation.signs 32 0x532032a773a5a3b4a25350b1b041b4a0325073b8ba75b783a07250b1703173a5a3b4a253b043b451a3413250a175a0b4a4b354b1b451541073b871b550b1b781b051b431b031))).map Grid.toRows)
private def box27029_10_gram65_run0 : Option (Grid 12) := box27029_10_gram65_run0Rows.map Grid.ofRows
private theorem box27029_10_gram65_run0_eq : (box27029_10_gram63_right.bind (run row27029Orientation.signs 32 0x532032a773a5a3b4a25350b1b041b4a0325073b8ba75b783a07250b1703173a5a3b4a253b043b451a3413250a175a0b4a4b354b1b451541073b871b550b1b781b051b431b031)) = box27029_10_gram65_run0 := by decide +kernel

private def box27029_10_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram65_run0.bind (run row27029Orientation.signs 3 0x532032a773a5))).map Grid.toRows)
private def box27029_10_gram65_run32 : Option (Grid 12) := box27029_10_gram65_run32Rows.map Grid.ofRows
private theorem box27029_10_gram65_run32_eq : (box27029_10_gram65_run0.bind (run row27029Orientation.signs 3 0x532032a773a5)) = box27029_10_gram65_run32 := by decide +kernel

private theorem box27029_10_gram65_run : box27029_10_gram63_right.bind (run row27029Orientation.signs 35 0x532032a773a5a3b4a25350b1b041b4a0325073b8ba75b783a07250b1703173a5a3b4a253b043b451a3413250a175a0b4a4b354b1b451541073b871b550b1b781b051b431b031) = box27029_10_gram65_run32 :=
  run_from_eq row27029Orientation.signs 32 3 0x532032a773a5a3b4a25350b1b041b4a0325073b8ba75b783a07250b1703173a5a3b4a253b043b451a3413250a175a0b4a4b354b1b451541073b871b550b1b781b051b431b031 box27029_10_gram65_run0_eq (box27029_10_gram65_run32_eq)

def box27029_10_gram65 : Tree 12 := .close 35 0x532032a773a5a3b4a25350b1b041b4a0325073b8ba75b783a07250b1703173a5a3b4a253b043b451a3413250a175a0b4a4b354b1b451541073b871b550b1b781b051b431b031
private theorem box27029_10_gram65_checked : box27029_10_gram65.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram63_right = true :=
  Tree.checkToFrom_close_eq box27029_10_gram65_run (by decide +kernel)

def box27029_10_gram63 : Tree 12 := .split 14 0x541050b1b05350b1a4b0b05350b1b4515410b05350b1a3b8b043b431 1 11 (133223845208400) box27029_10_gram64 box27029_10_gram65
private theorem box27029_10_gram63_checked : box27029_10_gram63.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram59_right = true :=
  Tree.checkToFrom_split_eq box27029_10_gram63_run box27029_10_gram63_left_eq box27029_10_gram63_right_eq box27029_10_gram64_checked box27029_10_gram65_checked

def box27029_10_gram59 : Tree 12 := .split 2 0xa051a1b5 3 11 (-63320810712886) box27029_10_gram60 box27029_10_gram63
private theorem box27029_10_gram59_checked : box27029_10_gram59.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram58_left = true :=
  Tree.checkToFrom_split_eq box27029_10_gram59_run box27029_10_gram59_left_eq box27029_10_gram59_right_eq box27029_10_gram60_checked box27029_10_gram63_checked

private def box27029_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram58_right.bind (run row27029Orientation.signs 23 0x43b1b4a0ba75b783a072703173a5a3b4a4b3a253a3503250a0b4b451a051541073b871b550b1b781b051b431b031))).map Grid.toRows)
private def box27029_10_gram66_run0 : Option (Grid 12) := box27029_10_gram66_run0Rows.map Grid.ofRows
private theorem box27029_10_gram66_run0_eq : (box27029_10_gram58_right.bind (run row27029Orientation.signs 23 0x43b1b4a0ba75b783a072703173a5a3b4a4b3a253a3503250a0b4b451a051541073b871b550b1b781b051b431b031)) = box27029_10_gram66_run0 := by decide +kernel

private theorem box27029_10_gram66_run : box27029_10_gram58_right.bind (run row27029Orientation.signs 23 0x43b1b4a0ba75b783a072703173a5a3b4a4b3a253a3503250a0b4b451a051541073b871b550b1b781b051b431b031) = box27029_10_gram66_run0 :=
  box27029_10_gram66_run0_eq

def box27029_10_gram66 : Tree 12 := .close 23 0x43b1b4a0ba75b783a072703173a5a3b4a4b3a253a3503250a0b4b451a051541073b871b550b1b781b051b431b031
private theorem box27029_10_gram66_checked : box27029_10_gram66.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram58_right = true :=
  Tree.checkToFrom_close_eq box27029_10_gram66_run (by decide +kernel)

def box27029_10_gram58 : Tree 12 := .split 4 0xa053a3b873b8a3b5 1 11 (143884964195025) box27029_10_gram59 box27029_10_gram66
private theorem box27029_10_gram58_checked : box27029_10_gram58.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram57_left = true :=
  Tree.checkToFrom_split_eq box27029_10_gram58_run box27029_10_gram58_left_eq box27029_10_gram58_right_eq box27029_10_gram59_checked box27029_10_gram66_checked

private def box27029_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram57_right.bind (run row27029Orientation.signs 1 0xb053))).map Grid.toRows)
private def box27029_10_gram67_run0 : Option (Grid 12) := box27029_10_gram67_run0Rows.map Grid.ofRows
private theorem box27029_10_gram67_run0_eq : (box27029_10_gram57_right.bind (run row27029Orientation.signs 1 0xb053)) = box27029_10_gram67_run0 := by decide +kernel

private theorem box27029_10_gram67_run : box27029_10_gram57_right.bind (run row27029Orientation.signs 1 0xb053) = box27029_10_gram67_run0 :=
  box27029_10_gram67_run0_eq

private def box27029_10_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram67_run0 0 0 1 11 (143884964195025) false).map Grid.toRows)
private def box27029_10_gram67_left : Option (Grid 12) := box27029_10_gram67_leftRows.map Grid.ofRows
private theorem box27029_10_gram67_left_eq : splitChild? row27029Orientation.signs box27029_10_gram67_run0 0 0 1 11 (143884964195025) false = box27029_10_gram67_left := by decide +kernel

private def box27029_10_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram67_run0 0 0 1 11 (143884964195025) true).map Grid.toRows)
private def box27029_10_gram67_right : Option (Grid 12) := box27029_10_gram67_rightRows.map Grid.ofRows
private theorem box27029_10_gram67_right_eq : splitChild? row27029Orientation.signs box27029_10_gram67_run0 0 0 1 11 (143884964195025) true = box27029_10_gram67_right := by decide +kernel

private def box27029_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram67_left.bind (run row27029Orientation.signs 5 0x4210b410a1b5b451b031))).map Grid.toRows)
private def box27029_10_gram68_run0 : Option (Grid 12) := box27029_10_gram68_run0Rows.map Grid.ofRows
private theorem box27029_10_gram68_run0_eq : (box27029_10_gram67_left.bind (run row27029Orientation.signs 5 0x4210b410a1b5b451b031)) = box27029_10_gram68_run0 := by decide +kernel

private theorem box27029_10_gram68_run : box27029_10_gram67_left.bind (run row27029Orientation.signs 5 0x4210b410a1b5b451b031) = box27029_10_gram68_run0 :=
  box27029_10_gram68_run0_eq

private def box27029_10_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram68_run0 0 0 3 11 (-37377416147129) false).map Grid.toRows)
private def box27029_10_gram68_left : Option (Grid 12) := box27029_10_gram68_leftRows.map Grid.ofRows
private theorem box27029_10_gram68_left_eq : splitChild? row27029Orientation.signs box27029_10_gram68_run0 0 0 3 11 (-37377416147129) false = box27029_10_gram68_left := by decide +kernel

private def box27029_10_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram68_run0 0 0 3 11 (-37377416147129) true).map Grid.toRows)
private def box27029_10_gram68_right : Option (Grid 12) := box27029_10_gram68_rightRows.map Grid.ofRows
private theorem box27029_10_gram68_right_eq : splitChild? row27029Orientation.signs box27029_10_gram68_run0 0 0 3 11 (-37377416147129) true = box27029_10_gram68_right := by decide +kernel

private def box27029_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram68_left.bind (run row27029Orientation.signs 2 0xa3b8a3b5))).map Grid.toRows)
private def box27029_10_gram69_run0 : Option (Grid 12) := box27029_10_gram69_run0Rows.map Grid.ofRows
private theorem box27029_10_gram69_run0_eq : (box27029_10_gram68_left.bind (run row27029Orientation.signs 2 0xa3b8a3b5)) = box27029_10_gram69_run0 := by decide +kernel

private theorem box27029_10_gram69_run : box27029_10_gram68_left.bind (run row27029Orientation.signs 2 0xa3b8a3b5) = box27029_10_gram69_run0 :=
  box27029_10_gram69_run0_eq

private def box27029_10_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram69_run0 0 0 1 11 (133223845208400) false).map Grid.toRows)
private def box27029_10_gram69_left : Option (Grid 12) := box27029_10_gram69_leftRows.map Grid.ofRows
private theorem box27029_10_gram69_left_eq : splitChild? row27029Orientation.signs box27029_10_gram69_run0 0 0 1 11 (133223845208400) false = box27029_10_gram69_left := by decide +kernel

private def box27029_10_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram69_run0 0 0 1 11 (133223845208400) true).map Grid.toRows)
private def box27029_10_gram69_right : Option (Grid 12) := box27029_10_gram69_rightRows.map Grid.ofRows
private theorem box27029_10_gram69_right_eq : splitChild? row27029Orientation.signs box27029_10_gram69_run0 0 0 1 11 (133223845208400) true = box27029_10_gram69_right := by decide +kernel

private def box27029_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram69_left.bind (run row27029Orientation.signs 32 0x642064a942b660b4a6b3635064a9a6b365b3b2534231635065b36372321073a5a3b12180a3b463b4a1728271218064a9a4b8ba75a253b78182712180a3b482b3b2538143804376b165b161b03250a4b884b353b160b150b1b431b031))).map Grid.toRows)
private def box27029_10_gram70_run0 : Option (Grid 12) := box27029_10_gram70_run0Rows.map Grid.ofRows
private theorem box27029_10_gram70_run0_eq : (box27029_10_gram69_left.bind (run row27029Orientation.signs 32 0x642064a942b660b4a6b3635064a9a6b365b3b2534231635065b36372321073a5a3b12180a3b463b4a1728271218064a9a4b8ba75a253b78182712180a3b482b3b2538143804376b165b161b03250a4b884b353b160b150b1b431b031)) = box27029_10_gram70_run0 := by decide +kernel

private def box27029_10_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram70_run0.bind (run row27029Orientation.signs 14 0x642064a942b660b4a6b3635064a9a6b365b3b2534231635065b36372))).map Grid.toRows)
private def box27029_10_gram70_run32 : Option (Grid 12) := box27029_10_gram70_run32Rows.map Grid.ofRows
private theorem box27029_10_gram70_run32_eq : (box27029_10_gram70_run0.bind (run row27029Orientation.signs 14 0x642064a942b660b4a6b3635064a9a6b365b3b2534231635065b36372)) = box27029_10_gram70_run32 := by decide +kernel

private theorem box27029_10_gram70_run : box27029_10_gram69_left.bind (run row27029Orientation.signs 46 0x642064a942b660b4a6b3635064a9a6b365b3b2534231635065b36372321073a5a3b12180a3b463b4a1728271218064a9a4b8ba75a253b78182712180a3b482b3b2538143804376b165b161b03250a4b884b353b160b150b1b431b031) = box27029_10_gram70_run32 :=
  run_from_eq row27029Orientation.signs 32 14 0x642064a942b660b4a6b3635064a9a6b365b3b2534231635065b36372321073a5a3b12180a3b463b4a1728271218064a9a4b8ba75a253b78182712180a3b482b3b2538143804376b165b161b03250a4b884b353b160b150b1b431b031 box27029_10_gram70_run0_eq (box27029_10_gram70_run32_eq)

def box27029_10_gram70 : Tree 12 := .close 46 0x642064a942b660b4a6b3635064a9a6b365b3b2534231635065b36372321073a5a3b12180a3b463b4a1728271218064a9a4b8ba75a253b78182712180a3b482b3b2538143804376b165b161b03250a4b884b353b160b150b1b431b031
private theorem box27029_10_gram70_checked : box27029_10_gram70.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram69_left = true :=
  Tree.checkToFrom_close_eq box27029_10_gram70_run (by decide +kernel)

private def box27029_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram69_right.bind (run row27029Orientation.signs 28 0x73a5a372a27182712180a28363b865a7a3b48671a341a17582b3b253814380433250a4b873b871b561b584b376b153b150b1b781b431b031))).map Grid.toRows)
private def box27029_10_gram71_run0 : Option (Grid 12) := box27029_10_gram71_run0Rows.map Grid.ofRows
private theorem box27029_10_gram71_run0_eq : (box27029_10_gram69_right.bind (run row27029Orientation.signs 28 0x73a5a372a27182712180a28363b865a7a3b48671a341a17582b3b253814380433250a4b873b871b561b584b376b153b150b1b781b431b031)) = box27029_10_gram71_run0 := by decide +kernel

private theorem box27029_10_gram71_run : box27029_10_gram69_right.bind (run row27029Orientation.signs 28 0x73a5a372a27182712180a28363b865a7a3b48671a341a17582b3b253814380433250a4b873b871b561b584b376b153b150b1b781b431b031) = box27029_10_gram71_run0 :=
  box27029_10_gram71_run0_eq

private def box27029_10_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram71_run0 0 0 3 11 (-43863264788568) false).map Grid.toRows)
private def box27029_10_gram71_left : Option (Grid 12) := box27029_10_gram71_leftRows.map Grid.ofRows
private theorem box27029_10_gram71_left_eq : splitChild? row27029Orientation.signs box27029_10_gram71_run0 0 0 3 11 (-43863264788568) false = box27029_10_gram71_left := by decide +kernel

private def box27029_10_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram71_run0 0 0 3 11 (-43863264788568) true).map Grid.toRows)
private def box27029_10_gram71_right : Option (Grid 12) := box27029_10_gram71_rightRows.map Grid.ofRows
private theorem box27029_10_gram71_right_eq : splitChild? row27029Orientation.signs box27029_10_gram71_run0 0 0 3 11 (-43863264788568) true = box27029_10_gram71_right := by decide +kernel

private def box27029_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram71_left.bind (run row27029Orientation.signs 32 0xb3a6ba75a3b463b4a694a6b3a4b364b3b783ba536352325064a9a3b852a773a5ba75a3b463b4a8b3a6b365b3b783ba53a253a382a372637276b150b1a271827165b02180325064a9a4b873b873a5a3b484b380b3b043a37253b150b1a271b431b0312180))).map Grid.toRows)
private def box27029_10_gram72_run0 : Option (Grid 12) := box27029_10_gram72_run0Rows.map Grid.ofRows
private theorem box27029_10_gram72_run0_eq : (box27029_10_gram71_left.bind (run row27029Orientation.signs 32 0xb3a6ba75a3b463b4a694a6b3a4b364b3b783ba536352325064a9a3b852a773a5ba75a3b463b4a8b3a6b365b3b783ba53a253a382a372637276b150b1a271827165b02180325064a9a4b873b873a5a3b484b380b3b043a37253b150b1a271b431b0312180)) = box27029_10_gram72_run0 := by decide +kernel

private def box27029_10_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram72_run0.bind (run row27029Orientation.signs 18 0xb3a6ba75a3b463b4a694a6b3a4b364b3b783ba536352325064a9a3b852a773a5ba75a3b4))).map Grid.toRows)
private def box27029_10_gram72_run32 : Option (Grid 12) := box27029_10_gram72_run32Rows.map Grid.ofRows
private theorem box27029_10_gram72_run32_eq : (box27029_10_gram72_run0.bind (run row27029Orientation.signs 18 0xb3a6ba75a3b463b4a694a6b3a4b364b3b783ba536352325064a9a3b852a773a5ba75a3b4)) = box27029_10_gram72_run32 := by decide +kernel

private theorem box27029_10_gram72_run : box27029_10_gram71_left.bind (run row27029Orientation.signs 50 0xb3a6ba75a3b463b4a694a6b3a4b364b3b783ba536352325064a9a3b852a773a5ba75a3b463b4a8b3a6b365b3b783ba53a253a382a372637276b150b1a271827165b02180325064a9a4b873b873a5a3b484b380b3b043a37253b150b1a271b431b0312180) = box27029_10_gram72_run32 :=
  run_from_eq row27029Orientation.signs 32 18 0xb3a6ba75a3b463b4a694a6b3a4b364b3b783ba536352325064a9a3b852a773a5ba75a3b463b4a8b3a6b365b3b783ba53a253a382a372637276b150b1a271827165b02180325064a9a4b873b873a5a3b484b380b3b043a37253b150b1a271b431b0312180 box27029_10_gram72_run0_eq (box27029_10_gram72_run32_eq)

def box27029_10_gram72 : Tree 12 := .close 50 0xb3a6ba75a3b463b4a694a6b3a4b364b3b783ba536352325064a9a3b852a773a5ba75a3b463b4a8b3a6b365b3b783ba53a253a382a372637276b150b1a271827165b02180325064a9a4b873b873a5a3b484b380b3b043a37253b150b1a271b431b0312180
private theorem box27029_10_gram72_checked : box27029_10_gram72.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram71_left = true :=
  Tree.checkToFrom_close_eq box27029_10_gram72_run (by decide +kernel)

private def box27029_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram71_right.bind (run row27029Orientation.signs 26 0x64a9a496a694a6b3a4b364b3ba53a382a3726352a2712180325064a9a4b863b8a3b4a6b365b384b382b380b3b253637253b1b431))).map Grid.toRows)
private def box27029_10_gram73_run0 : Option (Grid 12) := box27029_10_gram73_run0Rows.map Grid.ofRows
private theorem box27029_10_gram73_run0_eq : (box27029_10_gram71_right.bind (run row27029Orientation.signs 26 0x64a9a496a694a6b3a4b364b3ba53a382a3726352a2712180325064a9a4b863b8a3b4a6b365b384b382b380b3b253637253b1b431)) = box27029_10_gram73_run0 := by decide +kernel

private theorem box27029_10_gram73_run : box27029_10_gram71_right.bind (run row27029Orientation.signs 26 0x64a9a496a694a6b3a4b364b3ba53a382a3726352a2712180325064a9a4b863b8a3b4a6b365b384b382b380b3b253637253b1b431) = box27029_10_gram73_run0 :=
  box27029_10_gram73_run0_eq

def box27029_10_gram73 : Tree 12 := .close 26 0x64a9a496a694a6b3a4b364b3ba53a382a3726352a2712180325064a9a4b863b8a3b4a6b365b384b382b380b3b253637253b1b431
private theorem box27029_10_gram73_checked : box27029_10_gram73.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram71_right = true :=
  Tree.checkToFrom_close_eq box27029_10_gram73_run (by decide +kernel)

def box27029_10_gram71 : Tree 12 := .split 28 0x73a5a372a27182712180a28363b865a7a3b48671a341a17582b3b253814380433250a4b873b871b561b584b376b153b150b1b781b431b031 3 11 (-43863264788568) box27029_10_gram72 box27029_10_gram73
private theorem box27029_10_gram71_checked : box27029_10_gram71.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram69_right = true :=
  Tree.checkToFrom_split_eq box27029_10_gram71_run box27029_10_gram71_left_eq box27029_10_gram71_right_eq box27029_10_gram72_checked box27029_10_gram73_checked

def box27029_10_gram69 : Tree 12 := .split 2 0xa3b8a3b5 1 11 (133223845208400) box27029_10_gram70 box27029_10_gram71
private theorem box27029_10_gram69_checked : box27029_10_gram69.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram68_left = true :=
  Tree.checkToFrom_split_eq box27029_10_gram69_run box27029_10_gram69_left_eq box27029_10_gram69_right_eq box27029_10_gram70_checked box27029_10_gram71_checked

private def box27029_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram68_right.bind (run row27029Orientation.signs 20 0x218082b3b2533210218063b882b38671321081438043a0512180a3b884b382b380b353b1b431b031))).map Grid.toRows)
private def box27029_10_gram74_run0 : Option (Grid 12) := box27029_10_gram74_run0Rows.map Grid.ofRows
private theorem box27029_10_gram74_run0_eq : (box27029_10_gram68_right.bind (run row27029Orientation.signs 20 0x218082b3b2533210218063b882b38671321081438043a0512180a3b884b382b380b353b1b431b031)) = box27029_10_gram74_run0 := by decide +kernel

private theorem box27029_10_gram74_run : box27029_10_gram68_right.bind (run row27029Orientation.signs 20 0x218082b3b2533210218063b882b38671321081438043a0512180a3b884b382b380b353b1b431b031) = box27029_10_gram74_run0 :=
  box27029_10_gram74_run0_eq

private def box27029_10_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram74_run0 0 0 1 11 (133223845208400) false).map Grid.toRows)
private def box27029_10_gram74_left : Option (Grid 12) := box27029_10_gram74_leftRows.map Grid.ofRows
private theorem box27029_10_gram74_left_eq : splitChild? row27029Orientation.signs box27029_10_gram74_run0 0 0 1 11 (133223845208400) false = box27029_10_gram74_left := by decide +kernel

private def box27029_10_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram74_run0 0 0 1 11 (133223845208400) true).map Grid.toRows)
private def box27029_10_gram74_right : Option (Grid 12) := box27029_10_gram74_rightRows.map Grid.ofRows
private theorem box27029_10_gram74_right_eq : splitChild? row27029Orientation.signs box27029_10_gram74_run0 0 0 1 11 (133223845208400) true = box27029_10_gram74_right := by decide +kernel

private def box27029_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram74_left.bind (run row27029Orientation.signs 32 0x32a773a6a396a6757365326593b463b4a694b96465b364b36352a3b17621a480a2802180321064a9ba75a67565b382b3b253a082a17263526152a0b1b721762161b0a480a280a1802180321063b865b382b3b253a082a0726352a0b160b1a28170818671328021806350321065b382b3814380436372a17261b032802180a28773b584b382b380b3b25376b165b153b160b150b1b431b03161b03210))).map Grid.toRows)
private def box27029_10_gram75_run0 : Option (Grid 12) := box27029_10_gram75_run0Rows.map Grid.ofRows
private theorem box27029_10_gram75_run0_eq : (box27029_10_gram74_left.bind (run row27029Orientation.signs 32 0x32a773a6a396a6757365326593b463b4a694b96465b364b36352a3b17621a480a2802180321064a9ba75a67565b382b3b253a082a17263526152a0b1b721762161b0a480a280a1802180321063b865b382b3b253a082a0726352a0b160b1a28170818671328021806350321065b382b3814380436372a17261b032802180a28773b584b382b380b3b25376b165b153b160b150b1b431b03161b03210)) = box27029_10_gram75_run0 := by decide +kernel

private def box27029_10_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram75_run0.bind (run row27029Orientation.signs 32 0x32a773a6a396a6757365326593b463b4a694b96465b364b36352a3b17621a480a2802180321064a9ba75a67565b382b3b253a082a17263526152a0b1b721762161b0a480a280a1802180321063b865b382b3b253a082a0726352a0b1))).map Grid.toRows)
private def box27029_10_gram75_run32 : Option (Grid 12) := box27029_10_gram75_run32Rows.map Grid.ofRows
private theorem box27029_10_gram75_run32_eq : (box27029_10_gram75_run0.bind (run row27029Orientation.signs 32 0x32a773a6a396a6757365326593b463b4a694b96465b364b36352a3b17621a480a2802180321064a9ba75a67565b382b3b253a082a17263526152a0b1b721762161b0a480a280a1802180321063b865b382b3b253a082a0726352a0b1)) = box27029_10_gram75_run32 := by decide +kernel

private def box27029_10_gram75_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram75_run32.bind (run row27029Orientation.signs 14 0x32a773a6a396a6757365326593b463b4a694b96465b364b36352a3b1))).map Grid.toRows)
private def box27029_10_gram75_run64 : Option (Grid 12) := box27029_10_gram75_run64Rows.map Grid.ofRows
private theorem box27029_10_gram75_run64_eq : (box27029_10_gram75_run32.bind (run row27029Orientation.signs 14 0x32a773a6a396a6757365326593b463b4a694b96465b364b36352a3b1)) = box27029_10_gram75_run64 := by decide +kernel

private theorem box27029_10_gram75_run : box27029_10_gram74_left.bind (run row27029Orientation.signs 78 0x32a773a6a396a6757365326593b463b4a694b96465b364b36352a3b17621a480a2802180321064a9ba75a67565b382b3b253a082a17263526152a0b1b721762161b0a480a280a1802180321063b865b382b3b253a082a0726352a0b160b1a28170818671328021806350321065b382b3814380436372a17261b032802180a28773b584b382b380b3b25376b165b153b160b150b1b431b03161b03210) = box27029_10_gram75_run64 :=
  run_from_eq row27029Orientation.signs 32 46 0x32a773a6a396a6757365326593b463b4a694b96465b364b36352a3b17621a480a2802180321064a9ba75a67565b382b3b253a082a17263526152a0b1b721762161b0a480a280a1802180321063b865b382b3b253a082a0726352a0b160b1a28170818671328021806350321065b382b3814380436372a17261b032802180a28773b584b382b380b3b25376b165b153b160b150b1b431b03161b03210 box27029_10_gram75_run0_eq (run_from_eq row27029Orientation.signs 32 14 0x32a773a6a396a6757365326593b463b4a694b96465b364b36352a3b17621a480a2802180321064a9ba75a67565b382b3b253a082a17263526152a0b1b721762161b0a480a280a1802180321063b865b382b3b253a082a0726352a0b1 box27029_10_gram75_run32_eq (box27029_10_gram75_run64_eq))

def box27029_10_gram75 : Tree 12 := .close 78 0x32a773a6a396a6757365326593b463b4a694b96465b364b36352a3b17621a480a2802180321064a9ba75a67565b382b3b253a082a17263526152a0b1b721762161b0a480a280a1802180321063b865b382b3b253a082a0726352a0b160b1a28170818671328021806350321065b382b3814380436372a17261b032802180a28773b584b382b380b3b25376b165b153b160b150b1b431b03161b03210
private theorem box27029_10_gram75_checked : box27029_10_gram75.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram74_left = true :=
  Tree.checkToFrom_close_eq box27029_10_gram75_run (by decide +kernel)

private def box27029_10_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram74_right.bind (run row27029Orientation.signs 32 0xa39693b463b4a694b964a6b3a4b364b3a3826352a3b1a271827164a9ba75a175a3b4a6b365b3a1726352a3b1b721a480a280a180218063b871b5ba7565b381438043a0826372a0727081867165718271b721762161b021803250a28773b571b561b5a3b4a0b4a4b384b382b3b25376b153b170b160b150b1b781b431b0313210))).map Grid.toRows)
private def box27029_10_gram76_run0 : Option (Grid 12) := box27029_10_gram76_run0Rows.map Grid.ofRows
private theorem box27029_10_gram76_run0_eq : (box27029_10_gram74_right.bind (run row27029Orientation.signs 32 0xa39693b463b4a694b964a6b3a4b364b3a3826352a3b1a271827164a9ba75a175a3b4a6b365b3a1726352a3b1b721a480a280a180218063b871b5ba7565b381438043a0826372a0727081867165718271b721762161b021803250a28773b571b561b5a3b4a0b4a4b384b382b3b25376b153b170b160b150b1b781b431b0313210)) = box27029_10_gram76_run0 := by decide +kernel

private def box27029_10_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram76_run0.bind (run row27029Orientation.signs 32 0xa39693b463b4a694b964a6b3a4b364b3a3826352a3b1a271827164a9ba75a175a3b4a6b365b3a1726352a3b1b721a480a280a180218063b871b5ba7565b38143))).map Grid.toRows)
private def box27029_10_gram76_run32 : Option (Grid 12) := box27029_10_gram76_run32Rows.map Grid.ofRows
private theorem box27029_10_gram76_run32_eq : (box27029_10_gram76_run0.bind (run row27029Orientation.signs 32 0xa39693b463b4a694b964a6b3a4b364b3a3826352a3b1a271827164a9ba75a175a3b4a6b365b3a1726352a3b1b721a480a280a180218063b871b5ba7565b38143)) = box27029_10_gram76_run32 := by decide +kernel

private theorem box27029_10_gram76_run : box27029_10_gram74_right.bind (run row27029Orientation.signs 64 0xa39693b463b4a694b964a6b3a4b364b3a3826352a3b1a271827164a9ba75a175a3b4a6b365b3a1726352a3b1b721a480a280a180218063b871b5ba7565b381438043a0826372a0727081867165718271b721762161b021803250a28773b571b561b5a3b4a0b4a4b384b382b3b25376b153b170b160b150b1b781b431b0313210) = box27029_10_gram76_run32 :=
  run_from_eq row27029Orientation.signs 32 32 0xa39693b463b4a694b964a6b3a4b364b3a3826352a3b1a271827164a9ba75a175a3b4a6b365b3a1726352a3b1b721a480a280a180218063b871b5ba7565b381438043a0826372a0727081867165718271b721762161b021803250a28773b571b561b5a3b4a0b4a4b384b382b3b25376b153b170b160b150b1b781b431b0313210 box27029_10_gram76_run0_eq (box27029_10_gram76_run32_eq)

def box27029_10_gram76 : Tree 12 := .close 64 0xa39693b463b4a694b964a6b3a4b364b3a3826352a3b1a271827164a9ba75a175a3b4a6b365b3a1726352a3b1b721a480a280a180218063b871b5ba7565b381438043a0826372a0727081867165718271b721762161b021803250a28773b571b561b5a3b4a0b4a4b384b382b3b25376b153b170b160b150b1b781b431b0313210
private theorem box27029_10_gram76_checked : box27029_10_gram76.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram74_right = true :=
  Tree.checkToFrom_close_eq box27029_10_gram76_run (by decide +kernel)

def box27029_10_gram74 : Tree 12 := .split 20 0x218082b3b2533210218063b882b38671321081438043a0512180a3b884b382b380b353b1b431b031 1 11 (133223845208400) box27029_10_gram75 box27029_10_gram76
private theorem box27029_10_gram74_checked : box27029_10_gram74.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram68_right = true :=
  Tree.checkToFrom_split_eq box27029_10_gram74_run box27029_10_gram74_left_eq box27029_10_gram74_right_eq box27029_10_gram75_checked box27029_10_gram76_checked

def box27029_10_gram68 : Tree 12 := .split 5 0x4210b410a1b5b451b031 3 11 (-37377416147129) box27029_10_gram69 box27029_10_gram74
private theorem box27029_10_gram68_checked : box27029_10_gram68.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram67_left = true :=
  Tree.checkToFrom_split_eq box27029_10_gram68_run box27029_10_gram68_left_eq box27029_10_gram68_right_eq box27029_10_gram69_checked box27029_10_gram74_checked

private def box27029_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram67_right.bind (run row27029Orientation.signs 10 0xa1758671a051541071b561b550b1b781b051b031))).map Grid.toRows)
private def box27029_10_gram77_run0 : Option (Grid 12) := box27029_10_gram77_run0Rows.map Grid.ofRows
private theorem box27029_10_gram77_run0_eq : (box27029_10_gram67_right.bind (run row27029Orientation.signs 10 0xa1758671a051541071b561b550b1b781b051b031)) = box27029_10_gram77_run0 := by decide +kernel

private theorem box27029_10_gram77_run : box27029_10_gram67_right.bind (run row27029Orientation.signs 10 0xa1758671a051541071b561b550b1b781b051b031) = box27029_10_gram77_run0 :=
  box27029_10_gram77_run0_eq

private def box27029_10_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram77_run0 0 0 3 11 (-37377416147129) false).map Grid.toRows)
private def box27029_10_gram77_left : Option (Grid 12) := box27029_10_gram77_leftRows.map Grid.ofRows
private theorem box27029_10_gram77_left_eq : splitChild? row27029Orientation.signs box27029_10_gram77_run0 0 0 3 11 (-37377416147129) false = box27029_10_gram77_left := by decide +kernel

private def box27029_10_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram77_run0 0 0 3 11 (-37377416147129) true).map Grid.toRows)
private def box27029_10_gram77_right : Option (Grid 12) := box27029_10_gram77_rightRows.map Grid.ofRows
private theorem box27029_10_gram77_right_eq : splitChild? row27029Orientation.signs box27029_10_gram77_run0 0 0 3 11 (-37377416147129) true = box27029_10_gram77_right := by decide +kernel

private def box27029_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram77_left.bind (run row27029Orientation.signs 19 0x8043a072a28784b354b382b3b2533250a4b350b1b4517031a3b873b870b554b3b043b451b431))).map Grid.toRows)
private def box27029_10_gram78_run0 : Option (Grid 12) := box27029_10_gram78_run0Rows.map Grid.ofRows
private theorem box27029_10_gram78_run0_eq : (box27029_10_gram77_left.bind (run row27029Orientation.signs 19 0x8043a072a28784b354b382b3b2533250a4b350b1b4517031a3b873b870b554b3b043b451b431)) = box27029_10_gram78_run0 := by decide +kernel

private theorem box27029_10_gram78_run : box27029_10_gram77_left.bind (run row27029Orientation.signs 19 0x8043a072a28784b354b382b3b2533250a4b350b1b4517031a3b873b870b554b3b043b451b431) = box27029_10_gram78_run0 :=
  box27029_10_gram78_run0_eq

private def box27029_10_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram78_run0 0 0 1 11 (154546083181650) false).map Grid.toRows)
private def box27029_10_gram78_left : Option (Grid 12) := box27029_10_gram78_leftRows.map Grid.ofRows
private theorem box27029_10_gram78_left_eq : splitChild? row27029Orientation.signs box27029_10_gram78_run0 0 0 1 11 (154546083181650) false = box27029_10_gram78_left := by decide +kernel

private def box27029_10_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram78_run0 0 0 1 11 (154546083181650) true).map Grid.toRows)
private def box27029_10_gram78_right : Option (Grid 12) := box27029_10_gram78_rightRows.map Grid.ofRows
private theorem box27029_10_gram78_right_eq : splitChild? row27029Orientation.signs box27029_10_gram78_run0 0 0 1 11 (154546083181650) true = box27029_10_gram78_right := by decide +kernel

private def box27029_10_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram78_left.bind (run row27029Orientation.signs 32 0x312032b6217563b4b2a3b4a064a971b5ba75b275a6b3a4b3b7836372a0727052703152a773a5a253a382a372a283a372a3b482b3b253a341a280325063b8a17582b3a07276b150b1a48170313250a1b571b5a0b480b3b04350b1b451b431))).map Grid.toRows)
private def box27029_10_gram79_run0 : Option (Grid 12) := box27029_10_gram79_run0Rows.map Grid.ofRows
private theorem box27029_10_gram79_run0_eq : (box27029_10_gram78_left.bind (run row27029Orientation.signs 32 0x312032b6217563b4b2a3b4a064a971b5ba75b275a6b3a4b3b7836372a0727052703152a773a5a253a382a372a283a372a3b482b3b253a341a280325063b8a17582b3a07276b150b1a48170313250a1b571b5a0b480b3b04350b1b451b431)) = box27029_10_gram79_run0 := by decide +kernel

private def box27029_10_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram79_run0.bind (run row27029Orientation.signs 15 0x312032b6217563b4b2a3b4a064a971b5ba75b275a6b3a4b3b7836372a072))).map Grid.toRows)
private def box27029_10_gram79_run32 : Option (Grid 12) := box27029_10_gram79_run32Rows.map Grid.ofRows
private theorem box27029_10_gram79_run32_eq : (box27029_10_gram79_run0.bind (run row27029Orientation.signs 15 0x312032b6217563b4b2a3b4a064a971b5ba75b275a6b3a4b3b7836372a072)) = box27029_10_gram79_run32 := by decide +kernel

private theorem box27029_10_gram79_run : box27029_10_gram78_left.bind (run row27029Orientation.signs 47 0x312032b6217563b4b2a3b4a064a971b5ba75b275a6b3a4b3b7836372a0727052703152a773a5a253a382a372a283a372a3b482b3b253a341a280325063b8a17582b3a07276b150b1a48170313250a1b571b5a0b480b3b04350b1b451b431) = box27029_10_gram79_run32 :=
  run_from_eq row27029Orientation.signs 32 15 0x312032b6217563b4b2a3b4a064a971b5ba75b275a6b3a4b3b7836372a0727052703152a773a5a253a382a372a283a372a3b482b3b253a341a280325063b8a17582b3a07276b150b1a48170313250a1b571b5a0b480b3b04350b1b451b431 box27029_10_gram79_run0_eq (box27029_10_gram79_run32_eq)

def box27029_10_gram79 : Tree 12 := .close 47 0x312032b6217563b4b2a3b4a064a971b5ba75b275a6b3a4b3b7836372a0727052703152a773a5a253a382a372a283a372a3b482b3b253a341a280325063b8a17582b3a07276b150b1a48170313250a1b571b5a0b480b3b04350b1b451b431
private theorem box27029_10_gram79_checked : box27029_10_gram79.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram78_left = true :=
  Tree.checkToFrom_close_eq box27029_10_gram79_run (by decide +kernel)

private def box27029_10_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram78_right.bind (run row27029Orientation.signs 21 0xb051504154a0a450a072a4817031a28073b873b570b5a0b480b3a25354b1a3b150b1b781b051b431b031))).map Grid.toRows)
private def box27029_10_gram80_run0 : Option (Grid 12) := box27029_10_gram80_run0Rows.map Grid.ofRows
private theorem box27029_10_gram80_run0_eq : (box27029_10_gram78_right.bind (run row27029Orientation.signs 21 0xb051504154a0a450a072a4817031a28073b873b570b5a0b480b3a25354b1a3b150b1b781b051b431b031)) = box27029_10_gram80_run0 := by decide +kernel

private theorem box27029_10_gram80_run : box27029_10_gram78_right.bind (run row27029Orientation.signs 21 0xb051504154a0a450a072a4817031a28073b873b570b5a0b480b3a25354b1a3b150b1b781b051b431b031) = box27029_10_gram80_run0 :=
  box27029_10_gram80_run0_eq

def box27029_10_gram80 : Tree 12 := .close 21 0xb051504154a0a450a072a4817031a28073b873b570b5a0b480b3a25354b1a3b150b1b781b051b431b031
private theorem box27029_10_gram80_checked : box27029_10_gram80.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram78_right = true :=
  Tree.checkToFrom_close_eq box27029_10_gram80_run (by decide +kernel)

def box27029_10_gram78 : Tree 12 := .split 19 0x8043a072a28784b354b382b3b2533250a4b350b1b4517031a3b873b870b554b3b043b451b431 1 11 (154546083181650) box27029_10_gram79 box27029_10_gram80
private theorem box27029_10_gram78_checked : box27029_10_gram78.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram77_left = true :=
  Tree.checkToFrom_split_eq box27029_10_gram78_run box27029_10_gram78_left_eq box27029_10_gram78_right_eq box27029_10_gram79_checked box27029_10_gram80_checked

private def box27029_10_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram77_right.bind (run row27029Orientation.signs 5 0xa3b863b854b3b451b431))).map Grid.toRows)
private def box27029_10_gram81_run0 : Option (Grid 12) := box27029_10_gram81_run0Rows.map Grid.ofRows
private theorem box27029_10_gram81_run0_eq : (box27029_10_gram77_right.bind (run row27029Orientation.signs 5 0xa3b863b854b3b451b431)) = box27029_10_gram81_run0 := by decide +kernel

private theorem box27029_10_gram81_run : box27029_10_gram77_right.bind (run row27029Orientation.signs 5 0xa3b863b854b3b451b431) = box27029_10_gram81_run0 :=
  box27029_10_gram81_run0_eq

private def box27029_10_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram81_run0 0 0 1 11 (154546083181650) false).map Grid.toRows)
private def box27029_10_gram81_left : Option (Grid 12) := box27029_10_gram81_leftRows.map Grid.ofRows
private theorem box27029_10_gram81_left_eq : splitChild? row27029Orientation.signs box27029_10_gram81_run0 0 0 1 11 (154546083181650) false = box27029_10_gram81_left := by decide +kernel

private def box27029_10_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram81_run0 0 0 1 11 (154546083181650) true).map Grid.toRows)
private def box27029_10_gram81_right : Option (Grid 12) := box27029_10_gram81_rightRows.map Grid.ofRows
private theorem box27029_10_gram81_right_eq : splitChild? row27029Orientation.signs box27029_10_gram81_run0 0 0 1 11 (154546083181650) true = box27029_10_gram81_right := by decide +kernel

private def box27029_10_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram81_left.bind (run row27029Orientation.signs 32 0x64a9a694a6b3a4b364b3ba53a382a37273526352a271218064a9a175a6b365b3a4b3a2b382b3b25380436372325073b571b5a3b4a4b384b376b153b150b1b431b031))).map Grid.toRows)
private def box27029_10_gram82_run0 : Option (Grid 12) := box27029_10_gram82_run0Rows.map Grid.ofRows
private theorem box27029_10_gram82_run0_eq : (box27029_10_gram81_left.bind (run row27029Orientation.signs 32 0x64a9a694a6b3a4b364b3ba53a382a37273526352a271218064a9a175a6b365b3a4b3a2b382b3b25380436372325073b571b5a3b4a4b384b376b153b150b1b431b031)) = box27029_10_gram82_run0 := by decide +kernel

private def box27029_10_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram82_run0.bind (run row27029Orientation.signs 1 0x64a9))).map Grid.toRows)
private def box27029_10_gram82_run32 : Option (Grid 12) := box27029_10_gram82_run32Rows.map Grid.ofRows
private theorem box27029_10_gram82_run32_eq : (box27029_10_gram82_run0.bind (run row27029Orientation.signs 1 0x64a9)) = box27029_10_gram82_run32 := by decide +kernel

private theorem box27029_10_gram82_run : box27029_10_gram81_left.bind (run row27029Orientation.signs 33 0x64a9a694a6b3a4b364b3ba53a382a37273526352a271218064a9a175a6b365b3a4b3a2b382b3b25380436372325073b571b5a3b4a4b384b376b153b150b1b431b031) = box27029_10_gram82_run32 :=
  run_from_eq row27029Orientation.signs 32 1 0x64a9a694a6b3a4b364b3ba53a382a37273526352a271218064a9a175a6b365b3a4b3a2b382b3b25380436372325073b571b5a3b4a4b384b376b153b150b1b431b031 box27029_10_gram82_run0_eq (box27029_10_gram82_run32_eq)

def box27029_10_gram82 : Tree 12 := .close 33 0x64a9a694a6b3a4b364b3ba53a382a37273526352a271218064a9a175a6b365b3a4b3a2b382b3b25380436372325073b571b5a3b4a4b384b376b153b150b1b431b031
private theorem box27029_10_gram82_checked : box27029_10_gram82.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram81_left = true :=
  Tree.checkToFrom_close_eq box27029_10_gram82_run (by decide +kernel)

private def box27029_10_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram81_right.bind (run row27029Orientation.signs 29 0x506465b36352605264a9a6b365b3a4b3a382a3727352635265b3a2b382b3b2536372325073b5b275a3b4a4b376b150b1b781b451b051b431b031))).map Grid.toRows)
private def box27029_10_gram83_run0 : Option (Grid 12) := box27029_10_gram83_run0Rows.map Grid.ofRows
private theorem box27029_10_gram83_run0_eq : (box27029_10_gram81_right.bind (run row27029Orientation.signs 29 0x506465b36352605264a9a6b365b3a4b3a382a3727352635265b3a2b382b3b2536372325073b5b275a3b4a4b376b150b1b781b451b051b431b031)) = box27029_10_gram83_run0 := by decide +kernel

private theorem box27029_10_gram83_run : box27029_10_gram81_right.bind (run row27029Orientation.signs 29 0x506465b36352605264a9a6b365b3a4b3a382a3727352635265b3a2b382b3b2536372325073b5b275a3b4a4b376b150b1b781b451b051b431b031) = box27029_10_gram83_run0 :=
  box27029_10_gram83_run0_eq

def box27029_10_gram83 : Tree 12 := .close 29 0x506465b36352605264a9a6b365b3a4b3a382a3727352635265b3a2b382b3b2536372325073b5b275a3b4a4b376b150b1b781b451b051b431b031
private theorem box27029_10_gram83_checked : box27029_10_gram83.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram81_right = true :=
  Tree.checkToFrom_close_eq box27029_10_gram83_run (by decide +kernel)

def box27029_10_gram81 : Tree 12 := .split 5 0xa3b863b854b3b451b431 1 11 (154546083181650) box27029_10_gram82 box27029_10_gram83
private theorem box27029_10_gram81_checked : box27029_10_gram81.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram77_right = true :=
  Tree.checkToFrom_split_eq box27029_10_gram81_run box27029_10_gram81_left_eq box27029_10_gram81_right_eq box27029_10_gram82_checked box27029_10_gram83_checked

def box27029_10_gram77 : Tree 12 := .split 10 0xa1758671a051541071b561b550b1b781b051b031 3 11 (-37377416147129) box27029_10_gram78 box27029_10_gram81
private theorem box27029_10_gram77_checked : box27029_10_gram77.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram67_right = true :=
  Tree.checkToFrom_split_eq box27029_10_gram77_run box27029_10_gram77_left_eq box27029_10_gram77_right_eq box27029_10_gram78_checked box27029_10_gram81_checked

def box27029_10_gram67 : Tree 12 := .split 1 0xb053 1 11 (143884964195025) box27029_10_gram68 box27029_10_gram77
private theorem box27029_10_gram67_checked : box27029_10_gram67.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram57_right = true :=
  Tree.checkToFrom_split_eq box27029_10_gram67_run box27029_10_gram67_left_eq box27029_10_gram67_right_eq box27029_10_gram68_checked box27029_10_gram77_checked

def box27029_10_gram57 : Tree 12 := .split 3 0xa17571b5b051 3 11 (-50349113430007) box27029_10_gram58 box27029_10_gram67
private theorem box27029_10_gram57_checked : box27029_10_gram57.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram56_left = true :=
  Tree.checkToFrom_split_eq box27029_10_gram57_run box27029_10_gram57_left_eq box27029_10_gram57_right_eq box27029_10_gram58_checked box27029_10_gram67_checked

private def box27029_10_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram56_right.bind (run row27029Orientation.signs 32 0x821021b582b3b253b14381438043803284b18271b4a0b3103210b043a0727032a0515041b43154b0b43021303210a1b8a2b773b521b570b5ba75b27584b350b1b781b351b051b431b031))).map Grid.toRows)
private def box27029_10_gram84_run0 : Option (Grid 12) := box27029_10_gram84_run0Rows.map Grid.ofRows
private theorem box27029_10_gram84_run0_eq : (box27029_10_gram56_right.bind (run row27029Orientation.signs 32 0x821021b582b3b253b14381438043803284b18271b4a0b3103210b043a0727032a0515041b43154b0b43021303210a1b8a2b773b521b570b5ba75b27584b350b1b781b351b051b431b031)) = box27029_10_gram84_run0 := by decide +kernel

private def box27029_10_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram84_run0.bind (run row27029Orientation.signs 5 0x821021b582b3b253b143))).map Grid.toRows)
private def box27029_10_gram84_run32 : Option (Grid 12) := box27029_10_gram84_run32Rows.map Grid.ofRows
private theorem box27029_10_gram84_run32_eq : (box27029_10_gram84_run0.bind (run row27029Orientation.signs 5 0x821021b582b3b253b143)) = box27029_10_gram84_run32 := by decide +kernel

private theorem box27029_10_gram84_run : box27029_10_gram56_right.bind (run row27029Orientation.signs 37 0x821021b582b3b253b14381438043803284b18271b4a0b3103210b043a0727032a0515041b43154b0b43021303210a1b8a2b773b521b570b5ba75b27584b350b1b781b351b051b431b031) = box27029_10_gram84_run32 :=
  run_from_eq row27029Orientation.signs 32 5 0x821021b582b3b253b14381438043803284b18271b4a0b3103210b043a0727032a0515041b43154b0b43021303210a1b8a2b773b521b570b5ba75b27584b350b1b781b351b051b431b031 box27029_10_gram84_run0_eq (box27029_10_gram84_run32_eq)

def box27029_10_gram84 : Tree 12 := .close 37 0x821021b582b3b253b14381438043803284b18271b4a0b3103210b043a0727032a0515041b43154b0b43021303210a1b8a2b773b521b570b5ba75b27584b350b1b781b351b051b431b031
private theorem box27029_10_gram84_checked : box27029_10_gram84.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram56_right = true :=
  Tree.checkToFrom_close_eq box27029_10_gram84_run (by decide +kernel)

def box27029_10_gram56 : Tree 12 := .split 0 0x0 1 11 (165207202168275) box27029_10_gram57 box27029_10_gram84
private theorem box27029_10_gram56_checked : box27029_10_gram56.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram54_right = true :=
  Tree.checkToFrom_split_eq box27029_10_gram56_run box27029_10_gram56_left_eq box27029_10_gram56_right_eq box27029_10_gram57_checked box27029_10_gram84_checked

def box27029_10_gram54 : Tree 12 := .split 3 0x61b5b781b351 3 11 (-76292507995764) box27029_10_gram55 box27029_10_gram56
theorem box27029_10_gram54_checked : box27029_10_gram54.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27029_10_gram54_run box27029_10_gram54_left_eq box27029_10_gram54_right_eq box27029_10_gram55_checked box27029_10_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
