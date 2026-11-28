module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box08.Bounds

/-! # Gram checks for row 30129 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram4_right.bind (run row30129Orientation.signs 3 0xb194b4859154))).map Grid.toRows)
private def box30129_8_gram16_run0 : Option (Grid 12) := box30129_8_gram16_run0Rows.map Grid.ofRows
private theorem box30129_8_gram16_run0_eq : (box30129_8_gram4_right.bind (run row30129Orientation.signs 3 0xb194b4859154)) = box30129_8_gram16_run0 := by decide +kernel

private theorem box30129_8_gram16_run : box30129_8_gram4_right.bind (run row30129Orientation.signs 3 0xb194b4859154) = box30129_8_gram16_run0 :=
  box30129_8_gram16_run0_eq

private def box30129_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram16_run0 0 0 2 8 (-170618141446817) false).map Grid.toRows)
private def box30129_8_gram16_left : Option (Grid 12) := box30129_8_gram16_leftRows.map Grid.ofRows
private theorem box30129_8_gram16_left_eq : splitChild? row30129Orientation.signs box30129_8_gram16_run0 0 0 2 8 (-170618141446817) false = box30129_8_gram16_left := by decide +kernel

private def box30129_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram16_run0 0 0 2 8 (-170618141446817) true).map Grid.toRows)
private def box30129_8_gram16_right : Option (Grid 12) := box30129_8_gram16_rightRows.map Grid.ofRows
private theorem box30129_8_gram16_right_eq : splitChild? row30129Orientation.signs box30129_8_gram16_run0 0 0 2 8 (-170618141446817) true = box30129_8_gram16_right := by decide +kernel

private theorem box30129_8_gram17_run : box30129_8_gram16_left.bind (run row30129Orientation.signs 0 0x0) = box30129_8_gram16_left :=
  run_from_zero row30129Orientation.signs 0 box30129_8_gram16_left

private def box30129_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram16_left 0 0 5 8 (-111292458142525) false).map Grid.toRows)
private def box30129_8_gram17_left : Option (Grid 12) := box30129_8_gram17_leftRows.map Grid.ofRows
private theorem box30129_8_gram17_left_eq : splitChild? row30129Orientation.signs box30129_8_gram16_left 0 0 5 8 (-111292458142525) false = box30129_8_gram17_left := by decide +kernel

private def box30129_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram16_left 0 0 5 8 (-111292458142525) true).map Grid.toRows)
private def box30129_8_gram17_right : Option (Grid 12) := box30129_8_gram17_rightRows.map Grid.ofRows
private theorem box30129_8_gram17_right_eq : splitChild? row30129Orientation.signs box30129_8_gram16_left 0 0 5 8 (-111292458142525) true = box30129_8_gram17_right := by decide +kernel

private def box30129_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram17_left.bind (run row30129Orientation.signs 32 0x80a780b6b0a6a086a0b5ba85a685b08570856085b06580656054706385628052764286b165b150b187a1608150814081546164517180723061203210b1a67063b0628062406287a160a1a0813120321085ba61baa6b864b842b8b2a8a6b586b5a1b5b2657654605465826152a05280525081408164515021b1a6a6b586b5a1b581b521b572a5ba85a285b2656582865261528052312085ba61ba21baa6b864b8a2b8a6b586b5ba85b26565828652615285ba21ba86b5a1b5ba85a285b2656582865285ba86b57195ba85b1946582865285bab5a87598ba85b485b185))).map Grid.toRows)
private def box30129_8_gram18_run0 : Option (Grid 12) := box30129_8_gram18_run0Rows.map Grid.ofRows
private theorem box30129_8_gram18_run0_eq : (box30129_8_gram17_left.bind (run row30129Orientation.signs 32 0x80a780b6b0a6a086a0b5ba85a685b08570856085b06580656054706385628052764286b165b150b187a1608150814081546164517180723061203210b1a67063b0628062406287a160a1a0813120321085ba61baa6b864b842b8b2a8a6b586b5a1b5b2657654605465826152a05280525081408164515021b1a6a6b586b5a1b581b521b572a5ba85a285b2656582865261528052312085ba61ba21baa6b864b8a2b8a6b586b5ba85b26565828652615285ba21ba86b5a1b5ba85a285b2656582865285ba86b57195ba85b1946582865285bab5a87598ba85b485b185)) = box30129_8_gram18_run0 := by decide +kernel

private def box30129_8_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram18_run0.bind (run row30129Orientation.signs 32 0x80a780b6b0a6a086a0b5ba85a685b08570856085b06580656054706385628052764286b165b150b187a1608150814081546164517180723061203210b1a67063b0628062406287a160a1a0813120321085ba61baa6b864b842b8b2a8a6b586b5a1b5b2657654605465826152a05280525081408164515021b1a6a6b586b5a1b581b521b572a5ba85a285b2656582865261528052312085ba61ba21ba))).map Grid.toRows)
private def box30129_8_gram18_run32 : Option (Grid 12) := box30129_8_gram18_run32Rows.map Grid.ofRows
private theorem box30129_8_gram18_run32_eq : (box30129_8_gram18_run0.bind (run row30129Orientation.signs 32 0x80a780b6b0a6a086a0b5ba85a685b08570856085b06580656054706385628052764286b165b150b187a1608150814081546164517180723061203210b1a67063b0628062406287a160a1a0813120321085ba61baa6b864b842b8b2a8a6b586b5a1b5b2657654605465826152a05280525081408164515021b1a6a6b586b5a1b581b521b572a5ba85a285b2656582865261528052312085ba61ba21ba)) = box30129_8_gram18_run32 := by decide +kernel

private def box30129_8_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram18_run32.bind (run row30129Orientation.signs 32 0x80a780b6b0a6a086a0b5ba85a685b08570856085b06580656054706385628052764286b165b150b187a1608150814081546164517180723061203210b1a67063b0628062406287a160a1a0813120321085ba61baa6b864b842b8b2a8))).map Grid.toRows)
private def box30129_8_gram18_run64 : Option (Grid 12) := box30129_8_gram18_run64Rows.map Grid.ofRows
private theorem box30129_8_gram18_run64_eq : (box30129_8_gram18_run32.bind (run row30129Orientation.signs 32 0x80a780b6b0a6a086a0b5ba85a685b08570856085b06580656054706385628052764286b165b150b187a1608150814081546164517180723061203210b1a67063b0628062406287a160a1a0813120321085ba61baa6b864b842b8b2a8)) = box30129_8_gram18_run64 := by decide +kernel

private def box30129_8_gram18_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram18_run64.bind (run row30129Orientation.signs 14 0x80a780b6b0a6a086a0b5ba85a685b08570856085b065806560547063))).map Grid.toRows)
private def box30129_8_gram18_run96 : Option (Grid 12) := box30129_8_gram18_run96Rows.map Grid.ofRows
private theorem box30129_8_gram18_run96_eq : (box30129_8_gram18_run64.bind (run row30129Orientation.signs 14 0x80a780b6b0a6a086a0b5ba85a685b08570856085b065806560547063)) = box30129_8_gram18_run96 := by decide +kernel

private theorem box30129_8_gram18_run : box30129_8_gram17_left.bind (run row30129Orientation.signs 110 0x80a780b6b0a6a086a0b5ba85a685b08570856085b06580656054706385628052764286b165b150b187a1608150814081546164517180723061203210b1a67063b0628062406287a160a1a0813120321085ba61baa6b864b842b8b2a8a6b586b5a1b5b2657654605465826152a05280525081408164515021b1a6a6b586b5a1b581b521b572a5ba85a285b2656582865261528052312085ba61ba21baa6b864b8a2b8a6b586b5ba85b26565828652615285ba21ba86b5a1b5ba85a285b2656582865285ba86b57195ba85b1946582865285bab5a87598ba85b485b185) = box30129_8_gram18_run96 :=
  run_from_eq row30129Orientation.signs 32 78 0x80a780b6b0a6a086a0b5ba85a685b08570856085b06580656054706385628052764286b165b150b187a1608150814081546164517180723061203210b1a67063b0628062406287a160a1a0813120321085ba61baa6b864b842b8b2a8a6b586b5a1b5b2657654605465826152a05280525081408164515021b1a6a6b586b5a1b581b521b572a5ba85a285b2656582865261528052312085ba61ba21baa6b864b8a2b8a6b586b5ba85b26565828652615285ba21ba86b5a1b5ba85a285b2656582865285ba86b57195ba85b1946582865285bab5a87598ba85b485b185 box30129_8_gram18_run0_eq (run_from_eq row30129Orientation.signs 32 46 0x80a780b6b0a6a086a0b5ba85a685b08570856085b06580656054706385628052764286b165b150b187a1608150814081546164517180723061203210b1a67063b0628062406287a160a1a0813120321085ba61baa6b864b842b8b2a8a6b586b5a1b5b2657654605465826152a05280525081408164515021b1a6a6b586b5a1b581b521b572a5ba85a285b2656582865261528052312085ba61ba21ba box30129_8_gram18_run32_eq (run_from_eq row30129Orientation.signs 32 14 0x80a780b6b0a6a086a0b5ba85a685b08570856085b06580656054706385628052764286b165b150b187a1608150814081546164517180723061203210b1a67063b0628062406287a160a1a0813120321085ba61baa6b864b842b8b2a8 box30129_8_gram18_run64_eq (box30129_8_gram18_run96_eq)))

def box30129_8_gram18 : Tree 12 := .close 110 0x80a780b6b0a6a086a0b5ba85a685b08570856085b06580656054706385628052764286b165b150b187a1608150814081546164517180723061203210b1a67063b0628062406287a160a1a0813120321085ba61baa6b864b842b8b2a8a6b586b5a1b5b2657654605465826152a05280525081408164515021b1a6a6b586b5a1b581b521b572a5ba85a285b2656582865261528052312085ba61ba21baa6b864b8a2b8a6b586b5ba85b26565828652615285ba21ba86b5a1b5ba85a285b2656582865285ba86b57195ba85b1946582865285bab5a87598ba85b485b185
private theorem box30129_8_gram18_checked : box30129_8_gram18.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram18_run (by decide +kernel)

private def box30129_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram17_right.bind (run row30129Orientation.signs 4 0xba85b18565828652))).map Grid.toRows)
private def box30129_8_gram19_run0 : Option (Grid 12) := box30129_8_gram19_run0Rows.map Grid.ofRows
private theorem box30129_8_gram19_run0_eq : (box30129_8_gram17_right.bind (run row30129Orientation.signs 4 0xba85b18565828652)) = box30129_8_gram19_run0 := by decide +kernel

private theorem box30129_8_gram19_run : box30129_8_gram17_right.bind (run row30129Orientation.signs 4 0xba85b18565828652) = box30129_8_gram19_run0 :=
  box30129_8_gram19_run0_eq

private def box30129_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram19_run0 0 0 4 5 (94263702111541) false).map Grid.toRows)
private def box30129_8_gram19_left : Option (Grid 12) := box30129_8_gram19_leftRows.map Grid.ofRows
private theorem box30129_8_gram19_left_eq : splitChild? row30129Orientation.signs box30129_8_gram19_run0 0 0 4 5 (94263702111541) false = box30129_8_gram19_left := by decide +kernel

private def box30129_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram19_run0 0 0 4 5 (94263702111541) true).map Grid.toRows)
private def box30129_8_gram19_right : Option (Grid 12) := box30129_8_gram19_rightRows.map Grid.ofRows
private theorem box30129_8_gram19_right_eq : splitChild? row30129Orientation.signs box30129_8_gram19_run0 0 0 4 5 (94263702111541) true = box30129_8_gram19_right := by decide +kernel

private def box30129_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram19_left.bind (run row30129Orientation.signs 1 0x9154))).map Grid.toRows)
private def box30129_8_gram20_run0 : Option (Grid 12) := box30129_8_gram20_run0Rows.map Grid.ofRows
private theorem box30129_8_gram20_run0_eq : (box30129_8_gram19_left.bind (run row30129Orientation.signs 1 0x9154)) = box30129_8_gram20_run0 := by decide +kernel

private theorem box30129_8_gram20_run : box30129_8_gram19_left.bind (run row30129Orientation.signs 1 0x9154) = box30129_8_gram20_run0 :=
  box30129_8_gram20_run0_eq

private def box30129_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram20_run0 0 0 2 8 (-188865473873863) false).map Grid.toRows)
private def box30129_8_gram20_left : Option (Grid 12) := box30129_8_gram20_leftRows.map Grid.ofRows
private theorem box30129_8_gram20_left_eq : splitChild? row30129Orientation.signs box30129_8_gram20_run0 0 0 2 8 (-188865473873863) false = box30129_8_gram20_left := by decide +kernel

private def box30129_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram20_run0 0 0 2 8 (-188865473873863) true).map Grid.toRows)
private def box30129_8_gram20_right : Option (Grid 12) := box30129_8_gram20_rightRows.map Grid.ofRows
private theorem box30129_8_gram20_right_eq : splitChild? row30129Orientation.signs box30129_8_gram20_run0 0 0 2 8 (-188865473873863) true = box30129_8_gram20_right := by decide +kernel

private def box30129_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram20_left.bind (run row30129Orientation.signs 9 0x865265b886b565828562865286b565828652))).map Grid.toRows)
private def box30129_8_gram21_run0 : Option (Grid 12) := box30129_8_gram21_run0Rows.map Grid.ofRows
private theorem box30129_8_gram21_run0_eq : (box30129_8_gram20_left.bind (run row30129Orientation.signs 9 0x865265b886b565828562865286b565828652)) = box30129_8_gram21_run0 := by decide +kernel

private theorem box30129_8_gram21_run : box30129_8_gram20_left.bind (run row30129Orientation.signs 9 0x865265b886b565828562865286b565828652) = box30129_8_gram21_run0 :=
  box30129_8_gram21_run0_eq

def box30129_8_gram21 : Tree 12 := .close 9 0x865265b886b565828562865286b565828652
private theorem box30129_8_gram21_checked : box30129_8_gram21.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram21_run (by decide +kernel)

private def box30129_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram20_right.bind (run row30129Orientation.signs 32 0xa6b8b46571a476546152645161ba64b8a2b8b1a6b28686b572a5a685a46575a46582865261526142a6b864b886b5a68265828652425186b5219465828652425121ba42b8b2a886b5a285b2656582))).map Grid.toRows)
private def box30129_8_gram22_run0 : Option (Grid 12) := box30129_8_gram22_run0Rows.map Grid.ofRows
private theorem box30129_8_gram22_run0_eq : (box30129_8_gram20_right.bind (run row30129Orientation.signs 32 0xa6b8b46571a476546152645161ba64b8a2b8b1a6b28686b572a5a685a46575a46582865261526142a6b864b886b5a68265828652425186b5219465828652425121ba42b8b2a886b5a285b2656582)) = box30129_8_gram22_run0 := by decide +kernel

private def box30129_8_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram22_run0.bind (run row30129Orientation.signs 7 0xa6b8b46571a476546152645161ba))).map Grid.toRows)
private def box30129_8_gram22_run32 : Option (Grid 12) := box30129_8_gram22_run32Rows.map Grid.ofRows
private theorem box30129_8_gram22_run32_eq : (box30129_8_gram22_run0.bind (run row30129Orientation.signs 7 0xa6b8b46571a476546152645161ba)) = box30129_8_gram22_run32 := by decide +kernel

private theorem box30129_8_gram22_run : box30129_8_gram20_right.bind (run row30129Orientation.signs 39 0xa6b8b46571a476546152645161ba64b8a2b8b1a6b28686b572a5a685a46575a46582865261526142a6b864b886b5a68265828652425186b5219465828652425121ba42b8b2a886b5a285b2656582) = box30129_8_gram22_run32 :=
  run_from_eq row30129Orientation.signs 32 7 0xa6b8b46571a476546152645161ba64b8a2b8b1a6b28686b572a5a685a46575a46582865261526142a6b864b886b5a68265828652425186b5219465828652425121ba42b8b2a886b5a285b2656582 box30129_8_gram22_run0_eq (box30129_8_gram22_run32_eq)

private def box30129_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram22_run32 0 0 5 8 (-97430074448768) false).map Grid.toRows)
private def box30129_8_gram22_left : Option (Grid 12) := box30129_8_gram22_leftRows.map Grid.ofRows
private theorem box30129_8_gram22_left_eq : splitChild? row30129Orientation.signs box30129_8_gram22_run32 0 0 5 8 (-97430074448768) false = box30129_8_gram22_left := by decide +kernel

private def box30129_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram22_run32 0 0 5 8 (-97430074448768) true).map Grid.toRows)
private def box30129_8_gram22_right : Option (Grid 12) := box30129_8_gram22_rightRows.map Grid.ofRows
private theorem box30129_8_gram22_right_eq : splitChild? row30129Orientation.signs box30129_8_gram22_run32 0 0 5 8 (-97430074448768) true = box30129_8_gram22_right := by decide +kernel

private def box30129_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram22_left.bind (run row30129Orientation.signs 32 0x607360a2764270a1a061645161baa6b864b8ba85a685a165b194a07360736582a062865261527642a361317061ba64b8a2b842b8b5a8b2a8b28686b572a57195ba85a685a285b465a165b194756472647164765461546073706365826451))).map Grid.toRows)
private def box30129_8_gram23_run0 : Option (Grid 12) := box30129_8_gram23_run0Rows.map Grid.ofRows
private theorem box30129_8_gram23_run0_eq : (box30129_8_gram22_left.bind (run row30129Orientation.signs 32 0x607360a2764270a1a061645161baa6b864b8ba85a685a165b194a07360736582a062865261527642a361317061ba64b8a2b842b8b5a8b2a8b28686b572a57195ba85a685a285b465a165b194756472647164765461546073706365826451)) = box30129_8_gram23_run0 := by decide +kernel

private def box30129_8_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram23_run0.bind (run row30129Orientation.signs 15 0x607360a2764270a1a061645161baa6b864b8ba85a685a165b194a0736073))).map Grid.toRows)
private def box30129_8_gram23_run32 : Option (Grid 12) := box30129_8_gram23_run32Rows.map Grid.ofRows
private theorem box30129_8_gram23_run32_eq : (box30129_8_gram23_run0.bind (run row30129Orientation.signs 15 0x607360a2764270a1a061645161baa6b864b8ba85a685a165b194a0736073)) = box30129_8_gram23_run32 := by decide +kernel

private theorem box30129_8_gram23_run : box30129_8_gram22_left.bind (run row30129Orientation.signs 47 0x607360a2764270a1a061645161baa6b864b8ba85a685a165b194a07360736582a062865261527642a361317061ba64b8a2b842b8b5a8b2a8b28686b572a57195ba85a685a285b465a165b194756472647164765461546073706365826451) = box30129_8_gram23_run32 :=
  run_from_eq row30129Orientation.signs 32 15 0x607360a2764270a1a061645161baa6b864b8ba85a685a165b194a07360736582a062865261527642a361317061ba64b8a2b842b8b5a8b2a8b28686b572a57195ba85a685a285b465a165b194756472647164765461546073706365826451 box30129_8_gram23_run0_eq (box30129_8_gram23_run32_eq)

def box30129_8_gram23 : Tree 12 := .close 47 0x607360a2764270a1a061645161baa6b864b8ba85a685a165b194a07360736582a062865261527642a361317061ba64b8a2b842b8b5a8b2a8b28686b572a57195ba85a685a285b465a165b194756472647164765461546073706365826451
private theorem box30129_8_gram23_checked : box30129_8_gram23.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram22_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram23_run (by decide +kernel)

private def box30129_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram22_right.bind (run row30129Orientation.signs 6 0x42b942b8b28686b565828652))).map Grid.toRows)
private def box30129_8_gram24_run0 : Option (Grid 12) := box30129_8_gram24_run0Rows.map Grid.ofRows
private theorem box30129_8_gram24_run0_eq : (box30129_8_gram22_right.bind (run row30129Orientation.signs 6 0x42b942b8b28686b565828652)) = box30129_8_gram24_run0 := by decide +kernel

private theorem box30129_8_gram24_run : box30129_8_gram22_right.bind (run row30129Orientation.signs 6 0x42b942b8b28686b565828652) = box30129_8_gram24_run0 :=
  box30129_8_gram24_run0_eq

def box30129_8_gram24 : Tree 12 := .close 6 0x42b942b8b28686b565828652
private theorem box30129_8_gram24_checked : box30129_8_gram24.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box30129_8_gram24_run (by decide +kernel)

def box30129_8_gram22 : Tree 12 := .split 39 0xa6b8b46571a476546152645161ba64b8a2b8b1a6b28686b572a5a685a46575a46582865261526142a6b864b886b5a68265828652425186b5219465828652425121ba42b8b2a886b5a285b2656582 5 8 (-97430074448768) box30129_8_gram23 box30129_8_gram24
private theorem box30129_8_gram22_checked : box30129_8_gram22.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram20_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram22_run box30129_8_gram22_left_eq box30129_8_gram22_right_eq box30129_8_gram23_checked box30129_8_gram24_checked

def box30129_8_gram20 : Tree 12 := .split 1 0x9154 2 8 (-188865473873863) box30129_8_gram21 box30129_8_gram22
private theorem box30129_8_gram20_checked : box30129_8_gram20.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram19_left = true :=
  Tree.checkToFrom_split_eq box30129_8_gram20_run box30129_8_gram20_left_eq box30129_8_gram20_right_eq box30129_8_gram21_checked box30129_8_gram22_checked

private def box30129_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram19_right.bind (run row30129Orientation.signs 3 0x81b5b1949154))).map Grid.toRows)
private def box30129_8_gram25_run0 : Option (Grid 12) := box30129_8_gram25_run0Rows.map Grid.ofRows
private theorem box30129_8_gram25_run0_eq : (box30129_8_gram19_right.bind (run row30129Orientation.signs 3 0x81b5b1949154)) = box30129_8_gram25_run0 := by decide +kernel

private theorem box30129_8_gram25_run : box30129_8_gram19_right.bind (run row30129Orientation.signs 3 0x81b5b1949154) = box30129_8_gram25_run0 :=
  box30129_8_gram25_run0_eq

private def box30129_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram25_run0 0 0 2 8 (-188865473873863) false).map Grid.toRows)
private def box30129_8_gram25_left : Option (Grid 12) := box30129_8_gram25_leftRows.map Grid.ofRows
private theorem box30129_8_gram25_left_eq : splitChild? row30129Orientation.signs box30129_8_gram25_run0 0 0 2 8 (-188865473873863) false = box30129_8_gram25_left := by decide +kernel

private def box30129_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram25_run0 0 0 2 8 (-188865473873863) true).map Grid.toRows)
private def box30129_8_gram25_right : Option (Grid 12) := box30129_8_gram25_rightRows.map Grid.ofRows
private theorem box30129_8_gram25_right_eq : splitChild? row30129Orientation.signs box30129_8_gram25_run0 0 0 2 8 (-188865473873863) true = box30129_8_gram25_right := by decide +kernel

private def box30129_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram25_left.bind (run row30129Orientation.signs 9 0x865265b886b565828562865286b565828652))).map Grid.toRows)
private def box30129_8_gram26_run0 : Option (Grid 12) := box30129_8_gram26_run0Rows.map Grid.ofRows
private theorem box30129_8_gram26_run0_eq : (box30129_8_gram25_left.bind (run row30129Orientation.signs 9 0x865265b886b565828562865286b565828652)) = box30129_8_gram26_run0 := by decide +kernel

private theorem box30129_8_gram26_run : box30129_8_gram25_left.bind (run row30129Orientation.signs 9 0x865265b886b565828562865286b565828652) = box30129_8_gram26_run0 :=
  box30129_8_gram26_run0_eq

def box30129_8_gram26 : Tree 12 := .close 9 0x865265b886b565828562865286b565828652
private theorem box30129_8_gram26_checked : box30129_8_gram26.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram26_run (by decide +kernel)

private def box30129_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram25_right.bind (run row30129Orientation.signs 31 0x81b6b165b194816461546152b4516451654161ba64b8b1a686b5a6856582615261424251a6b864b886b52194a6826582865242b8b2a886b5a285b2656582))).map Grid.toRows)
private def box30129_8_gram27_run0 : Option (Grid 12) := box30129_8_gram27_run0Rows.map Grid.ofRows
private theorem box30129_8_gram27_run0_eq : (box30129_8_gram25_right.bind (run row30129Orientation.signs 31 0x81b6b165b194816461546152b4516451654161ba64b8b1a686b5a6856582615261424251a6b864b886b52194a6826582865242b8b2a886b5a285b2656582)) = box30129_8_gram27_run0 := by decide +kernel

private theorem box30129_8_gram27_run : box30129_8_gram25_right.bind (run row30129Orientation.signs 31 0x81b6b165b194816461546152b4516451654161ba64b8b1a686b5a6856582615261424251a6b864b886b52194a6826582865242b8b2a886b5a285b2656582) = box30129_8_gram27_run0 :=
  box30129_8_gram27_run0_eq

def box30129_8_gram27 : Tree 12 := .close 31 0x81b6b165b194816461546152b4516451654161ba64b8b1a686b5a6856582615261424251a6b864b886b52194a6826582865242b8b2a886b5a285b2656582
private theorem box30129_8_gram27_checked : box30129_8_gram27.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box30129_8_gram27_run (by decide +kernel)

def box30129_8_gram25 : Tree 12 := .split 3 0x81b5b1949154 2 8 (-188865473873863) box30129_8_gram26 box30129_8_gram27
private theorem box30129_8_gram25_checked : box30129_8_gram25.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram19_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram25_run box30129_8_gram25_left_eq box30129_8_gram25_right_eq box30129_8_gram26_checked box30129_8_gram27_checked

def box30129_8_gram19 : Tree 12 := .split 4 0xba85b18565828652 4 5 (94263702111541) box30129_8_gram20 box30129_8_gram25
private theorem box30129_8_gram19_checked : box30129_8_gram19.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram17_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram19_run box30129_8_gram19_left_eq box30129_8_gram19_right_eq box30129_8_gram20_checked box30129_8_gram25_checked

def box30129_8_gram17 : Tree 12 := .split 0 0x0 5 8 (-111292458142525) box30129_8_gram18 box30129_8_gram19
private theorem box30129_8_gram17_checked : box30129_8_gram17.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box30129_8_gram17_run box30129_8_gram17_left_eq box30129_8_gram17_right_eq box30129_8_gram18_checked box30129_8_gram19_checked

private theorem box30129_8_gram28_run : box30129_8_gram16_right.bind (run row30129Orientation.signs 0 0x0) = box30129_8_gram16_right :=
  run_from_zero row30129Orientation.signs 0 box30129_8_gram16_right

private def box30129_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram16_right 0 0 5 8 (-111292458142525) false).map Grid.toRows)
private def box30129_8_gram28_left : Option (Grid 12) := box30129_8_gram28_leftRows.map Grid.ofRows
private theorem box30129_8_gram28_left_eq : splitChild? row30129Orientation.signs box30129_8_gram16_right 0 0 5 8 (-111292458142525) false = box30129_8_gram28_left := by decide +kernel

private def box30129_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram16_right 0 0 5 8 (-111292458142525) true).map Grid.toRows)
private def box30129_8_gram28_right : Option (Grid 12) := box30129_8_gram28_rightRows.map Grid.ofRows
private theorem box30129_8_gram28_right_eq : splitChild? row30129Orientation.signs box30129_8_gram16_right 0 0 5 8 (-111292458142525) true = box30129_8_gram28_right := by decide +kernel

private def box30129_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram28_left.bind (run row30129Orientation.signs 32 0x60737642604270a1a07140717451645171206120721042b821b5a0b560b572a57195ba85b265b0657564b05471637063605240527642504250b16451b25171a0312021b5a0b572a5b165b06575647264706365824062615260527642504250b1a0816451723042b886b564b5b26570636582b062806240626152b052764260326451b2517230321042b886b564b561b521b5a285b26576546582615250213120321085ba61baa6b586b581b521b572a5ba85b26565826142312085ba21ba86b564b5a1b5ba85a285b2656582b251425185ba21ba64b8ba85a285b19485ba42b8b5a8b2a8759886b5b2a5ba85b485a285b185))).map Grid.toRows)
private def box30129_8_gram29_run0 : Option (Grid 12) := box30129_8_gram29_run0Rows.map Grid.ofRows
private theorem box30129_8_gram29_run0_eq : (box30129_8_gram28_left.bind (run row30129Orientation.signs 32 0x60737642604270a1a07140717451645171206120721042b821b5a0b560b572a57195ba85b265b0657564b05471637063605240527642504250b16451b25171a0312021b5a0b572a5b165b06575647264706365824062615260527642504250b1a0816451723042b886b564b5b26570636582b062806240626152b052764260326451b2517230321042b886b564b561b521b5a285b26576546582615250213120321085ba61baa6b586b581b521b572a5ba85b26565826142312085ba21ba86b564b5a1b5ba85a285b2656582b251425185ba21ba64b8ba85a285b19485ba42b8b5a8b2a8759886b5b2a5ba85b485a285b185)) = box30129_8_gram29_run0 := by decide +kernel

private def box30129_8_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram29_run0.bind (run row30129Orientation.signs 32 0x60737642604270a1a07140717451645171206120721042b821b5a0b560b572a57195ba85b265b0657564b05471637063605240527642504250b16451b25171a0312021b5a0b572a5b165b06575647264706365824062615260527642504250b1a0816451723042b886b564b5b26570636582b062806240626152b052764260326451b2517230321042b886b564b561b521b5a285b26576546582615250213120321085ba61baa6b586b581b521b572a5ba85))).map Grid.toRows)
private def box30129_8_gram29_run32 : Option (Grid 12) := box30129_8_gram29_run32Rows.map Grid.ofRows
private theorem box30129_8_gram29_run32_eq : (box30129_8_gram29_run0.bind (run row30129Orientation.signs 32 0x60737642604270a1a07140717451645171206120721042b821b5a0b560b572a57195ba85b265b0657564b05471637063605240527642504250b16451b25171a0312021b5a0b572a5b165b06575647264706365824062615260527642504250b1a0816451723042b886b564b5b26570636582b062806240626152b052764260326451b2517230321042b886b564b561b521b5a285b26576546582615250213120321085ba61baa6b586b581b521b572a5ba85)) = box30129_8_gram29_run32 := by decide +kernel

private def box30129_8_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram29_run32.bind (run row30129Orientation.signs 32 0x60737642604270a1a07140717451645171206120721042b821b5a0b560b572a57195ba85b265b0657564b05471637063605240527642504250b16451b25171a0312021b5a0b572a5b165b06575647264706365824062615260527642504250b1a0816451723042b886b564b5b26570636582))).map Grid.toRows)
private def box30129_8_gram29_run64 : Option (Grid 12) := box30129_8_gram29_run64Rows.map Grid.ofRows
private theorem box30129_8_gram29_run64_eq : (box30129_8_gram29_run32.bind (run row30129Orientation.signs 32 0x60737642604270a1a07140717451645171206120721042b821b5a0b560b572a57195ba85b265b0657564b05471637063605240527642504250b16451b25171a0312021b5a0b572a5b165b06575647264706365824062615260527642504250b1a0816451723042b886b564b5b26570636582)) = box30129_8_gram29_run64 := by decide +kernel

private def box30129_8_gram29_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram29_run64.bind (run row30129Orientation.signs 25 0x60737642604270a1a07140717451645171206120721042b821b5a0b560b572a57195ba85b265b0657564b054716370636052))).map Grid.toRows)
private def box30129_8_gram29_run96 : Option (Grid 12) := box30129_8_gram29_run96Rows.map Grid.ofRows
private theorem box30129_8_gram29_run96_eq : (box30129_8_gram29_run64.bind (run row30129Orientation.signs 25 0x60737642604270a1a07140717451645171206120721042b821b5a0b560b572a57195ba85b265b0657564b054716370636052)) = box30129_8_gram29_run96 := by decide +kernel

private theorem box30129_8_gram29_run : box30129_8_gram28_left.bind (run row30129Orientation.signs 121 0x60737642604270a1a07140717451645171206120721042b821b5a0b560b572a57195ba85b265b0657564b05471637063605240527642504250b16451b25171a0312021b5a0b572a5b165b06575647264706365824062615260527642504250b1a0816451723042b886b564b5b26570636582b062806240626152b052764260326451b2517230321042b886b564b561b521b5a285b26576546582615250213120321085ba61baa6b586b581b521b572a5ba85b26565826142312085ba21ba86b564b5a1b5ba85a285b2656582b251425185ba21ba64b8ba85a285b19485ba42b8b5a8b2a8759886b5b2a5ba85b485a285b185) = box30129_8_gram29_run96 :=
  run_from_eq row30129Orientation.signs 32 89 0x60737642604270a1a07140717451645171206120721042b821b5a0b560b572a57195ba85b265b0657564b05471637063605240527642504250b16451b25171a0312021b5a0b572a5b165b06575647264706365824062615260527642504250b1a0816451723042b886b564b5b26570636582b062806240626152b052764260326451b2517230321042b886b564b561b521b5a285b26576546582615250213120321085ba61baa6b586b581b521b572a5ba85b26565826142312085ba21ba86b564b5a1b5ba85a285b2656582b251425185ba21ba64b8ba85a285b19485ba42b8b5a8b2a8759886b5b2a5ba85b485a285b185 box30129_8_gram29_run0_eq (run_from_eq row30129Orientation.signs 32 57 0x60737642604270a1a07140717451645171206120721042b821b5a0b560b572a57195ba85b265b0657564b05471637063605240527642504250b16451b25171a0312021b5a0b572a5b165b06575647264706365824062615260527642504250b1a0816451723042b886b564b5b26570636582b062806240626152b052764260326451b2517230321042b886b564b561b521b5a285b26576546582615250213120321085ba61baa6b586b581b521b572a5ba85 box30129_8_gram29_run32_eq (run_from_eq row30129Orientation.signs 32 25 0x60737642604270a1a07140717451645171206120721042b821b5a0b560b572a57195ba85b265b0657564b05471637063605240527642504250b16451b25171a0312021b5a0b572a5b165b06575647264706365824062615260527642504250b1a0816451723042b886b564b5b26570636582 box30129_8_gram29_run64_eq (box30129_8_gram29_run96_eq)))

def box30129_8_gram29 : Tree 12 := .close 121 0x60737642604270a1a07140717451645171206120721042b821b5a0b560b572a57195ba85b265b0657564b05471637063605240527642504250b16451b25171a0312021b5a0b572a5b165b06575647264706365824062615260527642504250b1a0816451723042b886b564b5b26570636582b062806240626152b052764260326451b2517230321042b886b564b561b521b5a285b26576546582615250213120321085ba61baa6b586b581b521b572a5ba85b26565826142312085ba21ba86b564b5a1b5ba85a285b2656582b251425185ba21ba64b8ba85a285b19485ba42b8b5a8b2a8759886b5b2a5ba85b485a285b185
private theorem box30129_8_gram29_checked : box30129_8_gram29.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram28_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram29_run (by decide +kernel)

private def box30129_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram28_right.bind (run row30129Orientation.signs 11 0x21944251219464b842b8ba85b285b185b26565828652))).map Grid.toRows)
private def box30129_8_gram30_run0 : Option (Grid 12) := box30129_8_gram30_run0Rows.map Grid.ofRows
private theorem box30129_8_gram30_run0_eq : (box30129_8_gram28_right.bind (run row30129Orientation.signs 11 0x21944251219464b842b8ba85b285b185b26565828652)) = box30129_8_gram30_run0 := by decide +kernel

private theorem box30129_8_gram30_run : box30129_8_gram28_right.bind (run row30129Orientation.signs 11 0x21944251219464b842b8ba85b285b185b26565828652) = box30129_8_gram30_run0 :=
  box30129_8_gram30_run0_eq

private def box30129_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram30_run0 0 0 4 5 (94263702111541) false).map Grid.toRows)
private def box30129_8_gram30_left : Option (Grid 12) := box30129_8_gram30_leftRows.map Grid.ofRows
private theorem box30129_8_gram30_left_eq : splitChild? row30129Orientation.signs box30129_8_gram30_run0 0 0 4 5 (94263702111541) false = box30129_8_gram30_left := by decide +kernel

private def box30129_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram30_run0 0 0 4 5 (94263702111541) true).map Grid.toRows)
private def box30129_8_gram30_right : Option (Grid 12) := box30129_8_gram30_rightRows.map Grid.ofRows
private theorem box30129_8_gram30_right_eq : splitChild? row30129Orientation.signs box30129_8_gram30_run0 0 0 4 5 (94263702111541) true = box30129_8_gram30_right := by decide +kernel

private def box30129_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram30_left.bind (run row30129Orientation.signs 13 0x86b5658286b5658286b5658286b5658286b57594219491544251))).map Grid.toRows)
private def box30129_8_gram31_run0 : Option (Grid 12) := box30129_8_gram31_run0Rows.map Grid.ofRows
private theorem box30129_8_gram31_run0_eq : (box30129_8_gram30_left.bind (run row30129Orientation.signs 13 0x86b5658286b5658286b5658286b5658286b57594219491544251)) = box30129_8_gram31_run0 := by decide +kernel

private theorem box30129_8_gram31_run : box30129_8_gram30_left.bind (run row30129Orientation.signs 13 0x86b5658286b5658286b5658286b5658286b57594219491544251) = box30129_8_gram31_run0 :=
  box30129_8_gram31_run0_eq

private def box30129_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram31_run0 0 0 2 8 (-152370809019772) false).map Grid.toRows)
private def box30129_8_gram31_left : Option (Grid 12) := box30129_8_gram31_leftRows.map Grid.ofRows
private theorem box30129_8_gram31_left_eq : splitChild? row30129Orientation.signs box30129_8_gram31_run0 0 0 2 8 (-152370809019772) false = box30129_8_gram31_left := by decide +kernel

private def box30129_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram31_run0 0 0 2 8 (-152370809019772) true).map Grid.toRows)
private def box30129_8_gram31_right : Option (Grid 12) := box30129_8_gram31_rightRows.map Grid.ofRows
private theorem box30129_8_gram31_right_eq : splitChild? row30129Orientation.signs box30129_8_gram31_run0 0 0 2 8 (-152370809019772) true = box30129_8_gram31_right := by decide +kernel

private def box30129_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram31_left.bind (run row30129Orientation.signs 32 0x74507410508787a5719570857063806240628052605240815061504142b861b5b294b19475646054607365825062406280527642603240815021321064b842b886b587a572a5b4658165b2947564726461542154607365827642645164b842b886b572a5b465b2657564726486526152645161ba64b8b1a6658261528052502131203210a6b886b576542154a682658264b842b8b2a886b572a5a28565828652))).map Grid.toRows)
private def box30129_8_gram32_run0 : Option (Grid 12) := box30129_8_gram32_run0Rows.map Grid.ofRows
private theorem box30129_8_gram32_run0_eq : (box30129_8_gram31_left.bind (run row30129Orientation.signs 32 0x74507410508787a5719570857063806240628052605240815061504142b861b5b294b19475646054607365825062406280527642603240815021321064b842b886b587a572a5b4658165b2947564726461542154607365827642645164b842b886b572a5b465b2657564726486526152645161ba64b8b1a6658261528052502131203210a6b886b576542154a682658264b842b8b2a886b572a5a28565828652)) = box30129_8_gram32_run0 := by decide +kernel

private def box30129_8_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram32_run0.bind (run row30129Orientation.signs 32 0x74507410508787a5719570857063806240628052605240815061504142b861b5b294b19475646054607365825062406280527642603240815021321064b842b886b587a572a5b4658165b2947564726461542154607365827642645164b842b8))).map Grid.toRows)
private def box30129_8_gram32_run32 : Option (Grid 12) := box30129_8_gram32_run32Rows.map Grid.ofRows
private theorem box30129_8_gram32_run32_eq : (box30129_8_gram32_run0.bind (run row30129Orientation.signs 32 0x74507410508787a5719570857063806240628052605240815061504142b861b5b294b19475646054607365825062406280527642603240815021321064b842b886b587a572a5b4658165b2947564726461542154607365827642645164b842b8)) = box30129_8_gram32_run32 := by decide +kernel

private def box30129_8_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram32_run32.bind (run row30129Orientation.signs 16 0x74507410508787a5719570857063806240628052605240815061504142b861b5))).map Grid.toRows)
private def box30129_8_gram32_run64 : Option (Grid 12) := box30129_8_gram32_run64Rows.map Grid.ofRows
private theorem box30129_8_gram32_run64_eq : (box30129_8_gram32_run32.bind (run row30129Orientation.signs 16 0x74507410508787a5719570857063806240628052605240815061504142b861b5)) = box30129_8_gram32_run64 := by decide +kernel

private theorem box30129_8_gram32_run : box30129_8_gram31_left.bind (run row30129Orientation.signs 80 0x74507410508787a5719570857063806240628052605240815061504142b861b5b294b19475646054607365825062406280527642603240815021321064b842b886b587a572a5b4658165b2947564726461542154607365827642645164b842b886b572a5b465b2657564726486526152645161ba64b8b1a6658261528052502131203210a6b886b576542154a682658264b842b8b2a886b572a5a28565828652) = box30129_8_gram32_run64 :=
  run_from_eq row30129Orientation.signs 32 48 0x74507410508787a5719570857063806240628052605240815061504142b861b5b294b19475646054607365825062406280527642603240815021321064b842b886b587a572a5b4658165b2947564726461542154607365827642645164b842b886b572a5b465b2657564726486526152645161ba64b8b1a6658261528052502131203210a6b886b576542154a682658264b842b8b2a886b572a5a28565828652 box30129_8_gram32_run0_eq (run_from_eq row30129Orientation.signs 32 16 0x74507410508787a5719570857063806240628052605240815061504142b861b5b294b19475646054607365825062406280527642603240815021321064b842b886b587a572a5b4658165b2947564726461542154607365827642645164b842b8 box30129_8_gram32_run32_eq (box30129_8_gram32_run64_eq))

def box30129_8_gram32 : Tree 12 := .close 80 0x74507410508787a5719570857063806240628052605240815061504142b861b5b294b19475646054607365825062406280527642603240815021321064b842b886b587a572a5b4658165b2947564726461542154607365827642645164b842b886b572a5b465b2657564726486526152645161ba64b8b1a6658261528052502131203210a6b886b576542154a682658264b842b8b2a886b572a5a28565828652
private theorem box30129_8_gram32_checked : box30129_8_gram32.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram31_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram32_run (by decide +kernel)

private def box30129_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram31_right.bind (run row30129Orientation.signs 32 0x6073605276427041504164507120721042b864b57195b265706365824062605240525042504142b886b564b5b29476547254658240626052502142b886b564b56485b265b2942154658242b8b2a886b572a5a285b2656582))).map Grid.toRows)
private def box30129_8_gram33_run0 : Option (Grid 12) := box30129_8_gram33_run0Rows.map Grid.ofRows
private theorem box30129_8_gram33_run0_eq : (box30129_8_gram31_right.bind (run row30129Orientation.signs 32 0x6073605276427041504164507120721042b864b57195b265706365824062605240525042504142b886b564b5b29476547254658240626052502142b886b564b56485b265b2942154658242b8b2a886b572a5a285b2656582)) = box30129_8_gram33_run0 := by decide +kernel

private def box30129_8_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram33_run0.bind (run row30129Orientation.signs 12 0x6073605276427041504164507120721042b864b57195b265))).map Grid.toRows)
private def box30129_8_gram33_run32 : Option (Grid 12) := box30129_8_gram33_run32Rows.map Grid.ofRows
private theorem box30129_8_gram33_run32_eq : (box30129_8_gram33_run0.bind (run row30129Orientation.signs 12 0x6073605276427041504164507120721042b864b57195b265)) = box30129_8_gram33_run32 := by decide +kernel

private theorem box30129_8_gram33_run : box30129_8_gram31_right.bind (run row30129Orientation.signs 44 0x6073605276427041504164507120721042b864b57195b265706365824062605240525042504142b886b564b5b29476547254658240626052502142b886b564b56485b265b2942154658242b8b2a886b572a5a285b2656582) = box30129_8_gram33_run32 :=
  run_from_eq row30129Orientation.signs 32 12 0x6073605276427041504164507120721042b864b57195b265706365824062605240525042504142b886b564b5b29476547254658240626052502142b886b564b56485b265b2942154658242b8b2a886b572a5a285b2656582 box30129_8_gram33_run0_eq (box30129_8_gram33_run32_eq)

def box30129_8_gram33 : Tree 12 := .close 44 0x6073605276427041504164507120721042b864b57195b265706365824062605240525042504142b886b564b5b29476547254658240626052502142b886b564b56485b265b2942154658242b8b2a886b572a5a285b2656582
private theorem box30129_8_gram33_checked : box30129_8_gram33.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram31_right = true :=
  Tree.checkToFrom_close_eq box30129_8_gram33_run (by decide +kernel)

def box30129_8_gram31 : Tree 12 := .split 13 0x86b5658286b5658286b5658286b5658286b57594219491544251 2 8 (-152370809019772) box30129_8_gram32 box30129_8_gram33
private theorem box30129_8_gram31_checked : box30129_8_gram31.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram30_left = true :=
  Tree.checkToFrom_split_eq box30129_8_gram31_run box30129_8_gram31_left_eq box30129_8_gram31_right_eq box30129_8_gram32_checked box30129_8_gram33_checked

private def box30129_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram30_right.bind (run row30129Orientation.signs 11 0x42b886b5b265b294b194658286b5b48575a491544251))).map Grid.toRows)
private def box30129_8_gram34_run0 : Option (Grid 12) := box30129_8_gram34_run0Rows.map Grid.ofRows
private theorem box30129_8_gram34_run0_eq : (box30129_8_gram30_right.bind (run row30129Orientation.signs 11 0x42b886b5b265b294b194658286b5b48575a491544251)) = box30129_8_gram34_run0 := by decide +kernel

private theorem box30129_8_gram34_run : box30129_8_gram30_right.bind (run row30129Orientation.signs 11 0x42b886b5b265b294b194658286b5b48575a491544251) = box30129_8_gram34_run0 :=
  box30129_8_gram34_run0_eq

private def box30129_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram34_run0 0 0 2 8 (-152370809019772) false).map Grid.toRows)
private def box30129_8_gram34_left : Option (Grid 12) := box30129_8_gram34_leftRows.map Grid.ofRows
private theorem box30129_8_gram34_left_eq : splitChild? row30129Orientation.signs box30129_8_gram34_run0 0 0 2 8 (-152370809019772) false = box30129_8_gram34_left := by decide +kernel

private def box30129_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram34_run0 0 0 2 8 (-152370809019772) true).map Grid.toRows)
private def box30129_8_gram34_right : Option (Grid 12) := box30129_8_gram34_rightRows.map Grid.ofRows
private theorem box30129_8_gram34_right_eq : splitChild? row30129Orientation.signs box30129_8_gram34_run0 0 0 2 8 (-152370809019772) true = box30129_8_gram34_right := by decide +kernel

private def box30129_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram34_left.bind (run row30129Orientation.signs 29 0x65b4b56465b1b561645164b8b465b165615465826152645161bab1a686b5a685a682658261526142a6b864b842b8b2a886b5a285219465828652))).map Grid.toRows)
private def box30129_8_gram35_run0 : Option (Grid 12) := box30129_8_gram35_run0Rows.map Grid.ofRows
private theorem box30129_8_gram35_run0_eq : (box30129_8_gram34_left.bind (run row30129Orientation.signs 29 0x65b4b56465b1b561645164b8b465b165615465826152645161bab1a686b5a685a682658261526142a6b864b842b8b2a886b5a285219465828652)) = box30129_8_gram35_run0 := by decide +kernel

private theorem box30129_8_gram35_run : box30129_8_gram34_left.bind (run row30129Orientation.signs 29 0x65b4b56465b1b561645164b8b465b165615465826152645161bab1a686b5a685a682658261526142a6b864b842b8b2a886b5a285219465828652) = box30129_8_gram35_run0 :=
  box30129_8_gram35_run0_eq

def box30129_8_gram35 : Tree 12 := .close 29 0x65b4b56465b1b561645164b8b465b165615465826152645161bab1a686b5a685a682658261526142a6b864b842b8b2a886b5a285219465828652
private theorem box30129_8_gram35_checked : box30129_8_gram35.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram34_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram35_run (by decide +kernel)

private def box30129_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram34_right.bind (run row30129Orientation.signs 32 0x705470634062405276426042645140515041723061203210605470634062605261425042405150213120321042b864b5b265b294219476546582504242b886b564b572a56485a285b265b2946582))).map Grid.toRows)
private def box30129_8_gram36_run0 : Option (Grid 12) := box30129_8_gram36_run0Rows.map Grid.ofRows
private theorem box30129_8_gram36_run0_eq : (box30129_8_gram34_right.bind (run row30129Orientation.signs 32 0x705470634062405276426042645140515041723061203210605470634062605261425042405150213120321042b864b5b265b294219476546582504242b886b564b572a56485a285b265b2946582)) = box30129_8_gram36_run0 := by decide +kernel

private def box30129_8_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram36_run0.bind (run row30129Orientation.signs 7 0x7054706340624052764260426451))).map Grid.toRows)
private def box30129_8_gram36_run32 : Option (Grid 12) := box30129_8_gram36_run32Rows.map Grid.ofRows
private theorem box30129_8_gram36_run32_eq : (box30129_8_gram36_run0.bind (run row30129Orientation.signs 7 0x7054706340624052764260426451)) = box30129_8_gram36_run32 := by decide +kernel

private theorem box30129_8_gram36_run : box30129_8_gram34_right.bind (run row30129Orientation.signs 39 0x705470634062405276426042645140515041723061203210605470634062605261425042405150213120321042b864b5b265b294219476546582504242b886b564b572a56485a285b265b2946582) = box30129_8_gram36_run32 :=
  run_from_eq row30129Orientation.signs 32 7 0x705470634062405276426042645140515041723061203210605470634062605261425042405150213120321042b864b5b265b294219476546582504242b886b564b572a56485a285b265b2946582 box30129_8_gram36_run0_eq (box30129_8_gram36_run32_eq)

def box30129_8_gram36 : Tree 12 := .close 39 0x705470634062405276426042645140515041723061203210605470634062605261425042405150213120321042b864b5b265b294219476546582504242b886b564b572a56485a285b265b2946582
private theorem box30129_8_gram36_checked : box30129_8_gram36.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram34_right = true :=
  Tree.checkToFrom_close_eq box30129_8_gram36_run (by decide +kernel)

def box30129_8_gram34 : Tree 12 := .split 11 0x42b886b5b265b294b194658286b5b48575a491544251 2 8 (-152370809019772) box30129_8_gram35 box30129_8_gram36
private theorem box30129_8_gram34_checked : box30129_8_gram34.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram30_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram34_run box30129_8_gram34_left_eq box30129_8_gram34_right_eq box30129_8_gram35_checked box30129_8_gram36_checked

def box30129_8_gram30 : Tree 12 := .split 11 0x21944251219464b842b8ba85b285b185b26565828652 4 5 (94263702111541) box30129_8_gram31 box30129_8_gram34
private theorem box30129_8_gram30_checked : box30129_8_gram30.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram28_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram30_run box30129_8_gram30_left_eq box30129_8_gram30_right_eq box30129_8_gram31_checked box30129_8_gram34_checked

def box30129_8_gram28 : Tree 12 := .split 0 0x0 5 8 (-111292458142525) box30129_8_gram29 box30129_8_gram30
private theorem box30129_8_gram28_checked : box30129_8_gram28.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram16_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram28_run box30129_8_gram28_left_eq box30129_8_gram28_right_eq box30129_8_gram29_checked box30129_8_gram30_checked

def box30129_8_gram16 : Tree 12 := .split 3 0xb194b4859154 2 8 (-170618141446817) box30129_8_gram17 box30129_8_gram28
theorem box30129_8_gram16_checked : box30129_8_gram16.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram16_run box30129_8_gram16_left_eq box30129_8_gram16_right_eq box30129_8_gram17_checked box30129_8_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
