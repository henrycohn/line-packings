module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box07.Bounds

/-! # Gram checks for row 30129 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram4_right.bind (run row30129Orientation.signs 3 0xb194b4859154))).map Grid.toRows)
private def box30129_7_gram16_run0 : Option (Grid 12) := box30129_7_gram16_run0Rows.map Grid.ofRows
private theorem box30129_7_gram16_run0_eq : (box30129_7_gram4_right.bind (run row30129Orientation.signs 3 0xb194b4859154)) = box30129_7_gram16_run0 := by decide +kernel

private theorem box30129_7_gram16_run : box30129_7_gram4_right.bind (run row30129Orientation.signs 3 0xb194b4859154) = box30129_7_gram16_run0 :=
  box30129_7_gram16_run0_eq

private def box30129_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram16_run0 0 0 2 8 (-169868133004791) false).map Grid.toRows)
private def box30129_7_gram16_left : Option (Grid 12) := box30129_7_gram16_leftRows.map Grid.ofRows
private theorem box30129_7_gram16_left_eq : splitChild? row30129Orientation.signs box30129_7_gram16_run0 0 0 2 8 (-169868133004791) false = box30129_7_gram16_left := by decide +kernel

private def box30129_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram16_run0 0 0 2 8 (-169868133004791) true).map Grid.toRows)
private def box30129_7_gram16_right : Option (Grid 12) := box30129_7_gram16_rightRows.map Grid.ofRows
private theorem box30129_7_gram16_right_eq : splitChild? row30129Orientation.signs box30129_7_gram16_run0 0 0 2 8 (-169868133004791) true = box30129_7_gram16_right := by decide +kernel

private theorem box30129_7_gram17_run : box30129_7_gram16_left.bind (run row30129Orientation.signs 0 0x0) = box30129_7_gram16_left :=
  run_from_zero row30129Orientation.signs 0 box30129_7_gram16_left

private def box30129_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram16_left 0 0 5 8 (-111080699513691) false).map Grid.toRows)
private def box30129_7_gram17_left : Option (Grid 12) := box30129_7_gram17_leftRows.map Grid.ofRows
private theorem box30129_7_gram17_left_eq : splitChild? row30129Orientation.signs box30129_7_gram16_left 0 0 5 8 (-111080699513691) false = box30129_7_gram17_left := by decide +kernel

private def box30129_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram16_left 0 0 5 8 (-111080699513691) true).map Grid.toRows)
private def box30129_7_gram17_right : Option (Grid 12) := box30129_7_gram17_rightRows.map Grid.ofRows
private theorem box30129_7_gram17_right_eq : splitChild? row30129Orientation.signs box30129_7_gram16_left 0 0 5 8 (-111080699513691) true = box30129_7_gram17_right := by decide +kernel

private def box30129_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram17_left.bind (run row30129Orientation.signs 32 0xb584b564856286b165b154616451b180612080b560b5b085b054b0628062b052805250b160a1a081508160546582b0628062615280526032508140815021321061baa6b864b8b1a6a6b586b5a1b521b5b2656582615280525081502131203210b2a8b1a6a6b586b5a1b581b521b5ba85a285b2656582865261528052312085ba21baa2b8b1a6a6b586b5a1b5ba8585ba61baa6b8ba85a285b265658286526152614285ba21ba64b842b8b2a8a6b586b5a1b5ba85a285b265658285ba86b5ba85b1946582865285bab5a8ba85b485b185))).map Grid.toRows)
private def box30129_7_gram18_run0 : Option (Grid 12) := box30129_7_gram18_run0Rows.map Grid.ofRows
private theorem box30129_7_gram18_run0_eq : (box30129_7_gram17_left.bind (run row30129Orientation.signs 32 0xb584b564856286b165b154616451b180612080b560b5b085b054b0628062b052805250b160a1a081508160546582b0628062615280526032508140815021321061baa6b864b8b1a6a6b586b5a1b521b5b2656582615280525081502131203210b2a8b1a6a6b586b5a1b581b521b5ba85a285b2656582865261528052312085ba21baa2b8b1a6a6b586b5a1b5ba8585ba61baa6b8ba85a285b265658286526152614285ba21ba64b842b8b2a8a6b586b5a1b5ba85a285b265658285ba86b5ba85b1946582865285bab5a8ba85b485b185)) = box30129_7_gram18_run0 := by decide +kernel

private def box30129_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram18_run0.bind (run row30129Orientation.signs 32 0xb584b564856286b165b154616451b180612080b560b5b085b054b0628062b052805250b160a1a081508160546582b0628062615280526032508140815021321061baa6b864b8b1a6a6b586b5a1b521b5b2656582615280525081502131203210b2a8b1a6a6b586b5a1b581b521b5ba85a285b2656582865261528052312085ba21baa2b8b1a6a6b586b5a1b5ba8585ba))).map Grid.toRows)
private def box30129_7_gram18_run32 : Option (Grid 12) := box30129_7_gram18_run32Rows.map Grid.ofRows
private theorem box30129_7_gram18_run32_eq : (box30129_7_gram18_run0.bind (run row30129Orientation.signs 32 0xb584b564856286b165b154616451b180612080b560b5b085b054b0628062b052805250b160a1a081508160546582b0628062615280526032508140815021321061baa6b864b8b1a6a6b586b5a1b521b5b2656582615280525081502131203210b2a8b1a6a6b586b5a1b581b521b5ba85a285b2656582865261528052312085ba21baa2b8b1a6a6b586b5a1b5ba8585ba)) = box30129_7_gram18_run32 := by decide +kernel

private def box30129_7_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram18_run32.bind (run row30129Orientation.signs 32 0xb584b564856286b165b154616451b180612080b560b5b085b054b0628062b052805250b160a1a081508160546582b0628062615280526032508140815021321061baa6b864b8b1a6a6b586b5a1b521b5))).map Grid.toRows)
private def box30129_7_gram18_run64 : Option (Grid 12) := box30129_7_gram18_run64Rows.map Grid.ofRows
private theorem box30129_7_gram18_run64_eq : (box30129_7_gram18_run32.bind (run row30129Orientation.signs 32 0xb584b564856286b165b154616451b180612080b560b5b085b054b0628062b052805250b160a1a081508160546582b0628062615280526032508140815021321061baa6b864b8b1a6a6b586b5a1b521b5)) = box30129_7_gram18_run64 := by decide +kernel

private def box30129_7_gram18_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram18_run64.bind (run row30129Orientation.signs 8 0xb584b564856286b165b154616451b180))).map Grid.toRows)
private def box30129_7_gram18_run96 : Option (Grid 12) := box30129_7_gram18_run96Rows.map Grid.ofRows
private theorem box30129_7_gram18_run96_eq : (box30129_7_gram18_run64.bind (run row30129Orientation.signs 8 0xb584b564856286b165b154616451b180)) = box30129_7_gram18_run96 := by decide +kernel

private theorem box30129_7_gram18_run : box30129_7_gram17_left.bind (run row30129Orientation.signs 104 0xb584b564856286b165b154616451b180612080b560b5b085b054b0628062b052805250b160a1a081508160546582b0628062615280526032508140815021321061baa6b864b8b1a6a6b586b5a1b521b5b2656582615280525081502131203210b2a8b1a6a6b586b5a1b581b521b5ba85a285b2656582865261528052312085ba21baa2b8b1a6a6b586b5a1b5ba8585ba61baa6b8ba85a285b265658286526152614285ba21ba64b842b8b2a8a6b586b5a1b5ba85a285b265658285ba86b5ba85b1946582865285bab5a8ba85b485b185) = box30129_7_gram18_run96 :=
  run_from_eq row30129Orientation.signs 32 72 0xb584b564856286b165b154616451b180612080b560b5b085b054b0628062b052805250b160a1a081508160546582b0628062615280526032508140815021321061baa6b864b8b1a6a6b586b5a1b521b5b2656582615280525081502131203210b2a8b1a6a6b586b5a1b581b521b5ba85a285b2656582865261528052312085ba21baa2b8b1a6a6b586b5a1b5ba8585ba61baa6b8ba85a285b265658286526152614285ba21ba64b842b8b2a8a6b586b5a1b5ba85a285b265658285ba86b5ba85b1946582865285bab5a8ba85b485b185 box30129_7_gram18_run0_eq (run_from_eq row30129Orientation.signs 32 40 0xb584b564856286b165b154616451b180612080b560b5b085b054b0628062b052805250b160a1a081508160546582b0628062615280526032508140815021321061baa6b864b8b1a6a6b586b5a1b521b5b2656582615280525081502131203210b2a8b1a6a6b586b5a1b581b521b5ba85a285b2656582865261528052312085ba21baa2b8b1a6a6b586b5a1b5ba8585ba box30129_7_gram18_run32_eq (run_from_eq row30129Orientation.signs 32 8 0xb584b564856286b165b154616451b180612080b560b5b085b054b0628062b052805250b160a1a081508160546582b0628062615280526032508140815021321061baa6b864b8b1a6a6b586b5a1b521b5 box30129_7_gram18_run64_eq (box30129_7_gram18_run96_eq)))

def box30129_7_gram18 : Tree 12 := .close 104 0xb584b564856286b165b154616451b180612080b560b5b085b054b0628062b052805250b160a1a081508160546582b0628062615280526032508140815021321061baa6b864b8b1a6a6b586b5a1b521b5b2656582615280525081502131203210b2a8b1a6a6b586b5a1b581b521b5ba85a285b2656582865261528052312085ba21baa2b8b1a6a6b586b5a1b5ba8585ba61baa6b8ba85a285b265658286526152614285ba21ba64b842b8b2a8a6b586b5a1b5ba85a285b265658285ba86b5ba85b1946582865285bab5a8ba85b485b185
private theorem box30129_7_gram18_checked : box30129_7_gram18.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box30129_7_gram18_run (by decide +kernel)

private theorem box30129_7_gram19_run : box30129_7_gram17_right.bind (run row30129Orientation.signs 0 0x0) = box30129_7_gram17_right :=
  run_from_zero row30129Orientation.signs 0 box30129_7_gram17_right

private def box30129_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram17_right 0 0 4 5 (93488898500248) false).map Grid.toRows)
private def box30129_7_gram19_left : Option (Grid 12) := box30129_7_gram19_leftRows.map Grid.ofRows
private theorem box30129_7_gram19_left_eq : splitChild? row30129Orientation.signs box30129_7_gram17_right 0 0 4 5 (93488898500248) false = box30129_7_gram19_left := by decide +kernel

private def box30129_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram17_right 0 0 4 5 (93488898500248) true).map Grid.toRows)
private def box30129_7_gram19_right : Option (Grid 12) := box30129_7_gram19_rightRows.map Grid.ofRows
private theorem box30129_7_gram19_right_eq : splitChild? row30129Orientation.signs box30129_7_gram17_right 0 0 4 5 (93488898500248) true = box30129_7_gram19_right := by decide +kernel

private def box30129_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram19_left.bind (run row30129Orientation.signs 20 0x86b5658286b56582865286b5658286b56582865286b5658286b5658286b565828652915465828652))).map Grid.toRows)
private def box30129_7_gram20_run0 : Option (Grid 12) := box30129_7_gram20_run0Rows.map Grid.ofRows
private theorem box30129_7_gram20_run0_eq : (box30129_7_gram19_left.bind (run row30129Orientation.signs 20 0x86b5658286b56582865286b5658286b56582865286b5658286b5658286b565828652915465828652)) = box30129_7_gram20_run0 := by decide +kernel

private theorem box30129_7_gram20_run : box30129_7_gram19_left.bind (run row30129Orientation.signs 20 0x86b5658286b56582865286b5658286b56582865286b5658286b5658286b565828652915465828652) = box30129_7_gram20_run0 :=
  box30129_7_gram20_run0_eq

private def box30129_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram20_run0 0 0 2 8 (-188305751699384) false).map Grid.toRows)
private def box30129_7_gram20_left : Option (Grid 12) := box30129_7_gram20_leftRows.map Grid.ofRows
private theorem box30129_7_gram20_left_eq : splitChild? row30129Orientation.signs box30129_7_gram20_run0 0 0 2 8 (-188305751699384) false = box30129_7_gram20_left := by decide +kernel

private def box30129_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram20_run0 0 0 2 8 (-188305751699384) true).map Grid.toRows)
private def box30129_7_gram20_right : Option (Grid 12) := box30129_7_gram20_rightRows.map Grid.ofRows
private theorem box30129_7_gram20_right_eq : splitChild? row30129Orientation.signs box30129_7_gram20_run0 0 0 2 8 (-188305751699384) true = box30129_7_gram20_right := by decide +kernel

private def box30129_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram20_left.bind (run row30129Orientation.signs 7 0x865265b86582856286b565828652))).map Grid.toRows)
private def box30129_7_gram21_run0 : Option (Grid 12) := box30129_7_gram21_run0Rows.map Grid.ofRows
private theorem box30129_7_gram21_run0_eq : (box30129_7_gram20_left.bind (run row30129Orientation.signs 7 0x865265b86582856286b565828652)) = box30129_7_gram21_run0 := by decide +kernel

private theorem box30129_7_gram21_run : box30129_7_gram20_left.bind (run row30129Orientation.signs 7 0x865265b86582856286b565828652) = box30129_7_gram21_run0 :=
  box30129_7_gram21_run0_eq

def box30129_7_gram21 : Tree 12 := .close 7 0x865265b86582856286b565828652
private theorem box30129_7_gram21_checked : box30129_7_gram21.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box30129_7_gram21_run (by decide +kernel)

private def box30129_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram20_right.bind (run row30129Orientation.signs 32 0x1065506460736582856240628652764270a160a150a14081a061645164b842b861b8b2a8b1a6b28686b572a57195a685a265a165b1948194986475647264a073607365828562a0628652615280527642ba81a3619651645150213170a6b864b8a2b842b861b8b2a898b6b1a6b28686b572a5ba85a685b465a265a165b194819498647564726471649854965421546073658285628652615296516451a6b864b8a2b842b8b2a8b28686b572a57195a685a285b46521947564765461546582856286526152645161ba64b842a8b1a686b5ba85a685a285b185a4657564a682658285628652615261424251a6b864b886b5648521946582865242b8b2a886b5a285b2656582))).map Grid.toRows)
private def box30129_7_gram22_run0 : Option (Grid 12) := box30129_7_gram22_run0Rows.map Grid.ofRows
private theorem box30129_7_gram22_run0_eq : (box30129_7_gram20_right.bind (run row30129Orientation.signs 32 0x1065506460736582856240628652764270a160a150a14081a061645164b842b861b8b2a8b1a6b28686b572a57195a685a265a165b1948194986475647264a073607365828562a0628652615280527642ba81a3619651645150213170a6b864b8a2b842b861b8b2a898b6b1a6b28686b572a5ba85a685b465a265a165b194819498647564726471649854965421546073658285628652615296516451a6b864b8a2b842b8b2a8b28686b572a57195a685a285b46521947564765461546582856286526152645161ba64b842a8b1a686b5ba85a685a285b185a4657564a682658285628652615261424251a6b864b886b5648521946582865242b8b2a886b5a285b2656582)) = box30129_7_gram22_run0 := by decide +kernel

private def box30129_7_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram22_run0.bind (run row30129Orientation.signs 32 0x1065506460736582856240628652764270a160a150a14081a061645164b842b861b8b2a8b1a6b28686b572a57195a685a265a165b1948194986475647264a073607365828562a0628652615280527642ba81a3619651645150213170a6b864b8a2b842b861b8b2a898b6b1a6b28686b572a5ba85a685b465a265a165b194819498647564726471649854965421546073658285628652615296516451a6b864b8a2b842b8b2a8b28686b572a57195a685a285b46521947564765461546582856286526152))).map Grid.toRows)
private def box30129_7_gram22_run32 : Option (Grid 12) := box30129_7_gram22_run32Rows.map Grid.ofRows
private theorem box30129_7_gram22_run32_eq : (box30129_7_gram22_run0.bind (run row30129Orientation.signs 32 0x1065506460736582856240628652764270a160a150a14081a061645164b842b861b8b2a8b1a6b28686b572a57195a685a265a165b1948194986475647264a073607365828562a0628652615280527642ba81a3619651645150213170a6b864b8a2b842b861b8b2a898b6b1a6b28686b572a5ba85a685b465a265a165b194819498647564726471649854965421546073658285628652615296516451a6b864b8a2b842b8b2a8b28686b572a57195a685a285b46521947564765461546582856286526152)) = box30129_7_gram22_run32 := by decide +kernel

private def box30129_7_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram22_run32.bind (run row30129Orientation.signs 32 0x1065506460736582856240628652764270a160a150a14081a061645164b842b861b8b2a8b1a6b28686b572a57195a685a265a165b1948194986475647264a073607365828562a0628652615280527642ba81a3619651645150213170a6b864b8a2b842b861b8b2a898b6b1a6b28686b572a5ba85a685b465a265a165b194819498647564))).map Grid.toRows)
private def box30129_7_gram22_run64 : Option (Grid 12) := box30129_7_gram22_run64Rows.map Grid.ofRows
private theorem box30129_7_gram22_run64_eq : (box30129_7_gram22_run32.bind (run row30129Orientation.signs 32 0x1065506460736582856240628652764270a160a150a14081a061645164b842b861b8b2a8b1a6b28686b572a57195a685a265a165b1948194986475647264a073607365828562a0628652615280527642ba81a3619651645150213170a6b864b8a2b842b861b8b2a898b6b1a6b28686b572a5ba85a685b465a265a165b194819498647564)) = box30129_7_gram22_run64 := by decide +kernel

private def box30129_7_gram22_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram22_run64.bind (run row30129Orientation.signs 32 0x1065506460736582856240628652764270a160a150a14081a061645164b842b861b8b2a8b1a6b28686b572a57195a685a265a165b1948194986475647264a07360736582))).map Grid.toRows)
private def box30129_7_gram22_run96 : Option (Grid 12) := box30129_7_gram22_run96Rows.map Grid.ofRows
private theorem box30129_7_gram22_run96_eq : (box30129_7_gram22_run64.bind (run row30129Orientation.signs 32 0x1065506460736582856240628652764270a160a150a14081a061645164b842b861b8b2a8b1a6b28686b572a57195a685a265a165b1948194986475647264a07360736582)) = box30129_7_gram22_run96 := by decide +kernel

private def box30129_7_gram22_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram22_run96.bind (run row30129Orientation.signs 2 0x10655064))).map Grid.toRows)
private def box30129_7_gram22_run128 : Option (Grid 12) := box30129_7_gram22_run128Rows.map Grid.ofRows
private theorem box30129_7_gram22_run128_eq : (box30129_7_gram22_run96.bind (run row30129Orientation.signs 2 0x10655064)) = box30129_7_gram22_run128 := by decide +kernel

private theorem box30129_7_gram22_run : box30129_7_gram20_right.bind (run row30129Orientation.signs 130 0x1065506460736582856240628652764270a160a150a14081a061645164b842b861b8b2a8b1a6b28686b572a57195a685a265a165b1948194986475647264a073607365828562a0628652615280527642ba81a3619651645150213170a6b864b8a2b842b861b8b2a898b6b1a6b28686b572a5ba85a685b465a265a165b194819498647564726471649854965421546073658285628652615296516451a6b864b8a2b842b8b2a8b28686b572a57195a685a285b46521947564765461546582856286526152645161ba64b842a8b1a686b5ba85a685a285b185a4657564a682658285628652615261424251a6b864b886b5648521946582865242b8b2a886b5a285b2656582) = box30129_7_gram22_run128 :=
  run_from_eq row30129Orientation.signs 32 98 0x1065506460736582856240628652764270a160a150a14081a061645164b842b861b8b2a8b1a6b28686b572a57195a685a265a165b1948194986475647264a073607365828562a0628652615280527642ba81a3619651645150213170a6b864b8a2b842b861b8b2a898b6b1a6b28686b572a5ba85a685b465a265a165b194819498647564726471649854965421546073658285628652615296516451a6b864b8a2b842b8b2a8b28686b572a57195a685a285b46521947564765461546582856286526152645161ba64b842a8b1a686b5ba85a685a285b185a4657564a682658285628652615261424251a6b864b886b5648521946582865242b8b2a886b5a285b2656582 box30129_7_gram22_run0_eq (run_from_eq row30129Orientation.signs 32 66 0x1065506460736582856240628652764270a160a150a14081a061645164b842b861b8b2a8b1a6b28686b572a57195a685a265a165b1948194986475647264a073607365828562a0628652615280527642ba81a3619651645150213170a6b864b8a2b842b861b8b2a898b6b1a6b28686b572a5ba85a685b465a265a165b194819498647564726471649854965421546073658285628652615296516451a6b864b8a2b842b8b2a8b28686b572a57195a685a285b46521947564765461546582856286526152 box30129_7_gram22_run32_eq (run_from_eq row30129Orientation.signs 32 34 0x1065506460736582856240628652764270a160a150a14081a061645164b842b861b8b2a8b1a6b28686b572a57195a685a265a165b1948194986475647264a073607365828562a0628652615280527642ba81a3619651645150213170a6b864b8a2b842b861b8b2a898b6b1a6b28686b572a5ba85a685b465a265a165b194819498647564 box30129_7_gram22_run64_eq (run_from_eq row30129Orientation.signs 32 2 0x1065506460736582856240628652764270a160a150a14081a061645164b842b861b8b2a8b1a6b28686b572a57195a685a265a165b1948194986475647264a07360736582 box30129_7_gram22_run96_eq (box30129_7_gram22_run128_eq))))

def box30129_7_gram22 : Tree 12 := .close 130 0x1065506460736582856240628652764270a160a150a14081a061645164b842b861b8b2a8b1a6b28686b572a57195a685a265a165b1948194986475647264a073607365828562a0628652615280527642ba81a3619651645150213170a6b864b8a2b842b861b8b2a898b6b1a6b28686b572a5ba85a685b465a265a165b194819498647564726471649854965421546073658285628652615296516451a6b864b8a2b842b8b2a8b28686b572a57195a685a285b46521947564765461546582856286526152645161ba64b842a8b1a686b5ba85a685a285b185a4657564a682658285628652615261424251a6b864b886b5648521946582865242b8b2a886b5a285b2656582
private theorem box30129_7_gram22_checked : box30129_7_gram22.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box30129_7_gram22_run (by decide +kernel)

def box30129_7_gram20 : Tree 12 := .split 20 0x86b5658286b56582865286b5658286b56582865286b5658286b5658286b565828652915465828652 2 8 (-188305751699384) box30129_7_gram21 box30129_7_gram22
private theorem box30129_7_gram20_checked : box30129_7_gram20.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram19_left = true :=
  Tree.checkToFrom_split_eq box30129_7_gram20_run box30129_7_gram20_left_eq box30129_7_gram20_right_eq box30129_7_gram21_checked box30129_7_gram22_checked

private def box30129_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram19_right.bind (run row30129Orientation.signs 5 0xb19465828652b4859154))).map Grid.toRows)
private def box30129_7_gram23_run0 : Option (Grid 12) := box30129_7_gram23_run0Rows.map Grid.ofRows
private theorem box30129_7_gram23_run0_eq : (box30129_7_gram19_right.bind (run row30129Orientation.signs 5 0xb19465828652b4859154)) = box30129_7_gram23_run0 := by decide +kernel

private theorem box30129_7_gram23_run : box30129_7_gram19_right.bind (run row30129Orientation.signs 5 0xb19465828652b4859154) = box30129_7_gram23_run0 :=
  box30129_7_gram23_run0_eq

private def box30129_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram23_run0 0 0 2 8 (-188305751699384) false).map Grid.toRows)
private def box30129_7_gram23_left : Option (Grid 12) := box30129_7_gram23_leftRows.map Grid.ofRows
private theorem box30129_7_gram23_left_eq : splitChild? row30129Orientation.signs box30129_7_gram23_run0 0 0 2 8 (-188305751699384) false = box30129_7_gram23_left := by decide +kernel

private def box30129_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram23_run0 0 0 2 8 (-188305751699384) true).map Grid.toRows)
private def box30129_7_gram23_right : Option (Grid 12) := box30129_7_gram23_rightRows.map Grid.ofRows
private theorem box30129_7_gram23_right_eq : splitChild? row30129Orientation.signs box30129_7_gram23_run0 0 0 2 8 (-188305751699384) true = box30129_7_gram23_right := by decide +kernel

private def box30129_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram23_left.bind (run row30129Orientation.signs 18 0x615261ba21ba65b861a8b28686b581b5ba85a685a68265828562a6b8a2b886b565828652))).map Grid.toRows)
private def box30129_7_gram24_run0 : Option (Grid 12) := box30129_7_gram24_run0Rows.map Grid.ofRows
private theorem box30129_7_gram24_run0_eq : (box30129_7_gram23_left.bind (run row30129Orientation.signs 18 0x615261ba21ba65b861a8b28686b581b5ba85a685a68265828562a6b8a2b886b565828652)) = box30129_7_gram24_run0 := by decide +kernel

private theorem box30129_7_gram24_run : box30129_7_gram23_left.bind (run row30129Orientation.signs 18 0x615261ba21ba65b861a8b28686b581b5ba85a685a68265828562a6b8a2b886b565828652) = box30129_7_gram24_run0 :=
  box30129_7_gram24_run0_eq

def box30129_7_gram24 : Tree 12 := .close 18 0x615261ba21ba65b861a8b28686b581b5ba85a685a68265828562a6b8a2b886b565828652
private theorem box30129_7_gram24_checked : box30129_7_gram24.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram23_left = true :=
  Tree.checkToFrom_close_eq box30129_7_gram24_run (by decide +kernel)

private def box30129_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram23_right.bind (run row30129Orientation.signs 29 0xb564b5615461b4516451654161ba64b8b1a686b5ba85a685b185a6826582615261424251a6b864b886b521946582865242b8b2a886b5b2656582))).map Grid.toRows)
private def box30129_7_gram25_run0 : Option (Grid 12) := box30129_7_gram25_run0Rows.map Grid.ofRows
private theorem box30129_7_gram25_run0_eq : (box30129_7_gram23_right.bind (run row30129Orientation.signs 29 0xb564b5615461b4516451654161ba64b8b1a686b5ba85a685b185a6826582615261424251a6b864b886b521946582865242b8b2a886b5b2656582)) = box30129_7_gram25_run0 := by decide +kernel

private theorem box30129_7_gram25_run : box30129_7_gram23_right.bind (run row30129Orientation.signs 29 0xb564b5615461b4516451654161ba64b8b1a686b5ba85a685b185a6826582615261424251a6b864b886b521946582865242b8b2a886b5b2656582) = box30129_7_gram25_run0 :=
  box30129_7_gram25_run0_eq

def box30129_7_gram25 : Tree 12 := .close 29 0xb564b5615461b4516451654161ba64b8b1a686b5ba85a685b185a6826582615261424251a6b864b886b521946582865242b8b2a886b5b2656582
private theorem box30129_7_gram25_checked : box30129_7_gram25.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box30129_7_gram25_run (by decide +kernel)

def box30129_7_gram23 : Tree 12 := .split 5 0xb19465828652b4859154 2 8 (-188305751699384) box30129_7_gram24 box30129_7_gram25
private theorem box30129_7_gram23_checked : box30129_7_gram23.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram19_right = true :=
  Tree.checkToFrom_split_eq box30129_7_gram23_run box30129_7_gram23_left_eq box30129_7_gram23_right_eq box30129_7_gram24_checked box30129_7_gram25_checked

def box30129_7_gram19 : Tree 12 := .split 0 0x0 4 5 (93488898500248) box30129_7_gram20 box30129_7_gram23
private theorem box30129_7_gram19_checked : box30129_7_gram19.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram17_right = true :=
  Tree.checkToFrom_split_eq box30129_7_gram19_run box30129_7_gram19_left_eq box30129_7_gram19_right_eq box30129_7_gram20_checked box30129_7_gram23_checked

def box30129_7_gram17 : Tree 12 := .split 0 0x0 5 8 (-111080699513691) box30129_7_gram18 box30129_7_gram19
private theorem box30129_7_gram17_checked : box30129_7_gram17.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box30129_7_gram17_run box30129_7_gram17_left_eq box30129_7_gram17_right_eq box30129_7_gram18_checked box30129_7_gram19_checked

private def box30129_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram16_right.bind (run row30129Orientation.signs 3 0x4251219442b8))).map Grid.toRows)
private def box30129_7_gram26_run0 : Option (Grid 12) := box30129_7_gram26_run0Rows.map Grid.ofRows
private theorem box30129_7_gram26_run0_eq : (box30129_7_gram16_right.bind (run row30129Orientation.signs 3 0x4251219442b8)) = box30129_7_gram26_run0 := by decide +kernel

private theorem box30129_7_gram26_run : box30129_7_gram16_right.bind (run row30129Orientation.signs 3 0x4251219442b8) = box30129_7_gram26_run0 :=
  box30129_7_gram26_run0_eq

private def box30129_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram26_run0 0 0 5 8 (-111080699513691) false).map Grid.toRows)
private def box30129_7_gram26_left : Option (Grid 12) := box30129_7_gram26_leftRows.map Grid.ofRows
private theorem box30129_7_gram26_left_eq : splitChild? row30129Orientation.signs box30129_7_gram26_run0 0 0 5 8 (-111080699513691) false = box30129_7_gram26_left := by decide +kernel

private def box30129_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram26_run0 0 0 5 8 (-111080699513691) true).map Grid.toRows)
private def box30129_7_gram26_right : Option (Grid 12) := box30129_7_gram26_rightRows.map Grid.ofRows
private theorem box30129_7_gram26_right_eq : splitChild? row30129Orientation.signs box30129_7_gram26_run0 0 0 5 8 (-111080699513691) true = box30129_7_gram26_right := by decide +kernel

private def box30129_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram26_left.bind (run row30129Orientation.signs 32 0x6073764260424071645170417450754071205074716370634062615260524052764250b13120321042b864b561b572a57195a285b265b065756472646582b0626052764250b1645172303120321085ba42b886b564b570636582b0626152b052764260326451b251502172303120321086b564b521b572a5ba85b26565823120321085ba61baa6b586b521b5ba85b2657654658261526142312085ba21ba86b564b5a1b5ba85a285b2656582425185ba64b886b5ba85b194219442b8b5a8b2a87598b485a285b185b2656582))).map Grid.toRows)
private def box30129_7_gram27_run0 : Option (Grid 12) := box30129_7_gram27_run0Rows.map Grid.ofRows
private theorem box30129_7_gram27_run0_eq : (box30129_7_gram26_left.bind (run row30129Orientation.signs 32 0x6073764260424071645170417450754071205074716370634062615260524052764250b13120321042b864b561b572a57195a285b265b065756472646582b0626052764250b1645172303120321085ba42b886b564b570636582b0626152b052764260326451b251502172303120321086b564b521b572a5ba85b26565823120321085ba61baa6b586b521b5ba85b2657654658261526142312085ba21ba86b564b5a1b5ba85a285b2656582425185ba64b886b5ba85b194219442b8b5a8b2a87598b485a285b185b2656582)) = box30129_7_gram27_run0 := by decide +kernel

private def box30129_7_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram27_run0.bind (run row30129Orientation.signs 32 0x6073764260424071645170417450754071205074716370634062615260524052764250b13120321042b864b561b572a57195a285b265b065756472646582b0626052764250b1645172303120321085ba42b886b564b570636582b0626152b052764260326451b251502172303120321086b564b521b572a5ba85b26565823120321085ba61baa6b586b521b5))).map Grid.toRows)
private def box30129_7_gram27_run32 : Option (Grid 12) := box30129_7_gram27_run32Rows.map Grid.ofRows
private theorem box30129_7_gram27_run32_eq : (box30129_7_gram27_run0.bind (run row30129Orientation.signs 32 0x6073764260424071645170417450754071205074716370634062615260524052764250b13120321042b864b561b572a57195a285b265b065756472646582b0626052764250b1645172303120321085ba42b886b564b570636582b0626152b052764260326451b251502172303120321086b564b521b572a5ba85b26565823120321085ba61baa6b586b521b5)) = box30129_7_gram27_run32 := by decide +kernel

private def box30129_7_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram27_run32.bind (run row30129Orientation.signs 32 0x6073764260424071645170417450754071205074716370634062615260524052764250b13120321042b864b561b572a57195a285b265b065756472646582b0626052764250b1645172303120))).map Grid.toRows)
private def box30129_7_gram27_run64 : Option (Grid 12) := box30129_7_gram27_run64Rows.map Grid.ofRows
private theorem box30129_7_gram27_run64_eq : (box30129_7_gram27_run32.bind (run row30129Orientation.signs 32 0x6073764260424071645170417450754071205074716370634062615260524052764250b13120321042b864b561b572a57195a285b265b065756472646582b0626052764250b1645172303120)) = box30129_7_gram27_run64 := by decide +kernel

private def box30129_7_gram27_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram27_run64.bind (run row30129Orientation.signs 6 0x607376426042407164517041))).map Grid.toRows)
private def box30129_7_gram27_run96 : Option (Grid 12) := box30129_7_gram27_run96Rows.map Grid.ofRows
private theorem box30129_7_gram27_run96_eq : (box30129_7_gram27_run64.bind (run row30129Orientation.signs 6 0x607376426042407164517041)) = box30129_7_gram27_run96 := by decide +kernel

private theorem box30129_7_gram27_run : box30129_7_gram26_left.bind (run row30129Orientation.signs 102 0x6073764260424071645170417450754071205074716370634062615260524052764250b13120321042b864b561b572a57195a285b265b065756472646582b0626052764250b1645172303120321085ba42b886b564b570636582b0626152b052764260326451b251502172303120321086b564b521b572a5ba85b26565823120321085ba61baa6b586b521b5ba85b2657654658261526142312085ba21ba86b564b5a1b5ba85a285b2656582425185ba64b886b5ba85b194219442b8b5a8b2a87598b485a285b185b2656582) = box30129_7_gram27_run96 :=
  run_from_eq row30129Orientation.signs 32 70 0x6073764260424071645170417450754071205074716370634062615260524052764250b13120321042b864b561b572a57195a285b265b065756472646582b0626052764250b1645172303120321085ba42b886b564b570636582b0626152b052764260326451b251502172303120321086b564b521b572a5ba85b26565823120321085ba61baa6b586b521b5ba85b2657654658261526142312085ba21ba86b564b5a1b5ba85a285b2656582425185ba64b886b5ba85b194219442b8b5a8b2a87598b485a285b185b2656582 box30129_7_gram27_run0_eq (run_from_eq row30129Orientation.signs 32 38 0x6073764260424071645170417450754071205074716370634062615260524052764250b13120321042b864b561b572a57195a285b265b065756472646582b0626052764250b1645172303120321085ba42b886b564b570636582b0626152b052764260326451b251502172303120321086b564b521b572a5ba85b26565823120321085ba61baa6b586b521b5 box30129_7_gram27_run32_eq (run_from_eq row30129Orientation.signs 32 6 0x6073764260424071645170417450754071205074716370634062615260524052764250b13120321042b864b561b572a57195a285b265b065756472646582b0626052764250b1645172303120 box30129_7_gram27_run64_eq (box30129_7_gram27_run96_eq)))

def box30129_7_gram27 : Tree 12 := .close 102 0x6073764260424071645170417450754071205074716370634062615260524052764250b13120321042b864b561b572a57195a285b265b065756472646582b0626052764250b1645172303120321085ba42b886b564b570636582b0626152b052764260326451b251502172303120321086b564b521b572a5ba85b26565823120321085ba61baa6b586b521b5ba85b2657654658261526142312085ba21ba86b564b5a1b5ba85a285b2656582425185ba64b886b5ba85b194219442b8b5a8b2a87598b485a285b185b2656582
private theorem box30129_7_gram27_checked : box30129_7_gram27.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box30129_7_gram27_run (by decide +kernel)

private def box30129_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram26_right.bind (run row30129Orientation.signs 9 0x219464b842b8ba85b285b185b26565828652))).map Grid.toRows)
private def box30129_7_gram28_run0 : Option (Grid 12) := box30129_7_gram28_run0Rows.map Grid.ofRows
private theorem box30129_7_gram28_run0_eq : (box30129_7_gram26_right.bind (run row30129Orientation.signs 9 0x219464b842b8ba85b285b185b26565828652)) = box30129_7_gram28_run0 := by decide +kernel

private theorem box30129_7_gram28_run : box30129_7_gram26_right.bind (run row30129Orientation.signs 9 0x219464b842b8ba85b285b185b26565828652) = box30129_7_gram28_run0 :=
  box30129_7_gram28_run0_eq

private def box30129_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram28_run0 0 0 4 5 (93488898500248) false).map Grid.toRows)
private def box30129_7_gram28_left : Option (Grid 12) := box30129_7_gram28_leftRows.map Grid.ofRows
private theorem box30129_7_gram28_left_eq : splitChild? row30129Orientation.signs box30129_7_gram28_run0 0 0 4 5 (93488898500248) false = box30129_7_gram28_left := by decide +kernel

private def box30129_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram28_run0 0 0 4 5 (93488898500248) true).map Grid.toRows)
private def box30129_7_gram28_right : Option (Grid 12) := box30129_7_gram28_rightRows.map Grid.ofRows
private theorem box30129_7_gram28_right_eq : splitChild? row30129Orientation.signs box30129_7_gram28_run0 0 0 4 5 (93488898500248) true = box30129_7_gram28_right := by decide +kernel

private def box30129_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram28_left.bind (run row30129Orientation.signs 11 0x86b5658286b56582312086b521547594219491544251))).map Grid.toRows)
private def box30129_7_gram29_run0 : Option (Grid 12) := box30129_7_gram29_run0Rows.map Grid.ofRows
private theorem box30129_7_gram29_run0_eq : (box30129_7_gram28_left.bind (run row30129Orientation.signs 11 0x86b5658286b56582312086b521547594219491544251)) = box30129_7_gram29_run0 := by decide +kernel

private theorem box30129_7_gram29_run : box30129_7_gram28_left.bind (run row30129Orientation.signs 11 0x86b5658286b56582312086b521547594219491544251) = box30129_7_gram29_run0 :=
  box30129_7_gram29_run0_eq

private def box30129_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram29_run0 0 0 2 8 (-151430514310198) false).map Grid.toRows)
private def box30129_7_gram29_left : Option (Grid 12) := box30129_7_gram29_leftRows.map Grid.ofRows
private theorem box30129_7_gram29_left_eq : splitChild? row30129Orientation.signs box30129_7_gram29_run0 0 0 2 8 (-151430514310198) false = box30129_7_gram29_left := by decide +kernel

private def box30129_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram29_run0 0 0 2 8 (-151430514310198) true).map Grid.toRows)
private def box30129_7_gram29_right : Option (Grid 12) := box30129_7_gram29_rightRows.map Grid.ofRows
private theorem box30129_7_gram29_right_eq : splitChild? row30129Orientation.signs box30129_7_gram29_run0 0 0 2 8 (-151430514310198) true = box30129_7_gram29_right := by decide +kernel

private def box30129_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram29_left.bind (run row30129Orientation.signs 32 0x721072a5719570857564716461547163706380628052605250616451502131206154215460736582615276426032321064b842b886b587a572a57195b465b26575647264645161bab1a676542154a682658261526142a6b864b842b8b2a886b572a5a28565828652))).map Grid.toRows)
private def box30129_7_gram30_run0 : Option (Grid 12) := box30129_7_gram30_run0Rows.map Grid.ofRows
private theorem box30129_7_gram30_run0_eq : (box30129_7_gram29_left.bind (run row30129Orientation.signs 32 0x721072a5719570857564716461547163706380628052605250616451502131206154215460736582615276426032321064b842b886b587a572a57195b465b26575647264645161bab1a676542154a682658261526142a6b864b842b8b2a886b572a5a28565828652)) = box30129_7_gram30_run0 := by decide +kernel

private def box30129_7_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram30_run0.bind (run row30129Orientation.signs 20 0x721072a5719570857564716461547163706380628052605250616451502131206154215460736582))).map Grid.toRows)
private def box30129_7_gram30_run32 : Option (Grid 12) := box30129_7_gram30_run32Rows.map Grid.ofRows
private theorem box30129_7_gram30_run32_eq : (box30129_7_gram30_run0.bind (run row30129Orientation.signs 20 0x721072a5719570857564716461547163706380628052605250616451502131206154215460736582)) = box30129_7_gram30_run32 := by decide +kernel

private theorem box30129_7_gram30_run : box30129_7_gram29_left.bind (run row30129Orientation.signs 52 0x721072a5719570857564716461547163706380628052605250616451502131206154215460736582615276426032321064b842b886b587a572a57195b465b26575647264645161bab1a676542154a682658261526142a6b864b842b8b2a886b572a5a28565828652) = box30129_7_gram30_run32 :=
  run_from_eq row30129Orientation.signs 32 20 0x721072a5719570857564716461547163706380628052605250616451502131206154215460736582615276426032321064b842b886b587a572a57195b465b26575647264645161bab1a676542154a682658261526142a6b864b842b8b2a886b572a5a28565828652 box30129_7_gram30_run0_eq (box30129_7_gram30_run32_eq)

def box30129_7_gram30 : Tree 12 := .close 52 0x721072a5719570857564716461547163706380628052605250616451502131206154215460736582615276426032321064b842b886b587a572a57195b465b26575647264645161bab1a676542154a682658261526142a6b864b842b8b2a886b572a5a28565828652
private theorem box30129_7_gram30_checked : box30129_7_gram30.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram29_left = true :=
  Tree.checkToFrom_close_eq box30129_7_gram30_run (by decide +kernel)

private def box30129_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram29_right.bind (run row30129Orientation.signs 32 0x217071207210719521949254705470634062605240527642754250417230321064b564857254706365824062605250213120321042b886b564b56485b265b29476542154658242b8b2a886b564b572a56485a285b2656582))).map Grid.toRows)
private def box30129_7_gram31_run0 : Option (Grid 12) := box30129_7_gram31_run0Rows.map Grid.ofRows
private theorem box30129_7_gram31_run0_eq : (box30129_7_gram29_right.bind (run row30129Orientation.signs 32 0x217071207210719521949254705470634062605240527642754250417230321064b564857254706365824062605250213120321042b886b564b56485b265b29476542154658242b8b2a886b564b572a56485a285b2656582)) = box30129_7_gram31_run0 := by decide +kernel

private def box30129_7_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram31_run0.bind (run row30129Orientation.signs 12 0x217071207210719521949254705470634062605240527642))).map Grid.toRows)
private def box30129_7_gram31_run32 : Option (Grid 12) := box30129_7_gram31_run32Rows.map Grid.ofRows
private theorem box30129_7_gram31_run32_eq : (box30129_7_gram31_run0.bind (run row30129Orientation.signs 12 0x217071207210719521949254705470634062605240527642)) = box30129_7_gram31_run32 := by decide +kernel

private theorem box30129_7_gram31_run : box30129_7_gram29_right.bind (run row30129Orientation.signs 44 0x217071207210719521949254705470634062605240527642754250417230321064b564857254706365824062605250213120321042b886b564b56485b265b29476542154658242b8b2a886b564b572a56485a285b2656582) = box30129_7_gram31_run32 :=
  run_from_eq row30129Orientation.signs 32 12 0x217071207210719521949254705470634062605240527642754250417230321064b564857254706365824062605250213120321042b886b564b56485b265b29476542154658242b8b2a886b564b572a56485a285b2656582 box30129_7_gram31_run0_eq (box30129_7_gram31_run32_eq)

def box30129_7_gram31 : Tree 12 := .close 44 0x217071207210719521949254705470634062605240527642754250417230321064b564857254706365824062605250213120321042b886b564b56485b265b29476542154658242b8b2a886b564b572a56485a285b2656582
private theorem box30129_7_gram31_checked : box30129_7_gram31.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram29_right = true :=
  Tree.checkToFrom_close_eq box30129_7_gram31_run (by decide +kernel)

def box30129_7_gram29 : Tree 12 := .split 11 0x86b5658286b56582312086b521547594219491544251 2 8 (-151430514310198) box30129_7_gram30 box30129_7_gram31
private theorem box30129_7_gram29_checked : box30129_7_gram29.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram28_left = true :=
  Tree.checkToFrom_split_eq box30129_7_gram29_run box30129_7_gram29_left_eq box30129_7_gram29_right_eq box30129_7_gram30_checked box30129_7_gram31_checked

private def box30129_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram28_right.bind (run row30129Orientation.signs 23 0x42b886b5b265b294658242b886b5b265b294658242b886b5b265b294658242b886b581b5b294b194b48591544251))).map Grid.toRows)
private def box30129_7_gram32_run0 : Option (Grid 12) := box30129_7_gram32_run0Rows.map Grid.ofRows
private theorem box30129_7_gram32_run0_eq : (box30129_7_gram28_right.bind (run row30129Orientation.signs 23 0x42b886b5b265b294658242b886b5b265b294658242b886b5b265b294658242b886b581b5b294b194b48591544251)) = box30129_7_gram32_run0 := by decide +kernel

private theorem box30129_7_gram32_run : box30129_7_gram28_right.bind (run row30129Orientation.signs 23 0x42b886b5b265b294658242b886b5b265b294658242b886b5b265b294658242b886b581b5b294b194b48591544251) = box30129_7_gram32_run0 :=
  box30129_7_gram32_run0_eq

private def box30129_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram32_run0 0 0 2 8 (-151430514310198) false).map Grid.toRows)
private def box30129_7_gram32_left : Option (Grid 12) := box30129_7_gram32_leftRows.map Grid.ofRows
private theorem box30129_7_gram32_left_eq : splitChild? row30129Orientation.signs box30129_7_gram32_run0 0 0 2 8 (-151430514310198) false = box30129_7_gram32_left := by decide +kernel

private def box30129_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram32_run0 0 0 2 8 (-151430514310198) true).map Grid.toRows)
private def box30129_7_gram32_right : Option (Grid 12) := box30129_7_gram32_rightRows.map Grid.ofRows
private theorem box30129_7_gram32_right_eq : splitChild? row30129Orientation.signs box30129_7_gram32_run0 0 0 2 8 (-151430514310198) true = box30129_7_gram32_right := by decide +kernel

private def box30129_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram32_left.bind (run row30129Orientation.signs 22 0x61b881b686b561b5b165816461546152645161b8b1a6a682658261526142a6b864b886b5a285219465828652))).map Grid.toRows)
private def box30129_7_gram33_run0 : Option (Grid 12) := box30129_7_gram33_run0Rows.map Grid.ofRows
private theorem box30129_7_gram33_run0_eq : (box30129_7_gram32_left.bind (run row30129Orientation.signs 22 0x61b881b686b561b5b165816461546152645161b8b1a6a682658261526142a6b864b886b5a285219465828652)) = box30129_7_gram33_run0 := by decide +kernel

private theorem box30129_7_gram33_run : box30129_7_gram32_left.bind (run row30129Orientation.signs 22 0x61b881b686b561b5b165816461546152645161b8b1a6a682658261526142a6b864b886b5a285219465828652) = box30129_7_gram33_run0 :=
  box30129_7_gram33_run0_eq

def box30129_7_gram33 : Tree 12 := .close 22 0x61b881b686b561b5b165816461546152645161b8b1a6a682658261526142a6b864b886b5a285219465828652
private theorem box30129_7_gram33_checked : box30129_7_gram33.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram32_left = true :=
  Tree.checkToFrom_close_eq box30129_7_gram33_run (by decide +kernel)

private def box30129_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram32_right.bind (run row30129Orientation.signs 19 0x50425041406260524051502142b864b56485b265b2942194658242b886b5b265b29465825042))).map Grid.toRows)
private def box30129_7_gram34_run0 : Option (Grid 12) := box30129_7_gram34_run0Rows.map Grid.ofRows
private theorem box30129_7_gram34_run0_eq : (box30129_7_gram32_right.bind (run row30129Orientation.signs 19 0x50425041406260524051502142b864b56485b265b2942194658242b886b5b265b29465825042)) = box30129_7_gram34_run0 := by decide +kernel

private theorem box30129_7_gram34_run : box30129_7_gram32_right.bind (run row30129Orientation.signs 19 0x50425041406260524051502142b864b56485b265b2942194658242b886b5b265b29465825042) = box30129_7_gram34_run0 :=
  box30129_7_gram34_run0_eq

def box30129_7_gram34 : Tree 12 := .close 19 0x50425041406260524051502142b864b56485b265b2942194658242b886b5b265b29465825042
private theorem box30129_7_gram34_checked : box30129_7_gram34.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram32_right = true :=
  Tree.checkToFrom_close_eq box30129_7_gram34_run (by decide +kernel)

def box30129_7_gram32 : Tree 12 := .split 23 0x42b886b5b265b294658242b886b5b265b294658242b886b5b265b294658242b886b581b5b294b194b48591544251 2 8 (-151430514310198) box30129_7_gram33 box30129_7_gram34
private theorem box30129_7_gram32_checked : box30129_7_gram32.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram28_right = true :=
  Tree.checkToFrom_split_eq box30129_7_gram32_run box30129_7_gram32_left_eq box30129_7_gram32_right_eq box30129_7_gram33_checked box30129_7_gram34_checked

def box30129_7_gram28 : Tree 12 := .split 9 0x219464b842b8ba85b285b185b26565828652 4 5 (93488898500248) box30129_7_gram29 box30129_7_gram32
private theorem box30129_7_gram28_checked : box30129_7_gram28.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram26_right = true :=
  Tree.checkToFrom_split_eq box30129_7_gram28_run box30129_7_gram28_left_eq box30129_7_gram28_right_eq box30129_7_gram29_checked box30129_7_gram32_checked

def box30129_7_gram26 : Tree 12 := .split 3 0x4251219442b8 5 8 (-111080699513691) box30129_7_gram27 box30129_7_gram28
private theorem box30129_7_gram26_checked : box30129_7_gram26.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram16_right = true :=
  Tree.checkToFrom_split_eq box30129_7_gram26_run box30129_7_gram26_left_eq box30129_7_gram26_right_eq box30129_7_gram27_checked box30129_7_gram28_checked

def box30129_7_gram16 : Tree 12 := .split 3 0xb194b4859154 2 8 (-169868133004791) box30129_7_gram17 box30129_7_gram26
theorem box30129_7_gram16_checked : box30129_7_gram16.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box30129_7_gram16_run box30129_7_gram16_left_eq box30129_7_gram16_right_eq box30129_7_gram17_checked box30129_7_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
