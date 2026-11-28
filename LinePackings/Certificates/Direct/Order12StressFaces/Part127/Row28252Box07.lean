module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28252Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28252Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28252 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28252_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28252Pattern row28252Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box28252_7_start : Option (Grid 12) := box28252_7_startRows.map Grid.ofRows
private theorem box28252_7_start_eq : (some (angleStart row28252Pattern row28252Cuts (208590549928640, 208959985835573))) = box28252_7_start := by decide +kernel

private def box28252_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_7_start.bind (run row28252Orientation.signs 28 0x4280ba908290a480a380218021306198b098a098b7849784718486b364b3a1936193b483b183b083814390438043a0919531903171408230))).map Grid.toRows)
private def box28252_7_gram0_run0 : Option (Grid 12) := box28252_7_gram0_run0Rows.map Grid.ofRows
private theorem box28252_7_gram0_run0_eq : (box28252_7_start.bind (run row28252Orientation.signs 28 0x4280ba908290a480a380218021306198b098a098b7849784718486b364b3a1936193b483b183b083814390438043a0919531903171408230)) = box28252_7_gram0_run0 := by decide +kernel

private theorem box28252_7_gram0_run : box28252_7_start.bind (run row28252Orientation.signs 28 0x4280ba908290a480a380218021306198b098a098b7849784718486b364b3a1936193b483b183b083814390438043a0919531903171408230) = box28252_7_gram0_run0 :=
  box28252_7_gram0_run0_eq

private def box28252_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_7_gram0_run0 0 0 5 6 (147863066302750) false).map Grid.toRows)
private def box28252_7_gram0_left : Option (Grid 12) := box28252_7_gram0_leftRows.map Grid.ofRows
private theorem box28252_7_gram0_left_eq : splitChild? row28252Orientation.signs box28252_7_gram0_run0 0 0 5 6 (147863066302750) false = box28252_7_gram0_left := by decide +kernel

private def box28252_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_7_gram0_run0 0 0 5 6 (147863066302750) true).map Grid.toRows)
private def box28252_7_gram0_right : Option (Grid 12) := box28252_7_gram0_rightRows.map Grid.ofRows
private theorem box28252_7_gram0_right_eq : splitChild? row28252Orientation.signs box28252_7_gram0_run0 0 0 5 6 (147863066302750) true = box28252_7_gram0_right := by decide +kernel

private def box28252_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_7_gram0_left.bind (run row28252Orientation.signs 4 0xb7637653a6b565b3))).map Grid.toRows)
private def box28252_7_gram1_run0 : Option (Grid 12) := box28252_7_gram1_run0Rows.map Grid.ofRows
private theorem box28252_7_gram1_run0_eq : (box28252_7_gram0_left.bind (run row28252Orientation.signs 4 0xb7637653a6b565b3)) = box28252_7_gram1_run0 := by decide +kernel

private theorem box28252_7_gram1_run : box28252_7_gram0_left.bind (run row28252Orientation.signs 4 0xb7637653a6b565b3) = box28252_7_gram1_run0 :=
  box28252_7_gram1_run0_eq

private def box28252_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_7_gram1_run0 0 0 6 10 (5478255411121) false).map Grid.toRows)
private def box28252_7_gram1_left : Option (Grid 12) := box28252_7_gram1_leftRows.map Grid.ofRows
private theorem box28252_7_gram1_left_eq : splitChild? row28252Orientation.signs box28252_7_gram1_run0 0 0 6 10 (5478255411121) false = box28252_7_gram1_left := by decide +kernel

private def box28252_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_7_gram1_run0 0 0 6 10 (5478255411121) true).map Grid.toRows)
private def box28252_7_gram1_right : Option (Grid 12) := box28252_7_gram1_rightRows.map Grid.ofRows
private theorem box28252_7_gram1_right_eq : splitChild? row28252Orientation.signs box28252_7_gram1_run0 0 0 6 10 (5478255411121) true = box28252_7_gram1_right := by decide +kernel

private def box28252_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_7_gram1_left.bind (run row28252Orientation.signs 1 0x5261))).map Grid.toRows)
private def box28252_7_gram2_run0 : Option (Grid 12) := box28252_7_gram2_run0Rows.map Grid.ofRows
private theorem box28252_7_gram2_run0_eq : (box28252_7_gram1_left.bind (run row28252Orientation.signs 1 0x5261)) = box28252_7_gram2_run0 := by decide +kernel

private theorem box28252_7_gram2_run : box28252_7_gram1_left.bind (run row28252Orientation.signs 1 0x5261) = box28252_7_gram2_run0 :=
  box28252_7_gram2_run0_eq

private def box28252_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_7_gram2_run0 0 0 2 5 (-35308272541114) false).map Grid.toRows)
private def box28252_7_gram2_left : Option (Grid 12) := box28252_7_gram2_leftRows.map Grid.ofRows
private theorem box28252_7_gram2_left_eq : splitChild? row28252Orientation.signs box28252_7_gram2_run0 0 0 2 5 (-35308272541114) false = box28252_7_gram2_left := by decide +kernel

private def box28252_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_7_gram2_run0 0 0 2 5 (-35308272541114) true).map Grid.toRows)
private def box28252_7_gram2_right : Option (Grid 12) := box28252_7_gram2_rightRows.map Grid.ofRows
private theorem box28252_7_gram2_right_eq : splitChild? row28252Orientation.signs box28252_7_gram2_run0 0 0 2 5 (-35308272541114) true = box28252_7_gram2_right := by decide +kernel

private def box28252_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_7_gram2_left.bind (run row28252Orientation.signs 1 0x5021))).map Grid.toRows)
private def box28252_7_gram3_run0 : Option (Grid 12) := box28252_7_gram3_run0Rows.map Grid.ofRows
private theorem box28252_7_gram3_run0_eq : (box28252_7_gram2_left.bind (run row28252Orientation.signs 1 0x5021)) = box28252_7_gram3_run0 := by decide +kernel

private theorem box28252_7_gram3_run : box28252_7_gram2_left.bind (run row28252Orientation.signs 1 0x5021) = box28252_7_gram3_run0 :=
  box28252_7_gram3_run0_eq

private def box28252_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_7_gram3_run0 0 0 7 11 (-46459335719261) false).map Grid.toRows)
private def box28252_7_gram3_left : Option (Grid 12) := box28252_7_gram3_leftRows.map Grid.ofRows
private theorem box28252_7_gram3_left_eq : splitChild? row28252Orientation.signs box28252_7_gram3_run0 0 0 7 11 (-46459335719261) false = box28252_7_gram3_left := by decide +kernel

private def box28252_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_7_gram3_run0 0 0 7 11 (-46459335719261) true).map Grid.toRows)
private def box28252_7_gram3_right : Option (Grid 12) := box28252_7_gram3_rightRows.map Grid.ofRows
private theorem box28252_7_gram3_right_eq : splitChild? row28252Orientation.signs box28252_7_gram3_run0 0 0 7 11 (-46459335719261) true = box28252_7_gram3_right := by decide +kernel

private def box28252_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_7_gram3_left.bind (run row28252Orientation.signs 32 0xa671762061a9a1956195609570949784718465b36053706297a187a15091a9819541534154a7a695a1956095718475b3b7535091a98195415341a48054a787a5a195a095509195418541a48054a7a09576b375b3b7539541504154a7b7a575b3756376b3))).map Grid.toRows)
private def box28252_7_gram4_run0 : Option (Grid 12) := box28252_7_gram4_run0Rows.map Grid.ofRows
private theorem box28252_7_gram4_run0_eq : (box28252_7_gram3_left.bind (run row28252Orientation.signs 32 0xa671762061a9a1956195609570949784718465b36053706297a187a15091a9819541534154a7a695a1956095718475b3b7535091a98195415341a48054a787a5a195a095509195418541a48054a7a09576b375b3b7539541504154a7b7a575b3756376b3)) = box28252_7_gram4_run0 := by decide +kernel

private def box28252_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_7_gram4_run0.bind (run row28252Orientation.signs 18 0xa671762061a9a1956195609570949784718465b36053706297a187a15091a98195415341))).map Grid.toRows)
private def box28252_7_gram4_run32 : Option (Grid 12) := box28252_7_gram4_run32Rows.map Grid.ofRows
private theorem box28252_7_gram4_run32_eq : (box28252_7_gram4_run0.bind (run row28252Orientation.signs 18 0xa671762061a9a1956195609570949784718465b36053706297a187a15091a98195415341)) = box28252_7_gram4_run32 := by decide +kernel

private theorem box28252_7_gram4_run : box28252_7_gram3_left.bind (run row28252Orientation.signs 50 0xa671762061a9a1956195609570949784718465b36053706297a187a15091a9819541534154a7a695a1956095718475b3b7535091a98195415341a48054a787a5a195a095509195418541a48054a7a09576b375b3b7539541504154a7b7a575b3756376b3) = box28252_7_gram4_run32 :=
  run_from_eq row28252Orientation.signs 32 18 0xa671762061a9a1956195609570949784718465b36053706297a187a15091a9819541534154a7a695a1956095718475b3b7535091a98195415341a48054a787a5a195a095509195418541a48054a7a09576b375b3b7539541504154a7b7a575b3756376b3 box28252_7_gram4_run0_eq (box28252_7_gram4_run32_eq)

def box28252_7_gram4 : Tree 12 := .close 50 0xa671762061a9a1956195609570949784718465b36053706297a187a15091a9819541534154a7a695a1956095718475b3b7535091a98195415341a48054a787a5a195a095509195418541a48054a7a09576b375b3b7539541504154a7b7a575b3756376b3
private theorem box28252_7_gram4_checked : box28252_7_gram4.checkToFrom row28252Orientation.signs (fun _ => false) box28252_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box28252_7_gram4_run (by decide +kernel)

private def box28252_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_7_gram3_right.bind (run row28252Orientation.signs 23 0x71a57184a17475b3719387a187a0b7907190a480974071a47062a491a091b098a1b560946472ba81b19876b3b973))).map Grid.toRows)
private def box28252_7_gram5_run0 : Option (Grid 12) := box28252_7_gram5_run0Rows.map Grid.ofRows
private theorem box28252_7_gram5_run0_eq : (box28252_7_gram3_right.bind (run row28252Orientation.signs 23 0x71a57184a17475b3719387a187a0b7907190a480974071a47062a491a091b098a1b560946472ba81b19876b3b973)) = box28252_7_gram5_run0 := by decide +kernel

private theorem box28252_7_gram5_run : box28252_7_gram3_right.bind (run row28252Orientation.signs 23 0x71a57184a17475b3719387a187a0b7907190a480974071a47062a491a091b098a1b560946472ba81b19876b3b973) = box28252_7_gram5_run0 :=
  box28252_7_gram5_run0_eq

def box28252_7_gram5 : Tree 12 := .close 23 0x71a57184a17475b3719387a187a0b7907190a480974071a47062a491a091b098a1b560946472ba81b19876b3b973
private theorem box28252_7_gram5_checked : box28252_7_gram5.checkToFrom row28252Orientation.signs (fun _ => false) box28252_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box28252_7_gram5_run (by decide +kernel)

def box28252_7_gram3 : Tree 12 := .split 1 0x5021 7 11 (-46459335719261) box28252_7_gram4 box28252_7_gram5
private theorem box28252_7_gram3_checked : box28252_7_gram3.checkToFrom row28252Orientation.signs (fun _ => false) box28252_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box28252_7_gram3_run box28252_7_gram3_left_eq box28252_7_gram3_right_eq box28252_7_gram4_checked box28252_7_gram5_checked

private def box28252_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_7_gram2_right.bind (run row28252Orientation.signs 23 0xb521b29021808240b198b09842a7b98682b4b284b4828691a2918291926161525261928042802180823032656152))).map Grid.toRows)
private def box28252_7_gram6_run0 : Option (Grid 12) := box28252_7_gram6_run0Rows.map Grid.ofRows
private theorem box28252_7_gram6_run0_eq : (box28252_7_gram2_right.bind (run row28252Orientation.signs 23 0xb521b29021808240b198b09842a7b98682b4b284b4828691a2918291926161525261928042802180823032656152)) = box28252_7_gram6_run0 := by decide +kernel

private theorem box28252_7_gram6_run : box28252_7_gram2_right.bind (run row28252Orientation.signs 23 0xb521b29021808240b198b09842a7b98682b4b284b4828691a2918291926161525261928042802180823032656152) = box28252_7_gram6_run0 :=
  box28252_7_gram6_run0_eq

def box28252_7_gram6 : Tree 12 := .close 23 0xb521b29021808240b198b09842a7b98682b4b284b4828691a2918291926161525261928042802180823032656152
private theorem box28252_7_gram6_checked : box28252_7_gram6.checkToFrom row28252Orientation.signs (fun _ => false) box28252_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box28252_7_gram6_run (by decide +kernel)

def box28252_7_gram2 : Tree 12 := .split 1 0x5261 2 5 (-35308272541114) box28252_7_gram3 box28252_7_gram6
private theorem box28252_7_gram2_checked : box28252_7_gram2.checkToFrom row28252Orientation.signs (fun _ => false) box28252_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box28252_7_gram2_run box28252_7_gram2_left_eq box28252_7_gram2_right_eq box28252_7_gram3_checked box28252_7_gram6_checked

private def box28252_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_7_gram1_right.bind (run row28252Orientation.signs 32 0x87a171808720a1b5709497847184ba6397a187a1a391a981a65161a9b198a1b57184ba6387a1a391a981a6518741b98061a9b0a8b198a1b571a4ba63a981b980b0a8b198a1b5a384ba63b980a480a380b0a8b198a091b980b0a8a1b5ba63))).map Grid.toRows)
private def box28252_7_gram7_run0 : Option (Grid 12) := box28252_7_gram7_run0Rows.map Grid.ofRows
private theorem box28252_7_gram7_run0_eq : (box28252_7_gram1_right.bind (run row28252Orientation.signs 32 0x87a171808720a1b5709497847184ba6397a187a1a391a981a65161a9b198a1b57184ba6387a1a391a981a6518741b98061a9b0a8b198a1b571a4ba63a981b980b0a8b198a1b5a384ba63b980a480a380b0a8b198a091b980b0a8a1b5ba63)) = box28252_7_gram7_run0 := by decide +kernel

private def box28252_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_7_gram7_run0.bind (run row28252Orientation.signs 15 0x87a171808720a1b5709497847184ba6397a187a1a391a981a65161a9b198))).map Grid.toRows)
private def box28252_7_gram7_run32 : Option (Grid 12) := box28252_7_gram7_run32Rows.map Grid.ofRows
private theorem box28252_7_gram7_run32_eq : (box28252_7_gram7_run0.bind (run row28252Orientation.signs 15 0x87a171808720a1b5709497847184ba6397a187a1a391a981a65161a9b198)) = box28252_7_gram7_run32 := by decide +kernel

private theorem box28252_7_gram7_run : box28252_7_gram1_right.bind (run row28252Orientation.signs 47 0x87a171808720a1b5709497847184ba6397a187a1a391a981a65161a9b198a1b57184ba6387a1a391a981a6518741b98061a9b0a8b198a1b571a4ba63a981b980b0a8b198a1b5a384ba63b980a480a380b0a8b198a091b980b0a8a1b5ba63) = box28252_7_gram7_run32 :=
  run_from_eq row28252Orientation.signs 32 15 0x87a171808720a1b5709497847184ba6397a187a1a391a981a65161a9b198a1b57184ba6387a1a391a981a6518741b98061a9b0a8b198a1b571a4ba63a981b980b0a8b198a1b5a384ba63b980a480a380b0a8b198a091b980b0a8a1b5ba63 box28252_7_gram7_run0_eq (box28252_7_gram7_run32_eq)

def box28252_7_gram7 : Tree 12 := .close 47 0x87a171808720a1b5709497847184ba6397a187a1a391a981a65161a9b198a1b57184ba6387a1a391a981a6518741b98061a9b0a8b198a1b571a4ba63a981b980b0a8b198a1b5a384ba63b980a480a380b0a8b198a091b980b0a8a1b5ba63
private theorem box28252_7_gram7_checked : box28252_7_gram7.checkToFrom row28252Orientation.signs (fun _ => false) box28252_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box28252_7_gram7_run (by decide +kernel)

def box28252_7_gram1 : Tree 12 := .split 4 0xb7637653a6b565b3 6 10 (5478255411121) box28252_7_gram2 box28252_7_gram7
private theorem box28252_7_gram1_checked : box28252_7_gram1.checkToFrom row28252Orientation.signs (fun _ => false) box28252_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box28252_7_gram1_run box28252_7_gram1_left_eq box28252_7_gram1_right_eq box28252_7_gram2_checked box28252_7_gram7_checked

private def box28252_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_7_gram0_right.bind (run row28252Orientation.signs 2 0x61b565b3))).map Grid.toRows)
private def box28252_7_gram8_run0 : Option (Grid 12) := box28252_7_gram8_run0Rows.map Grid.ofRows
private theorem box28252_7_gram8_run0_eq : (box28252_7_gram0_right.bind (run row28252Orientation.signs 2 0x61b565b3)) = box28252_7_gram8_run0 := by decide +kernel

private theorem box28252_7_gram8_run : box28252_7_gram0_right.bind (run row28252Orientation.signs 2 0x61b565b3) = box28252_7_gram8_run0 :=
  box28252_7_gram8_run0_eq

def box28252_7_gram8 : Tree 12 := .close 2 0x61b565b3
private theorem box28252_7_gram8_checked : box28252_7_gram8.checkToFrom row28252Orientation.signs (fun _ => false) box28252_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box28252_7_gram8_run (by decide +kernel)

def box28252_7_gram0 : Tree 12 := .split 28 0x4280ba908290a480a380218021306198b098a098b7849784718486b364b3a1936193b483b183b083814390438043a0919531903171408230 5 6 (147863066302750) box28252_7_gram1 box28252_7_gram8
private theorem box28252_7_gram0_checked : box28252_7_gram0.checkToFrom row28252Orientation.signs (fun _ => false) box28252_7_start = true :=
  Tree.checkToFrom_split_eq box28252_7_gram0_run box28252_7_gram0_left_eq box28252_7_gram0_right_eq box28252_7_gram1_checked box28252_7_gram8_checked

def box28252_7 : CoherenceTree 12 := .box box28252_7_gram0

theorem box28252_7_checked : box28252_7.withAngles row28252Pattern row28252Orientation.signs row28252Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28252Pattern) (s := row28252Orientation.signs) (cuts := row28252Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box28252_7_gram0)
    box28252_7_start_eq box28252_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
