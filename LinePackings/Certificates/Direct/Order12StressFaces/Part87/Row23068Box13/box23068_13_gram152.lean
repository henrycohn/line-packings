module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box13.Bounds

/-! # Gram checks for row 23068 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23068_13_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram94_right.bind (run row23068Orientation.signs 8 0x85b1b251b185718385b181b5b185ba81))).map Grid.toRows)
private def box23068_13_gram152_run0 : Option (Grid 12) := box23068_13_gram152_run0Rows.map Grid.ofRows
private theorem box23068_13_gram152_run0_eq : (box23068_13_gram94_right.bind (run row23068Orientation.signs 8 0x85b1b251b185718385b181b5b185ba81)) = box23068_13_gram152_run0 := by decide +kernel

private theorem box23068_13_gram152_run : box23068_13_gram94_right.bind (run row23068Orientation.signs 8 0x85b1b251b185718385b181b5b185ba81) = box23068_13_gram152_run0 :=
  box23068_13_gram152_run0_eq

private def box23068_13_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram152_run0 0 0 0 5 (187478418309003) false).map Grid.toRows)
private def box23068_13_gram152_left : Option (Grid 12) := box23068_13_gram152_leftRows.map Grid.ofRows
private theorem box23068_13_gram152_left_eq : splitChild? row23068Orientation.signs box23068_13_gram152_run0 0 0 0 5 (187478418309003) false = box23068_13_gram152_left := by decide +kernel

private def box23068_13_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram152_run0 0 0 0 5 (187478418309003) true).map Grid.toRows)
private def box23068_13_gram152_right : Option (Grid 12) := box23068_13_gram152_rightRows.map Grid.ofRows
private theorem box23068_13_gram152_right_eq : splitChild? row23068Orientation.signs box23068_13_gram152_run0 0 0 0 5 (187478418309003) true = box23068_13_gram152_right := by decide +kernel

private def box23068_13_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram152_left.bind (run row23068Orientation.signs 3 0xb18585315310))).map Grid.toRows)
private def box23068_13_gram153_run0 : Option (Grid 12) := box23068_13_gram153_run0Rows.map Grid.ofRows
private theorem box23068_13_gram153_run0_eq : (box23068_13_gram152_left.bind (run row23068Orientation.signs 3 0xb18585315310)) = box23068_13_gram153_run0 := by decide +kernel

private theorem box23068_13_gram153_run : box23068_13_gram152_left.bind (run row23068Orientation.signs 3 0xb18585315310) = box23068_13_gram153_run0 :=
  box23068_13_gram153_run0_eq

def box23068_13_gram153 : Tree 12 := .close 3 0xb18585315310
private theorem box23068_13_gram153_checked : box23068_13_gram153.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram152_left = true :=
  Tree.checkToFrom_close_eq box23068_13_gram153_run (by decide +kernel)

private def box23068_13_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram152_right.bind (run row23068Orientation.signs 3 0xa3b8b3515310))).map Grid.toRows)
private def box23068_13_gram154_run0 : Option (Grid 12) := box23068_13_gram154_run0Rows.map Grid.ofRows
private theorem box23068_13_gram154_run0_eq : (box23068_13_gram152_right.bind (run row23068Orientation.signs 3 0xa3b8b3515310)) = box23068_13_gram154_run0 := by decide +kernel

private theorem box23068_13_gram154_run : box23068_13_gram152_right.bind (run row23068Orientation.signs 3 0xa3b8b3515310) = box23068_13_gram154_run0 :=
  box23068_13_gram154_run0_eq

private def box23068_13_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram154_run0 0 0 0 5 (198219202072288) false).map Grid.toRows)
private def box23068_13_gram154_left : Option (Grid 12) := box23068_13_gram154_leftRows.map Grid.ofRows
private theorem box23068_13_gram154_left_eq : splitChild? row23068Orientation.signs box23068_13_gram154_run0 0 0 0 5 (198219202072288) false = box23068_13_gram154_left := by decide +kernel

private def box23068_13_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram154_run0 0 0 0 5 (198219202072288) true).map Grid.toRows)
private def box23068_13_gram154_right : Option (Grid 12) := box23068_13_gram154_rightRows.map Grid.ofRows
private theorem box23068_13_gram154_right_eq : splitChild? row23068Orientation.signs box23068_13_gram154_run0 0 0 0 5 (198219202072288) true = box23068_13_gram154_right := by decide +kernel

private def box23068_13_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram154_left.bind (run row23068Orientation.signs 3 0x81b585315310))).map Grid.toRows)
private def box23068_13_gram155_run0 : Option (Grid 12) := box23068_13_gram155_run0Rows.map Grid.ofRows
private theorem box23068_13_gram155_run0_eq : (box23068_13_gram154_left.bind (run row23068Orientation.signs 3 0x81b585315310)) = box23068_13_gram155_run0 := by decide +kernel

private theorem box23068_13_gram155_run : box23068_13_gram154_left.bind (run row23068Orientation.signs 3 0x81b585315310) = box23068_13_gram155_run0 :=
  box23068_13_gram155_run0_eq

def box23068_13_gram155 : Tree 12 := .close 3 0x81b585315310
private theorem box23068_13_gram155_checked : box23068_13_gram155.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram154_left = true :=
  Tree.checkToFrom_close_eq box23068_13_gram155_run (by decide +kernel)

private def box23068_13_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram154_right.bind (run row23068Orientation.signs 25 0x7532713232107453215365b23210a1842153845132102153753254b1b960b4603210b753b2532153b351b051325021505310))).map Grid.toRows)
private def box23068_13_gram156_run0 : Option (Grid 12) := box23068_13_gram156_run0Rows.map Grid.ofRows
private theorem box23068_13_gram156_run0_eq : (box23068_13_gram154_right.bind (run row23068Orientation.signs 25 0x7532713232107453215365b23210a1842153845132102153753254b1b960b4603210b753b2532153b351b051325021505310)) = box23068_13_gram156_run0 := by decide +kernel

private theorem box23068_13_gram156_run : box23068_13_gram154_right.bind (run row23068Orientation.signs 25 0x7532713232107453215365b23210a1842153845132102153753254b1b960b4603210b753b2532153b351b051325021505310) = box23068_13_gram156_run0 :=
  box23068_13_gram156_run0_eq

private def box23068_13_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram156_run0 0 0 1 11 (119081552588687) false).map Grid.toRows)
private def box23068_13_gram156_left : Option (Grid 12) := box23068_13_gram156_leftRows.map Grid.ofRows
private theorem box23068_13_gram156_left_eq : splitChild? row23068Orientation.signs box23068_13_gram156_run0 0 0 1 11 (119081552588687) false = box23068_13_gram156_left := by decide +kernel

private def box23068_13_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram156_run0 0 0 1 11 (119081552588687) true).map Grid.toRows)
private def box23068_13_gram156_right : Option (Grid 12) := box23068_13_gram156_rightRows.map Grid.ofRows
private theorem box23068_13_gram156_right_eq : splitChild? row23068Orientation.signs box23068_13_gram156_run0 0 0 1 11 (119081552588687) true = box23068_13_gram156_right := by decide +kernel

private def box23068_13_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram156_left.bind (run row23068Orientation.signs 32 0x42a77194a27374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781a581b751a3857194a184a57374b1b781b75184514351a3857194a57374b154b1a581b460a3857194a18474b1b781a5814061845191b061b0b46061b57194875385b154b1b05191b0))).map Grid.toRows)
private def box23068_13_gram157_run0 : Option (Grid 12) := box23068_13_gram157_run0Rows.map Grid.ofRows
private theorem box23068_13_gram157_run0_eq : (box23068_13_gram156_left.bind (run row23068Orientation.signs 32 0x42a77194a27374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781a581b751a3857194a184a57374b1b781b75184514351a3857194a57374b154b1a581b460a3857194a18474b1b781a5814061845191b061b0b46061b57194875385b154b1b05191b0)) = box23068_13_gram157_run0 := by decide +kernel

private def box23068_13_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram157_run0.bind (run row23068Orientation.signs 32 0x42a77194a27374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781a581b751a3857194))).map Grid.toRows)
private def box23068_13_gram157_run32 : Option (Grid 12) := box23068_13_gram157_run32Rows.map Grid.ofRows
private theorem box23068_13_gram157_run32_eq : (box23068_13_gram157_run0.bind (run row23068Orientation.signs 32 0x42a77194a27374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781a581b751a3857194)) = box23068_13_gram157_run32 := by decide +kernel

private def box23068_13_gram157_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram157_run32.bind (run row23068Orientation.signs 19 0x42a77194a27374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a385))).map Grid.toRows)
private def box23068_13_gram157_run64 : Option (Grid 12) := box23068_13_gram157_run64Rows.map Grid.ofRows
private theorem box23068_13_gram157_run64_eq : (box23068_13_gram157_run32.bind (run row23068Orientation.signs 19 0x42a77194a27374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a385)) = box23068_13_gram157_run64 := by decide +kernel

private theorem box23068_13_gram157_run : box23068_13_gram156_left.bind (run row23068Orientation.signs 83 0x42a77194a27374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781a581b751a3857194a184a57374b1b781b75184514351a3857194a57374b154b1a581b460a3857194a18474b1b781a5814061845191b061b0b46061b57194875385b154b1b05191b0) = box23068_13_gram157_run64 :=
  run_from_eq row23068Orientation.signs 32 51 0x42a77194a27374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781a581b751a3857194a184a57374b1b781b75184514351a3857194a57374b154b1a581b460a3857194a18474b1b781a5814061845191b061b0b46061b57194875385b154b1b05191b0 box23068_13_gram157_run0_eq (run_from_eq row23068Orientation.signs 32 19 0x42a77194a27374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781a581b751a3857194 box23068_13_gram157_run32_eq (box23068_13_gram157_run64_eq))

private def box23068_13_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram157_run64 0 0 0 5 (203589593953930) false).map Grid.toRows)
private def box23068_13_gram157_left : Option (Grid 12) := box23068_13_gram157_leftRows.map Grid.ofRows
private theorem box23068_13_gram157_left_eq : splitChild? row23068Orientation.signs box23068_13_gram157_run64 0 0 0 5 (203589593953930) false = box23068_13_gram157_left := by decide +kernel

private def box23068_13_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram157_run64 0 0 0 5 (203589593953930) true).map Grid.toRows)
private def box23068_13_gram157_right : Option (Grid 12) := box23068_13_gram157_rightRows.map Grid.ofRows
private theorem box23068_13_gram157_right_eq : splitChild? row23068Orientation.signs box23068_13_gram157_run64 0 0 0 5 (203589593953930) true = box23068_13_gram157_right := by decide +kernel

private def box23068_13_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram157_left.bind (run row23068Orientation.signs 16 0x81a781b57194a174875374537532713243518531543173214321325021505310))).map Grid.toRows)
private def box23068_13_gram158_run0 : Option (Grid 12) := box23068_13_gram158_run0Rows.map Grid.ofRows
private theorem box23068_13_gram158_run0_eq : (box23068_13_gram157_left.bind (run row23068Orientation.signs 16 0x81a781b57194a174875374537532713243518531543173214321325021505310)) = box23068_13_gram158_run0 := by decide +kernel

private theorem box23068_13_gram158_run : box23068_13_gram157_left.bind (run row23068Orientation.signs 16 0x81a781b57194a174875374537532713243518531543173214321325021505310) = box23068_13_gram158_run0 :=
  box23068_13_gram158_run0_eq

def box23068_13_gram158 : Tree 12 := .close 16 0x81a781b57194a174875374537532713243518531543173214321325021505310
private theorem box23068_13_gram158_checked : box23068_13_gram158.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram157_left = true :=
  Tree.checkToFrom_close_eq box23068_13_gram158_run (by decide +kernel)

private def box23068_13_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram157_right.bind (run row23068Orientation.signs 11 0x71a4a174a17374537532713273214321325021505310))).map Grid.toRows)
private def box23068_13_gram159_run0 : Option (Grid 12) := box23068_13_gram159_run0Rows.map Grid.ofRows
private theorem box23068_13_gram159_run0_eq : (box23068_13_gram157_right.bind (run row23068Orientation.signs 11 0x71a4a174a17374537532713273214321325021505310)) = box23068_13_gram159_run0 := by decide +kernel

private theorem box23068_13_gram159_run : box23068_13_gram157_right.bind (run row23068Orientation.signs 11 0x71a4a174a17374537532713273214321325021505310) = box23068_13_gram159_run0 :=
  box23068_13_gram159_run0_eq

def box23068_13_gram159 : Tree 12 := .close 11 0x71a4a174a17374537532713273214321325021505310
private theorem box23068_13_gram159_checked : box23068_13_gram159.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram157_right = true :=
  Tree.checkToFrom_close_eq box23068_13_gram159_run (by decide +kernel)

def box23068_13_gram157 : Tree 12 := .split 83 0x42a77194a27374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781b751a3857194a57374b1b781a581b751a3857194a184a57374b1b781b75184514351a3857194a57374b154b1a581b460a3857194a18474b1b781a5814061845191b061b0b46061b57194875385b154b1b05191b0 0 5 (203589593953930) box23068_13_gram158 box23068_13_gram159
private theorem box23068_13_gram157_checked : box23068_13_gram157.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram156_left = true :=
  Tree.checkToFrom_split_eq box23068_13_gram157_run box23068_13_gram157_left_eq box23068_13_gram157_right_eq box23068_13_gram158_checked box23068_13_gram159_checked

private def box23068_13_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram156_right.bind (run row23068Orientation.signs 3 0x853181b585b1))).map Grid.toRows)
private def box23068_13_gram160_run0 : Option (Grid 12) := box23068_13_gram160_run0Rows.map Grid.ofRows
private theorem box23068_13_gram160_run0_eq : (box23068_13_gram156_right.bind (run row23068Orientation.signs 3 0x853181b585b1)) = box23068_13_gram160_run0 := by decide +kernel

private theorem box23068_13_gram160_run : box23068_13_gram156_right.bind (run row23068Orientation.signs 3 0x853181b585b1) = box23068_13_gram160_run0 :=
  box23068_13_gram160_run0_eq

def box23068_13_gram160 : Tree 12 := .close 3 0x853181b585b1
private theorem box23068_13_gram160_checked : box23068_13_gram160.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram156_right = true :=
  Tree.checkToFrom_close_eq box23068_13_gram160_run (by decide +kernel)

def box23068_13_gram156 : Tree 12 := .split 25 0x7532713232107453215365b23210a1842153845132102153753254b1b960b4603210b753b2532153b351b051325021505310 1 11 (119081552588687) box23068_13_gram157 box23068_13_gram160
private theorem box23068_13_gram156_checked : box23068_13_gram156.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram154_right = true :=
  Tree.checkToFrom_split_eq box23068_13_gram156_run box23068_13_gram156_left_eq box23068_13_gram156_right_eq box23068_13_gram157_checked box23068_13_gram160_checked

def box23068_13_gram154 : Tree 12 := .split 3 0xa3b8b3515310 0 5 (198219202072288) box23068_13_gram155 box23068_13_gram156
private theorem box23068_13_gram154_checked : box23068_13_gram154.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram152_right = true :=
  Tree.checkToFrom_split_eq box23068_13_gram154_run box23068_13_gram154_left_eq box23068_13_gram154_right_eq box23068_13_gram155_checked box23068_13_gram156_checked

def box23068_13_gram152 : Tree 12 := .split 8 0x85b1b251b185718385b181b5b185ba81 0 5 (187478418309003) box23068_13_gram153 box23068_13_gram154
theorem box23068_13_gram152_checked : box23068_13_gram152.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram94_right = true :=
  Tree.checkToFrom_split_eq box23068_13_gram152_run box23068_13_gram152_left_eq box23068_13_gram152_right_eq box23068_13_gram153_checked box23068_13_gram154_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
