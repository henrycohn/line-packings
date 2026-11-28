module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box01.Bounds

/-! # Gram checks for row 23068 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23068_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_1_gram0_right.bind (run row23068Orientation.signs 17 0x85b1b18585b1502121303210b1852153213032102153213032102153ba8121303210))).map Grid.toRows)
private def box23068_1_gram16_run0 : Option (Grid 12) := box23068_1_gram16_run0Rows.map Grid.ofRows
private theorem box23068_1_gram16_run0_eq : (box23068_1_gram0_right.bind (run row23068Orientation.signs 17 0x85b1b18585b1502121303210b1852153213032102153213032102153ba8121303210)) = box23068_1_gram16_run0 := by decide +kernel

private theorem box23068_1_gram16_run : box23068_1_gram0_right.bind (run row23068Orientation.signs 17 0x85b1b18585b1502121303210b1852153213032102153213032102153ba8121303210) = box23068_1_gram16_run0 :=
  box23068_1_gram16_run0_eq

private def box23068_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_1_gram16_run0 0 0 0 5 (161330784534406) false).map Grid.toRows)
private def box23068_1_gram16_left : Option (Grid 12) := box23068_1_gram16_leftRows.map Grid.ofRows
private theorem box23068_1_gram16_left_eq : splitChild? row23068Orientation.signs box23068_1_gram16_run0 0 0 0 5 (161330784534406) false = box23068_1_gram16_left := by decide +kernel

private def box23068_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_1_gram16_run0 0 0 0 5 (161330784534406) true).map Grid.toRows)
private def box23068_1_gram16_right : Option (Grid 12) := box23068_1_gram16_rightRows.map Grid.ofRows
private theorem box23068_1_gram16_right_eq : splitChild? row23068Orientation.signs box23068_1_gram16_run0 0 0 0 5 (161330784534406) true = box23068_1_gram16_right := by decide +kernel

private def box23068_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_1_gram16_left.bind (run row23068Orientation.signs 32 0xb853b382b35285b182b1b281b261b251853182312150213053205310321082b581b5b18585b1b261b2518531502161b02150213053203210b1856152b051502121502130321065b2b251502121502130321050212150))).map Grid.toRows)
private def box23068_1_gram17_run0 : Option (Grid 12) := box23068_1_gram17_run0Rows.map Grid.ofRows
private theorem box23068_1_gram17_run0_eq : (box23068_1_gram16_left.bind (run row23068Orientation.signs 32 0xb853b382b35285b182b1b281b261b251853182312150213053205310321082b581b5b18585b1b261b2518531502161b02150213053203210b1856152b051502121502130321065b2b251502121502130321050212150)) = box23068_1_gram17_run0 := by decide +kernel

private def box23068_1_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_1_gram17_run0.bind (run row23068Orientation.signs 11 0xb853b382b35285b182b1b281b261b251853182312150))).map Grid.toRows)
private def box23068_1_gram17_run32 : Option (Grid 12) := box23068_1_gram17_run32Rows.map Grid.ofRows
private theorem box23068_1_gram17_run32_eq : (box23068_1_gram17_run0.bind (run row23068Orientation.signs 11 0xb853b382b35285b182b1b281b261b251853182312150)) = box23068_1_gram17_run32 := by decide +kernel

private theorem box23068_1_gram17_run : box23068_1_gram16_left.bind (run row23068Orientation.signs 43 0xb853b382b35285b182b1b281b261b251853182312150213053205310321082b581b5b18585b1b261b2518531502161b02150213053203210b1856152b051502121502130321065b2b251502121502130321050212150) = box23068_1_gram17_run32 :=
  run_from_eq row23068Orientation.signs 32 11 0xb853b382b35285b182b1b281b261b251853182312150213053205310321082b581b5b18585b1b261b2518531502161b02150213053203210b1856152b051502121502130321065b2b251502121502130321050212150 box23068_1_gram17_run0_eq (box23068_1_gram17_run32_eq)

def box23068_1_gram17 : Tree 12 := .close 43 0xb853b382b35285b182b1b281b261b251853182312150213053205310321082b581b5b18585b1b261b2518531502161b02150213053203210b1856152b051502121502130321065b2b251502121502130321050212150
private theorem box23068_1_gram17_checked : box23068_1_gram17.checkToFrom row23068Orientation.signs (fun _ => false) box23068_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box23068_1_gram17_run (by decide +kernel)

private def box23068_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_1_gram16_right.bind (run row23068Orientation.signs 3 0x917371327032))).map Grid.toRows)
private def box23068_1_gram18_run0 : Option (Grid 12) := box23068_1_gram18_run0Rows.map Grid.ofRows
private theorem box23068_1_gram18_run0_eq : (box23068_1_gram16_right.bind (run row23068Orientation.signs 3 0x917371327032)) = box23068_1_gram18_run0 := by decide +kernel

private theorem box23068_1_gram18_run : box23068_1_gram16_right.bind (run row23068Orientation.signs 3 0x917371327032) = box23068_1_gram18_run0 :=
  box23068_1_gram18_run0_eq

private def box23068_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_1_gram18_run0 0 0 1 11 (108970710635053) false).map Grid.toRows)
private def box23068_1_gram18_left : Option (Grid 12) := box23068_1_gram18_leftRows.map Grid.ofRows
private theorem box23068_1_gram18_left_eq : splitChild? row23068Orientation.signs box23068_1_gram18_run0 0 0 1 11 (108970710635053) false = box23068_1_gram18_left := by decide +kernel

private def box23068_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_1_gram18_run0 0 0 1 11 (108970710635053) true).map Grid.toRows)
private def box23068_1_gram18_right : Option (Grid 12) := box23068_1_gram18_rightRows.map Grid.ofRows
private theorem box23068_1_gram18_right_eq : splitChild? row23068Orientation.signs box23068_1_gram18_run0 0 0 1 11 (108970710635053) true = box23068_1_gram18_right := by decide +kernel

private def box23068_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_1_gram18_left.bind (run row23068Orientation.signs 2 0x85b14210))).map Grid.toRows)
private def box23068_1_gram19_run0 : Option (Grid 12) := box23068_1_gram19_run0Rows.map Grid.ofRows
private theorem box23068_1_gram19_run0_eq : (box23068_1_gram18_left.bind (run row23068Orientation.signs 2 0x85b14210)) = box23068_1_gram19_run0 := by decide +kernel

private theorem box23068_1_gram19_run : box23068_1_gram18_left.bind (run row23068Orientation.signs 2 0x85b14210) = box23068_1_gram19_run0 :=
  box23068_1_gram19_run0_eq

private def box23068_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_1_gram19_run0 0 0 0 5 (182928769743392) false).map Grid.toRows)
private def box23068_1_gram19_left : Option (Grid 12) := box23068_1_gram19_leftRows.map Grid.ofRows
private theorem box23068_1_gram19_left_eq : splitChild? row23068Orientation.signs box23068_1_gram19_run0 0 0 0 5 (182928769743392) false = box23068_1_gram19_left := by decide +kernel

private def box23068_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_1_gram19_run0 0 0 0 5 (182928769743392) true).map Grid.toRows)
private def box23068_1_gram19_right : Option (Grid 12) := box23068_1_gram19_rightRows.map Grid.ofRows
private theorem box23068_1_gram19_right_eq : splitChild? row23068Orientation.signs box23068_1_gram19_run0 0 0 0 5 (182928769743392) true = box23068_1_gram19_right := by decide +kernel

private def box23068_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_1_gram19_left.bind (run row23068Orientation.signs 32 0xb7a87194a184875321537532713274b1b75121303210b7a884a77194875321537532713274b1b75121303210b7a87194875321537532713284b174b1b751b46021303210b7a87194875321537532713274b14061b7516490b46021303210b7a87194875321537532713274b14061b7516490b46021303210b7a87194875321537532713274609160406161b0649076402130321061b5215360527032651032102153b75260527532769021306510321061b561b0b2518251b051805121505310))).map Grid.toRows)
private def box23068_1_gram20_run0 : Option (Grid 12) := box23068_1_gram20_run0Rows.map Grid.ofRows
private theorem box23068_1_gram20_run0_eq : (box23068_1_gram19_left.bind (run row23068Orientation.signs 32 0xb7a87194a184875321537532713274b1b75121303210b7a884a77194875321537532713274b1b75121303210b7a87194875321537532713284b174b1b751b46021303210b7a87194875321537532713274b14061b7516490b46021303210b7a87194875321537532713274b14061b7516490b46021303210b7a87194875321537532713274609160406161b0649076402130321061b5215360527032651032102153b75260527532769021306510321061b561b0b2518251b051805121505310)) = box23068_1_gram20_run0 := by decide +kernel

private def box23068_1_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_1_gram20_run0.bind (run row23068Orientation.signs 32 0xb7a87194a184875321537532713274b1b75121303210b7a884a77194875321537532713274b1b75121303210b7a87194875321537532713284b174b1b751b46021303210b7a87194875321537532713274b14061b7516490b46021303210b7a87194875321537532713274b14061b7516490b46021303210b7a8719487532153))).map Grid.toRows)
private def box23068_1_gram20_run32 : Option (Grid 12) := box23068_1_gram20_run32Rows.map Grid.ofRows
private theorem box23068_1_gram20_run32_eq : (box23068_1_gram20_run0.bind (run row23068Orientation.signs 32 0xb7a87194a184875321537532713274b1b75121303210b7a884a77194875321537532713274b1b75121303210b7a87194875321537532713284b174b1b751b46021303210b7a87194875321537532713274b14061b7516490b46021303210b7a87194875321537532713274b14061b7516490b46021303210b7a8719487532153)) = box23068_1_gram20_run32 := by decide +kernel

private def box23068_1_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_1_gram20_run32.bind (run row23068Orientation.signs 32 0xb7a87194a184875321537532713274b1b75121303210b7a884a77194875321537532713274b1b75121303210b7a87194875321537532713284b174b1b751b460))).map Grid.toRows)
private def box23068_1_gram20_run64 : Option (Grid 12) := box23068_1_gram20_run64Rows.map Grid.ofRows
private theorem box23068_1_gram20_run64_eq : (box23068_1_gram20_run32.bind (run row23068Orientation.signs 32 0xb7a87194a184875321537532713274b1b75121303210b7a884a77194875321537532713274b1b75121303210b7a87194875321537532713284b174b1b751b460)) = box23068_1_gram20_run64 := by decide +kernel

private theorem box23068_1_gram20_run : box23068_1_gram19_left.bind (run row23068Orientation.signs 96 0xb7a87194a184875321537532713274b1b75121303210b7a884a77194875321537532713274b1b75121303210b7a87194875321537532713284b174b1b751b46021303210b7a87194875321537532713274b14061b7516490b46021303210b7a87194875321537532713274b14061b7516490b46021303210b7a87194875321537532713274609160406161b0649076402130321061b5215360527032651032102153b75260527532769021306510321061b561b0b2518251b051805121505310) = box23068_1_gram20_run64 :=
  run_from_eq row23068Orientation.signs 32 64 0xb7a87194a184875321537532713274b1b75121303210b7a884a77194875321537532713274b1b75121303210b7a87194875321537532713284b174b1b751b46021303210b7a87194875321537532713274b14061b7516490b46021303210b7a87194875321537532713274b14061b7516490b46021303210b7a87194875321537532713274609160406161b0649076402130321061b5215360527032651032102153b75260527532769021306510321061b561b0b2518251b051805121505310 box23068_1_gram20_run0_eq (run_from_eq row23068Orientation.signs 32 32 0xb7a87194a184875321537532713274b1b75121303210b7a884a77194875321537532713274b1b75121303210b7a87194875321537532713284b174b1b751b46021303210b7a87194875321537532713274b14061b7516490b46021303210b7a87194875321537532713274b14061b7516490b46021303210b7a8719487532153 box23068_1_gram20_run32_eq (box23068_1_gram20_run64_eq))

private def box23068_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_1_gram20_run64 0 0 1 11 (93800577718284) false).map Grid.toRows)
private def box23068_1_gram20_left : Option (Grid 12) := box23068_1_gram20_leftRows.map Grid.ofRows
private theorem box23068_1_gram20_left_eq : splitChild? row23068Orientation.signs box23068_1_gram20_run64 0 0 1 11 (93800577718284) false = box23068_1_gram20_left := by decide +kernel

private def box23068_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_1_gram20_run64 0 0 1 11 (93800577718284) true).map Grid.toRows)
private def box23068_1_gram20_right : Option (Grid 12) := box23068_1_gram20_rightRows.map Grid.ofRows
private theorem box23068_1_gram20_right_eq : splitChild? row23068Orientation.signs box23068_1_gram20_run64 0 0 1 11 (93800577718284) true = box23068_1_gram20_right := by decide +kernel

private def box23068_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_1_gram20_left.bind (run row23068Orientation.signs 32 0x824184214270824074a842a884a781b585a4709487a3a573a27387b174b154b1a581846142614061b75161b0b460a3b8b7a861b5a1b4719487538253805375327132703286b185b174b1ba71b751b351b0514231b32121303210))).map Grid.toRows)
private def box23068_1_gram21_run0 : Option (Grid 12) := box23068_1_gram21_run0Rows.map Grid.ofRows
private theorem box23068_1_gram21_run0_eq : (box23068_1_gram20_left.bind (run row23068Orientation.signs 32 0x824184214270824074a842a884a781b585a4709487a3a573a27387b174b154b1a581846142614061b75161b0b460a3b8b7a861b5a1b4719487538253805375327132703286b185b174b1ba71b751b351b0514231b32121303210)) = box23068_1_gram21_run0 := by decide +kernel

private def box23068_1_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_1_gram21_run0.bind (run row23068Orientation.signs 13 0x824184214270824074a842a884a781b585a4709487a3a573a273))).map Grid.toRows)
private def box23068_1_gram21_run32 : Option (Grid 12) := box23068_1_gram21_run32Rows.map Grid.ofRows
private theorem box23068_1_gram21_run32_eq : (box23068_1_gram21_run0.bind (run row23068Orientation.signs 13 0x824184214270824074a842a884a781b585a4709487a3a573a273)) = box23068_1_gram21_run32 := by decide +kernel

private theorem box23068_1_gram21_run : box23068_1_gram20_left.bind (run row23068Orientation.signs 45 0x824184214270824074a842a884a781b585a4709487a3a573a27387b174b154b1a581846142614061b75161b0b460a3b8b7a861b5a1b4719487538253805375327132703286b185b174b1ba71b751b351b0514231b32121303210) = box23068_1_gram21_run32 :=
  run_from_eq row23068Orientation.signs 32 13 0x824184214270824074a842a884a781b585a4709487a3a573a27387b174b154b1a581846142614061b75161b0b460a3b8b7a861b5a1b4719487538253805375327132703286b185b174b1ba71b751b351b0514231b32121303210 box23068_1_gram21_run0_eq (box23068_1_gram21_run32_eq)

def box23068_1_gram21 : Tree 12 := .close 45 0x824184214270824074a842a884a781b585a4709487a3a573a27387b174b154b1a581846142614061b75161b0b460a3b8b7a861b5a1b4719487538253805375327132703286b185b174b1ba71b751b351b0514231b32121303210
private theorem box23068_1_gram21_checked : box23068_1_gram21.checkToFrom row23068Orientation.signs (fun _ => false) box23068_1_gram20_left = true :=
  Tree.checkToFrom_close_eq box23068_1_gram21_run (by decide +kernel)

private def box23068_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_1_gram20_right.bind (run row23068Orientation.signs 18 0x74a884a787a4846161b07490649084a761b5875386b185b174b14061b751b051705161b0))).map Grid.toRows)
private def box23068_1_gram22_run0 : Option (Grid 12) := box23068_1_gram22_run0Rows.map Grid.ofRows
private theorem box23068_1_gram22_run0_eq : (box23068_1_gram20_right.bind (run row23068Orientation.signs 18 0x74a884a787a4846161b07490649084a761b5875386b185b174b14061b751b051705161b0)) = box23068_1_gram22_run0 := by decide +kernel

private theorem box23068_1_gram22_run : box23068_1_gram20_right.bind (run row23068Orientation.signs 18 0x74a884a787a4846161b07490649084a761b5875386b185b174b14061b751b051705161b0) = box23068_1_gram22_run0 :=
  box23068_1_gram22_run0_eq

def box23068_1_gram22 : Tree 12 := .close 18 0x74a884a787a4846161b07490649084a761b5875386b185b174b14061b751b051705161b0
private theorem box23068_1_gram22_checked : box23068_1_gram22.checkToFrom row23068Orientation.signs (fun _ => false) box23068_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box23068_1_gram22_run (by decide +kernel)

def box23068_1_gram20 : Tree 12 := .split 96 0xb7a87194a184875321537532713274b1b75121303210b7a884a77194875321537532713274b1b75121303210b7a87194875321537532713284b174b1b751b46021303210b7a87194875321537532713274b14061b7516490b46021303210b7a87194875321537532713274b14061b7516490b46021303210b7a87194875321537532713274609160406161b0649076402130321061b5215360527032651032102153b75260527532769021306510321061b561b0b2518251b051805121505310 1 11 (93800577718284) box23068_1_gram21 box23068_1_gram22
private theorem box23068_1_gram20_checked : box23068_1_gram20.checkToFrom row23068Orientation.signs (fun _ => false) box23068_1_gram19_left = true :=
  Tree.checkToFrom_split_eq box23068_1_gram20_run box23068_1_gram20_left_eq box23068_1_gram20_right_eq box23068_1_gram21_checked box23068_1_gram22_checked

private def box23068_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_1_gram19_right.bind (run row23068Orientation.signs 22 0x7532713274313210b7a8719487532153713274313210b79671942153713291b0b960b4603210b05121505310))).map Grid.toRows)
private def box23068_1_gram23_run0 : Option (Grid 12) := box23068_1_gram23_run0Rows.map Grid.ofRows
private theorem box23068_1_gram23_run0_eq : (box23068_1_gram19_right.bind (run row23068Orientation.signs 22 0x7532713274313210b7a8719487532153713274313210b79671942153713291b0b960b4603210b05121505310)) = box23068_1_gram23_run0 := by decide +kernel

private theorem box23068_1_gram23_run : box23068_1_gram19_right.bind (run row23068Orientation.signs 22 0x7532713274313210b7a8719487532153713274313210b79671942153713291b0b960b4603210b05121505310) = box23068_1_gram23_run0 :=
  box23068_1_gram23_run0_eq

private def box23068_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_1_gram23_run0 0 0 1 11 (93800577718284) false).map Grid.toRows)
private def box23068_1_gram23_left : Option (Grid 12) := box23068_1_gram23_leftRows.map Grid.ofRows
private theorem box23068_1_gram23_left_eq : splitChild? row23068Orientation.signs box23068_1_gram23_run0 0 0 1 11 (93800577718284) false = box23068_1_gram23_left := by decide +kernel

private def box23068_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_1_gram23_run0 0 0 1 11 (93800577718284) true).map Grid.toRows)
private def box23068_1_gram23_right : Option (Grid 12) := box23068_1_gram23_rightRows.map Grid.ofRows
private theorem box23068_1_gram23_right_eq : splitChild? row23068Orientation.signs box23068_1_gram23_run0 0 0 1 11 (93800577718284) true = box23068_1_gram23_right := by decide +kernel

private def box23068_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_1_gram23_left.bind (run row23068Orientation.signs 32 0x732171a4a184a132a3b884a787a3a27374b1ba71b751a3b8b7a87194a18484b174b1b781ba71b751b490b960b460b7a884a77194a184875385b184b1b351b05191b0))).map Grid.toRows)
private def box23068_1_gram24_run0 : Option (Grid 12) := box23068_1_gram24_run0Rows.map Grid.ofRows
private theorem box23068_1_gram24_run0_eq : (box23068_1_gram23_left.bind (run row23068Orientation.signs 32 0x732171a4a184a132a3b884a787a3a27374b1ba71b751a3b8b7a87194a18484b174b1b781ba71b751b490b960b460b7a884a77194a184875385b184b1b351b05191b0)) = box23068_1_gram24_run0 := by decide +kernel

private def box23068_1_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_1_gram24_run0.bind (run row23068Orientation.signs 1 0x7321))).map Grid.toRows)
private def box23068_1_gram24_run32 : Option (Grid 12) := box23068_1_gram24_run32Rows.map Grid.ofRows
private theorem box23068_1_gram24_run32_eq : (box23068_1_gram24_run0.bind (run row23068Orientation.signs 1 0x7321)) = box23068_1_gram24_run32 := by decide +kernel

private theorem box23068_1_gram24_run : box23068_1_gram23_left.bind (run row23068Orientation.signs 33 0x732171a4a184a132a3b884a787a3a27374b1ba71b751a3b8b7a87194a18484b174b1b781ba71b751b490b960b460b7a884a77194a184875385b184b1b351b05191b0) = box23068_1_gram24_run32 :=
  run_from_eq row23068Orientation.signs 32 1 0x732171a4a184a132a3b884a787a3a27374b1ba71b751a3b8b7a87194a18484b174b1b781ba71b751b490b960b460b7a884a77194a184875385b184b1b351b05191b0 box23068_1_gram24_run0_eq (box23068_1_gram24_run32_eq)

def box23068_1_gram24 : Tree 12 := .close 33 0x732171a4a184a132a3b884a787a3a27374b1ba71b751a3b8b7a87194a18484b174b1b781ba71b751b490b960b460b7a884a77194a184875385b184b1b351b05191b0
private theorem box23068_1_gram24_checked : box23068_1_gram24.checkToFrom row23068Orientation.signs (fun _ => false) box23068_1_gram23_left = true :=
  Tree.checkToFrom_close_eq box23068_1_gram24_run (by decide +kernel)

private def box23068_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_1_gram23_right.bind (run row23068Orientation.signs 32 0x81a484b1b481b471b7517490b7a884a7a1b571b5719487a3ba73a57387b174b1a581b7517031a3b8b7a87194a18484b174b1ba71b75191b0b490b960b460b7a884a77194a184875385b174b1ba81b751b351b051))).map Grid.toRows)
private def box23068_1_gram25_run0 : Option (Grid 12) := box23068_1_gram25_run0Rows.map Grid.ofRows
private theorem box23068_1_gram25_run0_eq : (box23068_1_gram23_right.bind (run row23068Orientation.signs 32 0x81a484b1b481b471b7517490b7a884a7a1b571b5719487a3ba73a57387b174b1a581b7517031a3b8b7a87194a18484b174b1ba71b75191b0b490b960b460b7a884a77194a184875385b174b1ba81b751b351b051)) = box23068_1_gram25_run0 := by decide +kernel

private def box23068_1_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_1_gram25_run0.bind (run row23068Orientation.signs 10 0x81a484b1b481b471b7517490b7a884a7a1b571b5))).map Grid.toRows)
private def box23068_1_gram25_run32 : Option (Grid 12) := box23068_1_gram25_run32Rows.map Grid.ofRows
private theorem box23068_1_gram25_run32_eq : (box23068_1_gram25_run0.bind (run row23068Orientation.signs 10 0x81a484b1b481b471b7517490b7a884a7a1b571b5)) = box23068_1_gram25_run32 := by decide +kernel

private theorem box23068_1_gram25_run : box23068_1_gram23_right.bind (run row23068Orientation.signs 42 0x81a484b1b481b471b7517490b7a884a7a1b571b5719487a3ba73a57387b174b1a581b7517031a3b8b7a87194a18484b174b1ba71b75191b0b490b960b460b7a884a77194a184875385b174b1ba81b751b351b051) = box23068_1_gram25_run32 :=
  run_from_eq row23068Orientation.signs 32 10 0x81a484b1b481b471b7517490b7a884a7a1b571b5719487a3ba73a57387b174b1a581b7517031a3b8b7a87194a18484b174b1ba71b75191b0b490b960b460b7a884a77194a184875385b174b1ba81b751b351b051 box23068_1_gram25_run0_eq (box23068_1_gram25_run32_eq)

def box23068_1_gram25 : Tree 12 := .close 42 0x81a484b1b481b471b7517490b7a884a7a1b571b5719487a3ba73a57387b174b1a581b7517031a3b8b7a87194a18484b174b1ba71b75191b0b490b960b460b7a884a77194a184875385b174b1ba81b751b351b051
private theorem box23068_1_gram25_checked : box23068_1_gram25.checkToFrom row23068Orientation.signs (fun _ => false) box23068_1_gram23_right = true :=
  Tree.checkToFrom_close_eq box23068_1_gram25_run (by decide +kernel)

def box23068_1_gram23 : Tree 12 := .split 22 0x7532713274313210b7a8719487532153713274313210b79671942153713291b0b960b4603210b05121505310 1 11 (93800577718284) box23068_1_gram24 box23068_1_gram25
private theorem box23068_1_gram23_checked : box23068_1_gram23.checkToFrom row23068Orientation.signs (fun _ => false) box23068_1_gram19_right = true :=
  Tree.checkToFrom_split_eq box23068_1_gram23_run box23068_1_gram23_left_eq box23068_1_gram23_right_eq box23068_1_gram24_checked box23068_1_gram25_checked

def box23068_1_gram19 : Tree 12 := .split 2 0x85b14210 0 5 (182928769743392) box23068_1_gram20 box23068_1_gram23
private theorem box23068_1_gram19_checked : box23068_1_gram19.checkToFrom row23068Orientation.signs (fun _ => false) box23068_1_gram18_left = true :=
  Tree.checkToFrom_split_eq box23068_1_gram19_run box23068_1_gram19_left_eq box23068_1_gram19_right_eq box23068_1_gram20_checked box23068_1_gram23_checked

private def box23068_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_1_gram18_right.bind (run row23068Orientation.signs 32 0x61b07460b185a18485b140618451b05161b061b5b185763285b154b1b051b185635285b1b781b460651061b5b185875385b1b05161b081b5b18585b1ba81b051))).map Grid.toRows)
private def box23068_1_gram26_run0 : Option (Grid 12) := box23068_1_gram26_run0Rows.map Grid.ofRows
private theorem box23068_1_gram26_run0_eq : (box23068_1_gram18_right.bind (run row23068Orientation.signs 32 0x61b07460b185a18485b140618451b05161b061b5b185763285b154b1b051b185635285b1b781b460651061b5b185875385b1b05161b081b5b18585b1ba81b051)) = box23068_1_gram26_run0 := by decide +kernel

private theorem box23068_1_gram26_run : box23068_1_gram18_right.bind (run row23068Orientation.signs 32 0x61b07460b185a18485b140618451b05161b061b5b185763285b154b1b051b185635285b1b781b460651061b5b185875385b1b05161b081b5b18585b1ba81b051) = box23068_1_gram26_run0 :=
  box23068_1_gram26_run0_eq

private def box23068_1_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_1_gram26_run0 0 0 0 5 (182928769743392) false).map Grid.toRows)
private def box23068_1_gram26_left : Option (Grid 12) := box23068_1_gram26_leftRows.map Grid.ofRows
private theorem box23068_1_gram26_left_eq : splitChild? row23068Orientation.signs box23068_1_gram26_run0 0 0 0 5 (182928769743392) false = box23068_1_gram26_left := by decide +kernel

private def box23068_1_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_1_gram26_run0 0 0 0 5 (182928769743392) true).map Grid.toRows)
private def box23068_1_gram26_right : Option (Grid 12) := box23068_1_gram26_rightRows.map Grid.ofRows
private theorem box23068_1_gram26_right_eq : splitChild? row23068Orientation.signs box23068_1_gram26_run0 0 0 0 5 (182928769743392) true = box23068_1_gram26_right := by decide +kernel

private def box23068_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_1_gram26_left.bind (run row23068Orientation.signs 3 0x81b585315310))).map Grid.toRows)
private def box23068_1_gram27_run0 : Option (Grid 12) := box23068_1_gram27_run0Rows.map Grid.ofRows
private theorem box23068_1_gram27_run0_eq : (box23068_1_gram26_left.bind (run row23068Orientation.signs 3 0x81b585315310)) = box23068_1_gram27_run0 := by decide +kernel

private theorem box23068_1_gram27_run : box23068_1_gram26_left.bind (run row23068Orientation.signs 3 0x81b585315310) = box23068_1_gram27_run0 :=
  box23068_1_gram27_run0_eq

def box23068_1_gram27 : Tree 12 := .close 3 0x81b585315310
private theorem box23068_1_gram27_checked : box23068_1_gram27.checkToFrom row23068Orientation.signs (fun _ => false) box23068_1_gram26_left = true :=
  Tree.checkToFrom_close_eq box23068_1_gram27_run (by decide +kernel)

private def box23068_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_1_gram26_right.bind (run row23068Orientation.signs 32 0x71a8a1b771b5a1b47194753274b1ba71b471b7513210b7a871b57194a18487532153753274b1ba71b751b4603210b7a884a77194875321537532713274b1ba714061b7516490b46091603210b7a871948753215375327132406161b09160321061b52153b051215065105310))).map Grid.toRows)
private def box23068_1_gram28_run0 : Option (Grid 12) := box23068_1_gram28_run0Rows.map Grid.ofRows
private theorem box23068_1_gram28_run0_eq : (box23068_1_gram26_right.bind (run row23068Orientation.signs 32 0x71a8a1b771b5a1b47194753274b1ba71b471b7513210b7a871b57194a18487532153753274b1ba71b751b4603210b7a884a77194875321537532713274b1ba714061b7516490b46091603210b7a871948753215375327132406161b09160321061b52153b051215065105310)) = box23068_1_gram28_run0 := by decide +kernel

private def box23068_1_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_1_gram28_run0.bind (run row23068Orientation.signs 22 0x71a8a1b771b5a1b47194753274b1ba71b471b7513210b7a871b57194a18487532153753274b1ba71b751b460))).map Grid.toRows)
private def box23068_1_gram28_run32 : Option (Grid 12) := box23068_1_gram28_run32Rows.map Grid.ofRows
private theorem box23068_1_gram28_run32_eq : (box23068_1_gram28_run0.bind (run row23068Orientation.signs 22 0x71a8a1b771b5a1b47194753274b1ba71b471b7513210b7a871b57194a18487532153753274b1ba71b751b460)) = box23068_1_gram28_run32 := by decide +kernel

private theorem box23068_1_gram28_run : box23068_1_gram26_right.bind (run row23068Orientation.signs 54 0x71a8a1b771b5a1b47194753274b1ba71b471b7513210b7a871b57194a18487532153753274b1ba71b751b4603210b7a884a77194875321537532713274b1ba714061b7516490b46091603210b7a871948753215375327132406161b09160321061b52153b051215065105310) = box23068_1_gram28_run32 :=
  run_from_eq row23068Orientation.signs 32 22 0x71a8a1b771b5a1b47194753274b1ba71b471b7513210b7a871b57194a18487532153753274b1ba71b751b4603210b7a884a77194875321537532713274b1ba714061b7516490b46091603210b7a871948753215375327132406161b09160321061b52153b051215065105310 box23068_1_gram28_run0_eq (box23068_1_gram28_run32_eq)

def box23068_1_gram28 : Tree 12 := .close 54 0x71a8a1b771b5a1b47194753274b1ba71b471b7513210b7a871b57194a18487532153753274b1ba71b751b4603210b7a884a77194875321537532713274b1ba714061b7516490b46091603210b7a871948753215375327132406161b09160321061b52153b051215065105310
private theorem box23068_1_gram28_checked : box23068_1_gram28.checkToFrom row23068Orientation.signs (fun _ => false) box23068_1_gram26_right = true :=
  Tree.checkToFrom_close_eq box23068_1_gram28_run (by decide +kernel)

def box23068_1_gram26 : Tree 12 := .split 32 0x61b07460b185a18485b140618451b05161b061b5b185763285b154b1b051b185635285b1b781b460651061b5b185875385b1b05161b081b5b18585b1ba81b051 0 5 (182928769743392) box23068_1_gram27 box23068_1_gram28
private theorem box23068_1_gram26_checked : box23068_1_gram26.checkToFrom row23068Orientation.signs (fun _ => false) box23068_1_gram18_right = true :=
  Tree.checkToFrom_split_eq box23068_1_gram26_run box23068_1_gram26_left_eq box23068_1_gram26_right_eq box23068_1_gram27_checked box23068_1_gram28_checked

def box23068_1_gram18 : Tree 12 := .split 3 0x917371327032 1 11 (108970710635053) box23068_1_gram19 box23068_1_gram26
private theorem box23068_1_gram18_checked : box23068_1_gram18.checkToFrom row23068Orientation.signs (fun _ => false) box23068_1_gram16_right = true :=
  Tree.checkToFrom_split_eq box23068_1_gram18_run box23068_1_gram18_left_eq box23068_1_gram18_right_eq box23068_1_gram19_checked box23068_1_gram26_checked

def box23068_1_gram16 : Tree 12 := .split 17 0x85b1b18585b1502121303210b1852153213032102153213032102153ba8121303210 0 5 (161330784534406) box23068_1_gram17 box23068_1_gram18
theorem box23068_1_gram16_checked : box23068_1_gram16.checkToFrom row23068Orientation.signs (fun _ => false) box23068_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box23068_1_gram16_run box23068_1_gram16_left_eq box23068_1_gram16_right_eq box23068_1_gram17_checked box23068_1_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
