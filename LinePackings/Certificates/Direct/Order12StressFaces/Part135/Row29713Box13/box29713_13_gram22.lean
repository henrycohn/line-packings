module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box13.Bounds

/-! # Gram checks for row 29713 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29713_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram16_right.bind (run row29713Orientation.signs 5 0xa470504140a1a451a031))).map Grid.toRows)
private def box29713_13_gram22_run0 : Option (Grid 12) := box29713_13_gram22_run0Rows.map Grid.ofRows
private theorem box29713_13_gram22_run0_eq : (box29713_13_gram16_right.bind (run row29713Orientation.signs 5 0xa470504140a1a451a031)) = box29713_13_gram22_run0 := by decide +kernel

private theorem box29713_13_gram22_run : box29713_13_gram16_right.bind (run row29713Orientation.signs 5 0xa470504140a1a451a031) = box29713_13_gram22_run0 :=
  box29713_13_gram22_run0_eq

private def box29713_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram22_run0 0 0 5 10 (-78873424027516) false).map Grid.toRows)
private def box29713_13_gram22_left : Option (Grid 12) := box29713_13_gram22_leftRows.map Grid.ofRows
private theorem box29713_13_gram22_left_eq : splitChild? row29713Orientation.signs box29713_13_gram22_run0 0 0 5 10 (-78873424027516) false = box29713_13_gram22_left := by decide +kernel

private def box29713_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram22_run0 0 0 5 10 (-78873424027516) true).map Grid.toRows)
private def box29713_13_gram22_right : Option (Grid 12) := box29713_13_gram22_rightRows.map Grid.ofRows
private theorem box29713_13_gram22_right_eq : splitChild? row29713Orientation.signs box29713_13_gram22_run0 0 0 5 10 (-78873424027516) true = box29713_13_gram22_right := by decide +kernel

private def box29713_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram22_left.bind (run row29713Orientation.signs 3 0x504140a1a451))).map Grid.toRows)
private def box29713_13_gram23_run0 : Option (Grid 12) := box29713_13_gram23_run0Rows.map Grid.ofRows
private theorem box29713_13_gram23_run0_eq : (box29713_13_gram22_left.bind (run row29713Orientation.signs 3 0x504140a1a451)) = box29713_13_gram23_run0 := by decide +kernel

private theorem box29713_13_gram23_run : box29713_13_gram22_left.bind (run row29713Orientation.signs 3 0x504140a1a451) = box29713_13_gram23_run0 :=
  box29713_13_gram23_run0_eq

private def box29713_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram23_run0 0 0 1 10 (105293067480561) false).map Grid.toRows)
private def box29713_13_gram23_left : Option (Grid 12) := box29713_13_gram23_leftRows.map Grid.ofRows
private theorem box29713_13_gram23_left_eq : splitChild? row29713Orientation.signs box29713_13_gram23_run0 0 0 1 10 (105293067480561) false = box29713_13_gram23_left := by decide +kernel

private def box29713_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram23_run0 0 0 1 10 (105293067480561) true).map Grid.toRows)
private def box29713_13_gram23_right : Option (Grid 12) := box29713_13_gram23_rightRows.map Grid.ofRows
private theorem box29713_13_gram23_right_eq : splitChild? row29713Orientation.signs box29713_13_gram23_run0 0 0 1 10 (105293067480561) true = box29713_13_gram23_right := by decide +kernel

private def box29713_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram23_left.bind (run row29713Orientation.signs 19 0x87a164b5a874b4a071a0a4707062b3a060ba76a5b0a5504176a060bab0a150a140a1a451a031))).map Grid.toRows)
private def box29713_13_gram24_run0 : Option (Grid 12) := box29713_13_gram24_run0Rows.map Grid.ofRows
private theorem box29713_13_gram24_run0_eq : (box29713_13_gram23_left.bind (run row29713Orientation.signs 19 0x87a164b5a874b4a071a0a4707062b3a060ba76a5b0a5504176a060bab0a150a140a1a451a031)) = box29713_13_gram24_run0 := by decide +kernel

private theorem box29713_13_gram24_run : box29713_13_gram23_left.bind (run row29713Orientation.signs 19 0x87a164b5a874b4a071a0a4707062b3a060ba76a5b0a5504176a060bab0a150a140a1a451a031) = box29713_13_gram24_run0 :=
  box29713_13_gram24_run0_eq

private def box29713_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram24_run0 0 0 5 10 (-87405279348381) false).map Grid.toRows)
private def box29713_13_gram24_left : Option (Grid 12) := box29713_13_gram24_leftRows.map Grid.ofRows
private theorem box29713_13_gram24_left_eq : splitChild? row29713Orientation.signs box29713_13_gram24_run0 0 0 5 10 (-87405279348381) false = box29713_13_gram24_left := by decide +kernel

private def box29713_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram24_run0 0 0 5 10 (-87405279348381) true).map Grid.toRows)
private def box29713_13_gram24_right : Option (Grid 12) := box29713_13_gram24_rightRows.map Grid.ofRows
private theorem box29713_13_gram24_right_eq : splitChild? row29713Orientation.signs box29713_13_gram24_run0 0 0 5 10 (-87405279348381) true = box29713_13_gram24_right := by decide +kernel

private def box29713_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram24_left.bind (run row29713Orientation.signs 32 0x86546483856386438543867243a15341a47063ba83b9b398b8a683964396948664b576a5b4a59684a86483649463a8438672706287b196b143a1b8919681b8617541a831b7a071a0a47063ba83b964b576a5b3a561a481648672706296b187a1b861534176a075a0b4a060ba64b5b6a5b4a571a561a5b0a561a4a87443a150a1a451))).map Grid.toRows)
private def box29713_13_gram25_run0 : Option (Grid 12) := box29713_13_gram25_run0Rows.map Grid.ofRows
private theorem box29713_13_gram25_run0_eq : (box29713_13_gram24_left.bind (run row29713Orientation.signs 32 0x86546483856386438543867243a15341a47063ba83b9b398b8a683964396948664b576a5b4a59684a86483649463a8438672706287b196b143a1b8919681b8617541a831b7a071a0a47063ba83b964b576a5b3a561a481648672706296b187a1b861534176a075a0b4a060ba64b5b6a5b4a571a561a5b0a561a4a87443a150a1a451)) = box29713_13_gram25_run0 := by decide +kernel

private def box29713_13_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram25_run0.bind (run row29713Orientation.signs 32 0x86546483856386438543867243a15341a47063ba83b9b398b8a683964396948664b576a5b4a59684a86483649463a8438672706287b196b143a1b8919681b8617541))).map Grid.toRows)
private def box29713_13_gram25_run32 : Option (Grid 12) := box29713_13_gram25_run32Rows.map Grid.ofRows
private theorem box29713_13_gram25_run32_eq : (box29713_13_gram25_run0.bind (run row29713Orientation.signs 32 0x86546483856386438543867243a15341a47063ba83b9b398b8a683964396948664b576a5b4a59684a86483649463a8438672706287b196b143a1b8919681b8617541)) = box29713_13_gram25_run32 := by decide +kernel

private def box29713_13_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram25_run32.bind (run row29713Orientation.signs 1 0x8654))).map Grid.toRows)
private def box29713_13_gram25_run64 : Option (Grid 12) := box29713_13_gram25_run64Rows.map Grid.ofRows
private theorem box29713_13_gram25_run64_eq : (box29713_13_gram25_run32.bind (run row29713Orientation.signs 1 0x8654)) = box29713_13_gram25_run64 := by decide +kernel

private theorem box29713_13_gram25_run : box29713_13_gram24_left.bind (run row29713Orientation.signs 65 0x86546483856386438543867243a15341a47063ba83b9b398b8a683964396948664b576a5b4a59684a86483649463a8438672706287b196b143a1b8919681b8617541a831b7a071a0a47063ba83b964b576a5b3a561a481648672706296b187a1b861534176a075a0b4a060ba64b5b6a5b4a571a561a5b0a561a4a87443a150a1a451) = box29713_13_gram25_run64 :=
  run_from_eq row29713Orientation.signs 32 33 0x86546483856386438543867243a15341a47063ba83b9b398b8a683964396948664b576a5b4a59684a86483649463a8438672706287b196b143a1b8919681b8617541a831b7a071a0a47063ba83b964b576a5b3a561a481648672706296b187a1b861534176a075a0b4a060ba64b5b6a5b4a571a561a5b0a561a4a87443a150a1a451 box29713_13_gram25_run0_eq (run_from_eq row29713Orientation.signs 32 1 0x86546483856386438543867243a15341a47063ba83b9b398b8a683964396948664b576a5b4a59684a86483649463a8438672706287b196b143a1b8919681b8617541 box29713_13_gram25_run32_eq (box29713_13_gram25_run64_eq))

def box29713_13_gram25 : Tree 12 := .close 65 0x86546483856386438543867243a15341a47063ba83b9b398b8a683964396948664b576a5b4a59684a86483649463a8438672706287b196b143a1b8919681b8617541a831b7a071a0a47063ba83b964b576a5b3a561a481648672706296b187a1b861534176a075a0b4a060ba64b5b6a5b4a571a561a5b0a561a4a87443a150a1a451
private theorem box29713_13_gram25_checked : box29713_13_gram25.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_gram24_left = true :=
  Tree.checkToFrom_close_eq box29713_13_gram25_run (by decide +kernel)

private def box29713_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram24_right.bind (run row29713Orientation.signs 32 0x43b9b498b398b8a68396b4869486a8b586b564b5b4a5b485b865a86596848364856394638543867296b143a1b8919681a47083b9b8a664b576a561a5a8748174836491a386727062a9b1a8b187b196b143a1b891b861b7a0b4a0a470754063ba61ba60ba64b5b6a576a5b4a5b3a5b1a561a5b0a553a150a140a1a451))).map Grid.toRows)
private def box29713_13_gram26_run0 : Option (Grid 12) := box29713_13_gram26_run0Rows.map Grid.ofRows
private theorem box29713_13_gram26_run0_eq : (box29713_13_gram24_right.bind (run row29713Orientation.signs 32 0x43b9b498b398b8a68396b4869486a8b586b564b5b4a5b485b865a86596848364856394638543867296b143a1b8919681a47083b9b8a664b576a561a5a8748174836491a386727062a9b1a8b187b196b143a1b891b861b7a0b4a0a470754063ba61ba60ba64b5b6a576a5b4a5b3a5b1a561a5b0a553a150a140a1a451)) = box29713_13_gram26_run0 := by decide +kernel

private def box29713_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram26_run0.bind (run row29713Orientation.signs 30 0x43b9b498b398b8a68396b4869486a8b586b564b5b4a5b485b865a86596848364856394638543867296b143a1b8919681a47083b9b8a664b576a561a5))).map Grid.toRows)
private def box29713_13_gram26_run32 : Option (Grid 12) := box29713_13_gram26_run32Rows.map Grid.ofRows
private theorem box29713_13_gram26_run32_eq : (box29713_13_gram26_run0.bind (run row29713Orientation.signs 30 0x43b9b498b398b8a68396b4869486a8b586b564b5b4a5b485b865a86596848364856394638543867296b143a1b8919681a47083b9b8a664b576a561a5)) = box29713_13_gram26_run32 := by decide +kernel

private theorem box29713_13_gram26_run : box29713_13_gram24_right.bind (run row29713Orientation.signs 62 0x43b9b498b398b8a68396b4869486a8b586b564b5b4a5b485b865a86596848364856394638543867296b143a1b8919681a47083b9b8a664b576a561a5a8748174836491a386727062a9b1a8b187b196b143a1b891b861b7a0b4a0a470754063ba61ba60ba64b5b6a576a5b4a5b3a5b1a561a5b0a553a150a140a1a451) = box29713_13_gram26_run32 :=
  run_from_eq row29713Orientation.signs 32 30 0x43b9b498b398b8a68396b4869486a8b586b564b5b4a5b485b865a86596848364856394638543867296b143a1b8919681a47083b9b8a664b576a561a5a8748174836491a386727062a9b1a8b187b196b143a1b891b861b7a0b4a0a470754063ba61ba60ba64b5b6a576a5b4a5b3a5b1a561a5b0a553a150a140a1a451 box29713_13_gram26_run0_eq (box29713_13_gram26_run32_eq)

def box29713_13_gram26 : Tree 12 := .close 62 0x43b9b498b398b8a68396b4869486a8b586b564b5b4a5b485b865a86596848364856394638543867296b143a1b8919681a47083b9b8a664b576a561a5a8748174836491a386727062a9b1a8b187b196b143a1b891b861b7a0b4a0a470754063ba61ba60ba64b5b6a576a5b4a5b3a5b1a561a5b0a553a150a140a1a451
private theorem box29713_13_gram26_checked : box29713_13_gram26.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box29713_13_gram26_run (by decide +kernel)

def box29713_13_gram24 : Tree 12 := .split 19 0x87a164b5a874b4a071a0a4707062b3a060ba76a5b0a5504176a060bab0a150a140a1a451a031 5 10 (-87405279348381) box29713_13_gram25 box29713_13_gram26
private theorem box29713_13_gram24_checked : box29713_13_gram24.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_gram23_left = true :=
  Tree.checkToFrom_split_eq box29713_13_gram24_run box29713_13_gram24_left_eq box29713_13_gram24_right_eq box29713_13_gram25_checked box29713_13_gram26_checked

private def box29713_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram23_right.bind (run row29713Orientation.signs 32 0x817487a1817487a1a874817487a1817487a1817487a171a0a8748174a864706287a171a060ba64b576a5b0a5a87496b1b4615041872176a075a0b4a060ba71a561a5b0a5b065604343a1b0a150a140a1a451a031))).map Grid.toRows)
private def box29713_13_gram27_run0 : Option (Grid 12) := box29713_13_gram27_run0Rows.map Grid.ofRows
private theorem box29713_13_gram27_run0_eq : (box29713_13_gram23_right.bind (run row29713Orientation.signs 32 0x817487a1817487a1a874817487a1817487a1817487a171a0a8748174a864706287a171a060ba64b576a5b0a5a87496b1b4615041872176a075a0b4a060ba71a561a5b0a5b065604343a1b0a150a140a1a451a031)) = box29713_13_gram27_run0 := by decide +kernel

private def box29713_13_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram27_run0.bind (run row29713Orientation.signs 10 0x817487a1817487a1a874817487a1817487a18174))).map Grid.toRows)
private def box29713_13_gram27_run32 : Option (Grid 12) := box29713_13_gram27_run32Rows.map Grid.ofRows
private theorem box29713_13_gram27_run32_eq : (box29713_13_gram27_run0.bind (run row29713Orientation.signs 10 0x817487a1817487a1a874817487a1817487a18174)) = box29713_13_gram27_run32 := by decide +kernel

private theorem box29713_13_gram27_run : box29713_13_gram23_right.bind (run row29713Orientation.signs 42 0x817487a1817487a1a874817487a1817487a1817487a171a0a8748174a864706287a171a060ba64b576a5b0a5a87496b1b4615041872176a075a0b4a060ba71a561a5b0a5b065604343a1b0a150a140a1a451a031) = box29713_13_gram27_run32 :=
  run_from_eq row29713Orientation.signs 32 10 0x817487a1817487a1a874817487a1817487a1817487a171a0a8748174a864706287a171a060ba64b576a5b0a5a87496b1b4615041872176a075a0b4a060ba71a561a5b0a5b065604343a1b0a150a140a1a451a031 box29713_13_gram27_run0_eq (box29713_13_gram27_run32_eq)

private def box29713_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram27_run32 0 0 5 10 (-87405279348381) false).map Grid.toRows)
private def box29713_13_gram27_left : Option (Grid 12) := box29713_13_gram27_leftRows.map Grid.ofRows
private theorem box29713_13_gram27_left_eq : splitChild? row29713Orientation.signs box29713_13_gram27_run32 0 0 5 10 (-87405279348381) false = box29713_13_gram27_left := by decide +kernel

private def box29713_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram27_run32 0 0 5 10 (-87405279348381) true).map Grid.toRows)
private def box29713_13_gram27_right : Option (Grid 12) := box29713_13_gram27_rightRows.map Grid.ofRows
private theorem box29713_13_gram27_right_eq : splitChild? row29713Orientation.signs box29713_13_gram27_run32 0 0 5 10 (-87405279348381) true = box29713_13_gram27_right := by decide +kernel

private def box29713_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram27_left.bind (run row29713Orientation.signs 21 0x4396948696849463867296b19681872163ba64b5b6a576a5b4a5b3a571a561a5b36553a443a1a45175a0))).map Grid.toRows)
private def box29713_13_gram28_run0 : Option (Grid 12) := box29713_13_gram28_run0Rows.map Grid.ofRows
private theorem box29713_13_gram28_run0_eq : (box29713_13_gram27_left.bind (run row29713Orientation.signs 21 0x4396948696849463867296b19681872163ba64b5b6a576a5b4a5b3a571a561a5b36553a443a1a45175a0)) = box29713_13_gram28_run0 := by decide +kernel

private theorem box29713_13_gram28_run : box29713_13_gram27_left.bind (run row29713Orientation.signs 21 0x4396948696849463867296b19681872163ba64b5b6a576a5b4a5b3a571a561a5b36553a443a1a45175a0) = box29713_13_gram28_run0 :=
  box29713_13_gram28_run0_eq

def box29713_13_gram28 : Tree 12 := .close 21 0x4396948696849463867296b19681872163ba64b5b6a576a5b4a5b3a571a561a5b36553a443a1a45175a0
private theorem box29713_13_gram28_checked : box29713_13_gram28.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_gram27_left = true :=
  Tree.checkToFrom_close_eq box29713_13_gram28_run (by decide +kernel)

private def box29713_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram27_right.bind (run row29713Orientation.signs 32 0x853153ba83b9b398b8a685a6b3a5a865817483648643854387a143a1b8915341a83171a0a47063ba83b9b398b8a685a643868174a8648364b15487438672706287a1b891a83183b964b576a5b4a581748364875385436043867287a173a143a1b861754171a0a47063ba83b9b3a58174b364836485638672706287a1b86160ba64b5b6a576a5b4a563a561a5b0a5817487a1))).map Grid.toRows)
private def box29713_13_gram29_run0 : Option (Grid 12) := box29713_13_gram29_run0Rows.map Grid.ofRows
private theorem box29713_13_gram29_run0_eq : (box29713_13_gram27_right.bind (run row29713Orientation.signs 32 0x853153ba83b9b398b8a685a6b3a5a865817483648643854387a143a1b8915341a83171a0a47063ba83b9b398b8a685a643868174a8648364b15487438672706287a1b891a83183b964b576a5b4a581748364875385436043867287a173a143a1b861754171a0a47063ba83b9b3a58174b364836485638672706287a1b86160ba64b5b6a576a5b4a563a561a5b0a5817487a1)) = box29713_13_gram29_run0 := by decide +kernel

private def box29713_13_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram29_run0.bind (run row29713Orientation.signs 32 0x853153ba83b9b398b8a685a6b3a5a865817483648643854387a143a1b8915341a83171a0a47063ba83b9b398b8a685a643868174a8648364b15487438672706287a1b891a83183b964b576a5b4a581748364))).map Grid.toRows)
private def box29713_13_gram29_run32 : Option (Grid 12) := box29713_13_gram29_run32Rows.map Grid.ofRows
private theorem box29713_13_gram29_run32_eq : (box29713_13_gram29_run0.bind (run row29713Orientation.signs 32 0x853153ba83b9b398b8a685a6b3a5a865817483648643854387a143a1b8915341a83171a0a47063ba83b9b398b8a685a643868174a8648364b15487438672706287a1b891a83183b964b576a5b4a581748364)) = box29713_13_gram29_run32 := by decide +kernel

private def box29713_13_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram29_run32.bind (run row29713Orientation.signs 9 0x853153ba83b9b398b8a685a6b3a5a8658174))).map Grid.toRows)
private def box29713_13_gram29_run64 : Option (Grid 12) := box29713_13_gram29_run64Rows.map Grid.ofRows
private theorem box29713_13_gram29_run64_eq : (box29713_13_gram29_run32.bind (run row29713Orientation.signs 9 0x853153ba83b9b398b8a685a6b3a5a8658174)) = box29713_13_gram29_run64 := by decide +kernel

private theorem box29713_13_gram29_run : box29713_13_gram27_right.bind (run row29713Orientation.signs 73 0x853153ba83b9b398b8a685a6b3a5a865817483648643854387a143a1b8915341a83171a0a47063ba83b9b398b8a685a643868174a8648364b15487438672706287a1b891a83183b964b576a5b4a581748364875385436043867287a173a143a1b861754171a0a47063ba83b9b3a58174b364836485638672706287a1b86160ba64b5b6a576a5b4a563a561a5b0a5817487a1) = box29713_13_gram29_run64 :=
  run_from_eq row29713Orientation.signs 32 41 0x853153ba83b9b398b8a685a6b3a5a865817483648643854387a143a1b8915341a83171a0a47063ba83b9b398b8a685a643868174a8648364b15487438672706287a1b891a83183b964b576a5b4a581748364875385436043867287a173a143a1b861754171a0a47063ba83b9b3a58174b364836485638672706287a1b86160ba64b5b6a576a5b4a563a561a5b0a5817487a1 box29713_13_gram29_run0_eq (run_from_eq row29713Orientation.signs 32 9 0x853153ba83b9b398b8a685a6b3a5a865817483648643854387a143a1b8915341a83171a0a47063ba83b9b398b8a685a643868174a8648364b15487438672706287a1b891a83183b964b576a5b4a581748364 box29713_13_gram29_run32_eq (box29713_13_gram29_run64_eq))

def box29713_13_gram29 : Tree 12 := .close 73 0x853153ba83b9b398b8a685a6b3a5a865817483648643854387a143a1b8915341a83171a0a47063ba83b9b398b8a685a643868174a8648364b15487438672706287a1b891a83183b964b576a5b4a581748364875385436043867287a173a143a1b861754171a0a47063ba83b9b3a58174b364836485638672706287a1b86160ba64b5b6a576a5b4a563a561a5b0a5817487a1
private theorem box29713_13_gram29_checked : box29713_13_gram29.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_gram27_right = true :=
  Tree.checkToFrom_close_eq box29713_13_gram29_run (by decide +kernel)

def box29713_13_gram27 : Tree 12 := .split 42 0x817487a1817487a1a874817487a1817487a1817487a171a0a8748174a864706287a171a060ba64b576a5b0a5a87496b1b4615041872176a075a0b4a060ba71a561a5b0a5b065604343a1b0a150a140a1a451a031 5 10 (-87405279348381) box29713_13_gram28 box29713_13_gram29
private theorem box29713_13_gram27_checked : box29713_13_gram27.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_gram23_right = true :=
  Tree.checkToFrom_split_eq box29713_13_gram27_run box29713_13_gram27_left_eq box29713_13_gram27_right_eq box29713_13_gram28_checked box29713_13_gram29_checked

def box29713_13_gram23 : Tree 12 := .split 3 0x504140a1a451 1 10 (105293067480561) box29713_13_gram24 box29713_13_gram27
private theorem box29713_13_gram23_checked : box29713_13_gram23.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box29713_13_gram23_run box29713_13_gram23_left_eq box29713_13_gram23_right_eq box29713_13_gram24_checked box29713_13_gram27_checked

private def box29713_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram22_right.bind (run row29713Orientation.signs 4 0xb6a576a5b07550a1))).map Grid.toRows)
private def box29713_13_gram30_run0 : Option (Grid 12) := box29713_13_gram30_run0Rows.map Grid.ofRows
private theorem box29713_13_gram30_run0_eq : (box29713_13_gram22_right.bind (run row29713Orientation.signs 4 0xb6a576a5b07550a1)) = box29713_13_gram30_run0 := by decide +kernel

private theorem box29713_13_gram30_run : box29713_13_gram22_right.bind (run row29713Orientation.signs 4 0xb6a576a5b07550a1) = box29713_13_gram30_run0 :=
  box29713_13_gram30_run0_eq

private def box29713_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram30_run0 0 0 1 10 (105293067480561) false).map Grid.toRows)
private def box29713_13_gram30_left : Option (Grid 12) := box29713_13_gram30_leftRows.map Grid.ofRows
private theorem box29713_13_gram30_left_eq : splitChild? row29713Orientation.signs box29713_13_gram30_run0 0 0 1 10 (105293067480561) false = box29713_13_gram30_left := by decide +kernel

private def box29713_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram30_run0 0 0 1 10 (105293067480561) true).map Grid.toRows)
private def box29713_13_gram30_right : Option (Grid 12) := box29713_13_gram30_rightRows.map Grid.ofRows
private theorem box29713_13_gram30_right_eq : splitChild? row29713Orientation.signs box29713_13_gram30_run0 0 0 1 10 (105293067480561) true = box29713_13_gram30_right := by decide +kernel

private def box29713_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram30_left.bind (run row29713Orientation.signs 32 0x42a7a287a286428686b5b865a26587a485a4a8745283428385634263a8538543867283a153a143a1b891a541a470325063ba83b9b8a6b6a576a5b3a5b1a575a481a4a87486727062a8b187b1b3a153a140a1b891a54176a0a470526060bab1a5b0a5b365b0a150a140a1a451a03171a0))).map Grid.toRows)
private def box29713_13_gram31_run0 : Option (Grid 12) := box29713_13_gram31_run0Rows.map Grid.ofRows
private theorem box29713_13_gram31_run0_eq : (box29713_13_gram30_left.bind (run row29713Orientation.signs 32 0x42a7a287a286428686b5b865a26587a485a4a8745283428385634263a8538543867283a153a143a1b891a541a470325063ba83b9b8a6b6a576a5b3a5b1a575a481a4a87486727062a8b187b1b3a153a140a1b891a54176a0a470526060bab1a5b0a5b365b0a150a140a1a451a03171a0)) = box29713_13_gram31_run0 := by decide +kernel

private def box29713_13_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram31_run0.bind (run row29713Orientation.signs 24 0x42a7a287a286428686b5b865a26587a485a4a8745283428385634263a8538543867283a153a143a1b891a541a4703250))).map Grid.toRows)
private def box29713_13_gram31_run32 : Option (Grid 12) := box29713_13_gram31_run32Rows.map Grid.ofRows
private theorem box29713_13_gram31_run32_eq : (box29713_13_gram31_run0.bind (run row29713Orientation.signs 24 0x42a7a287a286428686b5b865a26587a485a4a8745283428385634263a8538543867283a153a143a1b891a541a4703250)) = box29713_13_gram31_run32 := by decide +kernel

private theorem box29713_13_gram31_run : box29713_13_gram30_left.bind (run row29713Orientation.signs 56 0x42a7a287a286428686b5b865a26587a485a4a8745283428385634263a8538543867283a153a143a1b891a541a470325063ba83b9b8a6b6a576a5b3a5b1a575a481a4a87486727062a8b187b1b3a153a140a1b891a54176a0a470526060bab1a5b0a5b365b0a150a140a1a451a03171a0) = box29713_13_gram31_run32 :=
  run_from_eq row29713Orientation.signs 32 24 0x42a7a287a286428686b5b865a26587a485a4a8745283428385634263a8538543867283a153a143a1b891a541a470325063ba83b9b8a6b6a576a5b3a5b1a575a481a4a87486727062a8b187b1b3a153a140a1b891a54176a0a470526060bab1a5b0a5b365b0a150a140a1a451a03171a0 box29713_13_gram31_run0_eq (box29713_13_gram31_run32_eq)

def box29713_13_gram31 : Tree 12 := .close 56 0x42a7a287a286428686b5b865a26587a485a4a8745283428385634263a8538543867283a153a143a1b891a541a470325063ba83b9b8a6b6a576a5b3a5b1a575a481a4a87486727062a8b187b1b3a153a140a1b891a54176a0a470526060bab1a5b0a5b365b0a150a140a1a451a03171a0
private theorem box29713_13_gram31_checked : box29713_13_gram31.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_gram30_left = true :=
  Tree.checkToFrom_close_eq box29713_13_gram31_run (by decide +kernel)

private def box29713_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram30_right.bind (run row29713Orientation.signs 32 0x83b9b8a664b576a5b4a5a8748174a843874387a173a143a17541a83171a0a47083b9b8a6a874817483648753a84385438672706287a143a1a831a47060ba83b964b576a5b4a5b0a5817483648753854350438672706273a143a1b861754171a0a47083b964b576a5b4a561a481748364875385438672706273a143a1b8617541b4a071a0a47060ba83b964b576a5b4a5b0a561a4817483648753854350438672706287a173a143a1b861754171a0a47060ba83b983648672706287a1b86164b576a5b4a5b0a561a481745043867287a143a1754171a0a4708174a864706287a164b576a5b4a58174a8647541b4a071a0a47060ba64b5b4a5b0a5a8745043706287a143a1b4a071a0a47076a5a874a86485636453706287a143a140a176a071a0a47063ba60bab3a573a561a5b0a5b365a874a864b3a153a1b0a150a140a1a451a031))).map Grid.toRows)
private def box29713_13_gram32_run0 : Option (Grid 12) := box29713_13_gram32_run0Rows.map Grid.ofRows
private theorem box29713_13_gram32_run0_eq : (box29713_13_gram30_right.bind (run row29713Orientation.signs 32 0x83b9b8a664b576a5b4a5a8748174a843874387a173a143a17541a83171a0a47083b9b8a6a874817483648753a84385438672706287a143a1a831a47060ba83b964b576a5b4a5b0a5817483648753854350438672706273a143a1b861754171a0a47083b964b576a5b4a561a481748364875385438672706273a143a1b8617541b4a071a0a47060ba83b964b576a5b4a5b0a561a4817483648753854350438672706287a173a143a1b861754171a0a47060ba83b983648672706287a1b86164b576a5b4a5b0a561a481745043867287a143a1754171a0a4708174a864706287a164b576a5b4a58174a8647541b4a071a0a47060ba64b5b4a5b0a5a8745043706287a143a1b4a071a0a47076a5a874a86485636453706287a143a140a176a071a0a47063ba60bab3a573a561a5b0a5b365a874a864b3a153a1b0a150a140a1a451a031)) = box29713_13_gram32_run0 := by decide +kernel

private def box29713_13_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram32_run0.bind (run row29713Orientation.signs 32 0x83b9b8a664b576a5b4a5a8748174a843874387a173a143a17541a83171a0a47083b9b8a6a874817483648753a84385438672706287a143a1a831a47060ba83b964b576a5b4a5b0a5817483648753854350438672706273a143a1b861754171a0a47083b964b576a5b4a561a481748364875385438672706273a143a1b8617541b4a071a0a47060ba83b964b576a5b4a5b0a561a4817483648753854350438672706287a173a143a1b861754171a0a47060ba83b983648672706287a1b86164b576a5b4a5b0a561a481745043867287a143a1754171a0a4708174a864706287a164b576a5b4a58174a8647541b4a071a0a47060ba64b5b4a5b0a5a8745043706287a1))).map Grid.toRows)
private def box29713_13_gram32_run32 : Option (Grid 12) := box29713_13_gram32_run32Rows.map Grid.ofRows
private theorem box29713_13_gram32_run32_eq : (box29713_13_gram32_run0.bind (run row29713Orientation.signs 32 0x83b9b8a664b576a5b4a5a8748174a843874387a173a143a17541a83171a0a47083b9b8a6a874817483648753a84385438672706287a143a1a831a47060ba83b964b576a5b4a5b0a5817483648753854350438672706273a143a1b861754171a0a47083b964b576a5b4a561a481748364875385438672706273a143a1b8617541b4a071a0a47060ba83b964b576a5b4a5b0a561a4817483648753854350438672706287a173a143a1b861754171a0a47060ba83b983648672706287a1b86164b576a5b4a5b0a561a481745043867287a143a1754171a0a4708174a864706287a164b576a5b4a58174a8647541b4a071a0a47060ba64b5b4a5b0a5a8745043706287a1)) = box29713_13_gram32_run32 := by decide +kernel

private def box29713_13_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram32_run32.bind (run row29713Orientation.signs 32 0x83b9b8a664b576a5b4a5a8748174a843874387a173a143a17541a83171a0a47083b9b8a6a874817483648753a84385438672706287a143a1a831a47060ba83b964b576a5b4a5b0a5817483648753854350438672706273a143a1b861754171a0a47083b964b576a5b4a561a481748364875385438672706273a143a1b8617541b4a071a0a47060ba83b964b576a5b4a5b0a561a4817483648753854350438672706287a173a143a1b861754171a0a47060ba83b983648672706287a1b86164b576a5))).map Grid.toRows)
private def box29713_13_gram32_run64 : Option (Grid 12) := box29713_13_gram32_run64Rows.map Grid.ofRows
private theorem box29713_13_gram32_run64_eq : (box29713_13_gram32_run32.bind (run row29713Orientation.signs 32 0x83b9b8a664b576a5b4a5a8748174a843874387a173a143a17541a83171a0a47083b9b8a6a874817483648753a84385438672706287a143a1a831a47060ba83b964b576a5b4a5b0a5817483648753854350438672706273a143a1b861754171a0a47083b964b576a5b4a561a481748364875385438672706273a143a1b8617541b4a071a0a47060ba83b964b576a5b4a5b0a561a4817483648753854350438672706287a173a143a1b861754171a0a47060ba83b983648672706287a1b86164b576a5)) = box29713_13_gram32_run64 := by decide +kernel

private def box29713_13_gram32_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram32_run64.bind (run row29713Orientation.signs 32 0x83b9b8a664b576a5b4a5a8748174a843874387a173a143a17541a83171a0a47083b9b8a6a874817483648753a84385438672706287a143a1a831a47060ba83b964b576a5b4a5b0a5817483648753854350438672706273a143a1b861754171a0a47083b964b576a5b4a561a481748364875385438672706273a143a1b8617541b4a0))).map Grid.toRows)
private def box29713_13_gram32_run96 : Option (Grid 12) := box29713_13_gram32_run96Rows.map Grid.ofRows
private theorem box29713_13_gram32_run96_eq : (box29713_13_gram32_run64.bind (run row29713Orientation.signs 32 0x83b9b8a664b576a5b4a5a8748174a843874387a173a143a17541a83171a0a47083b9b8a6a874817483648753a84385438672706287a143a1a831a47060ba83b964b576a5b4a5b0a5817483648753854350438672706273a143a1b861754171a0a47083b964b576a5b4a561a481748364875385438672706273a143a1b8617541b4a0)) = box29713_13_gram32_run96 := by decide +kernel

private def box29713_13_gram32_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram32_run96.bind (run row29713Orientation.signs 32 0x83b9b8a664b576a5b4a5a8748174a843874387a173a143a17541a83171a0a47083b9b8a6a874817483648753a84385438672706287a143a1a831a47060ba83b964b5))).map Grid.toRows)
private def box29713_13_gram32_run128 : Option (Grid 12) := box29713_13_gram32_run128Rows.map Grid.ofRows
private theorem box29713_13_gram32_run128_eq : (box29713_13_gram32_run96.bind (run row29713Orientation.signs 32 0x83b9b8a664b576a5b4a5a8748174a843874387a173a143a17541a83171a0a47083b9b8a6a874817483648753a84385438672706287a143a1a831a47060ba83b964b5)) = box29713_13_gram32_run128 := by decide +kernel

private def box29713_13_gram32_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram32_run128.bind (run row29713Orientation.signs 1 0x83b9))).map Grid.toRows)
private def box29713_13_gram32_run160 : Option (Grid 12) := box29713_13_gram32_run160Rows.map Grid.ofRows
private theorem box29713_13_gram32_run160_eq : (box29713_13_gram32_run128.bind (run row29713Orientation.signs 1 0x83b9)) = box29713_13_gram32_run160 := by decide +kernel

private theorem box29713_13_gram32_run : box29713_13_gram30_right.bind (run row29713Orientation.signs 161 0x83b9b8a664b576a5b4a5a8748174a843874387a173a143a17541a83171a0a47083b9b8a6a874817483648753a84385438672706287a143a1a831a47060ba83b964b576a5b4a5b0a5817483648753854350438672706273a143a1b861754171a0a47083b964b576a5b4a561a481748364875385438672706273a143a1b8617541b4a071a0a47060ba83b964b576a5b4a5b0a561a4817483648753854350438672706287a173a143a1b861754171a0a47060ba83b983648672706287a1b86164b576a5b4a5b0a561a481745043867287a143a1754171a0a4708174a864706287a164b576a5b4a58174a8647541b4a071a0a47060ba64b5b4a5b0a5a8745043706287a143a1b4a071a0a47076a5a874a86485636453706287a143a140a176a071a0a47063ba60bab3a573a561a5b0a5b365a874a864b3a153a1b0a150a140a1a451a031) = box29713_13_gram32_run160 :=
  run_from_eq row29713Orientation.signs 32 129 0x83b9b8a664b576a5b4a5a8748174a843874387a173a143a17541a83171a0a47083b9b8a6a874817483648753a84385438672706287a143a1a831a47060ba83b964b576a5b4a5b0a5817483648753854350438672706273a143a1b861754171a0a47083b964b576a5b4a561a481748364875385438672706273a143a1b8617541b4a071a0a47060ba83b964b576a5b4a5b0a561a4817483648753854350438672706287a173a143a1b861754171a0a47060ba83b983648672706287a1b86164b576a5b4a5b0a561a481745043867287a143a1754171a0a4708174a864706287a164b576a5b4a58174a8647541b4a071a0a47060ba64b5b4a5b0a5a8745043706287a143a1b4a071a0a47076a5a874a86485636453706287a143a140a176a071a0a47063ba60bab3a573a561a5b0a5b365a874a864b3a153a1b0a150a140a1a451a031 box29713_13_gram32_run0_eq (run_from_eq row29713Orientation.signs 32 97 0x83b9b8a664b576a5b4a5a8748174a843874387a173a143a17541a83171a0a47083b9b8a6a874817483648753a84385438672706287a143a1a831a47060ba83b964b576a5b4a5b0a5817483648753854350438672706273a143a1b861754171a0a47083b964b576a5b4a561a481748364875385438672706273a143a1b8617541b4a071a0a47060ba83b964b576a5b4a5b0a561a4817483648753854350438672706287a173a143a1b861754171a0a47060ba83b983648672706287a1b86164b576a5b4a5b0a561a481745043867287a143a1754171a0a4708174a864706287a164b576a5b4a58174a8647541b4a071a0a47060ba64b5b4a5b0a5a8745043706287a1 box29713_13_gram32_run32_eq (run_from_eq row29713Orientation.signs 32 65 0x83b9b8a664b576a5b4a5a8748174a843874387a173a143a17541a83171a0a47083b9b8a6a874817483648753a84385438672706287a143a1a831a47060ba83b964b576a5b4a5b0a5817483648753854350438672706273a143a1b861754171a0a47083b964b576a5b4a561a481748364875385438672706273a143a1b8617541b4a071a0a47060ba83b964b576a5b4a5b0a561a4817483648753854350438672706287a173a143a1b861754171a0a47060ba83b983648672706287a1b86164b576a5 box29713_13_gram32_run64_eq (run_from_eq row29713Orientation.signs 32 33 0x83b9b8a664b576a5b4a5a8748174a843874387a173a143a17541a83171a0a47083b9b8a6a874817483648753a84385438672706287a143a1a831a47060ba83b964b576a5b4a5b0a5817483648753854350438672706273a143a1b861754171a0a47083b964b576a5b4a561a481748364875385438672706273a143a1b8617541b4a0 box29713_13_gram32_run96_eq (run_from_eq row29713Orientation.signs 32 1 0x83b9b8a664b576a5b4a5a8748174a843874387a173a143a17541a83171a0a47083b9b8a6a874817483648753a84385438672706287a143a1a831a47060ba83b964b5 box29713_13_gram32_run128_eq (box29713_13_gram32_run160_eq)))))

private def box29713_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram32_run160 0 0 5 10 (-70341568706652) false).map Grid.toRows)
private def box29713_13_gram32_left : Option (Grid 12) := box29713_13_gram32_leftRows.map Grid.ofRows
private theorem box29713_13_gram32_left_eq : splitChild? row29713Orientation.signs box29713_13_gram32_run160 0 0 5 10 (-70341568706652) false = box29713_13_gram32_left := by decide +kernel

private def box29713_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram32_run160 0 0 5 10 (-70341568706652) true).map Grid.toRows)
private def box29713_13_gram32_right : Option (Grid 12) := box29713_13_gram32_rightRows.map Grid.ofRows
private theorem box29713_13_gram32_right_eq : splitChild? row29713Orientation.signs box29713_13_gram32_run160 0 0 5 10 (-70341568706652) true = box29713_13_gram32_right := by decide +kernel

private def box29713_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram32_left.bind (run row29713Orientation.signs 25 0x83b9b8a6a86583646483856386438543867243a1a831a47063ba83b9b8a664b5b6a576a5b4a5b3a583648672706253a1a831))).map Grid.toRows)
private def box29713_13_gram33_run0 : Option (Grid 12) := box29713_13_gram33_run0Rows.map Grid.ofRows
private theorem box29713_13_gram33_run0_eq : (box29713_13_gram32_left.bind (run row29713Orientation.signs 25 0x83b9b8a6a86583646483856386438543867243a1a831a47063ba83b9b8a664b5b6a576a5b4a5b3a583648672706253a1a831)) = box29713_13_gram33_run0 := by decide +kernel

private theorem box29713_13_gram33_run : box29713_13_gram32_left.bind (run row29713Orientation.signs 25 0x83b9b8a6a86583646483856386438543867243a1a831a47063ba83b9b8a664b5b6a576a5b4a5b3a583648672706253a1a831) = box29713_13_gram33_run0 :=
  box29713_13_gram33_run0_eq

def box29713_13_gram33 : Tree 12 := .close 25 0x83b9b8a6a86583646483856386438543867243a1a831a47063ba83b9b8a664b5b6a576a5b4a5b3a583648672706253a1a831
private theorem box29713_13_gram33_checked : box29713_13_gram33.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box29713_13_gram33_run (by decide +kernel)

private def box29713_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram32_right.bind (run row29713Orientation.signs 1 0xb6a5))).map Grid.toRows)
private def box29713_13_gram34_run0 : Option (Grid 12) := box29713_13_gram34_run0Rows.map Grid.ofRows
private theorem box29713_13_gram34_run0_eq : (box29713_13_gram32_right.bind (run row29713Orientation.signs 1 0xb6a5)) = box29713_13_gram34_run0 := by decide +kernel

private theorem box29713_13_gram34_run : box29713_13_gram32_right.bind (run row29713Orientation.signs 1 0xb6a5) = box29713_13_gram34_run0 :=
  box29713_13_gram34_run0_eq

def box29713_13_gram34 : Tree 12 := .close 1 0xb6a5
private theorem box29713_13_gram34_checked : box29713_13_gram34.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box29713_13_gram34_run (by decide +kernel)

def box29713_13_gram32 : Tree 12 := .split 161 0x83b9b8a664b576a5b4a5a8748174a843874387a173a143a17541a83171a0a47083b9b8a6a874817483648753a84385438672706287a143a1a831a47060ba83b964b576a5b4a5b0a5817483648753854350438672706273a143a1b861754171a0a47083b964b576a5b4a561a481748364875385438672706273a143a1b8617541b4a071a0a47060ba83b964b576a5b4a5b0a561a4817483648753854350438672706287a173a143a1b861754171a0a47060ba83b983648672706287a1b86164b576a5b4a5b0a561a481745043867287a143a1754171a0a4708174a864706287a164b576a5b4a58174a8647541b4a071a0a47060ba64b5b4a5b0a5a8745043706287a143a1b4a071a0a47076a5a874a86485636453706287a143a140a176a071a0a47063ba60bab3a573a561a5b0a5b365a874a864b3a153a1b0a150a140a1a451a031 5 10 (-70341568706652) box29713_13_gram33 box29713_13_gram34
private theorem box29713_13_gram32_checked : box29713_13_gram32.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_gram30_right = true :=
  Tree.checkToFrom_split_eq box29713_13_gram32_run box29713_13_gram32_left_eq box29713_13_gram32_right_eq box29713_13_gram33_checked box29713_13_gram34_checked

def box29713_13_gram30 : Tree 12 := .split 4 0xb6a576a5b07550a1 1 10 (105293067480561) box29713_13_gram31 box29713_13_gram32
private theorem box29713_13_gram30_checked : box29713_13_gram30.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box29713_13_gram30_run box29713_13_gram30_left_eq box29713_13_gram30_right_eq box29713_13_gram31_checked box29713_13_gram32_checked

def box29713_13_gram22 : Tree 12 := .split 5 0xa470504140a1a451a031 5 10 (-78873424027516) box29713_13_gram23 box29713_13_gram30
theorem box29713_13_gram22_checked : box29713_13_gram22.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box29713_13_gram22_run box29713_13_gram22_left_eq box29713_13_gram22_right_eq box29713_13_gram23_checked box29713_13_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
