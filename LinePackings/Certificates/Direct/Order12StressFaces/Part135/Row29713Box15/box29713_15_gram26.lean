module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box15.Bounds

/-! # Gram checks for row 29713 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29713_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram18_right.bind (run row29713Orientation.signs 8 0xa470a87440a15041a47040a1a451a031))).map Grid.toRows)
private def box29713_15_gram26_run0 : Option (Grid 12) := box29713_15_gram26_run0Rows.map Grid.ofRows
private theorem box29713_15_gram26_run0_eq : (box29713_15_gram18_right.bind (run row29713Orientation.signs 8 0xa470a87440a15041a47040a1a451a031)) = box29713_15_gram26_run0 := by decide +kernel

private theorem box29713_15_gram26_run : box29713_15_gram18_right.bind (run row29713Orientation.signs 8 0xa470a87440a15041a47040a1a451a031) = box29713_15_gram26_run0 :=
  box29713_15_gram26_run0_eq

private def box29713_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_15_gram26_run0 0 0 5 10 (-78429708374373) false).map Grid.toRows)
private def box29713_15_gram26_left : Option (Grid 12) := box29713_15_gram26_leftRows.map Grid.ofRows
private theorem box29713_15_gram26_left_eq : splitChild? row29713Orientation.signs box29713_15_gram26_run0 0 0 5 10 (-78429708374373) false = box29713_15_gram26_left := by decide +kernel

private def box29713_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_15_gram26_run0 0 0 5 10 (-78429708374373) true).map Grid.toRows)
private def box29713_15_gram26_right : Option (Grid 12) := box29713_15_gram26_rightRows.map Grid.ofRows
private theorem box29713_15_gram26_right_eq : splitChild? row29713Orientation.signs box29713_15_gram26_run0 0 0 5 10 (-78429708374373) true = box29713_15_gram26_right := by decide +kernel

private def box29713_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram26_left.bind (run row29713Orientation.signs 2 0xb6a5a275))).map Grid.toRows)
private def box29713_15_gram27_run0 : Option (Grid 12) := box29713_15_gram27_run0Rows.map Grid.ofRows
private theorem box29713_15_gram27_run0_eq : (box29713_15_gram26_left.bind (run row29713Orientation.signs 2 0xb6a5a275)) = box29713_15_gram27_run0 := by decide +kernel

private theorem box29713_15_gram27_run : box29713_15_gram26_left.bind (run row29713Orientation.signs 2 0xb6a5a275) = box29713_15_gram27_run0 :=
  box29713_15_gram27_run0_eq

private def box29713_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_15_gram27_run0 0 0 1 10 (105637197648874) false).map Grid.toRows)
private def box29713_15_gram27_left : Option (Grid 12) := box29713_15_gram27_leftRows.map Grid.ofRows
private theorem box29713_15_gram27_left_eq : splitChild? row29713Orientation.signs box29713_15_gram27_run0 0 0 1 10 (105637197648874) false = box29713_15_gram27_left := by decide +kernel

private def box29713_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_15_gram27_run0 0 0 1 10 (105637197648874) true).map Grid.toRows)
private def box29713_15_gram27_right : Option (Grid 12) := box29713_15_gram27_rightRows.map Grid.ofRows
private theorem box29713_15_gram27_right_eq : splitChild? row29713Orientation.signs box29713_15_gram27_run0 0 0 1 10 (105637197648874) true = box29713_15_gram27_right := by decide +kernel

private def box29713_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram27_left.bind (run row29713Orientation.signs 23 0x5041a86440a1a47064b5706287a176a0b4a0b3a071a060bab0a5a87487a1504132a0b0a150a140a1a451a03171a0))).map Grid.toRows)
private def box29713_15_gram28_run0 : Option (Grid 12) := box29713_15_gram28_run0Rows.map Grid.ofRows
private theorem box29713_15_gram28_run0_eq : (box29713_15_gram27_left.bind (run row29713Orientation.signs 23 0x5041a86440a1a47064b5706287a176a0b4a0b3a071a060bab0a5a87487a1504132a0b0a150a140a1a451a03171a0)) = box29713_15_gram28_run0 := by decide +kernel

private theorem box29713_15_gram28_run : box29713_15_gram27_left.bind (run row29713Orientation.signs 23 0x5041a86440a1a47064b5706287a176a0b4a0b3a071a060bab0a5a87487a1504132a0b0a150a140a1a451a03171a0) = box29713_15_gram28_run0 :=
  box29713_15_gram28_run0_eq

private def box29713_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_15_gram28_run0 0 0 5 10 (-86521931111168) false).map Grid.toRows)
private def box29713_15_gram28_left : Option (Grid 12) := box29713_15_gram28_leftRows.map Grid.ofRows
private theorem box29713_15_gram28_left_eq : splitChild? row29713Orientation.signs box29713_15_gram28_run0 0 0 5 10 (-86521931111168) false = box29713_15_gram28_left := by decide +kernel

private def box29713_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_15_gram28_run0 0 0 5 10 (-86521931111168) true).map Grid.toRows)
private def box29713_15_gram28_right : Option (Grid 12) := box29713_15_gram28_rightRows.map Grid.ofRows
private theorem box29713_15_gram28_right_eq : splitChild? row29713Orientation.signs box29713_15_gram28_run0 0 0 5 10 (-86521931111168) true = box29713_15_gram28_right := by decide +kernel

private def box29713_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram28_left.bind (run row29713Orientation.signs 32 0x83b9b8a686b5b3a5a865836485638543b8915341a83163ba83b9b398b8a6438664b5b4a5b3a58174a8648364b154a8438743867287a173a143a1b8915341a831b4a071a0a47083b964b5b4a583648164b1548672706243a1b861b4a0a47063ba76a5b3a561a48174b1548672706287a1534176a075a060ba64b5b6a576a5b4a571a561a5b0a5a87443a150a1a451))).map Grid.toRows)
private def box29713_15_gram29_run0 : Option (Grid 12) := box29713_15_gram29_run0Rows.map Grid.ofRows
private theorem box29713_15_gram29_run0_eq : (box29713_15_gram28_left.bind (run row29713Orientation.signs 32 0x83b9b8a686b5b3a5a865836485638543b8915341a83163ba83b9b398b8a6438664b5b4a5b3a58174a8648364b154a8438743867287a173a143a1b8915341a831b4a071a0a47083b964b5b4a583648164b1548672706243a1b861b4a0a47063ba76a5b3a561a48174b1548672706287a1534176a075a060ba64b5b6a576a5b4a571a561a5b0a5a87443a150a1a451)) = box29713_15_gram29_run0 := by decide +kernel

private def box29713_15_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram29_run0.bind (run row29713Orientation.signs 32 0x83b9b8a686b5b3a5a865836485638543b8915341a83163ba83b9b398b8a6438664b5b4a5b3a58174a8648364b154a8438743867287a173a143a1b8915341a831b4a071a0a47083b964b5b4a58364))).map Grid.toRows)
private def box29713_15_gram29_run32 : Option (Grid 12) := box29713_15_gram29_run32Rows.map Grid.ofRows
private theorem box29713_15_gram29_run32_eq : (box29713_15_gram29_run0.bind (run row29713Orientation.signs 32 0x83b9b8a686b5b3a5a865836485638543b8915341a83163ba83b9b398b8a6438664b5b4a5b3a58174a8648364b154a8438743867287a173a143a1b8915341a831b4a071a0a47083b964b5b4a58364)) = box29713_15_gram29_run32 := by decide +kernel

private def box29713_15_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram29_run32.bind (run row29713Orientation.signs 7 0x83b9b8a686b5b3a5a86583648563))).map Grid.toRows)
private def box29713_15_gram29_run64 : Option (Grid 12) := box29713_15_gram29_run64Rows.map Grid.ofRows
private theorem box29713_15_gram29_run64_eq : (box29713_15_gram29_run32.bind (run row29713Orientation.signs 7 0x83b9b8a686b5b3a5a86583648563)) = box29713_15_gram29_run64 := by decide +kernel

private theorem box29713_15_gram29_run : box29713_15_gram28_left.bind (run row29713Orientation.signs 71 0x83b9b8a686b5b3a5a865836485638543b8915341a83163ba83b9b398b8a6438664b5b4a5b3a58174a8648364b154a8438743867287a173a143a1b8915341a831b4a071a0a47083b964b5b4a583648164b1548672706243a1b861b4a0a47063ba76a5b3a561a48174b1548672706287a1534176a075a060ba64b5b6a576a5b4a571a561a5b0a5a87443a150a1a451) = box29713_15_gram29_run64 :=
  run_from_eq row29713Orientation.signs 32 39 0x83b9b8a686b5b3a5a865836485638543b8915341a83163ba83b9b398b8a6438664b5b4a5b3a58174a8648364b154a8438743867287a173a143a1b8915341a831b4a071a0a47083b964b5b4a583648164b1548672706243a1b861b4a0a47063ba76a5b3a561a48174b1548672706287a1534176a075a060ba64b5b6a576a5b4a571a561a5b0a5a87443a150a1a451 box29713_15_gram29_run0_eq (run_from_eq row29713Orientation.signs 32 7 0x83b9b8a686b5b3a5a865836485638543b8915341a83163ba83b9b398b8a6438664b5b4a5b3a58174a8648364b154a8438743867287a173a143a1b8915341a831b4a071a0a47083b964b5b4a58364 box29713_15_gram29_run32_eq (box29713_15_gram29_run64_eq))

def box29713_15_gram29 : Tree 12 := .close 71 0x83b9b8a686b5b3a5a865836485638543b8915341a83163ba83b9b398b8a6438664b5b4a5b3a58174a8648364b154a8438743867287a173a143a1b8915341a831b4a071a0a47083b964b5b4a583648164b1548672706243a1b861b4a0a47063ba76a5b3a561a48174b1548672706287a1534176a075a060ba64b5b6a576a5b4a571a561a5b0a5a87443a150a1a451
private theorem box29713_15_gram29_checked : box29713_15_gram29.checkToFrom row29713Orientation.signs (fun _ => false) box29713_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box29713_15_gram29_run (by decide +kernel)

private def box29713_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram28_right.bind (run row29713Orientation.signs 32 0x608480648654648385638653854360828672806243a1a470764063ba83b9b8a6438686b564b5b3a5b485a86580a48543708260828062604243a180a1b891b8615341a47083b985a6438686b564b5b4a5b485a865836481544283856385438672706243a1b891b861a831a470324083b9438664b576a5b4a58174836442838672706287b143a1b891b86171a0a4704270754083b964b576a5b4a5817483648672706287b143a1b891b861b7a0b4a071a0a470754064b576a5b4a561a581748672706287b1b891b861b7a071a0a470754061ba76a5b1a542637062b1a0754063ba60bab6a576a5b3a561a5b0a553a150a1))).map Grid.toRows)
private def box29713_15_gram30_run0 : Option (Grid 12) := box29713_15_gram30_run0Rows.map Grid.ofRows
private theorem box29713_15_gram30_run0_eq : (box29713_15_gram28_right.bind (run row29713Orientation.signs 32 0x608480648654648385638653854360828672806243a1a470764063ba83b9b8a6438686b564b5b3a5b485a86580a48543708260828062604243a180a1b891b8615341a47083b985a6438686b564b5b4a5b485a865836481544283856385438672706243a1b891b861a831a470324083b9438664b576a5b4a58174836442838672706287b143a1b891b86171a0a4704270754083b964b576a5b4a5817483648672706287b143a1b891b861b7a0b4a071a0a470754064b576a5b4a561a581748672706287b1b891b861b7a071a0a470754061ba76a5b1a542637062b1a0754063ba60bab6a576a5b3a561a5b0a553a150a1)) = box29713_15_gram30_run0 := by decide +kernel

private def box29713_15_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram30_run0.bind (run row29713Orientation.signs 32 0x608480648654648385638653854360828672806243a1a470764063ba83b9b8a6438686b564b5b3a5b485a86580a48543708260828062604243a180a1b891b8615341a47083b985a6438686b564b5b4a5b485a865836481544283856385438672706243a1b891b861a831a470324083b9438664b576a5b4a58174836442838672706287b143a1b891b86171a0a4704270754083b964b576a5b4a5817483648672706287b143a1b891b861b7a0b4a071a0))).map Grid.toRows)
private def box29713_15_gram30_run32 : Option (Grid 12) := box29713_15_gram30_run32Rows.map Grid.ofRows
private theorem box29713_15_gram30_run32_eq : (box29713_15_gram30_run0.bind (run row29713Orientation.signs 32 0x608480648654648385638653854360828672806243a1a470764063ba83b9b8a6438686b564b5b3a5b485a86580a48543708260828062604243a180a1b891b8615341a47083b985a6438686b564b5b4a5b485a865836481544283856385438672706243a1b891b861a831a470324083b9438664b576a5b4a58174836442838672706287b143a1b891b86171a0a4704270754083b964b576a5b4a5817483648672706287b143a1b891b861b7a0b4a071a0)) = box29713_15_gram30_run32 := by decide +kernel

private def box29713_15_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram30_run32.bind (run row29713Orientation.signs 32 0x608480648654648385638653854360828672806243a1a470764063ba83b9b8a6438686b564b5b3a5b485a86580a48543708260828062604243a180a1b891b8615341a47083b985a6438686b564b5b4a5b485a865836481544283856385438672706243a1b891b861a831a470324083b9))).map Grid.toRows)
private def box29713_15_gram30_run64 : Option (Grid 12) := box29713_15_gram30_run64Rows.map Grid.ofRows
private theorem box29713_15_gram30_run64_eq : (box29713_15_gram30_run32.bind (run row29713Orientation.signs 32 0x608480648654648385638653854360828672806243a1a470764063ba83b9b8a6438686b564b5b3a5b485a86580a48543708260828062604243a180a1b891b8615341a47083b985a6438686b564b5b4a5b485a865836481544283856385438672706243a1b891b861a831a470324083b9)) = box29713_15_gram30_run64 := by decide +kernel

private def box29713_15_gram30_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram30_run64.bind (run row29713Orientation.signs 24 0x608480648654648385638653854360828672806243a1a470764063ba83b9b8a6438686b564b5b3a5b485a86580a48543))).map Grid.toRows)
private def box29713_15_gram30_run96 : Option (Grid 12) := box29713_15_gram30_run96Rows.map Grid.ofRows
private theorem box29713_15_gram30_run96_eq : (box29713_15_gram30_run64.bind (run row29713Orientation.signs 24 0x608480648654648385638653854360828672806243a1a470764063ba83b9b8a6438686b564b5b3a5b485a86580a48543)) = box29713_15_gram30_run96 := by decide +kernel

private theorem box29713_15_gram30_run : box29713_15_gram28_right.bind (run row29713Orientation.signs 120 0x608480648654648385638653854360828672806243a1a470764063ba83b9b8a6438686b564b5b3a5b485a86580a48543708260828062604243a180a1b891b8615341a47083b985a6438686b564b5b4a5b485a865836481544283856385438672706243a1b891b861a831a470324083b9438664b576a5b4a58174836442838672706287b143a1b891b86171a0a4704270754083b964b576a5b4a5817483648672706287b143a1b891b861b7a0b4a071a0a470754064b576a5b4a561a581748672706287b1b891b861b7a071a0a470754061ba76a5b1a542637062b1a0754063ba60bab6a576a5b3a561a5b0a553a150a1) = box29713_15_gram30_run96 :=
  run_from_eq row29713Orientation.signs 32 88 0x608480648654648385638653854360828672806243a1a470764063ba83b9b8a6438686b564b5b3a5b485a86580a48543708260828062604243a180a1b891b8615341a47083b985a6438686b564b5b4a5b485a865836481544283856385438672706243a1b891b861a831a470324083b9438664b576a5b4a58174836442838672706287b143a1b891b86171a0a4704270754083b964b576a5b4a5817483648672706287b143a1b891b861b7a0b4a071a0a470754064b576a5b4a561a581748672706287b1b891b861b7a071a0a470754061ba76a5b1a542637062b1a0754063ba60bab6a576a5b3a561a5b0a553a150a1 box29713_15_gram30_run0_eq (run_from_eq row29713Orientation.signs 32 56 0x608480648654648385638653854360828672806243a1a470764063ba83b9b8a6438686b564b5b3a5b485a86580a48543708260828062604243a180a1b891b8615341a47083b985a6438686b564b5b4a5b485a865836481544283856385438672706243a1b891b861a831a470324083b9438664b576a5b4a58174836442838672706287b143a1b891b86171a0a4704270754083b964b576a5b4a5817483648672706287b143a1b891b861b7a0b4a071a0 box29713_15_gram30_run32_eq (run_from_eq row29713Orientation.signs 32 24 0x608480648654648385638653854360828672806243a1a470764063ba83b9b8a6438686b564b5b3a5b485a86580a48543708260828062604243a180a1b891b8615341a47083b985a6438686b564b5b4a5b485a865836481544283856385438672706243a1b891b861a831a470324083b9 box29713_15_gram30_run64_eq (box29713_15_gram30_run96_eq)))

def box29713_15_gram30 : Tree 12 := .close 120 0x608480648654648385638653854360828672806243a1a470764063ba83b9b8a6438686b564b5b3a5b485a86580a48543708260828062604243a180a1b891b8615341a47083b985a6438686b564b5b4a5b485a865836481544283856385438672706243a1b891b861a831a470324083b9438664b576a5b4a58174836442838672706287b143a1b891b86171a0a4704270754083b964b576a5b4a5817483648672706287b143a1b891b861b7a0b4a071a0a470754064b576a5b4a561a581748672706287b1b891b861b7a071a0a470754061ba76a5b1a542637062b1a0754063ba60bab6a576a5b3a561a5b0a553a150a1
private theorem box29713_15_gram30_checked : box29713_15_gram30.checkToFrom row29713Orientation.signs (fun _ => false) box29713_15_gram28_right = true :=
  Tree.checkToFrom_close_eq box29713_15_gram30_run (by decide +kernel)

def box29713_15_gram28 : Tree 12 := .split 23 0x5041a86440a1a47064b5706287a176a0b4a0b3a071a060bab0a5a87487a1504132a0b0a150a140a1a451a03171a0 5 10 (-86521931111168) box29713_15_gram29 box29713_15_gram30
private theorem box29713_15_gram28_checked : box29713_15_gram28.checkToFrom row29713Orientation.signs (fun _ => false) box29713_15_gram27_left = true :=
  Tree.checkToFrom_split_eq box29713_15_gram28_run box29713_15_gram28_left_eq box29713_15_gram28_right_eq box29713_15_gram29_checked box29713_15_gram30_checked

private def box29713_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram27_right.bind (run row29713Orientation.signs 32 0x8174867287a171a08174a864706287a1531060ba64b576a5b0a5a874817496b187a1b461504176a075a032a071a0b4a564a571a561a560a5a874604387a143a1b0a150a140a1a451a03171a0))).map Grid.toRows)
private def box29713_15_gram31_run0 : Option (Grid 12) := box29713_15_gram31_run0Rows.map Grid.ofRows
private theorem box29713_15_gram31_run0_eq : (box29713_15_gram27_right.bind (run row29713Orientation.signs 32 0x8174867287a171a08174a864706287a1531060ba64b576a5b0a5a874817496b187a1b461504176a075a032a071a0b4a564a571a561a560a5a874604387a143a1b0a150a140a1a451a03171a0)) = box29713_15_gram31_run0 := by decide +kernel

private def box29713_15_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram31_run0.bind (run row29713Orientation.signs 6 0x8174867287a171a08174a864))).map Grid.toRows)
private def box29713_15_gram31_run32 : Option (Grid 12) := box29713_15_gram31_run32Rows.map Grid.ofRows
private theorem box29713_15_gram31_run32_eq : (box29713_15_gram31_run0.bind (run row29713Orientation.signs 6 0x8174867287a171a08174a864)) = box29713_15_gram31_run32 := by decide +kernel

private theorem box29713_15_gram31_run : box29713_15_gram27_right.bind (run row29713Orientation.signs 38 0x8174867287a171a08174a864706287a1531060ba64b576a5b0a5a874817496b187a1b461504176a075a032a071a0b4a564a571a561a560a5a874604387a143a1b0a150a140a1a451a03171a0) = box29713_15_gram31_run32 :=
  run_from_eq row29713Orientation.signs 32 6 0x8174867287a171a08174a864706287a1531060ba64b576a5b0a5a874817496b187a1b461504176a075a032a071a0b4a564a571a561a560a5a874604387a143a1b0a150a140a1a451a03171a0 box29713_15_gram31_run0_eq (box29713_15_gram31_run32_eq)

private def box29713_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_15_gram31_run32 0 0 5 10 (-86521931111168) false).map Grid.toRows)
private def box29713_15_gram31_left : Option (Grid 12) := box29713_15_gram31_leftRows.map Grid.ofRows
private theorem box29713_15_gram31_left_eq : splitChild? row29713Orientation.signs box29713_15_gram31_run32 0 0 5 10 (-86521931111168) false = box29713_15_gram31_left := by decide +kernel

private def box29713_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_15_gram31_run32 0 0 5 10 (-86521931111168) true).map Grid.toRows)
private def box29713_15_gram31_right : Option (Grid 12) := box29713_15_gram31_rightRows.map Grid.ofRows
private theorem box29713_15_gram31_right_eq : splitChild? row29713Orientation.signs box29713_15_gram31_run32 0 0 5 10 (-86521931111168) true = box29713_15_gram31_right := by decide +kernel

private def box29713_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram31_left.bind (run row29713Orientation.signs 24 0xb39696849463867296b187a19681b1a063ba64b5b6a576a5b4a5b3a571a561a5b0a5b36553a450a443a150a1a45175a0))).map Grid.toRows)
private def box29713_15_gram32_run0 : Option (Grid 12) := box29713_15_gram32_run0Rows.map Grid.ofRows
private theorem box29713_15_gram32_run0_eq : (box29713_15_gram31_left.bind (run row29713Orientation.signs 24 0xb39696849463867296b187a19681b1a063ba64b5b6a576a5b4a5b3a571a561a5b0a5b36553a450a443a150a1a45175a0)) = box29713_15_gram32_run0 := by decide +kernel

private theorem box29713_15_gram32_run : box29713_15_gram31_left.bind (run row29713Orientation.signs 24 0xb39696849463867296b187a19681b1a063ba64b5b6a576a5b4a5b3a571a561a5b0a5b36553a450a443a150a1a45175a0) = box29713_15_gram32_run0 :=
  box29713_15_gram32_run0_eq

def box29713_15_gram32 : Tree 12 := .close 24 0xb39696849463867296b187a19681b1a063ba64b5b6a576a5b4a5b3a571a561a5b0a5b36553a450a443a150a1a45175a0
private theorem box29713_15_gram32_checked : box29713_15_gram32.checkToFrom row29713Orientation.signs (fun _ => false) box29713_15_gram31_left = true :=
  Tree.checkToFrom_close_eq box29713_15_gram32_run (by decide +kernel)

private def box29713_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram31_right.bind (run row29713Orientation.signs 32 0xa12021a821a7a28686a5a865a265815452838543a83183b985a64386b3a5a86585435381b861a831324083b961a885a6b3a581744283854387a15381b861a83183b961a885a643868174854387a1b861a83183b961a88174a8648364b1548743867287a1b861a83183b964b5b4a5817483644263867287a173a143a1b861a83171a0a47063ba83b9b3a5b364b154856386727062b86160ba64b5b6a576a5b4a561a5b0a5))).map Grid.toRows)
private def box29713_15_gram33_run0 : Option (Grid 12) := box29713_15_gram33_run0Rows.map Grid.ofRows
private theorem box29713_15_gram33_run0_eq : (box29713_15_gram31_right.bind (run row29713Orientation.signs 32 0xa12021a821a7a28686a5a865a265815452838543a83183b985a64386b3a5a86585435381b861a831324083b961a885a6b3a581744283854387a15381b861a83183b961a885a643868174854387a1b861a83183b961a88174a8648364b1548743867287a1b861a83183b964b5b4a5817483644263867287a173a143a1b861a83171a0a47063ba83b9b3a5b364b154856386727062b86160ba64b5b6a576a5b4a561a5b0a5)) = box29713_15_gram33_run0 := by decide +kernel

private def box29713_15_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram33_run0.bind (run row29713Orientation.signs 32 0xa12021a821a7a28686a5a865a265815452838543a83183b985a64386b3a5a86585435381b861a831324083b961a885a6b3a581744283854387a15381b861a83183b961a885a643868174854387a1b861a83183b961a88174a8648364b1548743867287a1))).map Grid.toRows)
private def box29713_15_gram33_run32 : Option (Grid 12) := box29713_15_gram33_run32Rows.map Grid.ofRows
private theorem box29713_15_gram33_run32_eq : (box29713_15_gram33_run0.bind (run row29713Orientation.signs 32 0xa12021a821a7a28686a5a865a265815452838543a83183b985a64386b3a5a86585435381b861a831324083b961a885a6b3a581744283854387a15381b861a83183b961a885a643868174854387a1b861a83183b961a88174a8648364b1548743867287a1)) = box29713_15_gram33_run32 := by decide +kernel

private def box29713_15_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram33_run32.bind (run row29713Orientation.signs 18 0xa12021a821a7a28686a5a865a265815452838543a83183b985a64386b3a5a86585435381))).map Grid.toRows)
private def box29713_15_gram33_run64 : Option (Grid 12) := box29713_15_gram33_run64Rows.map Grid.ofRows
private theorem box29713_15_gram33_run64_eq : (box29713_15_gram33_run32.bind (run row29713Orientation.signs 18 0xa12021a821a7a28686a5a865a265815452838543a83183b985a64386b3a5a86585435381)) = box29713_15_gram33_run64 := by decide +kernel

private theorem box29713_15_gram33_run : box29713_15_gram31_right.bind (run row29713Orientation.signs 82 0xa12021a821a7a28686a5a865a265815452838543a83183b985a64386b3a5a86585435381b861a831324083b961a885a6b3a581744283854387a15381b861a83183b961a885a643868174854387a1b861a83183b961a88174a8648364b1548743867287a1b861a83183b964b5b4a5817483644263867287a173a143a1b861a83171a0a47063ba83b9b3a5b364b154856386727062b86160ba64b5b6a576a5b4a561a5b0a5) = box29713_15_gram33_run64 :=
  run_from_eq row29713Orientation.signs 32 50 0xa12021a821a7a28686a5a865a265815452838543a83183b985a64386b3a5a86585435381b861a831324083b961a885a6b3a581744283854387a15381b861a83183b961a885a643868174854387a1b861a83183b961a88174a8648364b1548743867287a1b861a83183b964b5b4a5817483644263867287a173a143a1b861a83171a0a47063ba83b9b3a5b364b154856386727062b86160ba64b5b6a576a5b4a561a5b0a5 box29713_15_gram33_run0_eq (run_from_eq row29713Orientation.signs 32 18 0xa12021a821a7a28686a5a865a265815452838543a83183b985a64386b3a5a86585435381b861a831324083b961a885a6b3a581744283854387a15381b861a83183b961a885a643868174854387a1b861a83183b961a88174a8648364b1548743867287a1 box29713_15_gram33_run32_eq (box29713_15_gram33_run64_eq))

def box29713_15_gram33 : Tree 12 := .close 82 0xa12021a821a7a28686a5a865a265815452838543a83183b985a64386b3a5a86585435381b861a831324083b961a885a6b3a581744283854387a15381b861a83183b961a885a643868174854387a1b861a83183b961a88174a8648364b1548743867287a1b861a83183b964b5b4a5817483644263867287a173a143a1b861a83171a0a47063ba83b9b3a5b364b154856386727062b86160ba64b5b6a576a5b4a561a5b0a5
private theorem box29713_15_gram33_checked : box29713_15_gram33.checkToFrom row29713Orientation.signs (fun _ => false) box29713_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box29713_15_gram33_run (by decide +kernel)

def box29713_15_gram31 : Tree 12 := .split 38 0x8174867287a171a08174a864706287a1531060ba64b576a5b0a5a874817496b187a1b461504176a075a032a071a0b4a564a571a561a560a5a874604387a143a1b0a150a140a1a451a03171a0 5 10 (-86521931111168) box29713_15_gram32 box29713_15_gram33
private theorem box29713_15_gram31_checked : box29713_15_gram31.checkToFrom row29713Orientation.signs (fun _ => false) box29713_15_gram27_right = true :=
  Tree.checkToFrom_split_eq box29713_15_gram31_run box29713_15_gram31_left_eq box29713_15_gram31_right_eq box29713_15_gram32_checked box29713_15_gram33_checked

def box29713_15_gram27 : Tree 12 := .split 2 0xb6a5a275 1 10 (105637197648874) box29713_15_gram28 box29713_15_gram31
private theorem box29713_15_gram27_checked : box29713_15_gram27.checkToFrom row29713Orientation.signs (fun _ => false) box29713_15_gram26_left = true :=
  Tree.checkToFrom_split_eq box29713_15_gram27_run box29713_15_gram27_left_eq box29713_15_gram27_right_eq box29713_15_gram28_checked box29713_15_gram31_checked

private def box29713_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram26_right.bind (run row29713Orientation.signs 2 0xb6a576a5))).map Grid.toRows)
private def box29713_15_gram34_run0 : Option (Grid 12) := box29713_15_gram34_run0Rows.map Grid.ofRows
private theorem box29713_15_gram34_run0_eq : (box29713_15_gram26_right.bind (run row29713Orientation.signs 2 0xb6a576a5)) = box29713_15_gram34_run0 := by decide +kernel

private theorem box29713_15_gram34_run : box29713_15_gram26_right.bind (run row29713Orientation.signs 2 0xb6a576a5) = box29713_15_gram34_run0 :=
  box29713_15_gram34_run0_eq

private def box29713_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_15_gram34_run0 0 0 1 10 (105637197648874) false).map Grid.toRows)
private def box29713_15_gram34_left : Option (Grid 12) := box29713_15_gram34_leftRows.map Grid.ofRows
private theorem box29713_15_gram34_left_eq : splitChild? row29713Orientation.signs box29713_15_gram34_run0 0 0 1 10 (105637197648874) false = box29713_15_gram34_left := by decide +kernel

private def box29713_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_15_gram34_run0 0 0 1 10 (105637197648874) true).map Grid.toRows)
private def box29713_15_gram34_right : Option (Grid 12) := box29713_15_gram34_rightRows.map Grid.ofRows
private theorem box29713_15_gram34_right_eq : splitChild? row29713Orientation.signs box29713_15_gram34_run0 0 0 1 10 (105637197648874) true = box29713_15_gram34_right := by decide +kernel

private def box29713_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram34_left.bind (run row29713Orientation.signs 32 0x312032b821b8b398b198b8a6b2a6a28686b5b86581a4a8748364a26442838563a8538543867283a153a143a1b891a541a4704260a25063ba83b9b8a664b5b6a576a5b4a5b3a5b1a575a481a450a4a8745263a843708287a153a143a180a140a1a541b4a071a0a470325083b9b8a681a4a874a86464538672706287a143a140a176a0a470526063ba60bab3a5b0a5b36571a4a874a86487a153a1b0a150a140a1a451a03171a0))).map Grid.toRows)
private def box29713_15_gram35_run0 : Option (Grid 12) := box29713_15_gram35_run0Rows.map Grid.ofRows
private theorem box29713_15_gram35_run0_eq : (box29713_15_gram34_left.bind (run row29713Orientation.signs 32 0x312032b821b8b398b198b8a6b2a6a28686b5b86581a4a8748364a26442838563a8538543867283a153a143a1b891a541a4704260a25063ba83b9b8a664b5b6a576a5b4a5b3a5b1a575a481a450a4a8745263a843708287a153a143a180a140a1a541b4a071a0a470325083b9b8a681a4a874a86464538672706287a143a140a176a0a470526063ba60bab3a5b0a5b36571a4a874a86487a153a1b0a150a140a1a451a03171a0)) = box29713_15_gram35_run0 := by decide +kernel

private def box29713_15_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram35_run0.bind (run row29713Orientation.signs 32 0x312032b821b8b398b198b8a6b2a6a28686b5b86581a4a8748364a26442838563a8538543867283a153a143a1b891a541a4704260a25063ba83b9b8a664b5b6a576a5b4a5b3a5b1a575a481a450a4a8745263a843708287a153a143a180a140a1a541b4a071a0))).map Grid.toRows)
private def box29713_15_gram35_run32 : Option (Grid 12) := box29713_15_gram35_run32Rows.map Grid.ofRows
private theorem box29713_15_gram35_run32_eq : (box29713_15_gram35_run0.bind (run row29713Orientation.signs 32 0x312032b821b8b398b198b8a6b2a6a28686b5b86581a4a8748364a26442838563a8538543867283a153a143a1b891a541a4704260a25063ba83b9b8a664b5b6a576a5b4a5b3a5b1a575a481a450a4a8745263a843708287a153a143a180a140a1a541b4a071a0)) = box29713_15_gram35_run32 := by decide +kernel

private def box29713_15_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram35_run32.bind (run row29713Orientation.signs 19 0x312032b821b8b398b198b8a6b2a6a28686b5b86581a4a8748364a26442838563a85385438672))).map Grid.toRows)
private def box29713_15_gram35_run64 : Option (Grid 12) := box29713_15_gram35_run64Rows.map Grid.ofRows
private theorem box29713_15_gram35_run64_eq : (box29713_15_gram35_run32.bind (run row29713Orientation.signs 19 0x312032b821b8b398b198b8a6b2a6a28686b5b86581a4a8748364a26442838563a85385438672)) = box29713_15_gram35_run64 := by decide +kernel

private theorem box29713_15_gram35_run : box29713_15_gram34_left.bind (run row29713Orientation.signs 83 0x312032b821b8b398b198b8a6b2a6a28686b5b86581a4a8748364a26442838563a8538543867283a153a143a1b891a541a4704260a25063ba83b9b8a664b5b6a576a5b4a5b3a5b1a575a481a450a4a8745263a843708287a153a143a180a140a1a541b4a071a0a470325083b9b8a681a4a874a86464538672706287a143a140a176a0a470526063ba60bab3a5b0a5b36571a4a874a86487a153a1b0a150a140a1a451a03171a0) = box29713_15_gram35_run64 :=
  run_from_eq row29713Orientation.signs 32 51 0x312032b821b8b398b198b8a6b2a6a28686b5b86581a4a8748364a26442838563a8538543867283a153a143a1b891a541a4704260a25063ba83b9b8a664b5b6a576a5b4a5b3a5b1a575a481a450a4a8745263a843708287a153a143a180a140a1a541b4a071a0a470325083b9b8a681a4a874a86464538672706287a143a140a176a0a470526063ba60bab3a5b0a5b36571a4a874a86487a153a1b0a150a140a1a451a03171a0 box29713_15_gram35_run0_eq (run_from_eq row29713Orientation.signs 32 19 0x312032b821b8b398b198b8a6b2a6a28686b5b86581a4a8748364a26442838563a8538543867283a153a143a1b891a541a4704260a25063ba83b9b8a664b5b6a576a5b4a5b3a5b1a575a481a450a4a8745263a843708287a153a143a180a140a1a541b4a071a0 box29713_15_gram35_run32_eq (box29713_15_gram35_run64_eq))

def box29713_15_gram35 : Tree 12 := .close 83 0x312032b821b8b398b198b8a6b2a6a28686b5b86581a4a8748364a26442838563a8538543867283a153a143a1b891a541a4704260a25063ba83b9b8a664b5b6a576a5b4a5b3a5b1a575a481a450a4a8745263a843708287a153a143a180a140a1a541b4a071a0a470325083b9b8a681a4a874a86464538672706287a143a140a176a0a470526063ba60bab3a5b0a5b36571a4a874a86487a153a1b0a150a140a1a451a03171a0
private theorem box29713_15_gram35_checked : box29713_15_gram35.checkToFrom row29713Orientation.signs (fun _ => false) box29713_15_gram34_left = true :=
  Tree.checkToFrom_close_eq box29713_15_gram35_run (by decide +kernel)

private def box29713_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram34_right.bind (run row29713Orientation.signs 28 0x817487a1a86464b5b4a5a87487a1b4a071a0a470706276a060bab0a5a874b0a140a1a470b365b065604387a143a150a140a1a451a03171a0))).map Grid.toRows)
private def box29713_15_gram36_run0 : Option (Grid 12) := box29713_15_gram36_run0Rows.map Grid.ofRows
private theorem box29713_15_gram36_run0_eq : (box29713_15_gram34_right.bind (run row29713Orientation.signs 28 0x817487a1a86464b5b4a5a87487a1b4a071a0a470706276a060bab0a5a874b0a140a1a470b365b065604387a143a150a140a1a451a03171a0)) = box29713_15_gram36_run0 := by decide +kernel

private theorem box29713_15_gram36_run : box29713_15_gram34_right.bind (run row29713Orientation.signs 28 0x817487a1a86464b5b4a5a87487a1b4a071a0a470706276a060bab0a5a874b0a140a1a470b365b065604387a143a150a140a1a451a03171a0) = box29713_15_gram36_run0 :=
  box29713_15_gram36_run0_eq

private def box29713_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_15_gram36_run0 0 0 5 10 (-70337485637578) false).map Grid.toRows)
private def box29713_15_gram36_left : Option (Grid 12) := box29713_15_gram36_leftRows.map Grid.ofRows
private theorem box29713_15_gram36_left_eq : splitChild? row29713Orientation.signs box29713_15_gram36_run0 0 0 5 10 (-70337485637578) false = box29713_15_gram36_left := by decide +kernel

private def box29713_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_15_gram36_run0 0 0 5 10 (-70337485637578) true).map Grid.toRows)
private def box29713_15_gram36_right : Option (Grid 12) := box29713_15_gram36_rightRows.map Grid.ofRows
private theorem box29713_15_gram36_right_eq : splitChild? row29713Orientation.signs box29713_15_gram36_run0 0 0 5 10 (-70337485637578) true = box29713_15_gram36_right := by decide +kernel

private def box29713_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram36_left.bind (run row29713Orientation.signs 32 0x806286b180a1b891a83183b9b3a5b1a5b185b865a865815461838563854343a15341a47083b94386817483648672706287a1b891b861a83183b961a864b576a5b4a5a874817487538543867273a143a1b8617541a83171a0a47083b981748364875385438672706287a1b861a83183b976a5a874817487538543867287a173a143a1b861754171a0a47083b9a864b1a3856386727062b86176a0b1a063ba60ba64b5b6a5b4a5b3a573a561a5b0a58174867287a153a150a1))).map Grid.toRows)
private def box29713_15_gram37_run0 : Option (Grid 12) := box29713_15_gram37_run0Rows.map Grid.ofRows
private theorem box29713_15_gram37_run0_eq : (box29713_15_gram36_left.bind (run row29713Orientation.signs 32 0x806286b180a1b891a83183b9b3a5b1a5b185b865a865815461838563854343a15341a47083b94386817483648672706287a1b891b861a83183b961a864b576a5b4a5a874817487538543867273a143a1b8617541a83171a0a47083b981748364875385438672706287a1b861a83183b976a5a874817487538543867287a173a143a1b861754171a0a47083b9a864b1a3856386727062b86176a0b1a063ba60ba64b5b6a5b4a5b3a573a561a5b0a58174867287a153a150a1)) = box29713_15_gram37_run0 := by decide +kernel

private def box29713_15_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram37_run0.bind (run row29713Orientation.signs 32 0x806286b180a1b891a83183b9b3a5b1a5b185b865a865815461838563854343a15341a47083b94386817483648672706287a1b891b861a83183b961a864b576a5b4a5a874817487538543867273a143a1b8617541a83171a0a47083b981748364875385438672706287a1b861a83183b976a5a87481748753))).map Grid.toRows)
private def box29713_15_gram37_run32 : Option (Grid 12) := box29713_15_gram37_run32Rows.map Grid.ofRows
private theorem box29713_15_gram37_run32_eq : (box29713_15_gram37_run0.bind (run row29713Orientation.signs 32 0x806286b180a1b891a83183b9b3a5b1a5b185b865a865815461838563854343a15341a47083b94386817483648672706287a1b891b861a83183b961a864b576a5b4a5a874817487538543867273a143a1b8617541a83171a0a47083b981748364875385438672706287a1b861a83183b976a5a87481748753)) = box29713_15_gram37_run32 := by decide +kernel

private def box29713_15_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram37_run32.bind (run row29713Orientation.signs 28 0x806286b180a1b891a83183b9b3a5b1a5b185b865a865815461838563854343a15341a47083b94386817483648672706287a1b891b861a831))).map Grid.toRows)
private def box29713_15_gram37_run64 : Option (Grid 12) := box29713_15_gram37_run64Rows.map Grid.ofRows
private theorem box29713_15_gram37_run64_eq : (box29713_15_gram37_run32.bind (run row29713Orientation.signs 28 0x806286b180a1b891a83183b9b3a5b1a5b185b865a865815461838563854343a15341a47083b94386817483648672706287a1b891b861a831)) = box29713_15_gram37_run64 := by decide +kernel

private theorem box29713_15_gram37_run : box29713_15_gram36_left.bind (run row29713Orientation.signs 92 0x806286b180a1b891a83183b9b3a5b1a5b185b865a865815461838563854343a15341a47083b94386817483648672706287a1b891b861a83183b961a864b576a5b4a5a874817487538543867273a143a1b8617541a83171a0a47083b981748364875385438672706287a1b861a83183b976a5a874817487538543867287a173a143a1b861754171a0a47083b9a864b1a3856386727062b86176a0b1a063ba60ba64b5b6a5b4a5b3a573a561a5b0a58174867287a153a150a1) = box29713_15_gram37_run64 :=
  run_from_eq row29713Orientation.signs 32 60 0x806286b180a1b891a83183b9b3a5b1a5b185b865a865815461838563854343a15341a47083b94386817483648672706287a1b891b861a83183b961a864b576a5b4a5a874817487538543867273a143a1b8617541a83171a0a47083b981748364875385438672706287a1b861a83183b976a5a874817487538543867287a173a143a1b861754171a0a47083b9a864b1a3856386727062b86176a0b1a063ba60ba64b5b6a5b4a5b3a573a561a5b0a58174867287a153a150a1 box29713_15_gram37_run0_eq (run_from_eq row29713Orientation.signs 32 28 0x806286b180a1b891a83183b9b3a5b1a5b185b865a865815461838563854343a15341a47083b94386817483648672706287a1b891b861a83183b961a864b576a5b4a5a874817487538543867273a143a1b8617541a83171a0a47083b981748364875385438672706287a1b861a83183b976a5a87481748753 box29713_15_gram37_run32_eq (box29713_15_gram37_run64_eq))

def box29713_15_gram37 : Tree 12 := .close 92 0x806286b180a1b891a83183b9b3a5b1a5b185b865a865815461838563854343a15341a47083b94386817483648672706287a1b891b861a83183b961a864b576a5b4a5a874817487538543867273a143a1b8617541a83171a0a47083b981748364875385438672706287a1b861a83183b976a5a874817487538543867287a173a143a1b861754171a0a47083b9a864b1a3856386727062b86176a0b1a063ba60ba64b5b6a5b4a5b3a573a561a5b0a58174867287a153a150a1
private theorem box29713_15_gram37_checked : box29713_15_gram37.checkToFrom row29713Orientation.signs (fun _ => false) box29713_15_gram36_left = true :=
  Tree.checkToFrom_close_eq box29713_15_gram37_run (by decide +kernel)

private def box29713_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram36_right.bind (run row29713Orientation.signs 1 0xb6a5))).map Grid.toRows)
private def box29713_15_gram38_run0 : Option (Grid 12) := box29713_15_gram38_run0Rows.map Grid.ofRows
private theorem box29713_15_gram38_run0_eq : (box29713_15_gram36_right.bind (run row29713Orientation.signs 1 0xb6a5)) = box29713_15_gram38_run0 := by decide +kernel

private theorem box29713_15_gram38_run : box29713_15_gram36_right.bind (run row29713Orientation.signs 1 0xb6a5) = box29713_15_gram38_run0 :=
  box29713_15_gram38_run0_eq

def box29713_15_gram38 : Tree 12 := .close 1 0xb6a5
private theorem box29713_15_gram38_checked : box29713_15_gram38.checkToFrom row29713Orientation.signs (fun _ => false) box29713_15_gram36_right = true :=
  Tree.checkToFrom_close_eq box29713_15_gram38_run (by decide +kernel)

def box29713_15_gram36 : Tree 12 := .split 28 0x817487a1a86464b5b4a5a87487a1b4a071a0a470706276a060bab0a5a874b0a140a1a470b365b065604387a143a150a140a1a451a03171a0 5 10 (-70337485637578) box29713_15_gram37 box29713_15_gram38
private theorem box29713_15_gram36_checked : box29713_15_gram36.checkToFrom row29713Orientation.signs (fun _ => false) box29713_15_gram34_right = true :=
  Tree.checkToFrom_split_eq box29713_15_gram36_run box29713_15_gram36_left_eq box29713_15_gram36_right_eq box29713_15_gram37_checked box29713_15_gram38_checked

def box29713_15_gram34 : Tree 12 := .split 2 0xb6a576a5 1 10 (105637197648874) box29713_15_gram35 box29713_15_gram36
private theorem box29713_15_gram34_checked : box29713_15_gram34.checkToFrom row29713Orientation.signs (fun _ => false) box29713_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box29713_15_gram34_run box29713_15_gram34_left_eq box29713_15_gram34_right_eq box29713_15_gram35_checked box29713_15_gram36_checked

def box29713_15_gram26 : Tree 12 := .split 8 0xa470a87440a15041a47040a1a451a031 5 10 (-78429708374373) box29713_15_gram27 box29713_15_gram34
theorem box29713_15_gram26_checked : box29713_15_gram26.checkToFrom row29713Orientation.signs (fun _ => false) box29713_15_gram18_right = true :=
  Tree.checkToFrom_split_eq box29713_15_gram26_run box29713_15_gram26_left_eq box29713_15_gram26_right_eq box29713_15_gram27_checked box29713_15_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
