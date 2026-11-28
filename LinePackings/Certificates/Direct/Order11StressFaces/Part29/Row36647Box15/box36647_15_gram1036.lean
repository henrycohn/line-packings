module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_15_gram1036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1035_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
private def box36647_15_gram1036_run0 : Option (Grid 11) := box36647_15_gram1036_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1036_run0_eq : (box36647_15_gram1035_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_15_gram1036_run0 := by decide +kernel

private theorem box36647_15_gram1036_run : box36647_15_gram1035_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_15_gram1036_run0 :=
  box36647_15_gram1036_run0_eq

private def box36647_15_gram1036_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1036_run0 0 0 4 5 (53751889668118) false).map Grid.toRows)
private def box36647_15_gram1036_left : Option (Grid 11) := box36647_15_gram1036_leftRows.map Grid.ofRows
private theorem box36647_15_gram1036_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1036_run0 0 0 4 5 (53751889668118) false = box36647_15_gram1036_left := by decide +kernel

private def box36647_15_gram1036_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1036_run0 0 0 4 5 (53751889668118) true).map Grid.toRows)
private def box36647_15_gram1036_right : Option (Grid 11) := box36647_15_gram1036_rightRows.map Grid.ofRows
private theorem box36647_15_gram1036_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1036_run0 0 0 4 5 (53751889668118) true = box36647_15_gram1036_right := by decide +kernel

private def box36647_15_gram1037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1036_left.bind (run row36647Orientation.signs 2 0x91544251))).map Grid.toRows)
private def box36647_15_gram1037_run0 : Option (Grid 11) := box36647_15_gram1037_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1037_run0_eq : (box36647_15_gram1036_left.bind (run row36647Orientation.signs 2 0x91544251)) = box36647_15_gram1037_run0 := by decide +kernel

private theorem box36647_15_gram1037_run : box36647_15_gram1036_left.bind (run row36647Orientation.signs 2 0x91544251) = box36647_15_gram1037_run0 :=
  box36647_15_gram1037_run0_eq

private def box36647_15_gram1037_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1037_run0 0 0 4 6 (-53751889668118) false).map Grid.toRows)
private def box36647_15_gram1037_left : Option (Grid 11) := box36647_15_gram1037_leftRows.map Grid.ofRows
private theorem box36647_15_gram1037_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1037_run0 0 0 4 6 (-53751889668118) false = box36647_15_gram1037_left := by decide +kernel

private def box36647_15_gram1037_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1037_run0 0 0 4 6 (-53751889668118) true).map Grid.toRows)
private def box36647_15_gram1037_right : Option (Grid 11) := box36647_15_gram1037_rightRows.map Grid.ofRows
private theorem box36647_15_gram1037_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1037_run0 0 0 4 6 (-53751889668118) true = box36647_15_gram1037_right := by decide +kernel

private def box36647_15_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1037_left.bind (run row36647Orientation.signs 2 0x42a66194))).map Grid.toRows)
private def box36647_15_gram1038_run0 : Option (Grid 11) := box36647_15_gram1038_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1038_run0_eq : (box36647_15_gram1037_left.bind (run row36647Orientation.signs 2 0x42a66194)) = box36647_15_gram1038_run0 := by decide +kernel

private theorem box36647_15_gram1038_run : box36647_15_gram1037_left.bind (run row36647Orientation.signs 2 0x42a66194) = box36647_15_gram1038_run0 :=
  box36647_15_gram1038_run0_eq

private def box36647_15_gram1038_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1038_run0 0 0 5 6 (53751889668118) false).map Grid.toRows)
private def box36647_15_gram1038_left : Option (Grid 11) := box36647_15_gram1038_leftRows.map Grid.ofRows
private theorem box36647_15_gram1038_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1038_run0 0 0 5 6 (53751889668118) false = box36647_15_gram1038_left := by decide +kernel

private def box36647_15_gram1038_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1038_run0 0 0 5 6 (53751889668118) true).map Grid.toRows)
private def box36647_15_gram1038_right : Option (Grid 11) := box36647_15_gram1038_rightRows.map Grid.ofRows
private theorem box36647_15_gram1038_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1038_run0 0 0 5 6 (53751889668118) true = box36647_15_gram1038_right := by decide +kernel

private def box36647_15_gram1039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1038_left.bind (run row36647Orientation.signs 8 0x928682a5a465a26560544051502186a150a185615461216561946384986465a2a062605286a14381502131209186a265a165216561949864816465a286a181649154815486a58564546186a46194a465a265915465a25461a26561949564915465a2546121a6a2656194915465a261a5a2659564))).map Grid.toRows)
private def box36647_15_gram1039_run0 : Option (Grid 11) := box36647_15_gram1039_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1039_run0_eq : (box36647_15_gram1038_left.bind (run row36647Orientation.signs 8 0x928682a5a465a26560544051502186a150a185615461216561946384986465a2a062605286a14381502131209186a265a165216561949864816465a286a181649154815486a58564546186a46194a465a265915465a25461a26561949564915465a2546121a6a2656194915465a261a5a2659564)) = box36647_15_gram1039_run0 := by decide +kernel

private def box36647_15_gram1039_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1039_run0.bind (run row36647Orientation.signs 8 0x928682a5a465a26560544051502186a150a185615461216561946384986465a2a062605286a14381502131209186a265a165216561949864816465a286a181649154815486a58564546186a46194a465a265915465a25461a26561949564915465a25461))).map Grid.toRows)
private def box36647_15_gram1039_run8 : Option (Grid 11) := box36647_15_gram1039_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1039_run8_eq : (box36647_15_gram1039_run0.bind (run row36647Orientation.signs 8 0x928682a5a465a26560544051502186a150a185615461216561946384986465a2a062605286a14381502131209186a265a165216561949864816465a286a181649154815486a58564546186a46194a465a265915465a25461a26561949564915465a25461)) = box36647_15_gram1039_run8 := by decide +kernel

private def box36647_15_gram1039_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1039_run8.bind (run row36647Orientation.signs 8 0x928682a5a465a26560544051502186a150a185615461216561946384986465a2a062605286a14381502131209186a265a165216561949864816465a286a181649154815486a58564546186a46194a465a2659154))).map Grid.toRows)
private def box36647_15_gram1039_run16 : Option (Grid 11) := box36647_15_gram1039_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1039_run16_eq : (box36647_15_gram1039_run8.bind (run row36647Orientation.signs 8 0x928682a5a465a26560544051502186a150a185615461216561946384986465a2a062605286a14381502131209186a265a165216561949864816465a286a181649154815486a58564546186a46194a465a2659154)) = box36647_15_gram1039_run16 := by decide +kernel

private def box36647_15_gram1039_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1039_run16.bind (run row36647Orientation.signs 8 0x928682a5a465a26560544051502186a150a185615461216561946384986465a2a062605286a14381502131209186a265a165216561949864816465a286a1816491548154))).map Grid.toRows)
private def box36647_15_gram1039_run24 : Option (Grid 11) := box36647_15_gram1039_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1039_run24_eq : (box36647_15_gram1039_run16.bind (run row36647Orientation.signs 8 0x928682a5a465a26560544051502186a150a185615461216561946384986465a2a062605286a14381502131209186a265a165216561949864816465a286a1816491548154)) = box36647_15_gram1039_run24 := by decide +kernel

private def box36647_15_gram1039_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1039_run24.bind (run row36647Orientation.signs 8 0x928682a5a465a26560544051502186a150a185615461216561946384986465a2a062605286a14381502131209186a265a1652165))).map Grid.toRows)
private def box36647_15_gram1039_run32 : Option (Grid 11) := box36647_15_gram1039_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1039_run32_eq : (box36647_15_gram1039_run24.bind (run row36647Orientation.signs 8 0x928682a5a465a26560544051502186a150a185615461216561946384986465a2a062605286a14381502131209186a265a1652165)) = box36647_15_gram1039_run32 := by decide +kernel

private def box36647_15_gram1039_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1039_run32.bind (run row36647Orientation.signs 8 0x928682a5a465a26560544051502186a150a185615461216561946384986465a2a0626052))).map Grid.toRows)
private def box36647_15_gram1039_run40 : Option (Grid 11) := box36647_15_gram1039_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1039_run40_eq : (box36647_15_gram1039_run32.bind (run row36647Orientation.signs 8 0x928682a5a465a26560544051502186a150a185615461216561946384986465a2a0626052)) = box36647_15_gram1039_run40 := by decide +kernel

private def box36647_15_gram1039_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1039_run40.bind (run row36647Orientation.signs 8 0x928682a5a465a26560544051502186a150a18561))).map Grid.toRows)
private def box36647_15_gram1039_run48 : Option (Grid 11) := box36647_15_gram1039_run48Rows.map Grid.ofRows
private theorem box36647_15_gram1039_run48_eq : (box36647_15_gram1039_run40.bind (run row36647Orientation.signs 8 0x928682a5a465a26560544051502186a150a18561)) = box36647_15_gram1039_run48 := by decide +kernel

private def box36647_15_gram1039_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1039_run48.bind (run row36647Orientation.signs 2 0x928682a5))).map Grid.toRows)
private def box36647_15_gram1039_run56 : Option (Grid 11) := box36647_15_gram1039_run56Rows.map Grid.ofRows
private theorem box36647_15_gram1039_run56_eq : (box36647_15_gram1039_run48.bind (run row36647Orientation.signs 2 0x928682a5)) = box36647_15_gram1039_run56 := by decide +kernel

private theorem box36647_15_gram1039_run : box36647_15_gram1038_left.bind (run row36647Orientation.signs 58 0x928682a5a465a26560544051502186a150a185615461216561946384986465a2a062605286a14381502131209186a265a165216561949864816465a286a181649154815486a58564546186a46194a465a265915465a25461a26561949564915465a2546121a6a2656194915465a261a5a2659564) = box36647_15_gram1039_run56 :=
  run_from_eq row36647Orientation.signs 8 50 0x928682a5a465a26560544051502186a150a185615461216561946384986465a2a062605286a14381502131209186a265a165216561949864816465a286a181649154815486a58564546186a46194a465a265915465a25461a26561949564915465a2546121a6a2656194915465a261a5a2659564 box36647_15_gram1039_run0_eq (run_from_eq row36647Orientation.signs 8 42 0x928682a5a465a26560544051502186a150a185615461216561946384986465a2a062605286a14381502131209186a265a165216561949864816465a286a181649154815486a58564546186a46194a465a265915465a25461a26561949564915465a25461 box36647_15_gram1039_run8_eq (run_from_eq row36647Orientation.signs 8 34 0x928682a5a465a26560544051502186a150a185615461216561946384986465a2a062605286a14381502131209186a265a165216561949864816465a286a181649154815486a58564546186a46194a465a2659154 box36647_15_gram1039_run16_eq (run_from_eq row36647Orientation.signs 8 26 0x928682a5a465a26560544051502186a150a185615461216561946384986465a2a062605286a14381502131209186a265a165216561949864816465a286a1816491548154 box36647_15_gram1039_run24_eq (run_from_eq row36647Orientation.signs 8 18 0x928682a5a465a26560544051502186a150a185615461216561946384986465a2a062605286a14381502131209186a265a1652165 box36647_15_gram1039_run32_eq (run_from_eq row36647Orientation.signs 8 10 0x928682a5a465a26560544051502186a150a185615461216561946384986465a2a0626052 box36647_15_gram1039_run40_eq (run_from_eq row36647Orientation.signs 8 2 0x928682a5a465a26560544051502186a150a18561 box36647_15_gram1039_run48_eq (box36647_15_gram1039_run56_eq)))))))

private def box36647_15_gram1039_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1039_run56 0 0 4 6 (-78309170554478) false).map Grid.toRows)
private def box36647_15_gram1039_left : Option (Grid 11) := box36647_15_gram1039_leftRows.map Grid.ofRows
private theorem box36647_15_gram1039_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1039_run56 0 0 4 6 (-78309170554478) false = box36647_15_gram1039_left := by decide +kernel

private def box36647_15_gram1039_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1039_run56 0 0 4 6 (-78309170554478) true).map Grid.toRows)
private def box36647_15_gram1039_right : Option (Grid 11) := box36647_15_gram1039_rightRows.map Grid.ofRows
private theorem box36647_15_gram1039_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1039_run56 0 0 4 6 (-78309170554478) true = box36647_15_gram1039_right := by decide +kernel

private def box36647_15_gram1040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1039_left.bind (run row36647Orientation.signs 8 0x90629052605195709270509772969286957676547083807387927692749280929072506290416041749682967296928682a5426540659864956476546054708365a287927692749286a180a150a185615461605140515021928682a5a2654265a16521656194986485649164816465a2a0625461))).map Grid.toRows)
private def box36647_15_gram1040_run0 : Option (Grid 11) := box36647_15_gram1040_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1040_run0_eq : (box36647_15_gram1039_left.bind (run row36647Orientation.signs 8 0x90629052605195709270509772969286957676547083807387927692749280929072506290416041749682967296928682a5426540659864956476546054708365a287927692749286a180a150a185615461605140515021928682a5a2654265a16521656194986485649164816465a2a0625461)) = box36647_15_gram1040_run0 := by decide +kernel

private def box36647_15_gram1040_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1040_run0.bind (run row36647Orientation.signs 8 0x90629052605195709270509772969286957676547083807387927692749280929072506290416041749682967296928682a5426540659864956476546054708365a287927692749286a180a150a185615461605140515021928682a5a2654265a1652165))).map Grid.toRows)
private def box36647_15_gram1040_run8 : Option (Grid 11) := box36647_15_gram1040_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1040_run8_eq : (box36647_15_gram1040_run0.bind (run row36647Orientation.signs 8 0x90629052605195709270509772969286957676547083807387927692749280929072506290416041749682967296928682a5426540659864956476546054708365a287927692749286a180a150a185615461605140515021928682a5a2654265a1652165)) = box36647_15_gram1040_run8 := by decide +kernel

private def box36647_15_gram1040_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1040_run8.bind (run row36647Orientation.signs 8 0x90629052605195709270509772969286957676547083807387927692749280929072506290416041749682967296928682a5426540659864956476546054708365a287927692749286a180a150a1856154616051))).map Grid.toRows)
private def box36647_15_gram1040_run16 : Option (Grid 11) := box36647_15_gram1040_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1040_run16_eq : (box36647_15_gram1040_run8.bind (run row36647Orientation.signs 8 0x90629052605195709270509772969286957676547083807387927692749280929072506290416041749682967296928682a5426540659864956476546054708365a287927692749286a180a150a1856154616051)) = box36647_15_gram1040_run16 := by decide +kernel

private def box36647_15_gram1040_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1040_run16.bind (run row36647Orientation.signs 8 0x90629052605195709270509772969286957676547083807387927692749280929072506290416041749682967296928682a5426540659864956476546054708365a28792))).map Grid.toRows)
private def box36647_15_gram1040_run24 : Option (Grid 11) := box36647_15_gram1040_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1040_run24_eq : (box36647_15_gram1040_run16.bind (run row36647Orientation.signs 8 0x90629052605195709270509772969286957676547083807387927692749280929072506290416041749682967296928682a5426540659864956476546054708365a28792)) = box36647_15_gram1040_run24 := by decide +kernel

private def box36647_15_gram1040_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1040_run24.bind (run row36647Orientation.signs 8 0x90629052605195709270509772969286957676547083807387927692749280929072506290416041749682967296928682a54265))).map Grid.toRows)
private def box36647_15_gram1040_run32 : Option (Grid 11) := box36647_15_gram1040_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1040_run32_eq : (box36647_15_gram1040_run24.bind (run row36647Orientation.signs 8 0x90629052605195709270509772969286957676547083807387927692749280929072506290416041749682967296928682a54265)) = box36647_15_gram1040_run32 := by decide +kernel

private def box36647_15_gram1040_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1040_run32.bind (run row36647Orientation.signs 8 0x906290526051957092705097729692869576765470838073879276927492809290725062))).map Grid.toRows)
private def box36647_15_gram1040_run40 : Option (Grid 11) := box36647_15_gram1040_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1040_run40_eq : (box36647_15_gram1040_run32.bind (run row36647Orientation.signs 8 0x906290526051957092705097729692869576765470838073879276927492809290725062)) = box36647_15_gram1040_run40 := by decide +kernel

private def box36647_15_gram1040_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1040_run40.bind (run row36647Orientation.signs 8 0x9062905260519570927050977296928695767654))).map Grid.toRows)
private def box36647_15_gram1040_run48 : Option (Grid 11) := box36647_15_gram1040_run48Rows.map Grid.ofRows
private theorem box36647_15_gram1040_run48_eq : (box36647_15_gram1040_run40.bind (run row36647Orientation.signs 8 0x9062905260519570927050977296928695767654)) = box36647_15_gram1040_run48 := by decide +kernel

private def box36647_15_gram1040_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1040_run48.bind (run row36647Orientation.signs 2 0x90629052))).map Grid.toRows)
private def box36647_15_gram1040_run56 : Option (Grid 11) := box36647_15_gram1040_run56Rows.map Grid.ofRows
private theorem box36647_15_gram1040_run56_eq : (box36647_15_gram1040_run48.bind (run row36647Orientation.signs 2 0x90629052)) = box36647_15_gram1040_run56 := by decide +kernel

private theorem box36647_15_gram1040_run : box36647_15_gram1039_left.bind (run row36647Orientation.signs 58 0x90629052605195709270509772969286957676547083807387927692749280929072506290416041749682967296928682a5426540659864956476546054708365a287927692749286a180a150a185615461605140515021928682a5a2654265a16521656194986485649164816465a2a0625461) = box36647_15_gram1040_run56 :=
  run_from_eq row36647Orientation.signs 8 50 0x90629052605195709270509772969286957676547083807387927692749280929072506290416041749682967296928682a5426540659864956476546054708365a287927692749286a180a150a185615461605140515021928682a5a2654265a16521656194986485649164816465a2a0625461 box36647_15_gram1040_run0_eq (run_from_eq row36647Orientation.signs 8 42 0x90629052605195709270509772969286957676547083807387927692749280929072506290416041749682967296928682a5426540659864956476546054708365a287927692749286a180a150a185615461605140515021928682a5a2654265a1652165 box36647_15_gram1040_run8_eq (run_from_eq row36647Orientation.signs 8 34 0x90629052605195709270509772969286957676547083807387927692749280929072506290416041749682967296928682a5426540659864956476546054708365a287927692749286a180a150a1856154616051 box36647_15_gram1040_run16_eq (run_from_eq row36647Orientation.signs 8 26 0x90629052605195709270509772969286957676547083807387927692749280929072506290416041749682967296928682a5426540659864956476546054708365a28792 box36647_15_gram1040_run24_eq (run_from_eq row36647Orientation.signs 8 18 0x90629052605195709270509772969286957676547083807387927692749280929072506290416041749682967296928682a54265 box36647_15_gram1040_run32_eq (run_from_eq row36647Orientation.signs 8 10 0x906290526051957092705097729692869576765470838073879276927492809290725062 box36647_15_gram1040_run40_eq (run_from_eq row36647Orientation.signs 8 2 0x9062905260519570927050977296928695767654 box36647_15_gram1040_run48_eq (box36647_15_gram1040_run56_eq)))))))

def box36647_15_gram1040 : Tree 11 := .close 58 0x90629052605195709270509772969286957676547083807387927692749280929072506290416041749682967296928682a5426540659864956476546054708365a287927692749286a180a150a185615461605140515021928682a5a2654265a16521656194986485649164816465a2a0625461
private theorem box36647_15_gram1040_checked : box36647_15_gram1040.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1039_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1040_run (by decide +kernel)

private def box36647_15_gram1041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1039_right.bind (run row36647Orientation.signs 8 0x70637692709260926372907290627642638131a032707420421092a6749672964296928682a5a965406598649564856476546054708365a28792769274926092a9629562a06280625062605286a1a981a3815461a3615061904160414021421092a682a54265a165216540656194a96498648564916481646054a96250626381546150616041))).map Grid.toRows)
private def box36647_15_gram1041_run0 : Option (Grid 11) := box36647_15_gram1041_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1041_run0_eq : (box36647_15_gram1039_right.bind (run row36647Orientation.signs 8 0x70637692709260926372907290627642638131a032707420421092a6749672964296928682a5a965406598649564856476546054708365a28792769274926092a9629562a06280625062605286a1a981a3815461a3615061904160414021421092a682a54265a165216540656194a96498648564916481646054a96250626381546150616041)) = box36647_15_gram1041_run0 := by decide +kernel

private def box36647_15_gram1041_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1041_run0.bind (run row36647Orientation.signs 8 0x70637692709260926372907290627642638131a032707420421092a6749672964296928682a5a965406598649564856476546054708365a28792769274926092a9629562a06280625062605286a1a981a3815461a3615061904160414021421092a682a54265a165216540656194a964986485649164))).map Grid.toRows)
private def box36647_15_gram1041_run8 : Option (Grid 11) := box36647_15_gram1041_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1041_run8_eq : (box36647_15_gram1041_run0.bind (run row36647Orientation.signs 8 0x70637692709260926372907290627642638131a032707420421092a6749672964296928682a5a965406598649564856476546054708365a28792769274926092a9629562a06280625062605286a1a981a3815461a3615061904160414021421092a682a54265a165216540656194a964986485649164)) = box36647_15_gram1041_run8 := by decide +kernel

private def box36647_15_gram1041_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1041_run8.bind (run row36647Orientation.signs 8 0x70637692709260926372907290627642638131a032707420421092a6749672964296928682a5a965406598649564856476546054708365a28792769274926092a9629562a06280625062605286a1a981a3815461a3615061904160414021421092a682a54265))).map Grid.toRows)
private def box36647_15_gram1041_run16 : Option (Grid 11) := box36647_15_gram1041_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1041_run16_eq : (box36647_15_gram1041_run8.bind (run row36647Orientation.signs 8 0x70637692709260926372907290627642638131a032707420421092a6749672964296928682a5a965406598649564856476546054708365a28792769274926092a9629562a06280625062605286a1a981a3815461a3615061904160414021421092a682a54265)) = box36647_15_gram1041_run16 := by decide +kernel

private def box36647_15_gram1041_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1041_run16.bind (run row36647Orientation.signs 8 0x70637692709260926372907290627642638131a032707420421092a6749672964296928682a5a965406598649564856476546054708365a28792769274926092a9629562a06280625062605286a1a981a3815461a361))).map Grid.toRows)
private def box36647_15_gram1041_run24 : Option (Grid 11) := box36647_15_gram1041_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1041_run24_eq : (box36647_15_gram1041_run16.bind (run row36647Orientation.signs 8 0x70637692709260926372907290627642638131a032707420421092a6749672964296928682a5a965406598649564856476546054708365a28792769274926092a9629562a06280625062605286a1a981a3815461a361)) = box36647_15_gram1041_run24 := by decide +kernel

private def box36647_15_gram1041_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1041_run24.bind (run row36647Orientation.signs 8 0x70637692709260926372907290627642638131a032707420421092a6749672964296928682a5a965406598649564856476546054708365a28792769274926092a9629562a062))).map Grid.toRows)
private def box36647_15_gram1041_run32 : Option (Grid 11) := box36647_15_gram1041_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1041_run32_eq : (box36647_15_gram1041_run24.bind (run row36647Orientation.signs 8 0x70637692709260926372907290627642638131a032707420421092a6749672964296928682a5a965406598649564856476546054708365a28792769274926092a9629562a062)) = box36647_15_gram1041_run32 := by decide +kernel

private def box36647_15_gram1041_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1041_run32.bind (run row36647Orientation.signs 8 0x70637692709260926372907290627642638131a032707420421092a6749672964296928682a5a9654065986495648564765460547083))).map Grid.toRows)
private def box36647_15_gram1041_run40 : Option (Grid 11) := box36647_15_gram1041_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1041_run40_eq : (box36647_15_gram1041_run32.bind (run row36647Orientation.signs 8 0x70637692709260926372907290627642638131a032707420421092a6749672964296928682a5a9654065986495648564765460547083)) = box36647_15_gram1041_run40 := by decide +kernel

private def box36647_15_gram1041_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1041_run40.bind (run row36647Orientation.signs 8 0x70637692709260926372907290627642638131a032707420421092a6749672964296928682a5))).map Grid.toRows)
private def box36647_15_gram1041_run48 : Option (Grid 11) := box36647_15_gram1041_run48Rows.map Grid.ofRows
private theorem box36647_15_gram1041_run48_eq : (box36647_15_gram1041_run40.bind (run row36647Orientation.signs 8 0x70637692709260926372907290627642638131a032707420421092a6749672964296928682a5)) = box36647_15_gram1041_run48 := by decide +kernel

private def box36647_15_gram1041_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1041_run48.bind (run row36647Orientation.signs 8 0x70637692709260926372907290627642638131a03270))).map Grid.toRows)
private def box36647_15_gram1041_run56 : Option (Grid 11) := box36647_15_gram1041_run56Rows.map Grid.ofRows
private theorem box36647_15_gram1041_run56_eq : (box36647_15_gram1041_run48.bind (run row36647Orientation.signs 8 0x70637692709260926372907290627642638131a03270)) = box36647_15_gram1041_run56 := by decide +kernel

private def box36647_15_gram1041_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1041_run56.bind (run row36647Orientation.signs 3 0x706376927092))).map Grid.toRows)
private def box36647_15_gram1041_run64 : Option (Grid 11) := box36647_15_gram1041_run64Rows.map Grid.ofRows
private theorem box36647_15_gram1041_run64_eq : (box36647_15_gram1041_run56.bind (run row36647Orientation.signs 3 0x706376927092)) = box36647_15_gram1041_run64 := by decide +kernel

private theorem box36647_15_gram1041_run : box36647_15_gram1039_right.bind (run row36647Orientation.signs 67 0x70637692709260926372907290627642638131a032707420421092a6749672964296928682a5a965406598649564856476546054708365a28792769274926092a9629562a06280625062605286a1a981a3815461a3615061904160414021421092a682a54265a165216540656194a96498648564916481646054a96250626381546150616041) = box36647_15_gram1041_run64 :=
  run_from_eq row36647Orientation.signs 8 59 0x70637692709260926372907290627642638131a032707420421092a6749672964296928682a5a965406598649564856476546054708365a28792769274926092a9629562a06280625062605286a1a981a3815461a3615061904160414021421092a682a54265a165216540656194a96498648564916481646054a96250626381546150616041 box36647_15_gram1041_run0_eq (run_from_eq row36647Orientation.signs 8 51 0x70637692709260926372907290627642638131a032707420421092a6749672964296928682a5a965406598649564856476546054708365a28792769274926092a9629562a06280625062605286a1a981a3815461a3615061904160414021421092a682a54265a165216540656194a964986485649164 box36647_15_gram1041_run8_eq (run_from_eq row36647Orientation.signs 8 43 0x70637692709260926372907290627642638131a032707420421092a6749672964296928682a5a965406598649564856476546054708365a28792769274926092a9629562a06280625062605286a1a981a3815461a3615061904160414021421092a682a54265 box36647_15_gram1041_run16_eq (run_from_eq row36647Orientation.signs 8 35 0x70637692709260926372907290627642638131a032707420421092a6749672964296928682a5a965406598649564856476546054708365a28792769274926092a9629562a06280625062605286a1a981a3815461a361 box36647_15_gram1041_run24_eq (run_from_eq row36647Orientation.signs 8 27 0x70637692709260926372907290627642638131a032707420421092a6749672964296928682a5a965406598649564856476546054708365a28792769274926092a9629562a062 box36647_15_gram1041_run32_eq (run_from_eq row36647Orientation.signs 8 19 0x70637692709260926372907290627642638131a032707420421092a6749672964296928682a5a9654065986495648564765460547083 box36647_15_gram1041_run40_eq (run_from_eq row36647Orientation.signs 8 11 0x70637692709260926372907290627642638131a032707420421092a6749672964296928682a5 box36647_15_gram1041_run48_eq (run_from_eq row36647Orientation.signs 8 3 0x70637692709260926372907290627642638131a03270 box36647_15_gram1041_run56_eq (box36647_15_gram1041_run64_eq))))))))

def box36647_15_gram1041 : Tree 11 := .close 67 0x70637692709260926372907290627642638131a032707420421092a6749672964296928682a5a965406598649564856476546054708365a28792769274926092a9629562a06280625062605286a1a981a3815461a3615061904160414021421092a682a54265a165216540656194a96498648564916481646054a96250626381546150616041
private theorem box36647_15_gram1041_checked : box36647_15_gram1041.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1039_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1041_run (by decide +kernel)

def box36647_15_gram1039 : Tree 11 := .split 58 0x928682a5a465a26560544051502186a150a185615461216561946384986465a2a062605286a14381502131209186a265a165216561949864816465a286a181649154815486a58564546186a46194a465a265915465a25461a26561949564915465a2546121a6a2656194915465a261a5a2659564 4 6 (-78309170554478) box36647_15_gram1040 box36647_15_gram1041
private theorem box36647_15_gram1039_checked : box36647_15_gram1039.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1038_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1039_run box36647_15_gram1039_left_eq box36647_15_gram1039_right_eq box36647_15_gram1040_checked box36647_15_gram1041_checked

private def box36647_15_gram1042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1038_right.bind (run row36647Orientation.signs 3 0x21a6a2654265))).map Grid.toRows)
private def box36647_15_gram1042_run0 : Option (Grid 11) := box36647_15_gram1042_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1042_run0_eq : (box36647_15_gram1038_right.bind (run row36647Orientation.signs 3 0x21a6a2654265)) = box36647_15_gram1042_run0 := by decide +kernel

private theorem box36647_15_gram1042_run : box36647_15_gram1038_right.bind (run row36647Orientation.signs 3 0x21a6a2654265) = box36647_15_gram1042_run0 :=
  box36647_15_gram1042_run0_eq

private def box36647_15_gram1042_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1042_run0 0 0 4 5 (29194608781758) false).map Grid.toRows)
private def box36647_15_gram1042_left : Option (Grid 11) := box36647_15_gram1042_leftRows.map Grid.ofRows
private theorem box36647_15_gram1042_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1042_run0 0 0 4 5 (29194608781758) false = box36647_15_gram1042_left := by decide +kernel

private def box36647_15_gram1042_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1042_run0 0 0 4 5 (29194608781758) true).map Grid.toRows)
private def box36647_15_gram1042_right : Option (Grid 11) := box36647_15_gram1042_rightRows.map Grid.ofRows
private theorem box36647_15_gram1042_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1042_run0 0 0 4 5 (29194608781758) true = box36647_15_gram1042_right := by decide +kernel

private def box36647_15_gram1043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1042_left.bind (run row36647Orientation.signs 5 0x615221a6619491544251))).map Grid.toRows)
private def box36647_15_gram1043_run0 : Option (Grid 11) := box36647_15_gram1043_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1043_run0_eq : (box36647_15_gram1042_left.bind (run row36647Orientation.signs 5 0x615221a6619491544251)) = box36647_15_gram1043_run0 := by decide +kernel

private theorem box36647_15_gram1043_run : box36647_15_gram1042_left.bind (run row36647Orientation.signs 5 0x615221a6619491544251) = box36647_15_gram1043_run0 :=
  box36647_15_gram1043_run0_eq

private def box36647_15_gram1043_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1043_run0 0 0 4 6 (-78309170554478) false).map Grid.toRows)
private def box36647_15_gram1043_left : Option (Grid 11) := box36647_15_gram1043_leftRows.map Grid.ofRows
private theorem box36647_15_gram1043_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1043_run0 0 0 4 6 (-78309170554478) false = box36647_15_gram1043_left := by decide +kernel

private def box36647_15_gram1043_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1043_run0 0 0 4 6 (-78309170554478) true).map Grid.toRows)
private def box36647_15_gram1043_right : Option (Grid 11) := box36647_15_gram1043_rightRows.map Grid.ofRows
private theorem box36647_15_gram1043_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1043_run0 0 0 4 6 (-78309170554478) true = box36647_15_gram1043_right := by decide +kernel

private def box36647_15_gram1044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1043_left.bind (run row36647Orientation.signs 8 0x6384986486a1816486a181644051502121a686a5819461948564916486a561948564))).map Grid.toRows)
private def box36647_15_gram1044_run0 : Option (Grid 11) := box36647_15_gram1044_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1044_run0_eq : (box36647_15_gram1043_left.bind (run row36647Orientation.signs 8 0x6384986486a1816486a181644051502121a686a5819461948564916486a561948564)) = box36647_15_gram1044_run0 := by decide +kernel

private def box36647_15_gram1044_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1044_run0.bind (run row36647Orientation.signs 8 0x6384986486a1816486a181644051502121a6))).map Grid.toRows)
private def box36647_15_gram1044_run8 : Option (Grid 11) := box36647_15_gram1044_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1044_run8_eq : (box36647_15_gram1044_run0.bind (run row36647Orientation.signs 8 0x6384986486a1816486a181644051502121a6)) = box36647_15_gram1044_run8 := by decide +kernel

private def box36647_15_gram1044_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1044_run8.bind (run row36647Orientation.signs 1 0x6384))).map Grid.toRows)
private def box36647_15_gram1044_run16 : Option (Grid 11) := box36647_15_gram1044_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1044_run16_eq : (box36647_15_gram1044_run8.bind (run row36647Orientation.signs 1 0x6384)) = box36647_15_gram1044_run16 := by decide +kernel

private theorem box36647_15_gram1044_run : box36647_15_gram1043_left.bind (run row36647Orientation.signs 17 0x6384986486a1816486a181644051502121a686a5819461948564916486a561948564) = box36647_15_gram1044_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x6384986486a1816486a181644051502121a686a5819461948564916486a561948564 box36647_15_gram1044_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x6384986486a1816486a181644051502121a6 box36647_15_gram1044_run8_eq (box36647_15_gram1044_run16_eq))

private def box36647_15_gram1044_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1044_run16 0 0 5 6 (78309170554478) false).map Grid.toRows)
private def box36647_15_gram1044_left : Option (Grid 11) := box36647_15_gram1044_leftRows.map Grid.ofRows
private theorem box36647_15_gram1044_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1044_run16 0 0 5 6 (78309170554478) false = box36647_15_gram1044_left := by decide +kernel

private def box36647_15_gram1044_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1044_run16 0 0 5 6 (78309170554478) true).map Grid.toRows)
private def box36647_15_gram1044_right : Option (Grid 11) := box36647_15_gram1044_rightRows.map Grid.ofRows
private theorem box36647_15_gram1044_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1044_run16 0 0 5 6 (78309170554478) true = box36647_15_gram1044_right := by decide +kernel

private def box36647_15_gram1045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1044_left.bind (run row36647Orientation.signs 8 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264725460547083a07387927492809240725062a381803131a04210509792868264725460547083a0738792749280924072a062a3815061803131a04210749692868264765472546092907240724210749676547083809290724072a0625062a3817496765470838792769280926092907290416041421074969286406576546054708387927692809250626052a361506190416041749682969286986476547692749286a16381405150213120928682a5a2654265216595648564916481646152))).map Grid.toRows)
private def box36647_15_gram1045_run0 : Option (Grid 11) := box36647_15_gram1045_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1045_run0_eq : (box36647_15_gram1044_left.bind (run row36647Orientation.signs 8 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264725460547083a07387927492809240725062a381803131a04210509792868264725460547083a0738792749280924072a062a3815061803131a04210749692868264765472546092907240724210749676547083809290724072a0625062a3817496765470838792769280926092907290416041421074969286406576546054708387927692809250626052a361506190416041749682969286986476547692749286a16381405150213120928682a5a2654265216595648564916481646152)) = box36647_15_gram1045_run0 := by decide +kernel

private def box36647_15_gram1045_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1045_run0.bind (run row36647Orientation.signs 8 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264725460547083a07387927492809240725062a381803131a04210509792868264725460547083a0738792749280924072a062a3815061803131a04210749692868264765472546092907240724210749676547083809290724072a0625062a3817496765470838792769280926092907290416041421074969286406576546054708387927692809250626052a361506190416041749682969286986476547692749286a16381405150213120928682a5))).map Grid.toRows)
private def box36647_15_gram1045_run8 : Option (Grid 11) := box36647_15_gram1045_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1045_run8_eq : (box36647_15_gram1045_run0.bind (run row36647Orientation.signs 8 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264725460547083a07387927492809240725062a381803131a04210509792868264725460547083a0738792749280924072a062a3815061803131a04210749692868264765472546092907240724210749676547083809290724072a0625062a3817496765470838792769280926092907290416041421074969286406576546054708387927692809250626052a361506190416041749682969286986476547692749286a16381405150213120928682a5)) = box36647_15_gram1045_run8 := by decide +kernel

private def box36647_15_gram1045_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1045_run8.bind (run row36647Orientation.signs 8 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264725460547083a07387927492809240725062a381803131a04210509792868264725460547083a0738792749280924072a062a3815061803131a04210749692868264765472546092907240724210749676547083809290724072a0625062a3817496765470838792769280926092907290416041421074969286406576546054708387927692809250626052a361506190416041749682969286986476547692))).map Grid.toRows)
private def box36647_15_gram1045_run16 : Option (Grid 11) := box36647_15_gram1045_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1045_run16_eq : (box36647_15_gram1045_run8.bind (run row36647Orientation.signs 8 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264725460547083a07387927492809240725062a381803131a04210509792868264725460547083a0738792749280924072a062a3815061803131a04210749692868264765472546092907240724210749676547083809290724072a0625062a3817496765470838792769280926092907290416041421074969286406576546054708387927692809250626052a361506190416041749682969286986476547692)) = box36647_15_gram1045_run16 := by decide +kernel

private def box36647_15_gram1045_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1045_run16.bind (run row36647Orientation.signs 8 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264725460547083a07387927492809240725062a381803131a04210509792868264725460547083a0738792749280924072a062a3815061803131a04210749692868264765472546092907240724210749676547083809290724072a0625062a3817496765470838792769280926092907290416041421074969286406576546054708387927692809250626052a3615061))).map Grid.toRows)
private def box36647_15_gram1045_run24 : Option (Grid 11) := box36647_15_gram1045_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1045_run24_eq : (box36647_15_gram1045_run16.bind (run row36647Orientation.signs 8 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264725460547083a07387927492809240725062a381803131a04210509792868264725460547083a0738792749280924072a062a3815061803131a04210749692868264765472546092907240724210749676547083809290724072a0625062a3817496765470838792769280926092907290416041421074969286406576546054708387927692809250626052a3615061)) = box36647_15_gram1045_run24 := by decide +kernel

private def box36647_15_gram1045_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1045_run24.bind (run row36647Orientation.signs 8 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264725460547083a07387927492809240725062a381803131a04210509792868264725460547083a0738792749280924072a062a3815061803131a04210749692868264765472546092907240724210749676547083809290724072a0625062a3817496765470838792769280926092907290416041421074969286406576546054))).map Grid.toRows)
private def box36647_15_gram1045_run32 : Option (Grid 11) := box36647_15_gram1045_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1045_run32_eq : (box36647_15_gram1045_run24.bind (run row36647Orientation.signs 8 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264725460547083a07387927492809240725062a381803131a04210509792868264725460547083a0738792749280924072a062a3815061803131a04210749692868264765472546092907240724210749676547083809290724072a0625062a3817496765470838792769280926092907290416041421074969286406576546054)) = box36647_15_gram1045_run32 := by decide +kernel

private def box36647_15_gram1045_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1045_run32.bind (run row36647Orientation.signs 8 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264725460547083a07387927492809240725062a381803131a04210509792868264725460547083a0738792749280924072a062a3815061803131a04210749692868264765472546092907240724210749676547083809290724072a0625062a38174967654708387927692809260929072))).map Grid.toRows)
private def box36647_15_gram1045_run40 : Option (Grid 11) := box36647_15_gram1045_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1045_run40_eq : (box36647_15_gram1045_run32.bind (run row36647Orientation.signs 8 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264725460547083a07387927492809240725062a381803131a04210509792868264725460547083a0738792749280924072a062a3815061803131a04210749692868264765472546092907240724210749676547083809290724072a0625062a38174967654708387927692809260929072)) = box36647_15_gram1045_run40 := by decide +kernel

private def box36647_15_gram1045_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1045_run40.bind (run row36647Orientation.signs 8 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264725460547083a07387927492809240725062a381803131a04210509792868264725460547083a0738792749280924072a062a3815061803131a04210749692868264765472546092907240724210749676547083809290724072a0625062a381))).map Grid.toRows)
private def box36647_15_gram1045_run48 : Option (Grid 11) := box36647_15_gram1045_run48Rows.map Grid.ofRows
private theorem box36647_15_gram1045_run48_eq : (box36647_15_gram1045_run40.bind (run row36647Orientation.signs 8 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264725460547083a07387927492809240725062a381803131a04210509792868264725460547083a0738792749280924072a062a3815061803131a04210749692868264765472546092907240724210749676547083809290724072a0625062a381)) = box36647_15_gram1045_run48 := by decide +kernel

private def box36647_15_gram1045_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1045_run48.bind (run row36647Orientation.signs 8 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264725460547083a07387927492809240725062a381803131a04210509792868264725460547083a0738792749280924072a062a3815061803131a042107496928682647654725460929072407242107496))).map Grid.toRows)
private def box36647_15_gram1045_run56 : Option (Grid 11) := box36647_15_gram1045_run56Rows.map Grid.ofRows
private theorem box36647_15_gram1045_run56_eq : (box36647_15_gram1045_run48.bind (run row36647Orientation.signs 8 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264725460547083a07387927492809240725062a381803131a04210509792868264725460547083a0738792749280924072a062a3815061803131a042107496928682647654725460929072407242107496)) = box36647_15_gram1045_run56 := by decide +kernel

private def box36647_15_gram1045_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1045_run56.bind (run row36647Orientation.signs 8 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264725460547083a07387927492809240725062a381803131a04210509792868264725460547083a0738792749280924072a062a3815061803131a0421074969286))).map Grid.toRows)
private def box36647_15_gram1045_run64 : Option (Grid 11) := box36647_15_gram1045_run64Rows.map Grid.ofRows
private theorem box36647_15_gram1045_run64_eq : (box36647_15_gram1045_run56.bind (run row36647Orientation.signs 8 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264725460547083a07387927492809240725062a381803131a04210509792868264725460547083a0738792749280924072a062a3815061803131a0421074969286)) = box36647_15_gram1045_run64 := by decide +kernel

private def box36647_15_gram1045_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1045_run64.bind (run row36647Orientation.signs 8 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264725460547083a07387927492809240725062a381803131a04210509792868264725460547083a0738792749280924072))).map Grid.toRows)
private def box36647_15_gram1045_run72 : Option (Grid 11) := box36647_15_gram1045_run72Rows.map Grid.ofRows
private theorem box36647_15_gram1045_run72_eq : (box36647_15_gram1045_run64.bind (run row36647Orientation.signs 8 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264725460547083a07387927492809240725062a381803131a04210509792868264725460547083a0738792749280924072)) = box36647_15_gram1045_run72 := by decide +kernel

private def box36647_15_gram1045_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1045_run72.bind (run row36647Orientation.signs 8 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264725460547083a07387927492809240725062a381803131a04210509792868264))).map Grid.toRows)
private def box36647_15_gram1045_run80 : Option (Grid 11) := box36647_15_gram1045_run80Rows.map Grid.ofRows
private theorem box36647_15_gram1045_run80_eq : (box36647_15_gram1045_run72.bind (run row36647Orientation.signs 8 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264725460547083a07387927492809240725062a381803131a04210509792868264)) = box36647_15_gram1045_run80 := by decide +kernel

private def box36647_15_gram1045_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1045_run80.bind (run row36647Orientation.signs 8 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264725460547083a0738792749280924072))).map Grid.toRows)
private def box36647_15_gram1045_run88 : Option (Grid 11) := box36647_15_gram1045_run88Rows.map Grid.ofRows
private theorem box36647_15_gram1045_run88_eq : (box36647_15_gram1045_run80.bind (run row36647Orientation.signs 8 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264725460547083a0738792749280924072)) = box36647_15_gram1045_run88 := by decide +kernel

private def box36647_15_gram1045_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1045_run88.bind (run row36647Orientation.signs 8 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264))).map Grid.toRows)
private def box36647_15_gram1045_run96 : Option (Grid 11) := box36647_15_gram1045_run96Rows.map Grid.ofRows
private theorem box36647_15_gram1045_run96_eq : (box36647_15_gram1045_run88.bind (run row36647Orientation.signs 8 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264)) = box36647_15_gram1045_run96 := by decide +kernel

private def box36647_15_gram1045_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1045_run96.bind (run row36647Orientation.signs 8 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a0738073879274928092421032109286507482647254708387927492))).map Grid.toRows)
private def box36647_15_gram1045_run104 : Option (Grid 11) := box36647_15_gram1045_run104Rows.map Grid.ofRows
private theorem box36647_15_gram1045_run104_eq : (box36647_15_gram1045_run96.bind (run row36647Orientation.signs 8 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a0738073879274928092421032109286507482647254708387927492)) = box36647_15_gram1045_run104 := by decide +kernel

private def box36647_15_gram1045_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1045_run104.bind (run row36647Orientation.signs 8 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a07380738792749280924210))).map Grid.toRows)
private def box36647_15_gram1045_run112 : Option (Grid 11) := box36647_15_gram1045_run112Rows.map Grid.ofRows
private theorem box36647_15_gram1045_run112_eq : (box36647_15_gram1045_run104.bind (run row36647Orientation.signs 8 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a07380738792749280924210)) = box36647_15_gram1045_run112 := by decide +kernel

private def box36647_15_gram1045_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1045_run112.bind (run row36647Orientation.signs 8 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a042709286507482647254))).map Grid.toRows)
private def box36647_15_gram1045_run120 : Option (Grid 11) := box36647_15_gram1045_run120Rows.map Grid.ofRows
private theorem box36647_15_gram1045_run120_eq : (box36647_15_gram1045_run112.bind (run row36647Orientation.signs 8 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a042709286507482647254)) = box36647_15_gram1045_run120 := by decide +kernel

private def box36647_15_gram1045_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1045_run120.bind (run row36647Orientation.signs 8 0x329650747254705460547083807387927692749293724072506263a1a3818061427031203210329650748264725460547083807387927492809260929372907240725062))).map Grid.toRows)
private def box36647_15_gram1045_run128 : Option (Grid 11) := box36647_15_gram1045_run128Rows.map Grid.ofRows
private theorem box36647_15_gram1045_run128_eq : (box36647_15_gram1045_run120.bind (run row36647Orientation.signs 8 0x329650747254705460547083807387927692749293724072506263a1a3818061427031203210329650748264725460547083807387927492809260929372907240725062)) = box36647_15_gram1045_run128 := by decide +kernel

private def box36647_15_gram1045_run136Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1045_run128.bind (run row36647Orientation.signs 8 0x329650747254705460547083807387927692749293724072506263a1a38180614270312032103296507482647254605470838073))).map Grid.toRows)
private def box36647_15_gram1045_run136 : Option (Grid 11) := box36647_15_gram1045_run136Rows.map Grid.ofRows
private theorem box36647_15_gram1045_run136_eq : (box36647_15_gram1045_run128.bind (run row36647Orientation.signs 8 0x329650747254705460547083807387927692749293724072506263a1a38180614270312032103296507482647254605470838073)) = box36647_15_gram1045_run136 := by decide +kernel

private def box36647_15_gram1045_run144Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1045_run136.bind (run row36647Orientation.signs 8 0x329650747254705460547083807387927692749293724072506263a1a381806142703120))).map Grid.toRows)
private def box36647_15_gram1045_run144 : Option (Grid 11) := box36647_15_gram1045_run144Rows.map Grid.ofRows
private theorem box36647_15_gram1045_run144_eq : (box36647_15_gram1045_run136.bind (run row36647Orientation.signs 8 0x329650747254705460547083807387927692749293724072506263a1a381806142703120)) = box36647_15_gram1045_run144 := by decide +kernel

private def box36647_15_gram1045_run152Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1045_run144.bind (run row36647Orientation.signs 8 0x3296507472547054605470838073879276927492))).map Grid.toRows)
private def box36647_15_gram1045_run152 : Option (Grid 11) := box36647_15_gram1045_run152Rows.map Grid.ofRows
private theorem box36647_15_gram1045_run152_eq : (box36647_15_gram1045_run144.bind (run row36647Orientation.signs 8 0x3296507472547054605470838073879276927492)) = box36647_15_gram1045_run152 := by decide +kernel

private def box36647_15_gram1045_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1045_run152.bind (run row36647Orientation.signs 2 0x32965074))).map Grid.toRows)
private def box36647_15_gram1045_run160 : Option (Grid 11) := box36647_15_gram1045_run160Rows.map Grid.ofRows
private theorem box36647_15_gram1045_run160_eq : (box36647_15_gram1045_run152.bind (run row36647Orientation.signs 2 0x32965074)) = box36647_15_gram1045_run160 := by decide +kernel

private theorem box36647_15_gram1045_run : box36647_15_gram1044_left.bind (run row36647Orientation.signs 162 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264725460547083a07387927492809240725062a381803131a04210509792868264725460547083a0738792749280924072a062a3815061803131a04210749692868264765472546092907240724210749676547083809290724072a0625062a3817496765470838792769280926092907290416041421074969286406576546054708387927692809250626052a361506190416041749682969286986476547692749286a16381405150213120928682a5a2654265216595648564916481646152) = box36647_15_gram1045_run160 :=
  run_from_eq row36647Orientation.signs 8 154 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264725460547083a07387927492809240725062a381803131a04210509792868264725460547083a0738792749280924072a062a3815061803131a04210749692868264765472546092907240724210749676547083809290724072a0625062a3817496765470838792769280926092907290416041421074969286406576546054708387927692809250626052a361506190416041749682969286986476547692749286a16381405150213120928682a5a2654265216595648564916481646152 box36647_15_gram1045_run0_eq (run_from_eq row36647Orientation.signs 8 146 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264725460547083a07387927492809240725062a381803131a04210509792868264725460547083a0738792749280924072a062a3815061803131a04210749692868264765472546092907240724210749676547083809290724072a0625062a3817496765470838792769280926092907290416041421074969286406576546054708387927692809250626052a361506190416041749682969286986476547692749286a16381405150213120928682a5 box36647_15_gram1045_run8_eq (run_from_eq row36647Orientation.signs 8 138 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264725460547083a07387927492809240725062a381803131a04210509792868264725460547083a0738792749280924072a062a3815061803131a04210749692868264765472546092907240724210749676547083809290724072a0625062a3817496765470838792769280926092907290416041421074969286406576546054708387927692809250626052a361506190416041749682969286986476547692 box36647_15_gram1045_run16_eq (run_from_eq row36647Orientation.signs 8 130 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264725460547083a07387927492809240725062a381803131a04210509792868264725460547083a0738792749280924072a062a3815061803131a04210749692868264765472546092907240724210749676547083809290724072a0625062a3817496765470838792769280926092907290416041421074969286406576546054708387927692809250626052a3615061 box36647_15_gram1045_run24_eq (run_from_eq row36647Orientation.signs 8 122 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264725460547083a07387927492809240725062a381803131a04210509792868264725460547083a0738792749280924072a062a3815061803131a04210749692868264765472546092907240724210749676547083809290724072a0625062a3817496765470838792769280926092907290416041421074969286406576546054 box36647_15_gram1045_run32_eq (run_from_eq row36647Orientation.signs 8 114 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264725460547083a07387927492809240725062a381803131a04210509792868264725460547083a0738792749280924072a062a3815061803131a04210749692868264765472546092907240724210749676547083809290724072a0625062a38174967654708387927692809260929072 box36647_15_gram1045_run40_eq (run_from_eq row36647Orientation.signs 8 106 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264725460547083a07387927492809240725062a381803131a04210509792868264725460547083a0738792749280924072a062a3815061803131a04210749692868264765472546092907240724210749676547083809290724072a0625062a381 box36647_15_gram1045_run48_eq (run_from_eq row36647Orientation.signs 8 98 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264725460547083a07387927492809240725062a381803131a04210509792868264725460547083a0738792749280924072a062a3815061803131a042107496928682647654725460929072407242107496 box36647_15_gram1045_run56_eq (run_from_eq row36647Orientation.signs 8 90 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264725460547083a07387927492809240725062a381803131a04210509792868264725460547083a0738792749280924072a062a3815061803131a0421074969286 box36647_15_gram1045_run64_eq (run_from_eq row36647Orientation.signs 8 82 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264725460547083a07387927492809240725062a381803131a04210509792868264725460547083a0738792749280924072 box36647_15_gram1045_run72_eq (run_from_eq row36647Orientation.signs 8 74 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264725460547083a07387927492809240725062a381803131a04210509792868264 box36647_15_gram1045_run80_eq (run_from_eq row36647Orientation.signs 8 66 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264725460547083a0738792749280924072 box36647_15_gram1045_run88_eq (run_from_eq row36647Orientation.signs 8 58 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264 box36647_15_gram1045_run96_eq (run_from_eq row36647Orientation.signs 8 50 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a0738073879274928092421032109286507482647254708387927492 box36647_15_gram1045_run104_eq (run_from_eq row36647Orientation.signs 8 42 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a07380738792749280924210 box36647_15_gram1045_run112_eq (run_from_eq row36647Orientation.signs 8 34 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a042709286507482647254 box36647_15_gram1045_run120_eq (run_from_eq row36647Orientation.signs 8 26 0x329650747254705460547083807387927692749293724072506263a1a3818061427031203210329650748264725460547083807387927492809260929372907240725062 box36647_15_gram1045_run128_eq (run_from_eq row36647Orientation.signs 8 18 0x329650747254705460547083807387927692749293724072506263a1a38180614270312032103296507482647254605470838073 box36647_15_gram1045_run136_eq (run_from_eq row36647Orientation.signs 8 10 0x329650747254705460547083807387927692749293724072506263a1a381806142703120 box36647_15_gram1045_run144_eq (run_from_eq row36647Orientation.signs 8 2 0x3296507472547054605470838073879276927492 box36647_15_gram1045_run152_eq (box36647_15_gram1045_run160_eq))))))))))))))))))))

private def box36647_15_gram1045_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1045_run160 0 0 4 5 (16915968338578) false).map Grid.toRows)
private def box36647_15_gram1045_left : Option (Grid 11) := box36647_15_gram1045_leftRows.map Grid.ofRows
private theorem box36647_15_gram1045_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1045_run160 0 0 4 5 (16915968338578) false = box36647_15_gram1045_left := by decide +kernel

private def box36647_15_gram1045_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1045_run160 0 0 4 5 (16915968338578) true).map Grid.toRows)
private def box36647_15_gram1045_right : Option (Grid 11) := box36647_15_gram1045_rightRows.map Grid.ofRows
private theorem box36647_15_gram1045_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1045_run160 0 0 4 5 (16915968338578) true = box36647_15_gram1045_right := by decide +kernel

private def box36647_15_gram1046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1045_left.bind (run row36647Orientation.signs 8 0x607376927092609263729072906263a1a381927032703120))).map Grid.toRows)
private def box36647_15_gram1046_run0 : Option (Grid 11) := box36647_15_gram1046_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1046_run0_eq : (box36647_15_gram1045_left.bind (run row36647Orientation.signs 8 0x607376927092609263729072906263a1a381927032703120)) = box36647_15_gram1046_run0 := by decide +kernel

private def box36647_15_gram1046_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1046_run0.bind (run row36647Orientation.signs 4 0x6073769270926092))).map Grid.toRows)
private def box36647_15_gram1046_run8 : Option (Grid 11) := box36647_15_gram1046_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1046_run8_eq : (box36647_15_gram1046_run0.bind (run row36647Orientation.signs 4 0x6073769270926092)) = box36647_15_gram1046_run8 := by decide +kernel

private theorem box36647_15_gram1046_run : box36647_15_gram1045_left.bind (run row36647Orientation.signs 12 0x607376927092609263729072906263a1a381927032703120) = box36647_15_gram1046_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x607376927092609263729072906263a1a381927032703120 box36647_15_gram1046_run0_eq (box36647_15_gram1046_run8_eq)

def box36647_15_gram1046 : Tree 11 := .close 12 0x607376927092609263729072906263a1a381927032703120
private theorem box36647_15_gram1046_checked : box36647_15_gram1046.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1045_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1046_run (by decide +kernel)

private def box36647_15_gram1047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1045_right.bind (run row36647Orientation.signs 5 0x90626042425140519270))).map Grid.toRows)
private def box36647_15_gram1047_run0 : Option (Grid 11) := box36647_15_gram1047_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1047_run0_eq : (box36647_15_gram1045_right.bind (run row36647Orientation.signs 5 0x90626042425140519270)) = box36647_15_gram1047_run0 := by decide +kernel

private theorem box36647_15_gram1047_run : box36647_15_gram1045_right.bind (run row36647Orientation.signs 5 0x90626042425140519270) = box36647_15_gram1047_run0 :=
  box36647_15_gram1047_run0_eq

def box36647_15_gram1047 : Tree 11 := .close 5 0x90626042425140519270
private theorem box36647_15_gram1047_checked : box36647_15_gram1047.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1045_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1047_run (by decide +kernel)

def box36647_15_gram1045 : Tree 11 := .split 162 0x329650747254705460547083807387927692749293724072506263a1a381806142703120321032965074826472546054708380738792749280926092937290724072506263a1a38131a04270928650748264725460547083a073807387927492809242103210928650748264725470838792749240725062a381803131a0421092868264725460547083a07387927492809240725062a381803131a04210509792868264725460547083a0738792749280924072a062a3815061803131a04210749692868264765472546092907240724210749676547083809290724072a0625062a3817496765470838792769280926092907290416041421074969286406576546054708387927692809250626052a361506190416041749682969286986476547692749286a16381405150213120928682a5a2654265216595648564916481646152 4 5 (16915968338578) box36647_15_gram1046 box36647_15_gram1047
private theorem box36647_15_gram1045_checked : box36647_15_gram1045.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1044_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1045_run box36647_15_gram1045_left_eq box36647_15_gram1045_right_eq box36647_15_gram1046_checked box36647_15_gram1047_checked

private def box36647_15_gram1048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1044_right.bind (run row36647Orientation.signs 8 0x5097956490547083807387925462506264526542957042109286406598648264605470838792809250626452605250619041604140214210928682a540659864856460546052504286a1506160415021a26542652165916481646152))).map Grid.toRows)
private def box36647_15_gram1048_run0 : Option (Grid 11) := box36647_15_gram1048_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1048_run0_eq : (box36647_15_gram1044_right.bind (run row36647Orientation.signs 8 0x5097956490547083807387925462506264526542957042109286406598648264605470838792809250626452605250619041604140214210928682a540659864856460546052504286a1506160415021a26542652165916481646152)) = box36647_15_gram1048_run0 := by decide +kernel

private def box36647_15_gram1048_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1048_run0.bind (run row36647Orientation.signs 8 0x5097956490547083807387925462506264526542957042109286406598648264605470838792809250626452605250619041604140214210928682a540659864856460546052504286a15061))).map Grid.toRows)
private def box36647_15_gram1048_run8 : Option (Grid 11) := box36647_15_gram1048_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1048_run8_eq : (box36647_15_gram1048_run0.bind (run row36647Orientation.signs 8 0x5097956490547083807387925462506264526542957042109286406598648264605470838792809250626452605250619041604140214210928682a540659864856460546052504286a15061)) = box36647_15_gram1048_run8 := by decide +kernel

private def box36647_15_gram1048_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1048_run8.bind (run row36647Orientation.signs 8 0x5097956490547083807387925462506264526542957042109286406598648264605470838792809250626452605250619041604140214210928682a5))).map Grid.toRows)
private def box36647_15_gram1048_run16 : Option (Grid 11) := box36647_15_gram1048_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1048_run16_eq : (box36647_15_gram1048_run8.bind (run row36647Orientation.signs 8 0x5097956490547083807387925462506264526542957042109286406598648264605470838792809250626452605250619041604140214210928682a5)) = box36647_15_gram1048_run16 := by decide +kernel

private def box36647_15_gram1048_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1048_run16.bind (run row36647Orientation.signs 8 0x5097956490547083807387925462506264526542957042109286406598648264605470838792809250626452))).map Grid.toRows)
private def box36647_15_gram1048_run24 : Option (Grid 11) := box36647_15_gram1048_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1048_run24_eq : (box36647_15_gram1048_run16.bind (run row36647Orientation.signs 8 0x5097956490547083807387925462506264526542957042109286406598648264605470838792809250626452)) = box36647_15_gram1048_run24 := by decide +kernel

private def box36647_15_gram1048_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1048_run24.bind (run row36647Orientation.signs 8 0x50979564905470838073879254625062645265429570421092864065))).map Grid.toRows)
private def box36647_15_gram1048_run32 : Option (Grid 11) := box36647_15_gram1048_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1048_run32_eq : (box36647_15_gram1048_run24.bind (run row36647Orientation.signs 8 0x50979564905470838073879254625062645265429570421092864065)) = box36647_15_gram1048_run32 := by decide +kernel

private def box36647_15_gram1048_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1048_run32.bind (run row36647Orientation.signs 6 0x509795649054708380738792))).map Grid.toRows)
private def box36647_15_gram1048_run40 : Option (Grid 11) := box36647_15_gram1048_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1048_run40_eq : (box36647_15_gram1048_run32.bind (run row36647Orientation.signs 6 0x509795649054708380738792)) = box36647_15_gram1048_run40 := by decide +kernel

private theorem box36647_15_gram1048_run : box36647_15_gram1044_right.bind (run row36647Orientation.signs 46 0x5097956490547083807387925462506264526542957042109286406598648264605470838792809250626452605250619041604140214210928682a540659864856460546052504286a1506160415021a26542652165916481646152) = box36647_15_gram1048_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x5097956490547083807387925462506264526542957042109286406598648264605470838792809250626452605250619041604140214210928682a540659864856460546052504286a1506160415021a26542652165916481646152 box36647_15_gram1048_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x5097956490547083807387925462506264526542957042109286406598648264605470838792809250626452605250619041604140214210928682a540659864856460546052504286a15061 box36647_15_gram1048_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x5097956490547083807387925462506264526542957042109286406598648264605470838792809250626452605250619041604140214210928682a5 box36647_15_gram1048_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x5097956490547083807387925462506264526542957042109286406598648264605470838792809250626452 box36647_15_gram1048_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x50979564905470838073879254625062645265429570421092864065 box36647_15_gram1048_run32_eq (box36647_15_gram1048_run40_eq)))))

def box36647_15_gram1048 : Tree 11 := .close 46 0x5097956490547083807387925462506264526542957042109286406598648264605470838792809250626452605250619041604140214210928682a540659864856460546052504286a1506160415021a26542652165916481646152
private theorem box36647_15_gram1048_checked : box36647_15_gram1048.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1044_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1048_run (by decide +kernel)

def box36647_15_gram1044 : Tree 11 := .split 17 0x6384986486a1816486a181644051502121a686a5819461948564916486a561948564 5 6 (78309170554478) box36647_15_gram1045 box36647_15_gram1048
private theorem box36647_15_gram1044_checked : box36647_15_gram1044.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1043_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1044_run box36647_15_gram1044_left_eq box36647_15_gram1044_right_eq box36647_15_gram1045_checked box36647_15_gram1048_checked

private def box36647_15_gram1049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1043_right.bind (run row36647Orientation.signs 8 0x60737692709260929072906276426042638131a0421042969286406550748264816472547083a073749260929072a06280625062615265426042a381803131a04210406560547083a073879260929072a062806250626052a381a361506160413180429692864065605470838792806250626381604131208296928663849864826486a1405182a585648164506286a16041816460544051502121a686a5819461948564915486a54265986495648564))).map Grid.toRows)
private def box36647_15_gram1049_run0 : Option (Grid 11) := box36647_15_gram1049_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1049_run0_eq : (box36647_15_gram1043_right.bind (run row36647Orientation.signs 8 0x60737692709260929072906276426042638131a0421042969286406550748264816472547083a073749260929072a06280625062615265426042a381803131a04210406560547083a073879260929072a062806250626052a381a361506160413180429692864065605470838792806250626381604131208296928663849864826486a1405182a585648164506286a16041816460544051502121a686a5819461948564915486a54265986495648564)) = box36647_15_gram1049_run0 := by decide +kernel

private def box36647_15_gram1049_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1049_run0.bind (run row36647Orientation.signs 8 0x60737692709260929072906276426042638131a0421042969286406550748264816472547083a073749260929072a06280625062615265426042a381803131a04210406560547083a073879260929072a062806250626052a381a361506160413180429692864065605470838792806250626381604131208296928663849864826486a1405182a585648164506286a16041816460544051502121a686a58194))).map Grid.toRows)
private def box36647_15_gram1049_run8 : Option (Grid 11) := box36647_15_gram1049_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1049_run8_eq : (box36647_15_gram1049_run0.bind (run row36647Orientation.signs 8 0x60737692709260929072906276426042638131a0421042969286406550748264816472547083a073749260929072a06280625062615265426042a381803131a04210406560547083a073879260929072a062806250626052a381a361506160413180429692864065605470838792806250626381604131208296928663849864826486a1405182a585648164506286a16041816460544051502121a686a58194)) = box36647_15_gram1049_run8 := by decide +kernel

private def box36647_15_gram1049_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1049_run8.bind (run row36647Orientation.signs 8 0x60737692709260929072906276426042638131a0421042969286406550748264816472547083a073749260929072a06280625062615265426042a381803131a04210406560547083a073879260929072a062806250626052a381a361506160413180429692864065605470838792806250626381604131208296928663849864826486a1405182a585648164506286a1))).map Grid.toRows)
private def box36647_15_gram1049_run16 : Option (Grid 11) := box36647_15_gram1049_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1049_run16_eq : (box36647_15_gram1049_run8.bind (run row36647Orientation.signs 8 0x60737692709260929072906276426042638131a0421042969286406550748264816472547083a073749260929072a06280625062615265426042a381803131a04210406560547083a073879260929072a062806250626052a381a361506160413180429692864065605470838792806250626381604131208296928663849864826486a1405182a585648164506286a1)) = box36647_15_gram1049_run16 := by decide +kernel

private def box36647_15_gram1049_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1049_run16.bind (run row36647Orientation.signs 8 0x60737692709260929072906276426042638131a0421042969286406550748264816472547083a073749260929072a06280625062615265426042a381803131a04210406560547083a073879260929072a062806250626052a381a361506160413180429692864065605470838792806250626381604131208296928663849864))).map Grid.toRows)
private def box36647_15_gram1049_run24 : Option (Grid 11) := box36647_15_gram1049_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1049_run24_eq : (box36647_15_gram1049_run16.bind (run row36647Orientation.signs 8 0x60737692709260929072906276426042638131a0421042969286406550748264816472547083a073749260929072a06280625062615265426042a381803131a04210406560547083a073879260929072a062806250626052a381a361506160413180429692864065605470838792806250626381604131208296928663849864)) = box36647_15_gram1049_run24 := by decide +kernel

private def box36647_15_gram1049_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1049_run24.bind (run row36647Orientation.signs 8 0x60737692709260929072906276426042638131a0421042969286406550748264816472547083a073749260929072a06280625062615265426042a381803131a04210406560547083a073879260929072a062806250626052a381a3615061604131804296928640656054708387928062))).map Grid.toRows)
private def box36647_15_gram1049_run32 : Option (Grid 11) := box36647_15_gram1049_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1049_run32_eq : (box36647_15_gram1049_run24.bind (run row36647Orientation.signs 8 0x60737692709260929072906276426042638131a0421042969286406550748264816472547083a073749260929072a06280625062615265426042a381803131a04210406560547083a073879260929072a062806250626052a381a3615061604131804296928640656054708387928062)) = box36647_15_gram1049_run32 := by decide +kernel

private def box36647_15_gram1049_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1049_run32.bind (run row36647Orientation.signs 8 0x60737692709260929072906276426042638131a0421042969286406550748264816472547083a073749260929072a06280625062615265426042a381803131a04210406560547083a073879260929072a062806250626052a381a36150616041))).map Grid.toRows)
private def box36647_15_gram1049_run40 : Option (Grid 11) := box36647_15_gram1049_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1049_run40_eq : (box36647_15_gram1049_run32.bind (run row36647Orientation.signs 8 0x60737692709260929072906276426042638131a0421042969286406550748264816472547083a073749260929072a06280625062615265426042a381803131a04210406560547083a073879260929072a062806250626052a381a36150616041)) = box36647_15_gram1049_run40 := by decide +kernel

private def box36647_15_gram1049_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1049_run40.bind (run row36647Orientation.signs 8 0x60737692709260929072906276426042638131a0421042969286406550748264816472547083a073749260929072a06280625062615265426042a381803131a04210406560547083a073879260929072))).map Grid.toRows)
private def box36647_15_gram1049_run48 : Option (Grid 11) := box36647_15_gram1049_run48Rows.map Grid.ofRows
private theorem box36647_15_gram1049_run48_eq : (box36647_15_gram1049_run40.bind (run row36647Orientation.signs 8 0x60737692709260929072906276426042638131a0421042969286406550748264816472547083a073749260929072a06280625062615265426042a381803131a04210406560547083a073879260929072)) = box36647_15_gram1049_run48 := by decide +kernel

private def box36647_15_gram1049_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1049_run48.bind (run row36647Orientation.signs 8 0x60737692709260929072906276426042638131a0421042969286406550748264816472547083a073749260929072a06280625062615265426042a381803131a0))).map Grid.toRows)
private def box36647_15_gram1049_run56 : Option (Grid 11) := box36647_15_gram1049_run56Rows.map Grid.ofRows
private theorem box36647_15_gram1049_run56_eq : (box36647_15_gram1049_run48.bind (run row36647Orientation.signs 8 0x60737692709260929072906276426042638131a0421042969286406550748264816472547083a073749260929072a06280625062615265426042a381803131a0)) = box36647_15_gram1049_run56 := by decide +kernel

private def box36647_15_gram1049_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1049_run56.bind (run row36647Orientation.signs 8 0x60737692709260929072906276426042638131a0421042969286406550748264816472547083a073749260929072a062))).map Grid.toRows)
private def box36647_15_gram1049_run64 : Option (Grid 11) := box36647_15_gram1049_run64Rows.map Grid.ofRows
private theorem box36647_15_gram1049_run64_eq : (box36647_15_gram1049_run56.bind (run row36647Orientation.signs 8 0x60737692709260929072906276426042638131a0421042969286406550748264816472547083a073749260929072a062)) = box36647_15_gram1049_run64 := by decide +kernel

private def box36647_15_gram1049_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1049_run64.bind (run row36647Orientation.signs 8 0x60737692709260929072906276426042638131a0421042969286406550748264))).map Grid.toRows)
private def box36647_15_gram1049_run72 : Option (Grid 11) := box36647_15_gram1049_run72Rows.map Grid.ofRows
private theorem box36647_15_gram1049_run72_eq : (box36647_15_gram1049_run64.bind (run row36647Orientation.signs 8 0x60737692709260929072906276426042638131a0421042969286406550748264)) = box36647_15_gram1049_run72 := by decide +kernel

private def box36647_15_gram1049_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1049_run72.bind (run row36647Orientation.signs 8 0x60737692709260929072906276426042))).map Grid.toRows)
private def box36647_15_gram1049_run80 : Option (Grid 11) := box36647_15_gram1049_run80Rows.map Grid.ofRows
private theorem box36647_15_gram1049_run80_eq : (box36647_15_gram1049_run72.bind (run row36647Orientation.signs 8 0x60737692709260929072906276426042)) = box36647_15_gram1049_run80 := by decide +kernel

private theorem box36647_15_gram1049_run : box36647_15_gram1043_right.bind (run row36647Orientation.signs 88 0x60737692709260929072906276426042638131a0421042969286406550748264816472547083a073749260929072a06280625062615265426042a381803131a04210406560547083a073879260929072a062806250626052a381a361506160413180429692864065605470838792806250626381604131208296928663849864826486a1405182a585648164506286a16041816460544051502121a686a5819461948564915486a54265986495648564) = box36647_15_gram1049_run80 :=
  run_from_eq row36647Orientation.signs 8 80 0x60737692709260929072906276426042638131a0421042969286406550748264816472547083a073749260929072a06280625062615265426042a381803131a04210406560547083a073879260929072a062806250626052a381a361506160413180429692864065605470838792806250626381604131208296928663849864826486a1405182a585648164506286a16041816460544051502121a686a5819461948564915486a54265986495648564 box36647_15_gram1049_run0_eq (run_from_eq row36647Orientation.signs 8 72 0x60737692709260929072906276426042638131a0421042969286406550748264816472547083a073749260929072a06280625062615265426042a381803131a04210406560547083a073879260929072a062806250626052a381a361506160413180429692864065605470838792806250626381604131208296928663849864826486a1405182a585648164506286a16041816460544051502121a686a58194 box36647_15_gram1049_run8_eq (run_from_eq row36647Orientation.signs 8 64 0x60737692709260929072906276426042638131a0421042969286406550748264816472547083a073749260929072a06280625062615265426042a381803131a04210406560547083a073879260929072a062806250626052a381a361506160413180429692864065605470838792806250626381604131208296928663849864826486a1405182a585648164506286a1 box36647_15_gram1049_run16_eq (run_from_eq row36647Orientation.signs 8 56 0x60737692709260929072906276426042638131a0421042969286406550748264816472547083a073749260929072a06280625062615265426042a381803131a04210406560547083a073879260929072a062806250626052a381a361506160413180429692864065605470838792806250626381604131208296928663849864 box36647_15_gram1049_run24_eq (run_from_eq row36647Orientation.signs 8 48 0x60737692709260929072906276426042638131a0421042969286406550748264816472547083a073749260929072a06280625062615265426042a381803131a04210406560547083a073879260929072a062806250626052a381a3615061604131804296928640656054708387928062 box36647_15_gram1049_run32_eq (run_from_eq row36647Orientation.signs 8 40 0x60737692709260929072906276426042638131a0421042969286406550748264816472547083a073749260929072a06280625062615265426042a381803131a04210406560547083a073879260929072a062806250626052a381a36150616041 box36647_15_gram1049_run40_eq (run_from_eq row36647Orientation.signs 8 32 0x60737692709260929072906276426042638131a0421042969286406550748264816472547083a073749260929072a06280625062615265426042a381803131a04210406560547083a073879260929072 box36647_15_gram1049_run48_eq (run_from_eq row36647Orientation.signs 8 24 0x60737692709260929072906276426042638131a0421042969286406550748264816472547083a073749260929072a06280625062615265426042a381803131a0 box36647_15_gram1049_run56_eq (run_from_eq row36647Orientation.signs 8 16 0x60737692709260929072906276426042638131a0421042969286406550748264816472547083a073749260929072a062 box36647_15_gram1049_run64_eq (run_from_eq row36647Orientation.signs 8 8 0x60737692709260929072906276426042638131a0421042969286406550748264 box36647_15_gram1049_run72_eq (box36647_15_gram1049_run80_eq))))))))))

def box36647_15_gram1049 : Tree 11 := .close 88 0x60737692709260929072906276426042638131a0421042969286406550748264816472547083a073749260929072a06280625062615265426042a381803131a04210406560547083a073879260929072a062806250626052a381a361506160413180429692864065605470838792806250626381604131208296928663849864826486a1405182a585648164506286a16041816460544051502121a686a5819461948564915486a54265986495648564
private theorem box36647_15_gram1049_checked : box36647_15_gram1049.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1043_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1049_run (by decide +kernel)

def box36647_15_gram1043 : Tree 11 := .split 5 0x615221a6619491544251 4 6 (-78309170554478) box36647_15_gram1044 box36647_15_gram1049
private theorem box36647_15_gram1043_checked : box36647_15_gram1043.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1042_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1043_run box36647_15_gram1043_left_eq box36647_15_gram1043_right_eq box36647_15_gram1044_checked box36647_15_gram1049_checked

private def box36647_15_gram1050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1042_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_15_gram1050_run0 : Option (Grid 11) := box36647_15_gram1050_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1050_run0_eq : (box36647_15_gram1042_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_15_gram1050_run0 := by decide +kernel

private theorem box36647_15_gram1050_run : box36647_15_gram1042_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_15_gram1050_run0 :=
  box36647_15_gram1050_run0_eq

def box36647_15_gram1050 : Tree 11 := .close 2 0x65424251
private theorem box36647_15_gram1050_checked : box36647_15_gram1050.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1042_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1050_run (by decide +kernel)

def box36647_15_gram1042 : Tree 11 := .split 3 0x21a6a2654265 4 5 (29194608781758) box36647_15_gram1043 box36647_15_gram1050
private theorem box36647_15_gram1042_checked : box36647_15_gram1042.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1038_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1042_run box36647_15_gram1042_left_eq box36647_15_gram1042_right_eq box36647_15_gram1043_checked box36647_15_gram1050_checked

def box36647_15_gram1038 : Tree 11 := .split 2 0x42a66194 5 6 (53751889668118) box36647_15_gram1039 box36647_15_gram1042
private theorem box36647_15_gram1038_checked : box36647_15_gram1038.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1037_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1038_run box36647_15_gram1038_left_eq box36647_15_gram1038_right_eq box36647_15_gram1039_checked box36647_15_gram1042_checked

private def box36647_15_gram1051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1037_right.bind (run row36647Orientation.signs 8 0x92a6a964a452429692a6a964a462429692a6a964a462429692a6a9649864))).map Grid.toRows)
private def box36647_15_gram1051_run0 : Option (Grid 11) := box36647_15_gram1051_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1051_run0_eq : (box36647_15_gram1037_right.bind (run row36647Orientation.signs 8 0x92a6a964a452429692a6a964a462429692a6a964a462429692a6a9649864)) = box36647_15_gram1051_run0 := by decide +kernel

private def box36647_15_gram1051_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1051_run0.bind (run row36647Orientation.signs 7 0x92a6a964a452429692a6a964a462))).map Grid.toRows)
private def box36647_15_gram1051_run8 : Option (Grid 11) := box36647_15_gram1051_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1051_run8_eq : (box36647_15_gram1051_run0.bind (run row36647Orientation.signs 7 0x92a6a964a452429692a6a964a462)) = box36647_15_gram1051_run8 := by decide +kernel

private theorem box36647_15_gram1051_run : box36647_15_gram1037_right.bind (run row36647Orientation.signs 15 0x92a6a964a452429692a6a964a462429692a6a964a462429692a6a9649864) = box36647_15_gram1051_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x92a6a964a452429692a6a964a462429692a6a964a462429692a6a9649864 box36647_15_gram1051_run0_eq (box36647_15_gram1051_run8_eq)

private def box36647_15_gram1051_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1051_run8 0 0 5 6 (52272964341338) false).map Grid.toRows)
private def box36647_15_gram1051_left : Option (Grid 11) := box36647_15_gram1051_leftRows.map Grid.ofRows
private theorem box36647_15_gram1051_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1051_run8 0 0 5 6 (52272964341338) false = box36647_15_gram1051_left := by decide +kernel

private def box36647_15_gram1051_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1051_run8 0 0 5 6 (52272964341338) true).map Grid.toRows)
private def box36647_15_gram1051_right : Option (Grid 11) := box36647_15_gram1051_rightRows.map Grid.ofRows
private theorem box36647_15_gram1051_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1051_run8 0 0 5 6 (52272964341338) true = box36647_15_gram1051_right := by decide +kernel

private def box36647_15_gram1052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1051_left.bind (run row36647Orientation.signs 8 0x42515496429665a2956292a621a6a2656184a96465a2a962a452429661a5a465a2658194))).map Grid.toRows)
private def box36647_15_gram1052_run0 : Option (Grid 11) := box36647_15_gram1052_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1052_run0_eq : (box36647_15_gram1051_left.bind (run row36647Orientation.signs 8 0x42515496429665a2956292a621a6a2656184a96465a2a962a452429661a5a465a2658194)) = box36647_15_gram1052_run0 := by decide +kernel

private def box36647_15_gram1052_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1052_run0.bind (run row36647Orientation.signs 8 0x42515496429665a2956292a621a6a2656184a964))).map Grid.toRows)
private def box36647_15_gram1052_run8 : Option (Grid 11) := box36647_15_gram1052_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1052_run8_eq : (box36647_15_gram1052_run0.bind (run row36647Orientation.signs 8 0x42515496429665a2956292a621a6a2656184a964)) = box36647_15_gram1052_run8 := by decide +kernel

private def box36647_15_gram1052_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1052_run8.bind (run row36647Orientation.signs 2 0x42515496))).map Grid.toRows)
private def box36647_15_gram1052_run16 : Option (Grid 11) := box36647_15_gram1052_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1052_run16_eq : (box36647_15_gram1052_run8.bind (run row36647Orientation.signs 2 0x42515496)) = box36647_15_gram1052_run16 := by decide +kernel

private theorem box36647_15_gram1052_run : box36647_15_gram1051_left.bind (run row36647Orientation.signs 18 0x42515496429665a2956292a621a6a2656184a96465a2a962a452429661a5a465a2658194) = box36647_15_gram1052_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x42515496429665a2956292a621a6a2656184a96465a2a962a452429661a5a465a2658194 box36647_15_gram1052_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x42515496429665a2956292a621a6a2656184a964 box36647_15_gram1052_run8_eq (box36647_15_gram1052_run16_eq))

def box36647_15_gram1052 : Tree 11 := .close 18 0x42515496429665a2956292a621a6a2656184a96465a2a962a452429661a5a465a2658194
private theorem box36647_15_gram1052_checked : box36647_15_gram1052.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1051_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1052_run (by decide +kernel)

private def box36647_15_gram1053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1051_right.bind (run row36647Orientation.signs 8 0x429692a621a6a964a452615221a64296a265618465428194))).map Grid.toRows)
private def box36647_15_gram1053_run0 : Option (Grid 11) := box36647_15_gram1053_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1053_run0_eq : (box36647_15_gram1051_right.bind (run row36647Orientation.signs 8 0x429692a621a6a964a452615221a64296a265618465428194)) = box36647_15_gram1053_run0 := by decide +kernel

private def box36647_15_gram1053_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1053_run0.bind (run row36647Orientation.signs 4 0x429692a621a6a964))).map Grid.toRows)
private def box36647_15_gram1053_run8 : Option (Grid 11) := box36647_15_gram1053_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1053_run8_eq : (box36647_15_gram1053_run0.bind (run row36647Orientation.signs 4 0x429692a621a6a964)) = box36647_15_gram1053_run8 := by decide +kernel

private theorem box36647_15_gram1053_run : box36647_15_gram1051_right.bind (run row36647Orientation.signs 12 0x429692a621a6a964a452615221a64296a265618465428194) = box36647_15_gram1053_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x429692a621a6a964a452615221a64296a265618465428194 box36647_15_gram1053_run0_eq (box36647_15_gram1053_run8_eq)

private def box36647_15_gram1053_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1053_run8 0 0 4 5 (29194608781758) false).map Grid.toRows)
private def box36647_15_gram1053_left : Option (Grid 11) := box36647_15_gram1053_leftRows.map Grid.ofRows
private theorem box36647_15_gram1053_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1053_run8 0 0 4 5 (29194608781758) false = box36647_15_gram1053_left := by decide +kernel

private def box36647_15_gram1053_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1053_run8 0 0 4 5 (29194608781758) true).map Grid.toRows)
private def box36647_15_gram1053_right : Option (Grid 11) := box36647_15_gram1053_rightRows.map Grid.ofRows
private theorem box36647_15_gram1053_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1053_run8 0 0 4 5 (29194608781758) true = box36647_15_gram1053_right := by decide +kernel

private def box36647_15_gram1054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1053_left.bind (run row36647Orientation.signs 8 0x421042964065605450424051502192a62194a964a962429692a691a6a96292a6a465a265a964a4526452615265424251))).map Grid.toRows)
private def box36647_15_gram1054_run0 : Option (Grid 11) := box36647_15_gram1054_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1054_run0_eq : (box36647_15_gram1053_left.bind (run row36647Orientation.signs 8 0x421042964065605450424051502192a62194a964a962429692a691a6a96292a6a465a265a964a4526452615265424251)) = box36647_15_gram1054_run0 := by decide +kernel

private def box36647_15_gram1054_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1054_run0.bind (run row36647Orientation.signs 8 0x421042964065605450424051502192a62194a964a962429692a691a6a96292a6))).map Grid.toRows)
private def box36647_15_gram1054_run8 : Option (Grid 11) := box36647_15_gram1054_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1054_run8_eq : (box36647_15_gram1054_run0.bind (run row36647Orientation.signs 8 0x421042964065605450424051502192a62194a964a962429692a691a6a96292a6)) = box36647_15_gram1054_run8 := by decide +kernel

private def box36647_15_gram1054_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1054_run8.bind (run row36647Orientation.signs 8 0x421042964065605450424051502192a6))).map Grid.toRows)
private def box36647_15_gram1054_run16 : Option (Grid 11) := box36647_15_gram1054_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1054_run16_eq : (box36647_15_gram1054_run8.bind (run row36647Orientation.signs 8 0x421042964065605450424051502192a6)) = box36647_15_gram1054_run16 := by decide +kernel

private theorem box36647_15_gram1054_run : box36647_15_gram1053_left.bind (run row36647Orientation.signs 24 0x421042964065605450424051502192a62194a964a962429692a691a6a96292a6a465a265a964a4526452615265424251) = box36647_15_gram1054_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x421042964065605450424051502192a62194a964a962429692a691a6a96292a6a465a265a964a4526452615265424251 box36647_15_gram1054_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x421042964065605450424051502192a62194a964a962429692a691a6a96292a6 box36647_15_gram1054_run8_eq (box36647_15_gram1054_run16_eq))

def box36647_15_gram1054 : Tree 11 := .close 24 0x421042964065605450424051502192a62194a964a962429692a691a6a96292a6a465a265a964a4526452615265424251
private theorem box36647_15_gram1054_checked : box36647_15_gram1054.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1053_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1054_run (by decide +kernel)

private def box36647_15_gram1055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1053_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_15_gram1055_run0 : Option (Grid 11) := box36647_15_gram1055_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1055_run0_eq : (box36647_15_gram1053_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_15_gram1055_run0 := by decide +kernel

private theorem box36647_15_gram1055_run : box36647_15_gram1053_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_15_gram1055_run0 :=
  box36647_15_gram1055_run0_eq

def box36647_15_gram1055 : Tree 11 := .close 1 0x4251
private theorem box36647_15_gram1055_checked : box36647_15_gram1055.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1053_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1055_run (by decide +kernel)

def box36647_15_gram1053 : Tree 11 := .split 12 0x429692a621a6a964a452615221a64296a265618465428194 4 5 (29194608781758) box36647_15_gram1054 box36647_15_gram1055
private theorem box36647_15_gram1053_checked : box36647_15_gram1053.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1051_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1053_run box36647_15_gram1053_left_eq box36647_15_gram1053_right_eq box36647_15_gram1054_checked box36647_15_gram1055_checked

def box36647_15_gram1051 : Tree 11 := .split 15 0x92a6a964a452429692a6a964a462429692a6a964a462429692a6a9649864 5 6 (52272964341338) box36647_15_gram1052 box36647_15_gram1053
private theorem box36647_15_gram1051_checked : box36647_15_gram1051.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1037_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1051_run box36647_15_gram1051_left_eq box36647_15_gram1051_right_eq box36647_15_gram1052_checked box36647_15_gram1053_checked

def box36647_15_gram1037 : Tree 11 := .split 2 0x91544251 4 6 (-53751889668118) box36647_15_gram1038 box36647_15_gram1051
private theorem box36647_15_gram1037_checked : box36647_15_gram1037.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1036_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1037_run box36647_15_gram1037_left_eq box36647_15_gram1037_right_eq box36647_15_gram1038_checked box36647_15_gram1051_checked

private def box36647_15_gram1056_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1036_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_15_gram1056_run0 : Option (Grid 11) := box36647_15_gram1056_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1056_run0_eq : (box36647_15_gram1036_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_15_gram1056_run0 := by decide +kernel

private theorem box36647_15_gram1056_run : box36647_15_gram1036_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_15_gram1056_run0 :=
  box36647_15_gram1056_run0_eq

private def box36647_15_gram1056_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1056_run0 0 0 4 6 (-53751889668118) false).map Grid.toRows)
private def box36647_15_gram1056_left : Option (Grid 11) := box36647_15_gram1056_leftRows.map Grid.ofRows
private theorem box36647_15_gram1056_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1056_run0 0 0 4 6 (-53751889668118) false = box36647_15_gram1056_left := by decide +kernel

private def box36647_15_gram1056_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1056_run0 0 0 4 6 (-53751889668118) true).map Grid.toRows)
private def box36647_15_gram1056_right : Option (Grid 11) := box36647_15_gram1056_rightRows.map Grid.ofRows
private theorem box36647_15_gram1056_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1056_run0 0 0 4 6 (-53751889668118) true = box36647_15_gram1056_right := by decide +kernel

private theorem box36647_15_gram1057_run : box36647_15_gram1056_left.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram1056_left :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram1056_left

private def box36647_15_gram1057_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1056_left 0 0 5 6 (53751889668118) false).map Grid.toRows)
private def box36647_15_gram1057_left : Option (Grid 11) := box36647_15_gram1057_leftRows.map Grid.ofRows
private theorem box36647_15_gram1057_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1056_left 0 0 5 6 (53751889668118) false = box36647_15_gram1057_left := by decide +kernel

private def box36647_15_gram1057_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1056_left 0 0 5 6 (53751889668118) true).map Grid.toRows)
private def box36647_15_gram1057_right : Option (Grid 11) := box36647_15_gram1057_rightRows.map Grid.ofRows
private theorem box36647_15_gram1057_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1056_left 0 0 5 6 (53751889668118) true = box36647_15_gram1057_right := by decide +kernel

private def box36647_15_gram1058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1057_left.bind (run row36647Orientation.signs 8 0x425121a64265216561949154615465a242a661a5a465a2659564))).map Grid.toRows)
private def box36647_15_gram1058_run0 : Option (Grid 11) := box36647_15_gram1058_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1058_run0_eq : (box36647_15_gram1057_left.bind (run row36647Orientation.signs 8 0x425121a64265216561949154615465a242a661a5a465a2659564)) = box36647_15_gram1058_run0 := by decide +kernel

private def box36647_15_gram1058_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1058_run0.bind (run row36647Orientation.signs 5 0x425121a6426521656194))).map Grid.toRows)
private def box36647_15_gram1058_run8 : Option (Grid 11) := box36647_15_gram1058_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1058_run8_eq : (box36647_15_gram1058_run0.bind (run row36647Orientation.signs 5 0x425121a6426521656194)) = box36647_15_gram1058_run8 := by decide +kernel

private theorem box36647_15_gram1058_run : box36647_15_gram1057_left.bind (run row36647Orientation.signs 13 0x425121a64265216561949154615465a242a661a5a465a2659564) = box36647_15_gram1058_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x425121a64265216561949154615465a242a661a5a465a2659564 box36647_15_gram1058_run0_eq (box36647_15_gram1058_run8_eq)

def box36647_15_gram1058 : Tree 11 := .close 13 0x425121a64265216561949154615465a242a661a5a465a2659564
private theorem box36647_15_gram1058_checked : box36647_15_gram1058.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1057_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1058_run (by decide +kernel)

private def box36647_15_gram1059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1057_right.bind (run row36647Orientation.signs 2 0x42a69564))).map Grid.toRows)
private def box36647_15_gram1059_run0 : Option (Grid 11) := box36647_15_gram1059_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1059_run0_eq : (box36647_15_gram1057_right.bind (run row36647Orientation.signs 2 0x42a69564)) = box36647_15_gram1059_run0 := by decide +kernel

private theorem box36647_15_gram1059_run : box36647_15_gram1057_right.bind (run row36647Orientation.signs 2 0x42a69564) = box36647_15_gram1059_run0 :=
  box36647_15_gram1059_run0_eq

private def box36647_15_gram1059_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1059_run0 0 0 4 5 (78309170554478) false).map Grid.toRows)
private def box36647_15_gram1059_left : Option (Grid 11) := box36647_15_gram1059_leftRows.map Grid.ofRows
private theorem box36647_15_gram1059_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1059_run0 0 0 4 5 (78309170554478) false = box36647_15_gram1059_left := by decide +kernel

private def box36647_15_gram1059_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1059_run0 0 0 4 5 (78309170554478) true).map Grid.toRows)
private def box36647_15_gram1059_right : Option (Grid 11) := box36647_15_gram1059_rightRows.map Grid.ofRows
private theorem box36647_15_gram1059_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1059_run0 0 0 4 5 (78309170554478) true = box36647_15_gram1059_right := by decide +kernel

private def box36647_15_gram1060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1059_left.bind (run row36647Orientation.signs 7 0x546264526542425121a661949154))).map Grid.toRows)
private def box36647_15_gram1060_run0 : Option (Grid 11) := box36647_15_gram1060_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1060_run0_eq : (box36647_15_gram1059_left.bind (run row36647Orientation.signs 7 0x546264526542425121a661949154)) = box36647_15_gram1060_run0 := by decide +kernel

private theorem box36647_15_gram1060_run : box36647_15_gram1059_left.bind (run row36647Orientation.signs 7 0x546264526542425121a661949154) = box36647_15_gram1060_run0 :=
  box36647_15_gram1060_run0_eq

def box36647_15_gram1060 : Tree 11 := .close 7 0x546264526542425121a661949154
private theorem box36647_15_gram1060_checked : box36647_15_gram1060.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1059_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1060_run (by decide +kernel)

private def box36647_15_gram1061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1059_right.bind (run row36647Orientation.signs 8 0x64526542425121a66194915442a6a4659564))).map Grid.toRows)
private def box36647_15_gram1061_run0 : Option (Grid 11) := box36647_15_gram1061_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1061_run0_eq : (box36647_15_gram1059_right.bind (run row36647Orientation.signs 8 0x64526542425121a66194915442a6a4659564)) = box36647_15_gram1061_run0 := by decide +kernel

private def box36647_15_gram1061_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1061_run0.bind (run row36647Orientation.signs 1 0x6452))).map Grid.toRows)
private def box36647_15_gram1061_run8 : Option (Grid 11) := box36647_15_gram1061_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1061_run8_eq : (box36647_15_gram1061_run0.bind (run row36647Orientation.signs 1 0x6452)) = box36647_15_gram1061_run8 := by decide +kernel

private theorem box36647_15_gram1061_run : box36647_15_gram1059_right.bind (run row36647Orientation.signs 9 0x64526542425121a66194915442a6a4659564) = box36647_15_gram1061_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x64526542425121a66194915442a6a4659564 box36647_15_gram1061_run0_eq (box36647_15_gram1061_run8_eq)

def box36647_15_gram1061 : Tree 11 := .close 9 0x64526542425121a66194915442a6a4659564
private theorem box36647_15_gram1061_checked : box36647_15_gram1061.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1059_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1061_run (by decide +kernel)

def box36647_15_gram1059 : Tree 11 := .split 2 0x42a69564 4 5 (78309170554478) box36647_15_gram1060 box36647_15_gram1061
private theorem box36647_15_gram1059_checked : box36647_15_gram1059.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1057_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1059_run box36647_15_gram1059_left_eq box36647_15_gram1059_right_eq box36647_15_gram1060_checked box36647_15_gram1061_checked

def box36647_15_gram1057 : Tree 11 := .split 0 0x0 5 6 (53751889668118) box36647_15_gram1058 box36647_15_gram1059
private theorem box36647_15_gram1057_checked : box36647_15_gram1057.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1056_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1057_run box36647_15_gram1057_left_eq box36647_15_gram1057_right_eq box36647_15_gram1058_checked box36647_15_gram1059_checked

private def box36647_15_gram1062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1056_right.bind (run row36647Orientation.signs 8 0x617471647154615465a2769274926542425192a6429671a561a52175a265a764765471547492a962654292a64296a265a964a962a462654292a64296a964a96292a6a465a265a964a46265424296a465a265654292a642966184a964))).map Grid.toRows)
private def box36647_15_gram1062_run0 : Option (Grid 11) := box36647_15_gram1062_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1062_run0_eq : (box36647_15_gram1056_right.bind (run row36647Orientation.signs 8 0x617471647154615465a2769274926542425192a6429671a561a52175a265a764765471547492a962654292a64296a265a964a962a462654292a64296a964a96292a6a465a265a964a46265424296a465a265654292a642966184a964)) = box36647_15_gram1062_run0 := by decide +kernel

private def box36647_15_gram1062_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1062_run0.bind (run row36647Orientation.signs 8 0x617471647154615465a2769274926542425192a6429671a561a52175a265a764765471547492a962654292a64296a265a964a962a462654292a64296a964a96292a6a465a265a964a4626542))).map Grid.toRows)
private def box36647_15_gram1062_run8 : Option (Grid 11) := box36647_15_gram1062_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1062_run8_eq : (box36647_15_gram1062_run0.bind (run row36647Orientation.signs 8 0x617471647154615465a2769274926542425192a6429671a561a52175a265a764765471547492a962654292a64296a265a964a962a462654292a64296a964a96292a6a465a265a964a4626542)) = box36647_15_gram1062_run8 := by decide +kernel

private def box36647_15_gram1062_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1062_run8.bind (run row36647Orientation.signs 8 0x617471647154615465a2769274926542425192a6429671a561a52175a265a764765471547492a962654292a64296a265a964a962a462654292a64296))).map Grid.toRows)
private def box36647_15_gram1062_run16 : Option (Grid 11) := box36647_15_gram1062_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1062_run16_eq : (box36647_15_gram1062_run8.bind (run row36647Orientation.signs 8 0x617471647154615465a2769274926542425192a6429671a561a52175a265a764765471547492a962654292a64296a265a964a962a462654292a64296)) = box36647_15_gram1062_run16 := by decide +kernel

private def box36647_15_gram1062_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1062_run16.bind (run row36647Orientation.signs 8 0x617471647154615465a2769274926542425192a6429671a561a52175a265a764765471547492a962654292a6))).map Grid.toRows)
private def box36647_15_gram1062_run24 : Option (Grid 11) := box36647_15_gram1062_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1062_run24_eq : (box36647_15_gram1062_run16.bind (run row36647Orientation.signs 8 0x617471647154615465a2769274926542425192a6429671a561a52175a265a764765471547492a962654292a6)) = box36647_15_gram1062_run24 := by decide +kernel

private def box36647_15_gram1062_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1062_run24.bind (run row36647Orientation.signs 8 0x617471647154615465a2769274926542425192a6429671a561a52175))).map Grid.toRows)
private def box36647_15_gram1062_run32 : Option (Grid 11) := box36647_15_gram1062_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1062_run32_eq : (box36647_15_gram1062_run24.bind (run row36647Orientation.signs 8 0x617471647154615465a2769274926542425192a6429671a561a52175)) = box36647_15_gram1062_run32 := by decide +kernel

private def box36647_15_gram1062_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1062_run32.bind (run row36647Orientation.signs 6 0x617471647154615465a27692))).map Grid.toRows)
private def box36647_15_gram1062_run40 : Option (Grid 11) := box36647_15_gram1062_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1062_run40_eq : (box36647_15_gram1062_run32.bind (run row36647Orientation.signs 6 0x617471647154615465a27692)) = box36647_15_gram1062_run40 := by decide +kernel

private theorem box36647_15_gram1062_run : box36647_15_gram1056_right.bind (run row36647Orientation.signs 46 0x617471647154615465a2769274926542425192a6429671a561a52175a265a764765471547492a962654292a64296a265a964a962a462654292a64296a964a96292a6a465a265a964a46265424296a465a265654292a642966184a964) = box36647_15_gram1062_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x617471647154615465a2769274926542425192a6429671a561a52175a265a764765471547492a962654292a64296a265a964a962a462654292a64296a964a96292a6a465a265a964a46265424296a465a265654292a642966184a964 box36647_15_gram1062_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x617471647154615465a2769274926542425192a6429671a561a52175a265a764765471547492a962654292a64296a265a964a962a462654292a64296a964a96292a6a465a265a964a4626542 box36647_15_gram1062_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x617471647154615465a2769274926542425192a6429671a561a52175a265a764765471547492a962654292a64296a265a964a962a462654292a64296 box36647_15_gram1062_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x617471647154615465a2769274926542425192a6429671a561a52175a265a764765471547492a962654292a6 box36647_15_gram1062_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x617471647154615465a2769274926542425192a6429671a561a52175 box36647_15_gram1062_run32_eq (box36647_15_gram1062_run40_eq)))))

def box36647_15_gram1062 : Tree 11 := .close 46 0x617471647154615465a2769274926542425192a6429671a561a52175a265a764765471547492a962654292a64296a265a964a962a462654292a64296a964a96292a6a465a265a964a46265424296a465a265654292a642966184a964
private theorem box36647_15_gram1062_checked : box36647_15_gram1062.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1056_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1062_run (by decide +kernel)

def box36647_15_gram1056 : Tree 11 := .split 1 0x4251 4 6 (-53751889668118) box36647_15_gram1057 box36647_15_gram1062
private theorem box36647_15_gram1056_checked : box36647_15_gram1056.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1036_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1056_run box36647_15_gram1056_left_eq box36647_15_gram1056_right_eq box36647_15_gram1057_checked box36647_15_gram1062_checked

def box36647_15_gram1036 : Tree 11 := .split 2 0x61a5a265 4 5 (53751889668118) box36647_15_gram1037 box36647_15_gram1056
theorem box36647_15_gram1036_checked : box36647_15_gram1036.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1035_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1036_run box36647_15_gram1036_left_eq box36647_15_gram1036_right_eq box36647_15_gram1037_checked box36647_15_gram1056_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
