module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

/-! # Gram checks for row 36647 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_7_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram424_right.bind (run row36647Orientation.signs 2 0x9154a451))).map Grid.toRows)
private def box36647_7_gram454_run0 : Option (Grid 11) := box36647_7_gram454_run0Rows.map Grid.ofRows
private theorem box36647_7_gram454_run0_eq : (box36647_7_gram424_right.bind (run row36647Orientation.signs 2 0x9154a451)) = box36647_7_gram454_run0 := by decide +kernel

private theorem box36647_7_gram454_run : box36647_7_gram424_right.bind (run row36647Orientation.signs 2 0x9154a451) = box36647_7_gram454_run0 :=
  box36647_7_gram454_run0_eq

private def box36647_7_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram454_run0 0 0 4 6 (-172313925735363) false).map Grid.toRows)
private def box36647_7_gram454_left : Option (Grid 11) := box36647_7_gram454_leftRows.map Grid.ofRows
private theorem box36647_7_gram454_left_eq : splitChild? row36647Orientation.signs box36647_7_gram454_run0 0 0 4 6 (-172313925735363) false = box36647_7_gram454_left := by decide +kernel

private def box36647_7_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram454_run0 0 0 4 6 (-172313925735363) true).map Grid.toRows)
private def box36647_7_gram454_right : Option (Grid 11) := box36647_7_gram454_rightRows.map Grid.ofRows
private theorem box36647_7_gram454_right_eq : splitChild? row36647Orientation.signs box36647_7_gram454_run0 0 0 4 6 (-172313925735363) true = box36647_7_gram454_right := by decide +kernel

private def box36647_7_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram454_left.bind (run row36647Orientation.signs 6 0x618481a9a9649864a4968694))).map Grid.toRows)
private def box36647_7_gram455_run0 : Option (Grid 11) := box36647_7_gram455_run0Rows.map Grid.ofRows
private theorem box36647_7_gram455_run0_eq : (box36647_7_gram454_left.bind (run row36647Orientation.signs 6 0x618481a9a9649864a4968694)) = box36647_7_gram455_run0 := by decide +kernel

private theorem box36647_7_gram455_run : box36647_7_gram454_left.bind (run row36647Orientation.signs 6 0x618481a9a9649864a4968694) = box36647_7_gram455_run0 :=
  box36647_7_gram455_run0_eq

private def box36647_7_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram455_run0 0 0 5 6 (70943010843551) false).map Grid.toRows)
private def box36647_7_gram455_left : Option (Grid 11) := box36647_7_gram455_leftRows.map Grid.ofRows
private theorem box36647_7_gram455_left_eq : splitChild? row36647Orientation.signs box36647_7_gram455_run0 0 0 5 6 (70943010843551) false = box36647_7_gram455_left := by decide +kernel

private def box36647_7_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram455_run0 0 0 5 6 (70943010843551) true).map Grid.toRows)
private def box36647_7_gram455_right : Option (Grid 11) := box36647_7_gram455_rightRows.map Grid.ofRows
private theorem box36647_7_gram455_right_eq : splitChild? row36647Orientation.signs box36647_7_gram455_run0 0 0 5 6 (70943010843551) true = box36647_7_gram455_right := by decide +kernel

private def box36647_7_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram455_left.bind (run row36647Orientation.signs 5 0x615221a6615221a6a265))).map Grid.toRows)
private def box36647_7_gram456_run0 : Option (Grid 11) := box36647_7_gram456_run0Rows.map Grid.ofRows
private theorem box36647_7_gram456_run0_eq : (box36647_7_gram455_left.bind (run row36647Orientation.signs 5 0x615221a6615221a6a265)) = box36647_7_gram456_run0 := by decide +kernel

private theorem box36647_7_gram456_run : box36647_7_gram455_left.bind (run row36647Orientation.signs 5 0x615221a6615221a6a265) = box36647_7_gram456_run0 :=
  box36647_7_gram456_run0_eq

private def box36647_7_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram456_run0 0 0 4 5 (134299832650932) false).map Grid.toRows)
private def box36647_7_gram456_left : Option (Grid 11) := box36647_7_gram456_leftRows.map Grid.ofRows
private theorem box36647_7_gram456_left_eq : splitChild? row36647Orientation.signs box36647_7_gram456_run0 0 0 4 5 (134299832650932) false = box36647_7_gram456_left := by decide +kernel

private def box36647_7_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram456_run0 0 0 4 5 (134299832650932) true).map Grid.toRows)
private def box36647_7_gram456_right : Option (Grid 11) := box36647_7_gram456_rightRows.map Grid.ofRows
private theorem box36647_7_gram456_right_eq : splitChild? row36647Orientation.signs box36647_7_gram456_run0 0 0 4 5 (134299832650932) true = box36647_7_gram456_right := by decide +kernel

private def box36647_7_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram456_left.bind (run row36647Orientation.signs 8 0x825461524251215421a66184425181a921a66152a96121a66184615281a921a66152a96121a6615221a6618481a942a6986486549154))).map Grid.toRows)
private def box36647_7_gram457_run0 : Option (Grid 11) := box36647_7_gram457_run0Rows.map Grid.ofRows
private theorem box36647_7_gram457_run0_eq : (box36647_7_gram456_left.bind (run row36647Orientation.signs 8 0x825461524251215421a66184425181a921a66152a96121a66184615281a921a66152a96121a6615221a6618481a942a6986486549154)) = box36647_7_gram457_run0 := by decide +kernel

private def box36647_7_gram457_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram457_run0.bind (run row36647Orientation.signs 8 0x825461524251215421a66184425181a921a66152a96121a66184615281a921a66152a96121a6))).map Grid.toRows)
private def box36647_7_gram457_run8 : Option (Grid 11) := box36647_7_gram457_run8Rows.map Grid.ofRows
private theorem box36647_7_gram457_run8_eq : (box36647_7_gram457_run0.bind (run row36647Orientation.signs 8 0x825461524251215421a66184425181a921a66152a96121a66184615281a921a66152a96121a6)) = box36647_7_gram457_run8 := by decide +kernel

private def box36647_7_gram457_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram457_run8.bind (run row36647Orientation.signs 8 0x825461524251215421a66184425181a921a66152a961))).map Grid.toRows)
private def box36647_7_gram457_run16 : Option (Grid 11) := box36647_7_gram457_run16Rows.map Grid.ofRows
private theorem box36647_7_gram457_run16_eq : (box36647_7_gram457_run8.bind (run row36647Orientation.signs 8 0x825461524251215421a66184425181a921a66152a961)) = box36647_7_gram457_run16 := by decide +kernel

private def box36647_7_gram457_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram457_run16.bind (run row36647Orientation.signs 3 0x825461524251))).map Grid.toRows)
private def box36647_7_gram457_run24 : Option (Grid 11) := box36647_7_gram457_run24Rows.map Grid.ofRows
private theorem box36647_7_gram457_run24_eq : (box36647_7_gram457_run16.bind (run row36647Orientation.signs 3 0x825461524251)) = box36647_7_gram457_run24 := by decide +kernel

private theorem box36647_7_gram457_run : box36647_7_gram456_left.bind (run row36647Orientation.signs 27 0x825461524251215421a66184425181a921a66152a96121a66184615281a921a66152a96121a6615221a6618481a942a6986486549154) = box36647_7_gram457_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x825461524251215421a66184425181a921a66152a96121a66184615281a921a66152a96121a6615221a6618481a942a6986486549154 box36647_7_gram457_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x825461524251215421a66184425181a921a66152a96121a66184615281a921a66152a96121a6 box36647_7_gram457_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x825461524251215421a66184425181a921a66152a961 box36647_7_gram457_run16_eq (box36647_7_gram457_run24_eq)))

private def box36647_7_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram457_run24 0 0 4 6 (-184985290096839) false).map Grid.toRows)
private def box36647_7_gram457_left : Option (Grid 11) := box36647_7_gram457_leftRows.map Grid.ofRows
private theorem box36647_7_gram457_left_eq : splitChild? row36647Orientation.signs box36647_7_gram457_run24 0 0 4 6 (-184985290096839) false = box36647_7_gram457_left := by decide +kernel

private def box36647_7_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram457_run24 0 0 4 6 (-184985290096839) true).map Grid.toRows)
private def box36647_7_gram457_right : Option (Grid 11) := box36647_7_gram457_rightRows.map Grid.ofRows
private theorem box36647_7_gram457_right_eq : splitChild? row36647Orientation.signs box36647_7_gram457_run24 0 0 4 6 (-184985290096839) true = box36647_7_gram457_right := by decide +kernel

private def box36647_7_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram457_left.bind (run row36647Orientation.signs 8 0x86a9a96191546154a4966184986495648654))).map Grid.toRows)
private def box36647_7_gram458_run0 : Option (Grid 11) := box36647_7_gram458_run0Rows.map Grid.ofRows
private theorem box36647_7_gram458_run0_eq : (box36647_7_gram457_left.bind (run row36647Orientation.signs 8 0x86a9a96191546154a4966184986495648654)) = box36647_7_gram458_run0 := by decide +kernel

private def box36647_7_gram458_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram458_run0.bind (run row36647Orientation.signs 1 0x86a9))).map Grid.toRows)
private def box36647_7_gram458_run8 : Option (Grid 11) := box36647_7_gram458_run8Rows.map Grid.ofRows
private theorem box36647_7_gram458_run8_eq : (box36647_7_gram458_run0.bind (run row36647Orientation.signs 1 0x86a9)) = box36647_7_gram458_run8 := by decide +kernel

private theorem box36647_7_gram458_run : box36647_7_gram457_left.bind (run row36647Orientation.signs 9 0x86a9a96191546154a4966184986495648654) = box36647_7_gram458_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x86a9a96191546154a4966184986495648654 box36647_7_gram458_run0_eq (box36647_7_gram458_run8_eq)

private def box36647_7_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram458_run8 0 0 5 6 (58271646482075) false).map Grid.toRows)
private def box36647_7_gram458_left : Option (Grid 11) := box36647_7_gram458_leftRows.map Grid.ofRows
private theorem box36647_7_gram458_left_eq : splitChild? row36647Orientation.signs box36647_7_gram458_run8 0 0 5 6 (58271646482075) false = box36647_7_gram458_left := by decide +kernel

private def box36647_7_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram458_run8 0 0 5 6 (58271646482075) true).map Grid.toRows)
private def box36647_7_gram458_right : Option (Grid 11) := box36647_7_gram458_rightRows.map Grid.ofRows
private theorem box36647_7_gram458_right_eq : splitChild? row36647Orientation.signs box36647_7_gram458_run8 0 0 5 6 (58271646482075) true = box36647_7_gram458_right := by decide +kernel

private def box36647_7_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram458_left.bind (run row36647Orientation.signs 8 0x80738742804270424051749250424051502182a992a6a265426521656154))).map Grid.toRows)
private def box36647_7_gram459_run0 : Option (Grid 11) := box36647_7_gram459_run0Rows.map Grid.ofRows
private theorem box36647_7_gram459_run0_eq : (box36647_7_gram458_left.bind (run row36647Orientation.signs 8 0x80738742804270424051749250424051502182a992a6a265426521656154)) = box36647_7_gram459_run0 := by decide +kernel

private def box36647_7_gram459_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram459_run0.bind (run row36647Orientation.signs 7 0x8073874280427042405174925042))).map Grid.toRows)
private def box36647_7_gram459_run8 : Option (Grid 11) := box36647_7_gram459_run8Rows.map Grid.ofRows
private theorem box36647_7_gram459_run8_eq : (box36647_7_gram459_run0.bind (run row36647Orientation.signs 7 0x8073874280427042405174925042)) = box36647_7_gram459_run8 := by decide +kernel

private theorem box36647_7_gram459_run : box36647_7_gram458_left.bind (run row36647Orientation.signs 15 0x80738742804270424051749250424051502182a992a6a265426521656154) = box36647_7_gram459_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x80738742804270424051749250424051502182a992a6a265426521656154 box36647_7_gram459_run0_eq (box36647_7_gram459_run8_eq)

def box36647_7_gram459 : Tree 11 := .close 15 0x80738742804270424051749250424051502182a992a6a265426521656154
private theorem box36647_7_gram459_checked : box36647_7_gram459.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram458_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram459_run (by decide +kernel)

private def box36647_7_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram458_right.bind (run row36647Orientation.signs 8 0x10767165769461747083879274926072804276917451712082a992a672a5a76571657083879280427042a7917691a961405182a992a67195806592a476949864915460525042a96140518541502186a981a942a6a4657465a26521659864956486549154615461529561))).map Grid.toRows)
private def box36647_7_gram460_run0 : Option (Grid 11) := box36647_7_gram460_run0Rows.map Grid.ofRows
private theorem box36647_7_gram460_run0_eq : (box36647_7_gram458_right.bind (run row36647Orientation.signs 8 0x10767165769461747083879274926072804276917451712082a992a672a5a76571657083879280427042a7917691a961405182a992a67195806592a476949864915460525042a96140518541502186a981a942a6a4657465a26521659864956486549154615461529561)) = box36647_7_gram460_run0 := by decide +kernel

private def box36647_7_gram460_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram460_run0.bind (run row36647Orientation.signs 8 0x10767165769461747083879274926072804276917451712082a992a672a5a76571657083879280427042a7917691a961405182a992a67195806592a476949864915460525042a96140518541502186a981a942a6a4657465a265))).map Grid.toRows)
private def box36647_7_gram460_run8 : Option (Grid 11) := box36647_7_gram460_run8Rows.map Grid.ofRows
private theorem box36647_7_gram460_run8_eq : (box36647_7_gram460_run0.bind (run row36647Orientation.signs 8 0x10767165769461747083879274926072804276917451712082a992a672a5a76571657083879280427042a7917691a961405182a992a67195806592a476949864915460525042a96140518541502186a981a942a6a4657465a265)) = box36647_7_gram460_run8 := by decide +kernel

private def box36647_7_gram460_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram460_run8.bind (run row36647Orientation.signs 8 0x10767165769461747083879274926072804276917451712082a992a672a5a76571657083879280427042a7917691a961405182a992a67195806592a476949864915460525042a9614051))).map Grid.toRows)
private def box36647_7_gram460_run16 : Option (Grid 11) := box36647_7_gram460_run16Rows.map Grid.ofRows
private theorem box36647_7_gram460_run16_eq : (box36647_7_gram460_run8.bind (run row36647Orientation.signs 8 0x10767165769461747083879274926072804276917451712082a992a672a5a76571657083879280427042a7917691a961405182a992a67195806592a476949864915460525042a9614051)) = box36647_7_gram460_run16 := by decide +kernel

private def box36647_7_gram460_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram460_run16.bind (run row36647Orientation.signs 8 0x10767165769461747083879274926072804276917451712082a992a672a5a76571657083879280427042a7917691a961405182a992a671958065))).map Grid.toRows)
private def box36647_7_gram460_run24 : Option (Grid 11) := box36647_7_gram460_run24Rows.map Grid.ofRows
private theorem box36647_7_gram460_run24_eq : (box36647_7_gram460_run16.bind (run row36647Orientation.signs 8 0x10767165769461747083879274926072804276917451712082a992a672a5a76571657083879280427042a7917691a961405182a992a671958065)) = box36647_7_gram460_run24 := by decide +kernel

private def box36647_7_gram460_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram460_run24.bind (run row36647Orientation.signs 8 0x10767165769461747083879274926072804276917451712082a992a672a5a76571657083879280427042))).map Grid.toRows)
private def box36647_7_gram460_run32 : Option (Grid 11) := box36647_7_gram460_run32Rows.map Grid.ofRows
private theorem box36647_7_gram460_run32_eq : (box36647_7_gram460_run24.bind (run row36647Orientation.signs 8 0x10767165769461747083879274926072804276917451712082a992a672a5a76571657083879280427042)) = box36647_7_gram460_run32 := by decide +kernel

private def box36647_7_gram460_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram460_run32.bind (run row36647Orientation.signs 8 0x10767165769461747083879274926072804276917451712082a9))).map Grid.toRows)
private def box36647_7_gram460_run40 : Option (Grid 11) := box36647_7_gram460_run40Rows.map Grid.ofRows
private theorem box36647_7_gram460_run40_eq : (box36647_7_gram460_run32.bind (run row36647Orientation.signs 8 0x10767165769461747083879274926072804276917451712082a9)) = box36647_7_gram460_run40 := by decide +kernel

private def box36647_7_gram460_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram460_run40.bind (run row36647Orientation.signs 5 0x10767165769461747083))).map Grid.toRows)
private def box36647_7_gram460_run48 : Option (Grid 11) := box36647_7_gram460_run48Rows.map Grid.ofRows
private theorem box36647_7_gram460_run48_eq : (box36647_7_gram460_run40.bind (run row36647Orientation.signs 5 0x10767165769461747083)) = box36647_7_gram460_run48 := by decide +kernel

private theorem box36647_7_gram460_run : box36647_7_gram458_right.bind (run row36647Orientation.signs 53 0x10767165769461747083879274926072804276917451712082a992a672a5a76571657083879280427042a7917691a961405182a992a67195806592a476949864915460525042a96140518541502186a981a942a6a4657465a26521659864956486549154615461529561) = box36647_7_gram460_run48 :=
  run_from_eq row36647Orientation.signs 8 45 0x10767165769461747083879274926072804276917451712082a992a672a5a76571657083879280427042a7917691a961405182a992a67195806592a476949864915460525042a96140518541502186a981a942a6a4657465a26521659864956486549154615461529561 box36647_7_gram460_run0_eq (run_from_eq row36647Orientation.signs 8 37 0x10767165769461747083879274926072804276917451712082a992a672a5a76571657083879280427042a7917691a961405182a992a67195806592a476949864915460525042a96140518541502186a981a942a6a4657465a265 box36647_7_gram460_run8_eq (run_from_eq row36647Orientation.signs 8 29 0x10767165769461747083879274926072804276917451712082a992a672a5a76571657083879280427042a7917691a961405182a992a67195806592a476949864915460525042a9614051 box36647_7_gram460_run16_eq (run_from_eq row36647Orientation.signs 8 21 0x10767165769461747083879274926072804276917451712082a992a672a5a76571657083879280427042a7917691a961405182a992a671958065 box36647_7_gram460_run24_eq (run_from_eq row36647Orientation.signs 8 13 0x10767165769461747083879274926072804276917451712082a992a672a5a76571657083879280427042 box36647_7_gram460_run32_eq (run_from_eq row36647Orientation.signs 8 5 0x10767165769461747083879274926072804276917451712082a9 box36647_7_gram460_run40_eq (box36647_7_gram460_run48_eq))))))

def box36647_7_gram460 : Tree 11 := .close 53 0x10767165769461747083879274926072804276917451712082a992a672a5a76571657083879280427042a7917691a961405182a992a67195806592a476949864915460525042a96140518541502186a981a942a6a4657465a26521659864956486549154615461529561
private theorem box36647_7_gram460_checked : box36647_7_gram460.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram458_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram460_run (by decide +kernel)

def box36647_7_gram458 : Tree 11 := .split 9 0x86a9a96191546154a4966184986495648654 5 6 (58271646482075) box36647_7_gram459 box36647_7_gram460
private theorem box36647_7_gram458_checked : box36647_7_gram458.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram457_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram458_run box36647_7_gram458_left_eq box36647_7_gram458_right_eq box36647_7_gram459_checked box36647_7_gram460_checked

private def box36647_7_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram457_right.bind (run row36647Orientation.signs 6 0x5164615461526542426542a6))).map Grid.toRows)
private def box36647_7_gram461_run0 : Option (Grid 11) := box36647_7_gram461_run0Rows.map Grid.ofRows
private theorem box36647_7_gram461_run0_eq : (box36647_7_gram457_right.bind (run row36647Orientation.signs 6 0x5164615461526542426542a6)) = box36647_7_gram461_run0 := by decide +kernel

private theorem box36647_7_gram461_run : box36647_7_gram457_right.bind (run row36647Orientation.signs 6 0x5164615461526542426542a6) = box36647_7_gram461_run0 :=
  box36647_7_gram461_run0_eq

def box36647_7_gram461 : Tree 11 := .close 6 0x5164615461526542426542a6
private theorem box36647_7_gram461_checked : box36647_7_gram461.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram457_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram461_run (by decide +kernel)

def box36647_7_gram457 : Tree 11 := .split 27 0x825461524251215421a66184425181a921a66152a96121a66184615281a921a66152a96121a6615221a6618481a942a6986486549154 4 6 (-184985290096839) box36647_7_gram458 box36647_7_gram461
private theorem box36647_7_gram457_checked : box36647_7_gram457.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram456_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram457_run box36647_7_gram457_left_eq box36647_7_gram457_right_eq box36647_7_gram458_checked box36647_7_gram461_checked

private def box36647_7_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram456_right.bind (run row36647Orientation.signs 8 0x328782a642a631768675a47521657694638461847154824381437482438263724372317287428732769185418230321031723210318081a991547154807374928742704295a1a961405192a691547492504295a1a96192a642a67496a475a765915495a1a7917691a9619154715495a17496915495a176919154715495a195a674968254915495a17691a96142513120216561849154615281a995a682a621a676946184a9649864865491547154a4517451))).map Grid.toRows)
private def box36647_7_gram462_run0 : Option (Grid 11) := box36647_7_gram462_run0Rows.map Grid.ofRows
private theorem box36647_7_gram462_run0_eq : (box36647_7_gram456_right.bind (run row36647Orientation.signs 8 0x328782a642a631768675a47521657694638461847154824381437482438263724372317287428732769185418230321031723210318081a991547154807374928742704295a1a961405192a691547492504295a1a96192a642a67496a475a765915495a1a7917691a9619154715495a17496915495a176919154715495a195a674968254915495a17691a96142513120216561849154615281a995a682a621a676946184a9649864865491547154a4517451)) = box36647_7_gram462_run0 := by decide +kernel

private def box36647_7_gram462_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram462_run0.bind (run row36647Orientation.signs 8 0x328782a642a631768675a47521657694638461847154824381437482438263724372317287428732769185418230321031723210318081a991547154807374928742704295a1a961405192a691547492504295a1a96192a642a67496a475a765915495a1a7917691a9619154715495a17496915495a176919154715495a195a674968254915495a17691a96142513120216561849154615281a995a682a621a67694))).map Grid.toRows)
private def box36647_7_gram462_run8 : Option (Grid 11) := box36647_7_gram462_run8Rows.map Grid.ofRows
private theorem box36647_7_gram462_run8_eq : (box36647_7_gram462_run0.bind (run row36647Orientation.signs 8 0x328782a642a631768675a47521657694638461847154824381437482438263724372317287428732769185418230321031723210318081a991547154807374928742704295a1a961405192a691547492504295a1a96192a642a67496a475a765915495a1a7917691a9619154715495a17496915495a176919154715495a195a674968254915495a17691a96142513120216561849154615281a995a682a621a67694)) = box36647_7_gram462_run8 := by decide +kernel

private def box36647_7_gram462_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram462_run8.bind (run row36647Orientation.signs 8 0x328782a642a631768675a47521657694638461847154824381437482438263724372317287428732769185418230321031723210318081a991547154807374928742704295a1a961405192a691547492504295a1a96192a642a67496a475a765915495a1a7917691a9619154715495a17496915495a176919154715495a195a674968254915495a17691a961425131202165))).map Grid.toRows)
private def box36647_7_gram462_run16 : Option (Grid 11) := box36647_7_gram462_run16Rows.map Grid.ofRows
private theorem box36647_7_gram462_run16_eq : (box36647_7_gram462_run8.bind (run row36647Orientation.signs 8 0x328782a642a631768675a47521657694638461847154824381437482438263724372317287428732769185418230321031723210318081a991547154807374928742704295a1a961405192a691547492504295a1a96192a642a67496a475a765915495a1a7917691a9619154715495a17496915495a176919154715495a195a674968254915495a17691a961425131202165)) = box36647_7_gram462_run16 := by decide +kernel

private def box36647_7_gram462_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram462_run16.bind (run row36647Orientation.signs 8 0x328782a642a631768675a47521657694638461847154824381437482438263724372317287428732769185418230321031723210318081a991547154807374928742704295a1a961405192a691547492504295a1a96192a642a67496a475a765915495a1a7917691a9619154715495a17496915495a176919154715495a195a67496))).map Grid.toRows)
private def box36647_7_gram462_run24 : Option (Grid 11) := box36647_7_gram462_run24Rows.map Grid.ofRows
private theorem box36647_7_gram462_run24_eq : (box36647_7_gram462_run16.bind (run row36647Orientation.signs 8 0x328782a642a631768675a47521657694638461847154824381437482438263724372317287428732769185418230321031723210318081a991547154807374928742704295a1a961405192a691547492504295a1a96192a642a67496a475a765915495a1a7917691a9619154715495a17496915495a176919154715495a195a67496)) = box36647_7_gram462_run24 := by decide +kernel

private def box36647_7_gram462_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram462_run24.bind (run row36647Orientation.signs 8 0x328782a642a631768675a47521657694638461847154824381437482438263724372317287428732769185418230321031723210318081a991547154807374928742704295a1a961405192a691547492504295a1a96192a642a67496a475a765915495a1a7917691a9619154715495a17496))).map Grid.toRows)
private def box36647_7_gram462_run32 : Option (Grid 11) := box36647_7_gram462_run32Rows.map Grid.ofRows
private theorem box36647_7_gram462_run32_eq : (box36647_7_gram462_run24.bind (run row36647Orientation.signs 8 0x328782a642a631768675a47521657694638461847154824381437482438263724372317287428732769185418230321031723210318081a991547154807374928742704295a1a961405192a691547492504295a1a96192a642a67496a475a765915495a1a7917691a9619154715495a17496)) = box36647_7_gram462_run32 := by decide +kernel

private def box36647_7_gram462_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram462_run32.bind (run row36647Orientation.signs 8 0x328782a642a631768675a47521657694638461847154824381437482438263724372317287428732769185418230321031723210318081a991547154807374928742704295a1a961405192a691547492504295a1a96192a642a67496a475a7659154))).map Grid.toRows)
private def box36647_7_gram462_run40 : Option (Grid 11) := box36647_7_gram462_run40Rows.map Grid.ofRows
private theorem box36647_7_gram462_run40_eq : (box36647_7_gram462_run32.bind (run row36647Orientation.signs 8 0x328782a642a631768675a47521657694638461847154824381437482438263724372317287428732769185418230321031723210318081a991547154807374928742704295a1a961405192a691547492504295a1a96192a642a67496a475a7659154)) = box36647_7_gram462_run40 := by decide +kernel

private def box36647_7_gram462_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram462_run40.bind (run row36647Orientation.signs 8 0x328782a642a631768675a47521657694638461847154824381437482438263724372317287428732769185418230321031723210318081a991547154807374928742704295a1a961405192a6915474925042))).map Grid.toRows)
private def box36647_7_gram462_run48 : Option (Grid 11) := box36647_7_gram462_run48Rows.map Grid.ofRows
private theorem box36647_7_gram462_run48_eq : (box36647_7_gram462_run40.bind (run row36647Orientation.signs 8 0x328782a642a631768675a47521657694638461847154824381437482438263724372317287428732769185418230321031723210318081a991547154807374928742704295a1a961405192a6915474925042)) = box36647_7_gram462_run48 := by decide +kernel

private def box36647_7_gram462_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram462_run48.bind (run row36647Orientation.signs 8 0x328782a642a631768675a47521657694638461847154824381437482438263724372317287428732769185418230321031723210318081a991547154807374928742))).map Grid.toRows)
private def box36647_7_gram462_run56 : Option (Grid 11) := box36647_7_gram462_run56Rows.map Grid.ofRows
private theorem box36647_7_gram462_run56_eq : (box36647_7_gram462_run48.bind (run row36647Orientation.signs 8 0x328782a642a631768675a47521657694638461847154824381437482438263724372317287428732769185418230321031723210318081a991547154807374928742)) = box36647_7_gram462_run56 := by decide +kernel

private def box36647_7_gram462_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram462_run56.bind (run row36647Orientation.signs 8 0x328782a642a631768675a4752165769463846184715482438143748243826372437231728742873276918541823032103172))).map Grid.toRows)
private def box36647_7_gram462_run64 : Option (Grid 11) := box36647_7_gram462_run64Rows.map Grid.ofRows
private theorem box36647_7_gram462_run64_eq : (box36647_7_gram462_run56.bind (run row36647Orientation.signs 8 0x328782a642a631768675a4752165769463846184715482438143748243826372437231728742873276918541823032103172)) = box36647_7_gram462_run64 := by decide +kernel

private def box36647_7_gram462_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram462_run64.bind (run row36647Orientation.signs 8 0x328782a642a631768675a47521657694638461847154824381437482438263724372))).map Grid.toRows)
private def box36647_7_gram462_run72 : Option (Grid 11) := box36647_7_gram462_run72Rows.map Grid.ofRows
private theorem box36647_7_gram462_run72_eq : (box36647_7_gram462_run64.bind (run row36647Orientation.signs 8 0x328782a642a631768675a47521657694638461847154824381437482438263724372)) = box36647_7_gram462_run72 := by decide +kernel

private def box36647_7_gram462_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram462_run72.bind (run row36647Orientation.signs 8 0x328782a642a631768675a475216576946384))).map Grid.toRows)
private def box36647_7_gram462_run80 : Option (Grid 11) := box36647_7_gram462_run80Rows.map Grid.ofRows
private theorem box36647_7_gram462_run80_eq : (box36647_7_gram462_run72.bind (run row36647Orientation.signs 8 0x328782a642a631768675a475216576946384)) = box36647_7_gram462_run80 := by decide +kernel

private def box36647_7_gram462_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram462_run80.bind (run row36647Orientation.signs 1 0x3287))).map Grid.toRows)
private def box36647_7_gram462_run88 : Option (Grid 11) := box36647_7_gram462_run88Rows.map Grid.ofRows
private theorem box36647_7_gram462_run88_eq : (box36647_7_gram462_run80.bind (run row36647Orientation.signs 1 0x3287)) = box36647_7_gram462_run88 := by decide +kernel

private theorem box36647_7_gram462_run : box36647_7_gram456_right.bind (run row36647Orientation.signs 89 0x328782a642a631768675a47521657694638461847154824381437482438263724372317287428732769185418230321031723210318081a991547154807374928742704295a1a961405192a691547492504295a1a96192a642a67496a475a765915495a1a7917691a9619154715495a17496915495a176919154715495a195a674968254915495a17691a96142513120216561849154615281a995a682a621a676946184a9649864865491547154a4517451) = box36647_7_gram462_run88 :=
  run_from_eq row36647Orientation.signs 8 81 0x328782a642a631768675a47521657694638461847154824381437482438263724372317287428732769185418230321031723210318081a991547154807374928742704295a1a961405192a691547492504295a1a96192a642a67496a475a765915495a1a7917691a9619154715495a17496915495a176919154715495a195a674968254915495a17691a96142513120216561849154615281a995a682a621a676946184a9649864865491547154a4517451 box36647_7_gram462_run0_eq (run_from_eq row36647Orientation.signs 8 73 0x328782a642a631768675a47521657694638461847154824381437482438263724372317287428732769185418230321031723210318081a991547154807374928742704295a1a961405192a691547492504295a1a96192a642a67496a475a765915495a1a7917691a9619154715495a17496915495a176919154715495a195a674968254915495a17691a96142513120216561849154615281a995a682a621a67694 box36647_7_gram462_run8_eq (run_from_eq row36647Orientation.signs 8 65 0x328782a642a631768675a47521657694638461847154824381437482438263724372317287428732769185418230321031723210318081a991547154807374928742704295a1a961405192a691547492504295a1a96192a642a67496a475a765915495a1a7917691a9619154715495a17496915495a176919154715495a195a674968254915495a17691a961425131202165 box36647_7_gram462_run16_eq (run_from_eq row36647Orientation.signs 8 57 0x328782a642a631768675a47521657694638461847154824381437482438263724372317287428732769185418230321031723210318081a991547154807374928742704295a1a961405192a691547492504295a1a96192a642a67496a475a765915495a1a7917691a9619154715495a17496915495a176919154715495a195a67496 box36647_7_gram462_run24_eq (run_from_eq row36647Orientation.signs 8 49 0x328782a642a631768675a47521657694638461847154824381437482438263724372317287428732769185418230321031723210318081a991547154807374928742704295a1a961405192a691547492504295a1a96192a642a67496a475a765915495a1a7917691a9619154715495a17496 box36647_7_gram462_run32_eq (run_from_eq row36647Orientation.signs 8 41 0x328782a642a631768675a47521657694638461847154824381437482438263724372317287428732769185418230321031723210318081a991547154807374928742704295a1a961405192a691547492504295a1a96192a642a67496a475a7659154 box36647_7_gram462_run40_eq (run_from_eq row36647Orientation.signs 8 33 0x328782a642a631768675a47521657694638461847154824381437482438263724372317287428732769185418230321031723210318081a991547154807374928742704295a1a961405192a6915474925042 box36647_7_gram462_run48_eq (run_from_eq row36647Orientation.signs 8 25 0x328782a642a631768675a47521657694638461847154824381437482438263724372317287428732769185418230321031723210318081a991547154807374928742 box36647_7_gram462_run56_eq (run_from_eq row36647Orientation.signs 8 17 0x328782a642a631768675a4752165769463846184715482438143748243826372437231728742873276918541823032103172 box36647_7_gram462_run64_eq (run_from_eq row36647Orientation.signs 8 9 0x328782a642a631768675a47521657694638461847154824381437482438263724372 box36647_7_gram462_run72_eq (run_from_eq row36647Orientation.signs 8 1 0x328782a642a631768675a475216576946384 box36647_7_gram462_run80_eq (box36647_7_gram462_run88_eq)))))))))))

private def box36647_7_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram462_run88 0 0 4 6 (-184985290096839) false).map Grid.toRows)
private def box36647_7_gram462_left : Option (Grid 11) := box36647_7_gram462_leftRows.map Grid.ofRows
private theorem box36647_7_gram462_left_eq : splitChild? row36647Orientation.signs box36647_7_gram462_run88 0 0 4 6 (-184985290096839) false = box36647_7_gram462_left := by decide +kernel

private def box36647_7_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram462_run88 0 0 4 6 (-184985290096839) true).map Grid.toRows)
private def box36647_7_gram462_right : Option (Grid 11) := box36647_7_gram462_rightRows.map Grid.ofRows
private theorem box36647_7_gram462_right_eq : splitChild? row36647Orientation.signs box36647_7_gram462_run88 0 0 4 6 (-184985290096839) true = box36647_7_gram462_right := by decide +kernel

private def box36647_7_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram462_left.bind (run row36647Orientation.signs 3 0x432121303120))).map Grid.toRows)
private def box36647_7_gram463_run0 : Option (Grid 11) := box36647_7_gram463_run0Rows.map Grid.ofRows
private theorem box36647_7_gram463_run0_eq : (box36647_7_gram462_left.bind (run row36647Orientation.signs 3 0x432121303120)) = box36647_7_gram463_run0 := by decide +kernel

private theorem box36647_7_gram463_run : box36647_7_gram462_left.bind (run row36647Orientation.signs 3 0x432121303120) = box36647_7_gram463_run0 :=
  box36647_7_gram463_run0_eq

def box36647_7_gram463 : Tree 11 := .close 3 0x432121303120
private theorem box36647_7_gram463_checked : box36647_7_gram463.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram462_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram463_run (by decide +kernel)

private def box36647_7_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram462_right.bind (run row36647Orientation.signs 3 0x432121303120))).map Grid.toRows)
private def box36647_7_gram464_run0 : Option (Grid 11) := box36647_7_gram464_run0Rows.map Grid.ofRows
private theorem box36647_7_gram464_run0_eq : (box36647_7_gram462_right.bind (run row36647Orientation.signs 3 0x432121303120)) = box36647_7_gram464_run0 := by decide +kernel

private theorem box36647_7_gram464_run : box36647_7_gram462_right.bind (run row36647Orientation.signs 3 0x432121303120) = box36647_7_gram464_run0 :=
  box36647_7_gram464_run0_eq

def box36647_7_gram464 : Tree 11 := .close 3 0x432121303120
private theorem box36647_7_gram464_checked : box36647_7_gram464.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram462_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram464_run (by decide +kernel)

def box36647_7_gram462 : Tree 11 := .split 89 0x328782a642a631768675a47521657694638461847154824381437482438263724372317287428732769185418230321031723210318081a991547154807374928742704295a1a961405192a691547492504295a1a96192a642a67496a475a765915495a1a7917691a9619154715495a17496915495a176919154715495a195a674968254915495a17691a96142513120216561849154615281a995a682a621a676946184a9649864865491547154a4517451 4 6 (-184985290096839) box36647_7_gram463 box36647_7_gram464
private theorem box36647_7_gram462_checked : box36647_7_gram462.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram456_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram462_run box36647_7_gram462_left_eq box36647_7_gram462_right_eq box36647_7_gram463_checked box36647_7_gram464_checked

def box36647_7_gram456 : Tree 11 := .split 5 0x615221a6615221a6a265 4 5 (134299832650932) box36647_7_gram457 box36647_7_gram462
private theorem box36647_7_gram456_checked : box36647_7_gram456.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram455_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram456_run box36647_7_gram456_left_eq box36647_7_gram456_right_eq box36647_7_gram457_checked box36647_7_gram462_checked

private def box36647_7_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram455_right.bind (run row36647Orientation.signs 8 0x9154956195a6a961216561849154405181a9a961615242a621a67465a2656184986495648654))).map Grid.toRows)
private def box36647_7_gram465_run0 : Option (Grid 11) := box36647_7_gram465_run0Rows.map Grid.ofRows
private theorem box36647_7_gram465_run0_eq : (box36647_7_gram455_right.bind (run row36647Orientation.signs 8 0x9154956195a6a961216561849154405181a9a961615242a621a67465a2656184986495648654)) = box36647_7_gram465_run0 := by decide +kernel

private def box36647_7_gram465_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram465_run0.bind (run row36647Orientation.signs 8 0x9154956195a6a961216561849154405181a9a9616152))).map Grid.toRows)
private def box36647_7_gram465_run8 : Option (Grid 11) := box36647_7_gram465_run8Rows.map Grid.ofRows
private theorem box36647_7_gram465_run8_eq : (box36647_7_gram465_run0.bind (run row36647Orientation.signs 8 0x9154956195a6a961216561849154405181a9a9616152)) = box36647_7_gram465_run8 := by decide +kernel

private def box36647_7_gram465_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram465_run8.bind (run row36647Orientation.signs 3 0x9154956195a6))).map Grid.toRows)
private def box36647_7_gram465_run16 : Option (Grid 11) := box36647_7_gram465_run16Rows.map Grid.ofRows
private theorem box36647_7_gram465_run16_eq : (box36647_7_gram465_run8.bind (run row36647Orientation.signs 3 0x9154956195a6)) = box36647_7_gram465_run16 := by decide +kernel

private theorem box36647_7_gram465_run : box36647_7_gram455_right.bind (run row36647Orientation.signs 19 0x9154956195a6a961216561849154405181a9a961615242a621a67465a2656184986495648654) = box36647_7_gram465_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x9154956195a6a961216561849154405181a9a961615242a621a67465a2656184986495648654 box36647_7_gram465_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x9154956195a6a961216561849154405181a9a9616152 box36647_7_gram465_run8_eq (box36647_7_gram465_run16_eq))

private def box36647_7_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram465_run16 0 0 4 5 (134299832650932) false).map Grid.toRows)
private def box36647_7_gram465_left : Option (Grid 11) := box36647_7_gram465_leftRows.map Grid.ofRows
private theorem box36647_7_gram465_left_eq : splitChild? row36647Orientation.signs box36647_7_gram465_run16 0 0 4 5 (134299832650932) false = box36647_7_gram465_left := by decide +kernel

private def box36647_7_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram465_run16 0 0 4 5 (134299832650932) true).map Grid.toRows)
private def box36647_7_gram465_right : Option (Grid 11) := box36647_7_gram465_rightRows.map Grid.ofRows
private theorem box36647_7_gram465_right_eq : splitChild? row36647Orientation.signs box36647_7_gram465_run16 0 0 4 5 (134299832650932) true = box36647_7_gram465_right := by decide +kernel

private def box36647_7_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram465_left.bind (run row36647Orientation.signs 8 0x7492a042704274969276a475a765769171547452749672a5a791769171547496769176a59154a791a961956195a69154a961956195a69154a961956195a69154a961956195a69154a9619561405195a682a6825491547154a0525042a961956142519041))).map Grid.toRows)
private def box36647_7_gram466_run0 : Option (Grid 11) := box36647_7_gram466_run0Rows.map Grid.ofRows
private theorem box36647_7_gram466_run0_eq : (box36647_7_gram465_left.bind (run row36647Orientation.signs 8 0x7492a042704274969276a475a765769171547452749672a5a791769171547496769176a59154a791a961956195a69154a961956195a69154a961956195a69154a961956195a69154a9619561405195a682a6825491547154a0525042a961956142519041)) = box36647_7_gram466_run0 := by decide +kernel

private def box36647_7_gram466_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram466_run0.bind (run row36647Orientation.signs 8 0x7492a042704274969276a475a765769171547452749672a5a791769171547496769176a59154a791a961956195a69154a961956195a69154a961956195a69154a961956195a69154a9619561405195a682a68254))).map Grid.toRows)
private def box36647_7_gram466_run8 : Option (Grid 11) := box36647_7_gram466_run8Rows.map Grid.ofRows
private theorem box36647_7_gram466_run8_eq : (box36647_7_gram466_run0.bind (run row36647Orientation.signs 8 0x7492a042704274969276a475a765769171547452749672a5a791769171547496769176a59154a791a961956195a69154a961956195a69154a961956195a69154a961956195a69154a9619561405195a682a68254)) = box36647_7_gram466_run8 := by decide +kernel

private def box36647_7_gram466_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram466_run8.bind (run row36647Orientation.signs 8 0x7492a042704274969276a475a765769171547452749672a5a791769171547496769176a59154a791a961956195a69154a961956195a69154a961956195a69154a9619561))).map Grid.toRows)
private def box36647_7_gram466_run16 : Option (Grid 11) := box36647_7_gram466_run16Rows.map Grid.ofRows
private theorem box36647_7_gram466_run16_eq : (box36647_7_gram466_run8.bind (run row36647Orientation.signs 8 0x7492a042704274969276a475a765769171547452749672a5a791769171547496769176a59154a791a961956195a69154a961956195a69154a961956195a69154a9619561)) = box36647_7_gram466_run16 := by decide +kernel

private def box36647_7_gram466_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram466_run16.bind (run row36647Orientation.signs 8 0x7492a042704274969276a475a765769171547452749672a5a791769171547496769176a59154a791a961956195a69154a9619561))).map Grid.toRows)
private def box36647_7_gram466_run24 : Option (Grid 11) := box36647_7_gram466_run24Rows.map Grid.ofRows
private theorem box36647_7_gram466_run24_eq : (box36647_7_gram466_run16.bind (run row36647Orientation.signs 8 0x7492a042704274969276a475a765769171547452749672a5a791769171547496769176a59154a791a961956195a69154a9619561)) = box36647_7_gram466_run24 := by decide +kernel

private def box36647_7_gram466_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram466_run24.bind (run row36647Orientation.signs 8 0x7492a042704274969276a475a765769171547452749672a5a791769171547496769176a5))).map Grid.toRows)
private def box36647_7_gram466_run32 : Option (Grid 11) := box36647_7_gram466_run32Rows.map Grid.ofRows
private theorem box36647_7_gram466_run32_eq : (box36647_7_gram466_run24.bind (run row36647Orientation.signs 8 0x7492a042704274969276a475a765769171547452749672a5a791769171547496769176a5)) = box36647_7_gram466_run32 := by decide +kernel

private def box36647_7_gram466_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram466_run32.bind (run row36647Orientation.signs 8 0x7492a042704274969276a475a765769171547452))).map Grid.toRows)
private def box36647_7_gram466_run40 : Option (Grid 11) := box36647_7_gram466_run40Rows.map Grid.ofRows
private theorem box36647_7_gram466_run40_eq : (box36647_7_gram466_run32.bind (run row36647Orientation.signs 8 0x7492a042704274969276a475a765769171547452)) = box36647_7_gram466_run40 := by decide +kernel

private def box36647_7_gram466_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram466_run40.bind (run row36647Orientation.signs 2 0x7492a042))).map Grid.toRows)
private def box36647_7_gram466_run48 : Option (Grid 11) := box36647_7_gram466_run48Rows.map Grid.ofRows
private theorem box36647_7_gram466_run48_eq : (box36647_7_gram466_run40.bind (run row36647Orientation.signs 2 0x7492a042)) = box36647_7_gram466_run48 := by decide +kernel

private theorem box36647_7_gram466_run : box36647_7_gram465_left.bind (run row36647Orientation.signs 50 0x7492a042704274969276a475a765769171547452749672a5a791769171547496769176a59154a791a961956195a69154a961956195a69154a961956195a69154a961956195a69154a9619561405195a682a6825491547154a0525042a961956142519041) = box36647_7_gram466_run48 :=
  run_from_eq row36647Orientation.signs 8 42 0x7492a042704274969276a475a765769171547452749672a5a791769171547496769176a59154a791a961956195a69154a961956195a69154a961956195a69154a961956195a69154a9619561405195a682a6825491547154a0525042a961956142519041 box36647_7_gram466_run0_eq (run_from_eq row36647Orientation.signs 8 34 0x7492a042704274969276a475a765769171547452749672a5a791769171547496769176a59154a791a961956195a69154a961956195a69154a961956195a69154a961956195a69154a9619561405195a682a68254 box36647_7_gram466_run8_eq (run_from_eq row36647Orientation.signs 8 26 0x7492a042704274969276a475a765769171547452749672a5a791769171547496769176a59154a791a961956195a69154a961956195a69154a961956195a69154a9619561 box36647_7_gram466_run16_eq (run_from_eq row36647Orientation.signs 8 18 0x7492a042704274969276a475a765769171547452749672a5a791769171547496769176a59154a791a961956195a69154a9619561 box36647_7_gram466_run24_eq (run_from_eq row36647Orientation.signs 8 10 0x7492a042704274969276a475a765769171547452749672a5a791769171547496769176a5 box36647_7_gram466_run32_eq (run_from_eq row36647Orientation.signs 8 2 0x7492a042704274969276a475a765769171547452 box36647_7_gram466_run40_eq (box36647_7_gram466_run48_eq))))))

private def box36647_7_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram466_run48 0 0 5 6 (83614375205027) false).map Grid.toRows)
private def box36647_7_gram466_left : Option (Grid 11) := box36647_7_gram466_leftRows.map Grid.ofRows
private theorem box36647_7_gram466_left_eq : splitChild? row36647Orientation.signs box36647_7_gram466_run48 0 0 5 6 (83614375205027) false = box36647_7_gram466_left := by decide +kernel

private def box36647_7_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram466_run48 0 0 5 6 (83614375205027) true).map Grid.toRows)
private def box36647_7_gram466_right : Option (Grid 11) := box36647_7_gram466_rightRows.map Grid.ofRows
private theorem box36647_7_gram466_right_eq : splitChild? row36647Orientation.signs box36647_7_gram466_run48 0 0 5 6 (83614375205027) true = box36647_7_gram466_right := by decide +kernel

private def box36647_7_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram466_left.bind (run row36647Orientation.signs 8 0x7430431040a8a475a0848073749274528742a0427042312092a642a672a5a26521653270))).map Grid.toRows)
private def box36647_7_gram467_run0 : Option (Grid 11) := box36647_7_gram467_run0Rows.map Grid.ofRows
private theorem box36647_7_gram467_run0_eq : (box36647_7_gram466_left.bind (run row36647Orientation.signs 8 0x7430431040a8a475a0848073749274528742a0427042312092a642a672a5a26521653270)) = box36647_7_gram467_run0 := by decide +kernel

private def box36647_7_gram467_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram467_run0.bind (run row36647Orientation.signs 8 0x7430431040a8a475a0848073749274528742a042))).map Grid.toRows)
private def box36647_7_gram467_run8 : Option (Grid 11) := box36647_7_gram467_run8Rows.map Grid.ofRows
private theorem box36647_7_gram467_run8_eq : (box36647_7_gram467_run0.bind (run row36647Orientation.signs 8 0x7430431040a8a475a0848073749274528742a042)) = box36647_7_gram467_run8 := by decide +kernel

private def box36647_7_gram467_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram467_run8.bind (run row36647Orientation.signs 2 0x74304310))).map Grid.toRows)
private def box36647_7_gram467_run16 : Option (Grid 11) := box36647_7_gram467_run16Rows.map Grid.ofRows
private theorem box36647_7_gram467_run16_eq : (box36647_7_gram467_run8.bind (run row36647Orientation.signs 2 0x74304310)) = box36647_7_gram467_run16 := by decide +kernel

private theorem box36647_7_gram467_run : box36647_7_gram466_left.bind (run row36647Orientation.signs 18 0x7430431040a8a475a0848073749274528742a0427042312092a642a672a5a26521653270) = box36647_7_gram467_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x7430431040a8a475a0848073749274528742a0427042312092a642a672a5a26521653270 box36647_7_gram467_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x7430431040a8a475a0848073749274528742a042 box36647_7_gram467_run8_eq (box36647_7_gram467_run16_eq))

def box36647_7_gram467 : Tree 11 := .close 18 0x7430431040a8a475a0848073749274528742a0427042312092a642a672a5a26521653270
private theorem box36647_7_gram467_checked : box36647_7_gram467.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram466_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram467_run (by decide +kernel)

private def box36647_7_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram466_right.bind (run row36647Orientation.signs 8 0x20a660a5a0848054807370825082a4526052874285425042745180a990a882a642a672a5a2657165a0848654807387427042))).map Grid.toRows)
private def box36647_7_gram468_run0 : Option (Grid 11) := box36647_7_gram468_run0Rows.map Grid.ofRows
private theorem box36647_7_gram468_run0_eq : (box36647_7_gram466_right.bind (run row36647Orientation.signs 8 0x20a660a5a0848054807370825082a4526052874285425042745180a990a882a642a672a5a2657165a0848654807387427042)) = box36647_7_gram468_run0 := by decide +kernel

private def box36647_7_gram468_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram468_run0.bind (run row36647Orientation.signs 8 0x20a660a5a0848054807370825082a4526052874285425042745180a990a882a642a6))).map Grid.toRows)
private def box36647_7_gram468_run8 : Option (Grid 11) := box36647_7_gram468_run8Rows.map Grid.ofRows
private theorem box36647_7_gram468_run8_eq : (box36647_7_gram468_run0.bind (run row36647Orientation.signs 8 0x20a660a5a0848054807370825082a4526052874285425042745180a990a882a642a6)) = box36647_7_gram468_run8 := by decide +kernel

private def box36647_7_gram468_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram468_run8.bind (run row36647Orientation.signs 8 0x20a660a5a0848054807370825082a4526052))).map Grid.toRows)
private def box36647_7_gram468_run16 : Option (Grid 11) := box36647_7_gram468_run16Rows.map Grid.ofRows
private theorem box36647_7_gram468_run16_eq : (box36647_7_gram468_run8.bind (run row36647Orientation.signs 8 0x20a660a5a0848054807370825082a4526052)) = box36647_7_gram468_run16 := by decide +kernel

private def box36647_7_gram468_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram468_run16.bind (run row36647Orientation.signs 1 0x20a6))).map Grid.toRows)
private def box36647_7_gram468_run24 : Option (Grid 11) := box36647_7_gram468_run24Rows.map Grid.ofRows
private theorem box36647_7_gram468_run24_eq : (box36647_7_gram468_run16.bind (run row36647Orientation.signs 1 0x20a6)) = box36647_7_gram468_run24 := by decide +kernel

private theorem box36647_7_gram468_run : box36647_7_gram466_right.bind (run row36647Orientation.signs 25 0x20a660a5a0848054807370825082a4526052874285425042745180a990a882a642a672a5a2657165a0848654807387427042) = box36647_7_gram468_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x20a660a5a0848054807370825082a4526052874285425042745180a990a882a642a672a5a2657165a0848654807387427042 box36647_7_gram468_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x20a660a5a0848054807370825082a4526052874285425042745180a990a882a642a6 box36647_7_gram468_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x20a660a5a0848054807370825082a4526052 box36647_7_gram468_run16_eq (box36647_7_gram468_run24_eq)))

def box36647_7_gram468 : Tree 11 := .close 25 0x20a660a5a0848054807370825082a4526052874285425042745180a990a882a642a672a5a2657165a0848654807387427042
private theorem box36647_7_gram468_checked : box36647_7_gram468.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram466_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram468_run (by decide +kernel)

def box36647_7_gram466 : Tree 11 := .split 50 0x7492a042704274969276a475a765769171547452749672a5a791769171547496769176a59154a791a961956195a69154a961956195a69154a961956195a69154a961956195a69154a9619561405195a682a6825491547154a0525042a961956142519041 5 6 (83614375205027) box36647_7_gram467 box36647_7_gram468
private theorem box36647_7_gram466_checked : box36647_7_gram466.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram465_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram466_run box36647_7_gram466_left_eq box36647_7_gram466_right_eq box36647_7_gram467_checked box36647_7_gram468_checked

private def box36647_7_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram465_right.bind (run row36647Orientation.signs 8 0x7054708350824082506274528742804240a18541a48081a9749642969276a08460849154807395628742a04270427691429692a4915471547492a961956195a674969276a475a765915474527691a961956172a5a76591547154a7917691a961956195a67496915471547691a9619561405195a682a6746576948654825491547154a0525042a961956174514251))).map Grid.toRows)
private def box36647_7_gram469_run0 : Option (Grid 11) := box36647_7_gram469_run0Rows.map Grid.ofRows
private theorem box36647_7_gram469_run0_eq : (box36647_7_gram465_right.bind (run row36647Orientation.signs 8 0x7054708350824082506274528742804240a18541a48081a9749642969276a08460849154807395628742a04270427691429692a4915471547492a961956195a674969276a475a765915474527691a961956172a5a76591547154a7917691a961956195a67496915471547691a9619561405195a682a6746576948654825491547154a0525042a961956174514251)) = box36647_7_gram469_run0 := by decide +kernel

private def box36647_7_gram469_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram469_run0.bind (run row36647Orientation.signs 8 0x7054708350824082506274528742804240a18541a48081a9749642969276a08460849154807395628742a04270427691429692a4915471547492a961956195a674969276a475a765915474527691a961956172a5a76591547154a7917691a961956195a67496915471547691a9619561405195a682a67465769486548254))).map Grid.toRows)
private def box36647_7_gram469_run8 : Option (Grid 11) := box36647_7_gram469_run8Rows.map Grid.ofRows
private theorem box36647_7_gram469_run8_eq : (box36647_7_gram469_run0.bind (run row36647Orientation.signs 8 0x7054708350824082506274528742804240a18541a48081a9749642969276a08460849154807395628742a04270427691429692a4915471547492a961956195a674969276a475a765915474527691a961956172a5a76591547154a7917691a961956195a67496915471547691a9619561405195a682a67465769486548254)) = box36647_7_gram469_run8 := by decide +kernel

private def box36647_7_gram469_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram469_run8.bind (run row36647Orientation.signs 8 0x7054708350824082506274528742804240a18541a48081a9749642969276a08460849154807395628742a04270427691429692a4915471547492a961956195a674969276a475a765915474527691a961956172a5a76591547154a7917691a961956195a67496915471547691a961))).map Grid.toRows)
private def box36647_7_gram469_run16 : Option (Grid 11) := box36647_7_gram469_run16Rows.map Grid.ofRows
private theorem box36647_7_gram469_run16_eq : (box36647_7_gram469_run8.bind (run row36647Orientation.signs 8 0x7054708350824082506274528742804240a18541a48081a9749642969276a08460849154807395628742a04270427691429692a4915471547492a961956195a674969276a475a765915474527691a961956172a5a76591547154a7917691a961956195a67496915471547691a961)) = box36647_7_gram469_run16 := by decide +kernel

private def box36647_7_gram469_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram469_run16.bind (run row36647Orientation.signs 8 0x7054708350824082506274528742804240a18541a48081a9749642969276a08460849154807395628742a04270427691429692a4915471547492a961956195a674969276a475a765915474527691a961956172a5a76591547154a7917691))).map Grid.toRows)
private def box36647_7_gram469_run24 : Option (Grid 11) := box36647_7_gram469_run24Rows.map Grid.ofRows
private theorem box36647_7_gram469_run24_eq : (box36647_7_gram469_run16.bind (run row36647Orientation.signs 8 0x7054708350824082506274528742804240a18541a48081a9749642969276a08460849154807395628742a04270427691429692a4915471547492a961956195a674969276a475a765915474527691a961956172a5a76591547154a7917691)) = box36647_7_gram469_run24 := by decide +kernel

private def box36647_7_gram469_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram469_run24.bind (run row36647Orientation.signs 8 0x7054708350824082506274528742804240a18541a48081a9749642969276a08460849154807395628742a04270427691429692a4915471547492a961956195a674969276a475a765915474527691))).map Grid.toRows)
private def box36647_7_gram469_run32 : Option (Grid 11) := box36647_7_gram469_run32Rows.map Grid.ofRows
private theorem box36647_7_gram469_run32_eq : (box36647_7_gram469_run24.bind (run row36647Orientation.signs 8 0x7054708350824082506274528742804240a18541a48081a9749642969276a08460849154807395628742a04270427691429692a4915471547492a961956195a674969276a475a765915474527691)) = box36647_7_gram469_run32 := by decide +kernel

private def box36647_7_gram469_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram469_run32.bind (run row36647Orientation.signs 8 0x7054708350824082506274528742804240a18541a48081a9749642969276a08460849154807395628742a04270427691429692a4915471547492a9619561))).map Grid.toRows)
private def box36647_7_gram469_run40 : Option (Grid 11) := box36647_7_gram469_run40Rows.map Grid.ofRows
private theorem box36647_7_gram469_run40_eq : (box36647_7_gram469_run32.bind (run row36647Orientation.signs 8 0x7054708350824082506274528742804240a18541a48081a9749642969276a08460849154807395628742a04270427691429692a4915471547492a9619561)) = box36647_7_gram469_run40 := by decide +kernel

private def box36647_7_gram469_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram469_run40.bind (run row36647Orientation.signs 8 0x7054708350824082506274528742804240a18541a48081a9749642969276a08460849154807395628742a0427042))).map Grid.toRows)
private def box36647_7_gram469_run48 : Option (Grid 11) := box36647_7_gram469_run48Rows.map Grid.ofRows
private theorem box36647_7_gram469_run48_eq : (box36647_7_gram469_run40.bind (run row36647Orientation.signs 8 0x7054708350824082506274528742804240a18541a48081a9749642969276a08460849154807395628742a0427042)) = box36647_7_gram469_run48 := by decide +kernel

private def box36647_7_gram469_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram469_run48.bind (run row36647Orientation.signs 8 0x7054708350824082506274528742804240a18541a48081a9749642969276))).map Grid.toRows)
private def box36647_7_gram469_run56 : Option (Grid 11) := box36647_7_gram469_run56Rows.map Grid.ofRows
private theorem box36647_7_gram469_run56_eq : (box36647_7_gram469_run48.bind (run row36647Orientation.signs 8 0x7054708350824082506274528742804240a18541a48081a9749642969276)) = box36647_7_gram469_run56 := by decide +kernel

private def box36647_7_gram469_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram469_run56.bind (run row36647Orientation.signs 7 0x7054708350824082506274528742))).map Grid.toRows)
private def box36647_7_gram469_run64 : Option (Grid 11) := box36647_7_gram469_run64Rows.map Grid.ofRows
private theorem box36647_7_gram469_run64_eq : (box36647_7_gram469_run56.bind (run row36647Orientation.signs 7 0x7054708350824082506274528742)) = box36647_7_gram469_run64 := by decide +kernel

private theorem box36647_7_gram469_run : box36647_7_gram465_right.bind (run row36647Orientation.signs 71 0x7054708350824082506274528742804240a18541a48081a9749642969276a08460849154807395628742a04270427691429692a4915471547492a961956195a674969276a475a765915474527691a961956172a5a76591547154a7917691a961956195a67496915471547691a9619561405195a682a6746576948654825491547154a0525042a961956174514251) = box36647_7_gram469_run64 :=
  run_from_eq row36647Orientation.signs 8 63 0x7054708350824082506274528742804240a18541a48081a9749642969276a08460849154807395628742a04270427691429692a4915471547492a961956195a674969276a475a765915474527691a961956172a5a76591547154a7917691a961956195a67496915471547691a9619561405195a682a6746576948654825491547154a0525042a961956174514251 box36647_7_gram469_run0_eq (run_from_eq row36647Orientation.signs 8 55 0x7054708350824082506274528742804240a18541a48081a9749642969276a08460849154807395628742a04270427691429692a4915471547492a961956195a674969276a475a765915474527691a961956172a5a76591547154a7917691a961956195a67496915471547691a9619561405195a682a67465769486548254 box36647_7_gram469_run8_eq (run_from_eq row36647Orientation.signs 8 47 0x7054708350824082506274528742804240a18541a48081a9749642969276a08460849154807395628742a04270427691429692a4915471547492a961956195a674969276a475a765915474527691a961956172a5a76591547154a7917691a961956195a67496915471547691a961 box36647_7_gram469_run16_eq (run_from_eq row36647Orientation.signs 8 39 0x7054708350824082506274528742804240a18541a48081a9749642969276a08460849154807395628742a04270427691429692a4915471547492a961956195a674969276a475a765915474527691a961956172a5a76591547154a7917691 box36647_7_gram469_run24_eq (run_from_eq row36647Orientation.signs 8 31 0x7054708350824082506274528742804240a18541a48081a9749642969276a08460849154807395628742a04270427691429692a4915471547492a961956195a674969276a475a765915474527691 box36647_7_gram469_run32_eq (run_from_eq row36647Orientation.signs 8 23 0x7054708350824082506274528742804240a18541a48081a9749642969276a08460849154807395628742a04270427691429692a4915471547492a9619561 box36647_7_gram469_run40_eq (run_from_eq row36647Orientation.signs 8 15 0x7054708350824082506274528742804240a18541a48081a9749642969276a08460849154807395628742a0427042 box36647_7_gram469_run48_eq (run_from_eq row36647Orientation.signs 8 7 0x7054708350824082506274528742804240a18541a48081a9749642969276 box36647_7_gram469_run56_eq (box36647_7_gram469_run64_eq))))))))

def box36647_7_gram469 : Tree 11 := .close 71 0x7054708350824082506274528742804240a18541a48081a9749642969276a08460849154807395628742a04270427691429692a4915471547492a961956195a674969276a475a765915474527691a961956172a5a76591547154a7917691a961956195a67496915471547691a9619561405195a682a6746576948654825491547154a0525042a961956174514251
private theorem box36647_7_gram469_checked : box36647_7_gram469.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram465_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram469_run (by decide +kernel)

def box36647_7_gram465 : Tree 11 := .split 19 0x9154956195a6a961216561849154405181a9a961615242a621a67465a2656184986495648654 4 5 (134299832650932) box36647_7_gram466 box36647_7_gram469
private theorem box36647_7_gram465_checked : box36647_7_gram465.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram455_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram465_run box36647_7_gram465_left_eq box36647_7_gram465_right_eq box36647_7_gram466_checked box36647_7_gram469_checked

def box36647_7_gram455 : Tree 11 := .split 6 0x618481a9a9649864a4968694 5 6 (70943010843551) box36647_7_gram456 box36647_7_gram465
private theorem box36647_7_gram455_checked : box36647_7_gram455.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram454_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram455_run box36647_7_gram455_left_eq box36647_7_gram455_right_eq box36647_7_gram456_checked box36647_7_gram465_checked

private def box36647_7_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram454_right.bind (run row36647Orientation.signs 3 0x92766194a964))).map Grid.toRows)
private def box36647_7_gram470_run0 : Option (Grid 11) := box36647_7_gram470_run0Rows.map Grid.ofRows
private theorem box36647_7_gram470_run0_eq : (box36647_7_gram454_right.bind (run row36647Orientation.signs 3 0x92766194a964)) = box36647_7_gram470_run0 := by decide +kernel

private theorem box36647_7_gram470_run : box36647_7_gram454_right.bind (run row36647Orientation.signs 3 0x92766194a964) = box36647_7_gram470_run0 :=
  box36647_7_gram470_run0_eq

private def box36647_7_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram470_run0 0 0 5 6 (70943010843551) false).map Grid.toRows)
private def box36647_7_gram470_left : Option (Grid 11) := box36647_7_gram470_leftRows.map Grid.ofRows
private theorem box36647_7_gram470_left_eq : splitChild? row36647Orientation.signs box36647_7_gram470_run0 0 0 5 6 (70943010843551) false = box36647_7_gram470_left := by decide +kernel

private def box36647_7_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram470_run0 0 0 5 6 (70943010843551) true).map Grid.toRows)
private def box36647_7_gram470_right : Option (Grid 11) := box36647_7_gram470_rightRows.map Grid.ofRows
private theorem box36647_7_gram470_right_eq : splitChild? row36647Orientation.signs box36647_7_gram470_run0 0 0 5 6 (70943010843551) true = box36647_7_gram470_right := by decide +kernel

private def box36647_7_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram470_left.bind (run row36647Orientation.signs 6 0x615221a6615242a621a6a265))).map Grid.toRows)
private def box36647_7_gram471_run0 : Option (Grid 11) := box36647_7_gram471_run0Rows.map Grid.ofRows
private theorem box36647_7_gram471_run0_eq : (box36647_7_gram470_left.bind (run row36647Orientation.signs 6 0x615221a6615242a621a6a265)) = box36647_7_gram471_run0 := by decide +kernel

private theorem box36647_7_gram471_run : box36647_7_gram470_left.bind (run row36647Orientation.signs 6 0x615221a6615242a621a6a265) = box36647_7_gram471_run0 :=
  box36647_7_gram471_run0_eq

private def box36647_7_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram471_run0 0 0 4 5 (134299832650932) false).map Grid.toRows)
private def box36647_7_gram471_left : Option (Grid 11) := box36647_7_gram471_leftRows.map Grid.ofRows
private theorem box36647_7_gram471_left_eq : splitChild? row36647Orientation.signs box36647_7_gram471_run0 0 0 4 5 (134299832650932) false = box36647_7_gram471_left := by decide +kernel

private def box36647_7_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram471_run0 0 0 4 5 (134299832650932) true).map Grid.toRows)
private def box36647_7_gram471_right : Option (Grid 11) := box36647_7_gram471_rightRows.map Grid.ofRows
private theorem box36647_7_gram471_right_eq : splitChild? row36647Orientation.signs box36647_7_gram471_run0 0 0 4 5 (134299832650932) true = box36647_7_gram471_right := by decide +kernel

private def box36647_7_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram471_left.bind (run row36647Orientation.signs 8 0x654242512154425121a6426561949154))).map Grid.toRows)
private def box36647_7_gram472_run0 : Option (Grid 11) := box36647_7_gram472_run0Rows.map Grid.ofRows
private theorem box36647_7_gram472_run0_eq : (box36647_7_gram471_left.bind (run row36647Orientation.signs 8 0x654242512154425121a6426561949154)) = box36647_7_gram472_run0 := by decide +kernel

private theorem box36647_7_gram472_run : box36647_7_gram471_left.bind (run row36647Orientation.signs 8 0x654242512154425121a6426561949154) = box36647_7_gram472_run0 :=
  box36647_7_gram472_run0_eq

def box36647_7_gram472 : Tree 11 := .close 8 0x654242512154425121a6426561949154
private theorem box36647_7_gram472_checked : box36647_7_gram472.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram471_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram472_run (by decide +kernel)

private def box36647_7_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram471_right.bind (run row36647Orientation.signs 8 0x6542425121a642656184615281a942a621a6a46586a4986486549154a451))).map Grid.toRows)
private def box36647_7_gram473_run0 : Option (Grid 11) := box36647_7_gram473_run0Rows.map Grid.ofRows
private theorem box36647_7_gram473_run0_eq : (box36647_7_gram471_right.bind (run row36647Orientation.signs 8 0x6542425121a642656184615281a942a621a6a46586a4986486549154a451)) = box36647_7_gram473_run0 := by decide +kernel

private def box36647_7_gram473_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram473_run0.bind (run row36647Orientation.signs 7 0x6542425121a642656184615281a9))).map Grid.toRows)
private def box36647_7_gram473_run8 : Option (Grid 11) := box36647_7_gram473_run8Rows.map Grid.ofRows
private theorem box36647_7_gram473_run8_eq : (box36647_7_gram473_run0.bind (run row36647Orientation.signs 7 0x6542425121a642656184615281a9)) = box36647_7_gram473_run8 := by decide +kernel

private theorem box36647_7_gram473_run : box36647_7_gram471_right.bind (run row36647Orientation.signs 15 0x6542425121a642656184615281a942a621a6a46586a4986486549154a451) = box36647_7_gram473_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x6542425121a642656184615281a942a621a6a46586a4986486549154a451 box36647_7_gram473_run0_eq (box36647_7_gram473_run8_eq)

def box36647_7_gram473 : Tree 11 := .close 15 0x6542425121a642656184615281a942a621a6a46586a4986486549154a451
private theorem box36647_7_gram473_checked : box36647_7_gram473.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram471_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram473_run (by decide +kernel)

def box36647_7_gram471 : Tree 11 := .split 6 0x615221a6615242a621a6a265 4 5 (134299832650932) box36647_7_gram472 box36647_7_gram473
private theorem box36647_7_gram471_checked : box36647_7_gram471.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram470_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram471_run box36647_7_gram471_left_eq box36647_7_gram471_right_eq box36647_7_gram472_checked box36647_7_gram473_checked

private def box36647_7_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram470_right.bind (run row36647Orientation.signs 8 0xa43243a1a391438142513120321081a931977195a265a16591a4618421549562a4625462a452645261529842654293a1a96142513120321082a6429621969276a26586a491a4618492647692a462615265424251312032104296216586a492a461848254a462a452a9614251312081a96184916421546152a961425181a921a66184a96181a96152a96121a66184615281a921a661849154615281a942a621a6a265986495648654))).map Grid.toRows)
private def box36647_7_gram474_run0 : Option (Grid 11) := box36647_7_gram474_run0Rows.map Grid.ofRows
private theorem box36647_7_gram474_run0_eq : (box36647_7_gram470_right.bind (run row36647Orientation.signs 8 0xa43243a1a391438142513120321081a931977195a265a16591a4618421549562a4625462a452645261529842654293a1a96142513120321082a6429621969276a26586a491a4618492647692a462615265424251312032104296216586a492a461848254a462a452a9614251312081a96184916421546152a961425181a921a66184a96181a96152a96121a66184615281a921a661849154615281a942a621a6a265986495648654)) = box36647_7_gram474_run0 := by decide +kernel

private def box36647_7_gram474_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram474_run0.bind (run row36647Orientation.signs 8 0xa43243a1a391438142513120321081a931977195a265a16591a4618421549562a4625462a452645261529842654293a1a96142513120321082a6429621969276a26586a491a4618492647692a462615265424251312032104296216586a492a461848254a462a452a9614251312081a96184916421546152a961425181a921a66184a96181a96152a96121a66184615281a921a661849154))).map Grid.toRows)
private def box36647_7_gram474_run8 : Option (Grid 11) := box36647_7_gram474_run8Rows.map Grid.ofRows
private theorem box36647_7_gram474_run8_eq : (box36647_7_gram474_run0.bind (run row36647Orientation.signs 8 0xa43243a1a391438142513120321081a931977195a265a16591a4618421549562a4625462a452645261529842654293a1a96142513120321082a6429621969276a26586a491a4618492647692a462615265424251312032104296216586a492a461848254a462a452a9614251312081a96184916421546152a961425181a921a66184a96181a96152a96121a66184615281a921a661849154)) = box36647_7_gram474_run8 := by decide +kernel

private def box36647_7_gram474_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram474_run8.bind (run row36647Orientation.signs 8 0xa43243a1a391438142513120321081a931977195a265a16591a4618421549562a4625462a452645261529842654293a1a96142513120321082a6429621969276a26586a491a4618492647692a462615265424251312032104296216586a492a461848254a462a452a9614251312081a96184916421546152a961425181a921a66184a96181a96152))).map Grid.toRows)
private def box36647_7_gram474_run16 : Option (Grid 11) := box36647_7_gram474_run16Rows.map Grid.ofRows
private theorem box36647_7_gram474_run16_eq : (box36647_7_gram474_run8.bind (run row36647Orientation.signs 8 0xa43243a1a391438142513120321081a931977195a265a16591a4618421549562a4625462a452645261529842654293a1a96142513120321082a6429621969276a26586a491a4618492647692a462615265424251312032104296216586a492a461848254a462a452a9614251312081a96184916421546152a961425181a921a66184a96181a96152)) = box36647_7_gram474_run16 := by decide +kernel

private def box36647_7_gram474_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram474_run16.bind (run row36647Orientation.signs 8 0xa43243a1a391438142513120321081a931977195a265a16591a4618421549562a4625462a452645261529842654293a1a96142513120321082a6429621969276a26586a491a4618492647692a462615265424251312032104296216586a492a461848254a462a452a9614251312081a96184916421546152))).map Grid.toRows)
private def box36647_7_gram474_run24 : Option (Grid 11) := box36647_7_gram474_run24Rows.map Grid.ofRows
private theorem box36647_7_gram474_run24_eq : (box36647_7_gram474_run16.bind (run row36647Orientation.signs 8 0xa43243a1a391438142513120321081a931977195a265a16591a4618421549562a4625462a452645261529842654293a1a96142513120321082a6429621969276a26586a491a4618492647692a462615265424251312032104296216586a492a461848254a462a452a9614251312081a96184916421546152)) = box36647_7_gram474_run24 := by decide +kernel

private def box36647_7_gram474_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram474_run24.bind (run row36647Orientation.signs 8 0xa43243a1a391438142513120321081a931977195a265a16591a4618421549562a4625462a452645261529842654293a1a96142513120321082a6429621969276a26586a491a4618492647692a462615265424251312032104296216586a492a461848254a462a452))).map Grid.toRows)
private def box36647_7_gram474_run32 : Option (Grid 11) := box36647_7_gram474_run32Rows.map Grid.ofRows
private theorem box36647_7_gram474_run32_eq : (box36647_7_gram474_run24.bind (run row36647Orientation.signs 8 0xa43243a1a391438142513120321081a931977195a265a16591a4618421549562a4625462a452645261529842654293a1a96142513120321082a6429621969276a26586a491a4618492647692a462615265424251312032104296216586a492a461848254a462a452)) = box36647_7_gram474_run32 := by decide +kernel

private def box36647_7_gram474_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram474_run32.bind (run row36647Orientation.signs 8 0xa43243a1a391438142513120321081a931977195a265a16591a4618421549562a4625462a452645261529842654293a1a96142513120321082a6429621969276a26586a491a4618492647692a46261526542425131203210))).map Grid.toRows)
private def box36647_7_gram474_run40 : Option (Grid 11) := box36647_7_gram474_run40Rows.map Grid.ofRows
private theorem box36647_7_gram474_run40_eq : (box36647_7_gram474_run32.bind (run row36647Orientation.signs 8 0xa43243a1a391438142513120321081a931977195a265a16591a4618421549562a4625462a452645261529842654293a1a96142513120321082a6429621969276a26586a491a4618492647692a46261526542425131203210)) = box36647_7_gram474_run40 := by decide +kernel

private def box36647_7_gram474_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram474_run40.bind (run row36647Orientation.signs 8 0xa43243a1a391438142513120321081a931977195a265a16591a4618421549562a4625462a452645261529842654293a1a96142513120321082a6429621969276a26586a491a46184))).map Grid.toRows)
private def box36647_7_gram474_run48 : Option (Grid 11) := box36647_7_gram474_run48Rows.map Grid.ofRows
private theorem box36647_7_gram474_run48_eq : (box36647_7_gram474_run40.bind (run row36647Orientation.signs 8 0xa43243a1a391438142513120321081a931977195a265a16591a4618421549562a4625462a452645261529842654293a1a96142513120321082a6429621969276a26586a491a46184)) = box36647_7_gram474_run48 := by decide +kernel

private def box36647_7_gram474_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram474_run48.bind (run row36647Orientation.signs 8 0xa43243a1a391438142513120321081a931977195a265a16591a4618421549562a4625462a452645261529842654293a1a961425131203210))).map Grid.toRows)
private def box36647_7_gram474_run56 : Option (Grid 11) := box36647_7_gram474_run56Rows.map Grid.ofRows
private theorem box36647_7_gram474_run56_eq : (box36647_7_gram474_run48.bind (run row36647Orientation.signs 8 0xa43243a1a391438142513120321081a931977195a265a16591a4618421549562a4625462a452645261529842654293a1a961425131203210)) = box36647_7_gram474_run56 := by decide +kernel

private def box36647_7_gram474_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram474_run56.bind (run row36647Orientation.signs 8 0xa43243a1a391438142513120321081a931977195a265a16591a4618421549562a4625462a4526452))).map Grid.toRows)
private def box36647_7_gram474_run64 : Option (Grid 11) := box36647_7_gram474_run64Rows.map Grid.ofRows
private theorem box36647_7_gram474_run64_eq : (box36647_7_gram474_run56.bind (run row36647Orientation.signs 8 0xa43243a1a391438142513120321081a931977195a265a16591a4618421549562a4625462a4526452)) = box36647_7_gram474_run64 := by decide +kernel

private def box36647_7_gram474_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram474_run64.bind (run row36647Orientation.signs 8 0xa43243a1a391438142513120321081a931977195a265a165))).map Grid.toRows)
private def box36647_7_gram474_run72 : Option (Grid 11) := box36647_7_gram474_run72Rows.map Grid.ofRows
private theorem box36647_7_gram474_run72_eq : (box36647_7_gram474_run64.bind (run row36647Orientation.signs 8 0xa43243a1a391438142513120321081a931977195a265a165)) = box36647_7_gram474_run72 := by decide +kernel

private def box36647_7_gram474_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram474_run72.bind (run row36647Orientation.signs 4 0xa43243a1a3914381))).map Grid.toRows)
private def box36647_7_gram474_run80 : Option (Grid 11) := box36647_7_gram474_run80Rows.map Grid.ofRows
private theorem box36647_7_gram474_run80_eq : (box36647_7_gram474_run72.bind (run row36647Orientation.signs 4 0xa43243a1a3914381)) = box36647_7_gram474_run80 := by decide +kernel

private theorem box36647_7_gram474_run : box36647_7_gram470_right.bind (run row36647Orientation.signs 84 0xa43243a1a391438142513120321081a931977195a265a16591a4618421549562a4625462a452645261529842654293a1a96142513120321082a6429621969276a26586a491a4618492647692a462615265424251312032104296216586a492a461848254a462a452a9614251312081a96184916421546152a961425181a921a66184a96181a96152a96121a66184615281a921a661849154615281a942a621a6a265986495648654) = box36647_7_gram474_run80 :=
  run_from_eq row36647Orientation.signs 8 76 0xa43243a1a391438142513120321081a931977195a265a16591a4618421549562a4625462a452645261529842654293a1a96142513120321082a6429621969276a26586a491a4618492647692a462615265424251312032104296216586a492a461848254a462a452a9614251312081a96184916421546152a961425181a921a66184a96181a96152a96121a66184615281a921a661849154615281a942a621a6a265986495648654 box36647_7_gram474_run0_eq (run_from_eq row36647Orientation.signs 8 68 0xa43243a1a391438142513120321081a931977195a265a16591a4618421549562a4625462a452645261529842654293a1a96142513120321082a6429621969276a26586a491a4618492647692a462615265424251312032104296216586a492a461848254a462a452a9614251312081a96184916421546152a961425181a921a66184a96181a96152a96121a66184615281a921a661849154 box36647_7_gram474_run8_eq (run_from_eq row36647Orientation.signs 8 60 0xa43243a1a391438142513120321081a931977195a265a16591a4618421549562a4625462a452645261529842654293a1a96142513120321082a6429621969276a26586a491a4618492647692a462615265424251312032104296216586a492a461848254a462a452a9614251312081a96184916421546152a961425181a921a66184a96181a96152 box36647_7_gram474_run16_eq (run_from_eq row36647Orientation.signs 8 52 0xa43243a1a391438142513120321081a931977195a265a16591a4618421549562a4625462a452645261529842654293a1a96142513120321082a6429621969276a26586a491a4618492647692a462615265424251312032104296216586a492a461848254a462a452a9614251312081a96184916421546152 box36647_7_gram474_run24_eq (run_from_eq row36647Orientation.signs 8 44 0xa43243a1a391438142513120321081a931977195a265a16591a4618421549562a4625462a452645261529842654293a1a96142513120321082a6429621969276a26586a491a4618492647692a462615265424251312032104296216586a492a461848254a462a452 box36647_7_gram474_run32_eq (run_from_eq row36647Orientation.signs 8 36 0xa43243a1a391438142513120321081a931977195a265a16591a4618421549562a4625462a452645261529842654293a1a96142513120321082a6429621969276a26586a491a4618492647692a46261526542425131203210 box36647_7_gram474_run40_eq (run_from_eq row36647Orientation.signs 8 28 0xa43243a1a391438142513120321081a931977195a265a16591a4618421549562a4625462a452645261529842654293a1a96142513120321082a6429621969276a26586a491a46184 box36647_7_gram474_run48_eq (run_from_eq row36647Orientation.signs 8 20 0xa43243a1a391438142513120321081a931977195a265a16591a4618421549562a4625462a452645261529842654293a1a961425131203210 box36647_7_gram474_run56_eq (run_from_eq row36647Orientation.signs 8 12 0xa43243a1a391438142513120321081a931977195a265a16591a4618421549562a4625462a4526452 box36647_7_gram474_run64_eq (run_from_eq row36647Orientation.signs 8 4 0xa43243a1a391438142513120321081a931977195a265a165 box36647_7_gram474_run72_eq (box36647_7_gram474_run80_eq))))))))))

def box36647_7_gram474 : Tree 11 := .close 84 0xa43243a1a391438142513120321081a931977195a265a16591a4618421549562a4625462a452645261529842654293a1a96142513120321082a6429621969276a26586a491a4618492647692a462615265424251312032104296216586a492a461848254a462a452a9614251312081a96184916421546152a961425181a921a66184a96181a96152a96121a66184615281a921a661849154615281a942a621a6a265986495648654
private theorem box36647_7_gram474_checked : box36647_7_gram474.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram470_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram474_run (by decide +kernel)

def box36647_7_gram470 : Tree 11 := .split 3 0x92766194a964 5 6 (70943010843551) box36647_7_gram471 box36647_7_gram474
private theorem box36647_7_gram470_checked : box36647_7_gram470.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram454_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram470_run box36647_7_gram470_left_eq box36647_7_gram470_right_eq box36647_7_gram471_checked box36647_7_gram474_checked

def box36647_7_gram454 : Tree 11 := .split 2 0x9154a451 4 6 (-172313925735363) box36647_7_gram455 box36647_7_gram470
theorem box36647_7_gram454_checked : box36647_7_gram454.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram424_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram454_run box36647_7_gram454_left_eq box36647_7_gram454_right_eq box36647_7_gram455_checked box36647_7_gram470_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
