module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12107 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12107_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12107Pattern row12107Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box12107_11_start : Option (Grid 12) := box12107_11_startRows.map Grid.ofRows
private theorem box12107_11_start_eq : (some (angleStart row12107Pattern row12107Cuts (207851678114774, 208221114021707))) = box12107_11_start := by decide +kernel

private def box12107_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_11_start.bind (run row12107Orientation.signs 20 0x21303210b3a7b29621303210a3b7b3a792b6b2962130a3b7b3a792b6b296439192b661949174b083))).map Grid.toRows)
private def box12107_11_gram0_run0 : Option (Grid 12) := box12107_11_gram0_run0Rows.map Grid.ofRows
private theorem box12107_11_gram0_run0_eq : (box12107_11_start.bind (run row12107Orientation.signs 20 0x21303210b3a7b29621303210a3b7b3a792b6b2962130a3b7b3a792b6b296439192b661949174b083)) = box12107_11_gram0_run0 := by decide +kernel

private theorem box12107_11_gram0_run : box12107_11_start.bind (run row12107Orientation.signs 20 0x21303210b3a7b29621303210a3b7b3a792b6b2962130a3b7b3a792b6b296439192b661949174b083) = box12107_11_gram0_run0 :=
  box12107_11_gram0_run0_eq

private def box12107_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_11_gram0_run0 0 0 4 8 (118922601472234) false).map Grid.toRows)
private def box12107_11_gram0_left : Option (Grid 12) := box12107_11_gram0_leftRows.map Grid.ofRows
private theorem box12107_11_gram0_left_eq : splitChild? row12107Orientation.signs box12107_11_gram0_run0 0 0 4 8 (118922601472234) false = box12107_11_gram0_left := by decide +kernel

private def box12107_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_11_gram0_run0 0 0 4 8 (118922601472234) true).map Grid.toRows)
private def box12107_11_gram0_right : Option (Grid 12) := box12107_11_gram0_rightRows.map Grid.ofRows
private theorem box12107_11_gram0_right_eq : splitChild? row12107Orientation.signs box12107_11_gram0_run0 0 0 4 8 (118922601472234) true = box12107_11_gram0_right := by decide +kernel

private def box12107_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_11_gram0_left.bind (run row12107Orientation.signs 7 0x9580904172307081408140318194))).map Grid.toRows)
private def box12107_11_gram1_run0 : Option (Grid 12) := box12107_11_gram1_run0Rows.map Grid.ofRows
private theorem box12107_11_gram1_run0_eq : (box12107_11_gram0_left.bind (run row12107Orientation.signs 7 0x9580904172307081408140318194)) = box12107_11_gram1_run0 := by decide +kernel

private theorem box12107_11_gram1_run : box12107_11_gram0_left.bind (run row12107Orientation.signs 7 0x9580904172307081408140318194) = box12107_11_gram1_run0 :=
  box12107_11_gram1_run0_eq

private def box12107_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_11_gram1_run0 0 0 4 11 (-129921240530685) false).map Grid.toRows)
private def box12107_11_gram1_left : Option (Grid 12) := box12107_11_gram1_leftRows.map Grid.ofRows
private theorem box12107_11_gram1_left_eq : splitChild? row12107Orientation.signs box12107_11_gram1_run0 0 0 4 11 (-129921240530685) false = box12107_11_gram1_left := by decide +kernel

private def box12107_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_11_gram1_run0 0 0 4 11 (-129921240530685) true).map Grid.toRows)
private def box12107_11_gram1_right : Option (Grid 12) := box12107_11_gram1_rightRows.map Grid.ofRows
private theorem box12107_11_gram1_right_eq : splitChild? row12107Orientation.signs box12107_11_gram1_run0 0 0 4 11 (-129921240530685) true = box12107_11_gram1_right := by decide +kernel

private theorem box12107_11_gram2_run : box12107_11_gram1_left.bind (run row12107Orientation.signs 0 0x0) = box12107_11_gram1_left :=
  run_from_zero row12107Orientation.signs 0 box12107_11_gram1_left

private def box12107_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_11_gram1_left 0 0 4 8 (75273083703657) false).map Grid.toRows)
private def box12107_11_gram2_left : Option (Grid 12) := box12107_11_gram2_leftRows.map Grid.ofRows
private theorem box12107_11_gram2_left_eq : splitChild? row12107Orientation.signs box12107_11_gram1_left 0 0 4 8 (75273083703657) false = box12107_11_gram2_left := by decide +kernel

private def box12107_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_11_gram1_left 0 0 4 8 (75273083703657) true).map Grid.toRows)
private def box12107_11_gram2_right : Option (Grid 12) := box12107_11_gram2_rightRows.map Grid.ofRows
private theorem box12107_11_gram2_right_eq : splitChild? row12107Orientation.signs box12107_11_gram1_left 0 0 4 8 (75273083703657) true = box12107_11_gram2_right := by decide +kernel

private def box12107_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_11_gram2_left.bind (run row12107Orientation.signs 32 0x90626032329192719341904172b06340b230723021304310321021b8639886947094b1849184b0849084608482b184914391b381938140818041b180b19481949184b084))).map Grid.toRows)
private def box12107_11_gram3_run0 : Option (Grid 12) := box12107_11_gram3_run0Rows.map Grid.ofRows
private theorem box12107_11_gram3_run0_eq : (box12107_11_gram2_left.bind (run row12107Orientation.signs 32 0x90626032329192719341904172b06340b230723021304310321021b8639886947094b1849184b0849084608482b184914391b381938140818041b180b19481949184b084)) = box12107_11_gram3_run0 := by decide +kernel

private def box12107_11_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_11_gram3_run0.bind (run row12107Orientation.signs 2 0x90626032))).map Grid.toRows)
private def box12107_11_gram3_run32 : Option (Grid 12) := box12107_11_gram3_run32Rows.map Grid.ofRows
private theorem box12107_11_gram3_run32_eq : (box12107_11_gram3_run0.bind (run row12107Orientation.signs 2 0x90626032)) = box12107_11_gram3_run32 := by decide +kernel

private theorem box12107_11_gram3_run : box12107_11_gram2_left.bind (run row12107Orientation.signs 34 0x90626032329192719341904172b06340b230723021304310321021b8639886947094b1849184b0849084608482b184914391b381938140818041b180b19481949184b084) = box12107_11_gram3_run32 :=
  run_from_eq row12107Orientation.signs 32 2 0x90626032329192719341904172b06340b230723021304310321021b8639886947094b1849184b0849084608482b184914391b381938140818041b180b19481949184b084 box12107_11_gram3_run0_eq (box12107_11_gram3_run32_eq)

def box12107_11_gram3 : Tree 12 := .close 34 0x90626032329192719341904172b06340b230723021304310321021b8639886947094b1849184b0849084608482b184914391b381938140818041b180b19481949184b084
private theorem box12107_11_gram3_checked : box12107_11_gram3.checkToFrom row12107Orientation.signs (fun _ => false) box12107_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box12107_11_gram3_run (by decide +kernel)

private theorem box12107_11_gram4_run : box12107_11_gram2_right.bind (run row12107Orientation.signs 0 0x0) = box12107_11_gram2_right :=
  run_from_zero row12107Orientation.signs 0 box12107_11_gram2_right

private def box12107_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_11_gram2_right 0 0 4 11 (-169071177276196) false).map Grid.toRows)
private def box12107_11_gram4_left : Option (Grid 12) := box12107_11_gram4_leftRows.map Grid.ofRows
private theorem box12107_11_gram4_left_eq : splitChild? row12107Orientation.signs box12107_11_gram2_right 0 0 4 11 (-169071177276196) false = box12107_11_gram4_left := by decide +kernel

private def box12107_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_11_gram2_right 0 0 4 11 (-169071177276196) true).map Grid.toRows)
private def box12107_11_gram4_right : Option (Grid 12) := box12107_11_gram4_rightRows.map Grid.ofRows
private theorem box12107_11_gram4_right_eq : splitChild? row12107Orientation.signs box12107_11_gram2_right 0 0 4 11 (-169071177276196) true = box12107_11_gram4_right := by decide +kernel

private def box12107_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_11_gram4_left.bind (run row12107Orientation.signs 9 0x40817694819451949174a96474ba64b9a9b4))).map Grid.toRows)
private def box12107_11_gram5_run0 : Option (Grid 12) := box12107_11_gram5_run0Rows.map Grid.ofRows
private theorem box12107_11_gram5_run0_eq : (box12107_11_gram4_left.bind (run row12107Orientation.signs 9 0x40817694819451949174a96474ba64b9a9b4)) = box12107_11_gram5_run0 := by decide +kernel

private theorem box12107_11_gram5_run : box12107_11_gram4_left.bind (run row12107Orientation.signs 9 0x40817694819451949174a96474ba64b9a9b4) = box12107_11_gram5_run0 :=
  box12107_11_gram5_run0_eq

private def box12107_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_11_gram5_run0 0 0 4 8 (97097842587945) false).map Grid.toRows)
private def box12107_11_gram5_left : Option (Grid 12) := box12107_11_gram5_leftRows.map Grid.ofRows
private theorem box12107_11_gram5_left_eq : splitChild? row12107Orientation.signs box12107_11_gram5_run0 0 0 4 8 (97097842587945) false = box12107_11_gram5_left := by decide +kernel

private def box12107_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_11_gram5_run0 0 0 4 8 (97097842587945) true).map Grid.toRows)
private def box12107_11_gram5_right : Option (Grid 12) := box12107_11_gram5_rightRows.map Grid.ofRows
private theorem box12107_11_gram5_right_eq : splitChild? row12107Orientation.signs box12107_11_gram5_run0 0 0 4 8 (97097842587945) true = box12107_11_gram5_right := by decide +kernel

private def box12107_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_11_gram5_left.bind (run row12107Orientation.signs 32 0x219792b672b6b296927172b0b23072302130b3a7b096b084908470846084a3646032a3919041804140313260864063406310431061b9a1b793846384b18460844381408163718041431087948694819491844081))).map Grid.toRows)
private def box12107_11_gram6_run0 : Option (Grid 12) := box12107_11_gram6_run0Rows.map Grid.ofRows
private theorem box12107_11_gram6_run0_eq : (box12107_11_gram5_left.bind (run row12107Orientation.signs 32 0x219792b672b6b296927172b0b23072302130b3a7b096b084908470846084a3646032a3919041804140313260864063406310431061b9a1b793846384b18460844381408163718041431087948694819491844081)) = box12107_11_gram6_run0 := by decide +kernel

private def box12107_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_11_gram6_run0.bind (run row12107Orientation.signs 10 0x219792b672b6b296927172b0b23072302130b3a7))).map Grid.toRows)
private def box12107_11_gram6_run32 : Option (Grid 12) := box12107_11_gram6_run32Rows.map Grid.ofRows
private theorem box12107_11_gram6_run32_eq : (box12107_11_gram6_run0.bind (run row12107Orientation.signs 10 0x219792b672b6b296927172b0b23072302130b3a7)) = box12107_11_gram6_run32 := by decide +kernel

private theorem box12107_11_gram6_run : box12107_11_gram5_left.bind (run row12107Orientation.signs 42 0x219792b672b6b296927172b0b23072302130b3a7b096b084908470846084a3646032a3919041804140313260864063406310431061b9a1b793846384b18460844381408163718041431087948694819491844081) = box12107_11_gram6_run32 :=
  run_from_eq row12107Orientation.signs 32 10 0x219792b672b6b296927172b0b23072302130b3a7b096b084908470846084a3646032a3919041804140313260864063406310431061b9a1b793846384b18460844381408163718041431087948694819491844081 box12107_11_gram6_run0_eq (box12107_11_gram6_run32_eq)

def box12107_11_gram6 : Tree 12 := .close 42 0x219792b672b6b296927172b0b23072302130b3a7b096b084908470846084a3646032a3919041804140313260864063406310431061b9a1b793846384b18460844381408163718041431087948694819491844081
private theorem box12107_11_gram6_checked : box12107_11_gram6.checkToFrom row12107Orientation.signs (fun _ => false) box12107_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box12107_11_gram6_run (by decide +kernel)

private def box12107_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_11_gram5_right.bind (run row12107Orientation.signs 4 0x6120608487948694))).map Grid.toRows)
private def box12107_11_gram7_run0 : Option (Grid 12) := box12107_11_gram7_run0Rows.map Grid.ofRows
private theorem box12107_11_gram7_run0_eq : (box12107_11_gram5_right.bind (run row12107Orientation.signs 4 0x6120608487948694)) = box12107_11_gram7_run0 := by decide +kernel

private theorem box12107_11_gram7_run : box12107_11_gram5_right.bind (run row12107Orientation.signs 4 0x6120608487948694) = box12107_11_gram7_run0 :=
  box12107_11_gram7_run0_eq

private def box12107_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_11_gram7_run0 0 0 4 11 (-188646145648952) false).map Grid.toRows)
private def box12107_11_gram7_left : Option (Grid 12) := box12107_11_gram7_leftRows.map Grid.ofRows
private theorem box12107_11_gram7_left_eq : splitChild? row12107Orientation.signs box12107_11_gram7_run0 0 0 4 11 (-188646145648952) false = box12107_11_gram7_left := by decide +kernel

private def box12107_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_11_gram7_run0 0 0 4 11 (-188646145648952) true).map Grid.toRows)
private def box12107_11_gram7_right : Option (Grid 12) := box12107_11_gram7_rightRows.map Grid.ofRows
private theorem box12107_11_gram7_right_eq : splitChild? row12107Orientation.signs box12107_11_gram7_run0 0 0 4 11 (-188646145648952) true = box12107_11_gram7_right := by decide +kernel

private def box12107_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_11_gram7_left.bind (run row12107Orientation.signs 28 0x1063615260323261603132602160613063206310608440816130631065b851b8b1a461a4869481946384a174917474ba64b9a197a9b4b894))).map Grid.toRows)
private def box12107_11_gram8_run0 : Option (Grid 12) := box12107_11_gram8_run0Rows.map Grid.ofRows
private theorem box12107_11_gram8_run0_eq : (box12107_11_gram7_left.bind (run row12107Orientation.signs 28 0x1063615260323261603132602160613063206310608440816130631065b851b8b1a461a4869481946384a174917474ba64b9a197a9b4b894)) = box12107_11_gram8_run0 := by decide +kernel

private theorem box12107_11_gram8_run : box12107_11_gram7_left.bind (run row12107Orientation.signs 28 0x1063615260323261603132602160613063206310608440816130631065b851b8b1a461a4869481946384a174917474ba64b9a197a9b4b894) = box12107_11_gram8_run0 :=
  box12107_11_gram8_run0_eq

def box12107_11_gram8 : Tree 12 := .close 28 0x1063615260323261603132602160613063206310608440816130631065b851b8b1a461a4869481946384a174917474ba64b9a197a9b4b894
private theorem box12107_11_gram8_checked : box12107_11_gram8.checkToFrom row12107Orientation.signs (fun _ => false) box12107_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box12107_11_gram8_run (by decide +kernel)

private def box12107_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_11_gram7_right.bind (run row12107Orientation.signs 32 0x21b992b6b296b196b28561a4a17491747164615282b19271216072306130631097baa6b965b851b8a19797b476b461a486947694a1948194638470846084b174a1749174a964864074ba64b9a9b4b894b184))).map Grid.toRows)
private def box12107_11_gram9_run0 : Option (Grid 12) := box12107_11_gram9_run0Rows.map Grid.ofRows
private theorem box12107_11_gram9_run0_eq : (box12107_11_gram7_right.bind (run row12107Orientation.signs 32 0x21b992b6b296b196b28561a4a17491747164615282b19271216072306130631097baa6b965b851b8a19797b476b461a486947694a1948194638470846084b174a1749174a964864074ba64b9a9b4b894b184)) = box12107_11_gram9_run0 := by decide +kernel

private def box12107_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_11_gram9_run0.bind (run row12107Orientation.signs 9 0x21b992b6b296b196b28561a4a17491747164))).map Grid.toRows)
private def box12107_11_gram9_run32 : Option (Grid 12) := box12107_11_gram9_run32Rows.map Grid.ofRows
private theorem box12107_11_gram9_run32_eq : (box12107_11_gram9_run0.bind (run row12107Orientation.signs 9 0x21b992b6b296b196b28561a4a17491747164)) = box12107_11_gram9_run32 := by decide +kernel

private theorem box12107_11_gram9_run : box12107_11_gram7_right.bind (run row12107Orientation.signs 41 0x21b992b6b296b196b28561a4a17491747164615282b19271216072306130631097baa6b965b851b8a19797b476b461a486947694a1948194638470846084b174a1749174a964864074ba64b9a9b4b894b184) = box12107_11_gram9_run32 :=
  run_from_eq row12107Orientation.signs 32 9 0x21b992b6b296b196b28561a4a17491747164615282b19271216072306130631097baa6b965b851b8a19797b476b461a486947694a1948194638470846084b174a1749174a964864074ba64b9a9b4b894b184 box12107_11_gram9_run0_eq (box12107_11_gram9_run32_eq)

def box12107_11_gram9 : Tree 12 := .close 41 0x21b992b6b296b196b28561a4a17491747164615282b19271216072306130631097baa6b965b851b8a19797b476b461a486947694a1948194638470846084b174a1749174a964864074ba64b9a9b4b894b184
private theorem box12107_11_gram9_checked : box12107_11_gram9.checkToFrom row12107Orientation.signs (fun _ => false) box12107_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box12107_11_gram9_run (by decide +kernel)

def box12107_11_gram7 : Tree 12 := .split 4 0x6120608487948694 4 11 (-188646145648952) box12107_11_gram8 box12107_11_gram9
private theorem box12107_11_gram7_checked : box12107_11_gram7.checkToFrom row12107Orientation.signs (fun _ => false) box12107_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box12107_11_gram7_run box12107_11_gram7_left_eq box12107_11_gram7_right_eq box12107_11_gram8_checked box12107_11_gram9_checked

def box12107_11_gram5 : Tree 12 := .split 9 0x40817694819451949174a96474ba64b9a9b4 4 8 (97097842587945) box12107_11_gram6 box12107_11_gram7
private theorem box12107_11_gram5_checked : box12107_11_gram5.checkToFrom row12107Orientation.signs (fun _ => false) box12107_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box12107_11_gram5_run box12107_11_gram5_left_eq box12107_11_gram5_right_eq box12107_11_gram6_checked box12107_11_gram7_checked

private def box12107_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_11_gram4_right.bind (run row12107Orientation.signs 32 0x92b6b296927676b476a474838473927172b0b23072304310b3a7b0847064a3914391938140818741804176b487947694a194819460849174a96474ba64b9a9b4))).map Grid.toRows)
private def box12107_11_gram10_run0 : Option (Grid 12) := box12107_11_gram10_run0Rows.map Grid.ofRows
private theorem box12107_11_gram10_run0_eq : (box12107_11_gram4_right.bind (run row12107Orientation.signs 32 0x92b6b296927676b476a474838473927172b0b23072304310b3a7b0847064a3914391938140818741804176b487947694a194819460849174a96474ba64b9a9b4)) = box12107_11_gram10_run0 := by decide +kernel

private theorem box12107_11_gram10_run : box12107_11_gram4_right.bind (run row12107Orientation.signs 32 0x92b6b296927676b476a474838473927172b0b23072304310b3a7b0847064a3914391938140818741804176b487947694a194819460849174a96474ba64b9a9b4) = box12107_11_gram10_run0 :=
  box12107_11_gram10_run0_eq

def box12107_11_gram10 : Tree 12 := .close 32 0x92b6b296927676b476a474838473927172b0b23072304310b3a7b0847064a3914391938140818741804176b487947694a194819460849174a96474ba64b9a9b4
private theorem box12107_11_gram10_checked : box12107_11_gram10.checkToFrom row12107Orientation.signs (fun _ => false) box12107_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box12107_11_gram10_run (by decide +kernel)

def box12107_11_gram4 : Tree 12 := .split 0 0x0 4 11 (-169071177276196) box12107_11_gram5 box12107_11_gram10
private theorem box12107_11_gram4_checked : box12107_11_gram4.checkToFrom row12107Orientation.signs (fun _ => false) box12107_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box12107_11_gram4_run box12107_11_gram4_left_eq box12107_11_gram4_right_eq box12107_11_gram5_checked box12107_11_gram10_checked

def box12107_11_gram2 : Tree 12 := .split 0 0x0 4 8 (75273083703657) box12107_11_gram3 box12107_11_gram4
private theorem box12107_11_gram2_checked : box12107_11_gram2.checkToFrom row12107Orientation.signs (fun _ => false) box12107_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box12107_11_gram2_run box12107_11_gram2_left_eq box12107_11_gram2_right_eq box12107_11_gram3_checked box12107_11_gram4_checked

private def box12107_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_11_gram1_right.bind (run row12107Orientation.signs 15 0x61206197219792b672a676b460849174b23074ba64b9b495b08454ba84b9))).map Grid.toRows)
private def box12107_11_gram11_run0 : Option (Grid 12) := box12107_11_gram11_run0Rows.map Grid.ofRows
private theorem box12107_11_gram11_run0_eq : (box12107_11_gram1_right.bind (run row12107Orientation.signs 15 0x61206197219792b672a676b460849174b23074ba64b9b495b08454ba84b9)) = box12107_11_gram11_run0 := by decide +kernel

private theorem box12107_11_gram11_run : box12107_11_gram1_right.bind (run row12107Orientation.signs 15 0x61206197219792b672a676b460849174b23074ba64b9b495b08454ba84b9) = box12107_11_gram11_run0 :=
  box12107_11_gram11_run0_eq

def box12107_11_gram11 : Tree 12 := .close 15 0x61206197219792b672a676b460849174b23074ba64b9b495b08454ba84b9
private theorem box12107_11_gram11_checked : box12107_11_gram11.checkToFrom row12107Orientation.signs (fun _ => false) box12107_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box12107_11_gram11_run (by decide +kernel)

def box12107_11_gram1 : Tree 12 := .split 7 0x9580904172307081408140318194 4 11 (-129921240530685) box12107_11_gram2 box12107_11_gram11
private theorem box12107_11_gram1_checked : box12107_11_gram1.checkToFrom row12107Orientation.signs (fun _ => false) box12107_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box12107_11_gram1_run box12107_11_gram1_left_eq box12107_11_gram1_right_eq box12107_11_gram2_checked box12107_11_gram11_checked

private def box12107_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_11_gram0_right.bind (run row12107Orientation.signs 7 0x431040314310403143104031b4a8))).map Grid.toRows)
private def box12107_11_gram12_run0 : Option (Grid 12) := box12107_11_gram12_run0Rows.map Grid.ofRows
private theorem box12107_11_gram12_run0_eq : (box12107_11_gram0_right.bind (run row12107Orientation.signs 7 0x431040314310403143104031b4a8)) = box12107_11_gram12_run0 := by decide +kernel

private theorem box12107_11_gram12_run : box12107_11_gram0_right.bind (run row12107Orientation.signs 7 0x431040314310403143104031b4a8) = box12107_11_gram12_run0 :=
  box12107_11_gram12_run0_eq

private def box12107_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_11_gram12_run0 0 0 4 11 (-149187378613999) false).map Grid.toRows)
private def box12107_11_gram12_left : Option (Grid 12) := box12107_11_gram12_leftRows.map Grid.ofRows
private theorem box12107_11_gram12_left_eq : splitChild? row12107Orientation.signs box12107_11_gram12_run0 0 0 4 11 (-149187378613999) false = box12107_11_gram12_left := by decide +kernel

private def box12107_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_11_gram12_run0 0 0 4 11 (-149187378613999) true).map Grid.toRows)
private def box12107_11_gram12_right : Option (Grid 12) := box12107_11_gram12_rightRows.map Grid.ofRows
private theorem box12107_11_gram12_right_eq : splitChild? row12107Orientation.signs box12107_11_gram12_run0 0 0 4 11 (-149187378613999) true = box12107_11_gram12_right := by decide +kernel

private def box12107_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_11_gram12_left.bind (run row12107Orientation.signs 3 0x4391917474ba))).map Grid.toRows)
private def box12107_11_gram13_run0 : Option (Grid 12) := box12107_11_gram13_run0Rows.map Grid.ofRows
private theorem box12107_11_gram13_run0_eq : (box12107_11_gram12_left.bind (run row12107Orientation.signs 3 0x4391917474ba)) = box12107_11_gram13_run0 := by decide +kernel

private theorem box12107_11_gram13_run : box12107_11_gram12_left.bind (run row12107Orientation.signs 3 0x4391917474ba) = box12107_11_gram13_run0 :=
  box12107_11_gram13_run0_eq

private def box12107_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_11_gram13_run0 0 0 4 8 (163571857746970) false).map Grid.toRows)
private def box12107_11_gram13_left : Option (Grid 12) := box12107_11_gram13_leftRows.map Grid.ofRows
private theorem box12107_11_gram13_left_eq : splitChild? row12107Orientation.signs box12107_11_gram13_run0 0 0 4 8 (163571857746970) false = box12107_11_gram13_left := by decide +kernel

private def box12107_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_11_gram13_run0 0 0 4 8 (163571857746970) true).map Grid.toRows)
private def box12107_11_gram13_right : Option (Grid 12) := box12107_11_gram13_rightRows.map Grid.ofRows
private theorem box12107_11_gram13_right_eq : splitChild? row12107Orientation.signs box12107_11_gram13_run0 0 0 4 8 (163571857746970) true = box12107_11_gram13_right := by decide +kernel

private def box12107_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_11_gram13_left.bind (run row12107Orientation.signs 2 0x43104031))).map Grid.toRows)
private def box12107_11_gram14_run0 : Option (Grid 12) := box12107_11_gram14_run0Rows.map Grid.ofRows
private theorem box12107_11_gram14_run0_eq : (box12107_11_gram13_left.bind (run row12107Orientation.signs 2 0x43104031)) = box12107_11_gram14_run0 := by decide +kernel

private theorem box12107_11_gram14_run : box12107_11_gram13_left.bind (run row12107Orientation.signs 2 0x43104031) = box12107_11_gram14_run0 :=
  box12107_11_gram14_run0_eq

private def box12107_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_11_gram14_run0 0 0 4 11 (-178704246317853) false).map Grid.toRows)
private def box12107_11_gram14_left : Option (Grid 12) := box12107_11_gram14_leftRows.map Grid.ofRows
private theorem box12107_11_gram14_left_eq : splitChild? row12107Orientation.signs box12107_11_gram14_run0 0 0 4 11 (-178704246317853) false = box12107_11_gram14_left := by decide +kernel

private def box12107_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_11_gram14_run0 0 0 4 11 (-178704246317853) true).map Grid.toRows)
private def box12107_11_gram14_right : Option (Grid 12) := box12107_11_gram14_rightRows.map Grid.ofRows
private theorem box12107_11_gram14_right_eq : splitChild? row12107Orientation.signs box12107_11_gram14_run0 0 0 4 11 (-178704246317853) true = box12107_11_gram14_right := by decide +kernel

private def box12107_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_11_gram14_left.bind (run row12107Orientation.signs 5 0x43917694917474ba64b9))).map Grid.toRows)
private def box12107_11_gram15_run0 : Option (Grid 12) := box12107_11_gram15_run0Rows.map Grid.ofRows
private theorem box12107_11_gram15_run0_eq : (box12107_11_gram14_left.bind (run row12107Orientation.signs 5 0x43917694917474ba64b9)) = box12107_11_gram15_run0 := by decide +kernel

private theorem box12107_11_gram15_run : box12107_11_gram14_left.bind (run row12107Orientation.signs 5 0x43917694917474ba64b9) = box12107_11_gram15_run0 :=
  box12107_11_gram15_run0_eq

private def box12107_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_11_gram15_run0 0 0 4 8 (141247229609602) false).map Grid.toRows)
private def box12107_11_gram15_left : Option (Grid 12) := box12107_11_gram15_leftRows.map Grid.ofRows
private theorem box12107_11_gram15_left_eq : splitChild? row12107Orientation.signs box12107_11_gram15_run0 0 0 4 8 (141247229609602) false = box12107_11_gram15_left := by decide +kernel

private def box12107_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_11_gram15_run0 0 0 4 8 (141247229609602) true).map Grid.toRows)
private def box12107_11_gram15_right : Option (Grid 12) := box12107_11_gram15_rightRows.map Grid.ofRows
private theorem box12107_11_gram15_right_eq : splitChild? row12107Orientation.signs box12107_11_gram15_run0 0 0 4 8 (141247229609602) true = box12107_11_gram15_right := by decide +kernel

private def box12107_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_11_gram15_left.bind (run row12107Orientation.signs 11 0x40316120431060844031431063714031431086944031))).map Grid.toRows)
private def box12107_11_gram16_run0 : Option (Grid 12) := box12107_11_gram16_run0Rows.map Grid.ofRows
private theorem box12107_11_gram16_run0_eq : (box12107_11_gram15_left.bind (run row12107Orientation.signs 11 0x40316120431060844031431063714031431086944031)) = box12107_11_gram16_run0 := by decide +kernel

private theorem box12107_11_gram16_run : box12107_11_gram15_left.bind (run row12107Orientation.signs 11 0x40316120431060844031431063714031431086944031) = box12107_11_gram16_run0 :=
  box12107_11_gram16_run0_eq

private def box12107_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_11_gram16_run0 0 0 4 11 (-193462680169780) false).map Grid.toRows)
private def box12107_11_gram16_left : Option (Grid 12) := box12107_11_gram16_leftRows.map Grid.ofRows
private theorem box12107_11_gram16_left_eq : splitChild? row12107Orientation.signs box12107_11_gram16_run0 0 0 4 11 (-193462680169780) false = box12107_11_gram16_left := by decide +kernel

private def box12107_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_11_gram16_run0 0 0 4 11 (-193462680169780) true).map Grid.toRows)
private def box12107_11_gram16_right : Option (Grid 12) := box12107_11_gram16_rightRows.map Grid.ofRows
private theorem box12107_11_gram16_right_eq : splitChild? row12107Orientation.signs box12107_11_gram16_run0 0 0 4 11 (-193462680169780) true = box12107_11_gram16_right := by decide +kernel

private def box12107_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_11_gram16_left.bind (run row12107Orientation.signs 14 0x84638643436163104310408661a486946384a17474ba64b9a197a9b4))).map Grid.toRows)
private def box12107_11_gram17_run0 : Option (Grid 12) := box12107_11_gram17_run0Rows.map Grid.ofRows
private theorem box12107_11_gram17_run0_eq : (box12107_11_gram16_left.bind (run row12107Orientation.signs 14 0x84638643436163104310408661a486946384a17474ba64b9a197a9b4)) = box12107_11_gram17_run0 := by decide +kernel

private theorem box12107_11_gram17_run : box12107_11_gram16_left.bind (run row12107Orientation.signs 14 0x84638643436163104310408661a486946384a17474ba64b9a197a9b4) = box12107_11_gram17_run0 :=
  box12107_11_gram17_run0_eq

def box12107_11_gram17 : Tree 12 := .close 14 0x84638643436163104310408661a486946384a17474ba64b9a197a9b4
private theorem box12107_11_gram17_checked : box12107_11_gram17.checkToFrom row12107Orientation.signs (fun _ => false) box12107_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box12107_11_gram17_run (by decide +kernel)

private def box12107_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_11_gram16_right.bind (run row12107Orientation.signs 16 0x60323261603132606130631061a463846084a174864074ba64b9a197a9b4a6b4))).map Grid.toRows)
private def box12107_11_gram18_run0 : Option (Grid 12) := box12107_11_gram18_run0Rows.map Grid.ofRows
private theorem box12107_11_gram18_run0_eq : (box12107_11_gram16_right.bind (run row12107Orientation.signs 16 0x60323261603132606130631061a463846084a174864074ba64b9a197a9b4a6b4)) = box12107_11_gram18_run0 := by decide +kernel

private theorem box12107_11_gram18_run : box12107_11_gram16_right.bind (run row12107Orientation.signs 16 0x60323261603132606130631061a463846084a174864074ba64b9a197a9b4a6b4) = box12107_11_gram18_run0 :=
  box12107_11_gram18_run0_eq

def box12107_11_gram18 : Tree 12 := .close 16 0x60323261603132606130631061a463846084a174864074ba64b9a197a9b4a6b4
private theorem box12107_11_gram18_checked : box12107_11_gram18.checkToFrom row12107Orientation.signs (fun _ => false) box12107_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box12107_11_gram18_run (by decide +kernel)

def box12107_11_gram16 : Tree 12 := .split 11 0x40316120431060844031431063714031431086944031 4 11 (-193462680169780) box12107_11_gram17 box12107_11_gram18
private theorem box12107_11_gram16_checked : box12107_11_gram16.checkToFrom row12107Orientation.signs (fun _ => false) box12107_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box12107_11_gram16_run box12107_11_gram16_left_eq box12107_11_gram16_right_eq box12107_11_gram17_checked box12107_11_gram18_checked

private def box12107_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_11_gram15_right.bind (run row12107Orientation.signs 6 0x608440314310403143104031))).map Grid.toRows)
private def box12107_11_gram19_run0 : Option (Grid 12) := box12107_11_gram19_run0Rows.map Grid.ofRows
private theorem box12107_11_gram19_run0_eq : (box12107_11_gram15_right.bind (run row12107Orientation.signs 6 0x608440314310403143104031)) = box12107_11_gram19_run0 := by decide +kernel

private theorem box12107_11_gram19_run : box12107_11_gram15_right.bind (run row12107Orientation.signs 6 0x608440314310403143104031) = box12107_11_gram19_run0 :=
  box12107_11_gram19_run0_eq

private def box12107_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_11_gram19_run0 0 0 4 11 (-193462680169780) false).map Grid.toRows)
private def box12107_11_gram19_left : Option (Grid 12) := box12107_11_gram19_leftRows.map Grid.ofRows
private theorem box12107_11_gram19_left_eq : splitChild? row12107Orientation.signs box12107_11_gram19_run0 0 0 4 11 (-193462680169780) false = box12107_11_gram19_left := by decide +kernel

private def box12107_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_11_gram19_run0 0 0 4 11 (-193462680169780) true).map Grid.toRows)
private def box12107_11_gram19_right : Option (Grid 12) := box12107_11_gram19_rightRows.map Grid.ofRows
private theorem box12107_11_gram19_right_eq : splitChild? row12107Orientation.signs box12107_11_gram19_run0 0 0 4 11 (-193462680169780) true = box12107_11_gram19_right := by decide +kernel

private def box12107_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_11_gram19_left.bind (run row12107Orientation.signs 13 0x312021b992b6b2969286b1a48694a174864074ba64b9a197a9b4))).map Grid.toRows)
private def box12107_11_gram20_run0 : Option (Grid 12) := box12107_11_gram20_run0Rows.map Grid.ofRows
private theorem box12107_11_gram20_run0_eq : (box12107_11_gram19_left.bind (run row12107Orientation.signs 13 0x312021b992b6b2969286b1a48694a174864074ba64b9a197a9b4)) = box12107_11_gram20_run0 := by decide +kernel

private theorem box12107_11_gram20_run : box12107_11_gram19_left.bind (run row12107Orientation.signs 13 0x312021b992b6b2969286b1a48694a174864074ba64b9a197a9b4) = box12107_11_gram20_run0 :=
  box12107_11_gram20_run0_eq

def box12107_11_gram20 : Tree 12 := .close 13 0x312021b992b6b2969286b1a48694a174864074ba64b9a197a9b4
private theorem box12107_11_gram20_checked : box12107_11_gram20.checkToFrom row12107Orientation.signs (fun _ => false) box12107_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box12107_11_gram20_run (by decide +kernel)

private def box12107_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_11_gram19_right.bind (run row12107Orientation.signs 17 0x612021b992b6b286b1a461a4869491746074864074ba64b9a197a9b486b476b4b894))).map Grid.toRows)
private def box12107_11_gram21_run0 : Option (Grid 12) := box12107_11_gram21_run0Rows.map Grid.ofRows
private theorem box12107_11_gram21_run0_eq : (box12107_11_gram19_right.bind (run row12107Orientation.signs 17 0x612021b992b6b286b1a461a4869491746074864074ba64b9a197a9b486b476b4b894)) = box12107_11_gram21_run0 := by decide +kernel

private theorem box12107_11_gram21_run : box12107_11_gram19_right.bind (run row12107Orientation.signs 17 0x612021b992b6b286b1a461a4869491746074864074ba64b9a197a9b486b476b4b894) = box12107_11_gram21_run0 :=
  box12107_11_gram21_run0_eq

def box12107_11_gram21 : Tree 12 := .close 17 0x612021b992b6b286b1a461a4869491746074864074ba64b9a197a9b486b476b4b894
private theorem box12107_11_gram21_checked : box12107_11_gram21.checkToFrom row12107Orientation.signs (fun _ => false) box12107_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box12107_11_gram21_run (by decide +kernel)

def box12107_11_gram19 : Tree 12 := .split 6 0x608440314310403143104031 4 11 (-193462680169780) box12107_11_gram20 box12107_11_gram21
private theorem box12107_11_gram19_checked : box12107_11_gram19.checkToFrom row12107Orientation.signs (fun _ => false) box12107_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box12107_11_gram19_run box12107_11_gram19_left_eq box12107_11_gram19_right_eq box12107_11_gram20_checked box12107_11_gram21_checked

def box12107_11_gram15 : Tree 12 := .split 5 0x43917694917474ba64b9 4 8 (141247229609602) box12107_11_gram16 box12107_11_gram19
private theorem box12107_11_gram15_checked : box12107_11_gram15.checkToFrom row12107Orientation.signs (fun _ => false) box12107_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box12107_11_gram15_run box12107_11_gram15_left_eq box12107_11_gram15_right_eq box12107_11_gram16_checked box12107_11_gram19_checked

private def box12107_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_11_gram14_right.bind (run row12107Orientation.signs 23 0x6120219792b6b296927172306074706440319174617460747064439197ba76b4769460849174a96474ba64b9a9b4))).map Grid.toRows)
private def box12107_11_gram22_run0 : Option (Grid 12) := box12107_11_gram22_run0Rows.map Grid.ofRows
private theorem box12107_11_gram22_run0_eq : (box12107_11_gram14_right.bind (run row12107Orientation.signs 23 0x6120219792b6b296927172306074706440319174617460747064439197ba76b4769460849174a96474ba64b9a9b4)) = box12107_11_gram22_run0 := by decide +kernel

private theorem box12107_11_gram22_run : box12107_11_gram14_right.bind (run row12107Orientation.signs 23 0x6120219792b6b296927172306074706440319174617460747064439197ba76b4769460849174a96474ba64b9a9b4) = box12107_11_gram22_run0 :=
  box12107_11_gram22_run0_eq

def box12107_11_gram22 : Tree 12 := .close 23 0x6120219792b6b296927172306074706440319174617460747064439197ba76b4769460849174a96474ba64b9a9b4
private theorem box12107_11_gram22_checked : box12107_11_gram22.checkToFrom row12107Orientation.signs (fun _ => false) box12107_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box12107_11_gram22_run (by decide +kernel)

def box12107_11_gram14 : Tree 12 := .split 2 0x43104031 4 11 (-178704246317853) box12107_11_gram15 box12107_11_gram22
private theorem box12107_11_gram14_checked : box12107_11_gram14.checkToFrom row12107Orientation.signs (fun _ => false) box12107_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box12107_11_gram14_run box12107_11_gram14_left_eq box12107_11_gram14_right_eq box12107_11_gram15_checked box12107_11_gram22_checked

private def box12107_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_11_gram13_right.bind (run row12107Orientation.signs 12 0x509865a4903187ba95a854a8a964a86464b986a4a8649041))).map Grid.toRows)
private def box12107_11_gram23_run0 : Option (Grid 12) := box12107_11_gram23_run0Rows.map Grid.ofRows
private theorem box12107_11_gram23_run0_eq : (box12107_11_gram13_right.bind (run row12107Orientation.signs 12 0x509865a4903187ba95a854a8a964a86464b986a4a8649041)) = box12107_11_gram23_run0 := by decide +kernel

private theorem box12107_11_gram23_run : box12107_11_gram13_right.bind (run row12107Orientation.signs 12 0x509865a4903187ba95a854a8a964a86464b986a4a8649041) = box12107_11_gram23_run0 :=
  box12107_11_gram23_run0_eq

private def box12107_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_11_gram23_run0 0 0 4 11 (-179006711872903) false).map Grid.toRows)
private def box12107_11_gram23_left : Option (Grid 12) := box12107_11_gram23_leftRows.map Grid.ofRows
private theorem box12107_11_gram23_left_eq : splitChild? row12107Orientation.signs box12107_11_gram23_run0 0 0 4 11 (-179006711872903) false = box12107_11_gram23_left := by decide +kernel

private def box12107_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_11_gram23_run0 0 0 4 11 (-179006711872903) true).map Grid.toRows)
private def box12107_11_gram23_right : Option (Grid 12) := box12107_11_gram23_rightRows.map Grid.ofRows
private theorem box12107_11_gram23_right_eq : splitChild? row12107Orientation.signs box12107_11_gram23_run0 0 0 4 11 (-179006711872903) true = box12107_11_gram23_right := by decide +kernel

private def box12107_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_11_gram23_left.bind (run row12107Orientation.signs 18 0x746176416120219772b672a561a4769475849174605474ba64b950b8a197a9b4b0544031))).map Grid.toRows)
private def box12107_11_gram24_run0 : Option (Grid 12) := box12107_11_gram24_run0Rows.map Grid.ofRows
private theorem box12107_11_gram24_run0_eq : (box12107_11_gram23_left.bind (run row12107Orientation.signs 18 0x746176416120219772b672a561a4769475849174605474ba64b950b8a197a9b4b0544031)) = box12107_11_gram24_run0 := by decide +kernel

private theorem box12107_11_gram24_run : box12107_11_gram23_left.bind (run row12107Orientation.signs 18 0x746176416120219772b672a561a4769475849174605474ba64b950b8a197a9b4b0544031) = box12107_11_gram24_run0 :=
  box12107_11_gram24_run0_eq

def box12107_11_gram24 : Tree 12 := .close 18 0x746176416120219772b672a561a4769475849174605474ba64b950b8a197a9b4b0544031
private theorem box12107_11_gram24_checked : box12107_11_gram24.checkToFrom row12107Orientation.signs (fun _ => false) box12107_11_gram23_left = true :=
  Tree.checkToFrom_close_eq box12107_11_gram24_run (by decide +kernel)

private def box12107_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_11_gram23_right.bind (run row12107Orientation.signs 17 0x76416120219772b672a576b475a461a47694a194a9849174605474ba64b950b8b054))).map Grid.toRows)
private def box12107_11_gram25_run0 : Option (Grid 12) := box12107_11_gram25_run0Rows.map Grid.ofRows
private theorem box12107_11_gram25_run0_eq : (box12107_11_gram23_right.bind (run row12107Orientation.signs 17 0x76416120219772b672a576b475a461a47694a194a9849174605474ba64b950b8b054)) = box12107_11_gram25_run0 := by decide +kernel

private theorem box12107_11_gram25_run : box12107_11_gram23_right.bind (run row12107Orientation.signs 17 0x76416120219772b672a576b475a461a47694a194a9849174605474ba64b950b8b054) = box12107_11_gram25_run0 :=
  box12107_11_gram25_run0_eq

def box12107_11_gram25 : Tree 12 := .close 17 0x76416120219772b672a576b475a461a47694a194a9849174605474ba64b950b8b054
private theorem box12107_11_gram25_checked : box12107_11_gram25.checkToFrom row12107Orientation.signs (fun _ => false) box12107_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box12107_11_gram25_run (by decide +kernel)

def box12107_11_gram23 : Tree 12 := .split 12 0x509865a4903187ba95a854a8a964a86464b986a4a8649041 4 11 (-179006711872903) box12107_11_gram24 box12107_11_gram25
private theorem box12107_11_gram23_checked : box12107_11_gram23.checkToFrom row12107Orientation.signs (fun _ => false) box12107_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box12107_11_gram23_run box12107_11_gram23_left_eq box12107_11_gram23_right_eq box12107_11_gram24_checked box12107_11_gram25_checked

def box12107_11_gram13 : Tree 12 := .split 3 0x4391917474ba 4 8 (163571857746970) box12107_11_gram14 box12107_11_gram23
private theorem box12107_11_gram13_checked : box12107_11_gram13.checkToFrom row12107Orientation.signs (fun _ => false) box12107_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box12107_11_gram13_run box12107_11_gram13_left_eq box12107_11_gram13_right_eq box12107_11_gram14_checked box12107_11_gram23_checked

private def box12107_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_11_gram12_right.bind (run row12107Orientation.signs 21 0x9132329193419321213043103210219792b672b64031b2304310b0844031431040314391917484ba74ba))).map Grid.toRows)
private def box12107_11_gram26_run0 : Option (Grid 12) := box12107_11_gram26_run0Rows.map Grid.ofRows
private theorem box12107_11_gram26_run0_eq : (box12107_11_gram12_right.bind (run row12107Orientation.signs 21 0x9132329193419321213043103210219792b672b64031b2304310b0844031431040314391917484ba74ba)) = box12107_11_gram26_run0 := by decide +kernel

private theorem box12107_11_gram26_run : box12107_11_gram12_right.bind (run row12107Orientation.signs 21 0x9132329193419321213043103210219792b672b64031b2304310b0844031431040314391917484ba74ba) = box12107_11_gram26_run0 :=
  box12107_11_gram26_run0_eq

def box12107_11_gram26 : Tree 12 := .close 21 0x9132329193419321213043103210219792b672b64031b2304310b0844031431040314391917484ba74ba
private theorem box12107_11_gram26_checked : box12107_11_gram26.checkToFrom row12107Orientation.signs (fun _ => false) box12107_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box12107_11_gram26_run (by decide +kernel)

def box12107_11_gram12 : Tree 12 := .split 7 0x431040314310403143104031b4a8 4 11 (-149187378613999) box12107_11_gram13 box12107_11_gram26
private theorem box12107_11_gram12_checked : box12107_11_gram12.checkToFrom row12107Orientation.signs (fun _ => false) box12107_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box12107_11_gram12_run box12107_11_gram12_left_eq box12107_11_gram12_right_eq box12107_11_gram13_checked box12107_11_gram26_checked

def box12107_11_gram0 : Tree 12 := .split 20 0x21303210b3a7b29621303210a3b7b3a792b6b2962130a3b7b3a792b6b296439192b661949174b083 4 8 (118922601472234) box12107_11_gram1 box12107_11_gram12
private theorem box12107_11_gram0_checked : box12107_11_gram0.checkToFrom row12107Orientation.signs (fun _ => false) box12107_11_start = true :=
  Tree.checkToFrom_split_eq box12107_11_gram0_run box12107_11_gram0_left_eq box12107_11_gram0_right_eq box12107_11_gram1_checked box12107_11_gram12_checked

def box12107_11 : CoherenceTree 12 := .box box12107_11_gram0

theorem box12107_11_checked : box12107_11.withAngles row12107Pattern row12107Orientation.signs row12107Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12107Pattern) (s := row12107Orientation.signs) (cuts := row12107Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box12107_11_gram0)
    box12107_11_start_eq box12107_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
