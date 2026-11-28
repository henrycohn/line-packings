module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

/-! # Gram checks for row 12112 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_15_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram176_left.bind (run row12112Orientation.signs 4 0x5163516265326132))).map Grid.toRows)
private def box12112_15_gram177_run0 : Option (Grid 12) := box12112_15_gram177_run0Rows.map Grid.ofRows
private theorem box12112_15_gram177_run0_eq : (box12112_15_gram176_left.bind (run row12112Orientation.signs 4 0x5163516265326132)) = box12112_15_gram177_run0 := by decide +kernel

private theorem box12112_15_gram177_run : box12112_15_gram176_left.bind (run row12112Orientation.signs 4 0x5163516265326132) = box12112_15_gram177_run0 :=
  box12112_15_gram177_run0_eq

private def box12112_15_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram177_run0 0 0 2 8 (-137347822306155) false).map Grid.toRows)
private def box12112_15_gram177_left : Option (Grid 12) := box12112_15_gram177_leftRows.map Grid.ofRows
private theorem box12112_15_gram177_left_eq : splitChild? row12112Orientation.signs box12112_15_gram177_run0 0 0 2 8 (-137347822306155) false = box12112_15_gram177_left := by decide +kernel

private def box12112_15_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram177_run0 0 0 2 8 (-137347822306155) true).map Grid.toRows)
private def box12112_15_gram177_right : Option (Grid 12) := box12112_15_gram177_rightRows.map Grid.ofRows
private theorem box12112_15_gram177_right_eq : splitChild? row12112Orientation.signs box12112_15_gram177_run0 0 0 2 8 (-137347822306155) true = box12112_15_gram177_right := by decide +kernel

private theorem box12112_15_gram178_run : box12112_15_gram177_left.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram177_left :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram177_left

private def box12112_15_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram177_left 0 0 2 3 (35698171143084) false).map Grid.toRows)
private def box12112_15_gram178_left : Option (Grid 12) := box12112_15_gram178_leftRows.map Grid.ofRows
private theorem box12112_15_gram178_left_eq : splitChild? row12112Orientation.signs box12112_15_gram177_left 0 0 2 3 (35698171143084) false = box12112_15_gram178_left := by decide +kernel

private def box12112_15_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram177_left 0 0 2 3 (35698171143084) true).map Grid.toRows)
private def box12112_15_gram178_right : Option (Grid 12) := box12112_15_gram178_rightRows.map Grid.ofRows
private theorem box12112_15_gram178_right_eq : splitChild? row12112Orientation.signs box12112_15_gram177_left 0 0 2 3 (35698171143084) true = box12112_15_gram178_right := by decide +kernel

private def box12112_15_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram178_left.bind (run row12112Orientation.signs 7 0x4210768372838652863265322130))).map Grid.toRows)
private def box12112_15_gram179_run0 : Option (Grid 12) := box12112_15_gram179_run0Rows.map Grid.ofRows
private theorem box12112_15_gram179_run0_eq : (box12112_15_gram178_left.bind (run row12112Orientation.signs 7 0x4210768372838652863265322130)) = box12112_15_gram179_run0 := by decide +kernel

private theorem box12112_15_gram179_run : box12112_15_gram178_left.bind (run row12112Orientation.signs 7 0x4210768372838652863265322130) = box12112_15_gram179_run0 :=
  box12112_15_gram179_run0_eq

private def box12112_15_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram179_run0 0 0 3 6 (-20338269811481) false).map Grid.toRows)
private def box12112_15_gram179_left : Option (Grid 12) := box12112_15_gram179_leftRows.map Grid.ofRows
private theorem box12112_15_gram179_left_eq : splitChild? row12112Orientation.signs box12112_15_gram179_run0 0 0 3 6 (-20338269811481) false = box12112_15_gram179_left := by decide +kernel

private def box12112_15_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram179_run0 0 0 3 6 (-20338269811481) true).map Grid.toRows)
private def box12112_15_gram179_right : Option (Grid 12) := box12112_15_gram179_rightRows.map Grid.ofRows
private theorem box12112_15_gram179_right_eq : splitChild? row12112Orientation.signs box12112_15_gram179_run0 0 0 3 6 (-20338269811481) true = box12112_15_gram179_right := by decide +kernel

private def box12112_15_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram179_left.bind (run row12112Orientation.signs 6 0x728575327563726376326132))).map Grid.toRows)
private def box12112_15_gram180_run0 : Option (Grid 12) := box12112_15_gram180_run0Rows.map Grid.ofRows
private theorem box12112_15_gram180_run0_eq : (box12112_15_gram179_left.bind (run row12112Orientation.signs 6 0x728575327563726376326132)) = box12112_15_gram180_run0 := by decide +kernel

private theorem box12112_15_gram180_run : box12112_15_gram179_left.bind (run row12112Orientation.signs 6 0x728575327563726376326132) = box12112_15_gram180_run0 :=
  box12112_15_gram180_run0_eq

private def box12112_15_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram180_run0 0 0 2 8 (-148913746987459) false).map Grid.toRows)
private def box12112_15_gram180_left : Option (Grid 12) := box12112_15_gram180_leftRows.map Grid.ofRows
private theorem box12112_15_gram180_left_eq : splitChild? row12112Orientation.signs box12112_15_gram180_run0 0 0 2 8 (-148913746987459) false = box12112_15_gram180_left := by decide +kernel

private def box12112_15_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram180_run0 0 0 2 8 (-148913746987459) true).map Grid.toRows)
private def box12112_15_gram180_right : Option (Grid 12) := box12112_15_gram180_rightRows.map Grid.ofRows
private theorem box12112_15_gram180_right_eq : splitChild? row12112Orientation.signs box12112_15_gram180_run0 0 0 2 8 (-148913746987459) true = box12112_15_gram180_right := by decide +kernel

private def box12112_15_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram180_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_15_gram181_run0 : Option (Grid 12) := box12112_15_gram181_run0Rows.map Grid.ofRows
private theorem box12112_15_gram181_run0_eq : (box12112_15_gram180_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_15_gram181_run0 := by decide +kernel

private theorem box12112_15_gram181_run : box12112_15_gram180_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_15_gram181_run0 :=
  box12112_15_gram181_run0_eq

private def box12112_15_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram181_run0 0 0 2 3 (28693373318102) false).map Grid.toRows)
private def box12112_15_gram181_left : Option (Grid 12) := box12112_15_gram181_leftRows.map Grid.ofRows
private theorem box12112_15_gram181_left_eq : splitChild? row12112Orientation.signs box12112_15_gram181_run0 0 0 2 3 (28693373318102) false = box12112_15_gram181_left := by decide +kernel

private def box12112_15_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram181_run0 0 0 2 3 (28693373318102) true).map Grid.toRows)
private def box12112_15_gram181_right : Option (Grid 12) := box12112_15_gram181_rightRows.map Grid.ofRows
private theorem box12112_15_gram181_right_eq : splitChild? row12112Orientation.signs box12112_15_gram181_run0 0 0 2 3 (28693373318102) true = box12112_15_gram181_right := by decide +kernel

private def box12112_15_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram181_left.bind (run row12112Orientation.signs 32 0xb194b983b372b832b432b13242b14251431054bab563b263b372b1729362b4324251405154bab1a5a1949283b563b263b1635163b37291729362653271325132927142109286b2767683728353829172863250322130))).map Grid.toRows)
private def box12112_15_gram182_run0 : Option (Grid 12) := box12112_15_gram182_run0Rows.map Grid.ofRows
private theorem box12112_15_gram182_run0_eq : (box12112_15_gram181_left.bind (run row12112Orientation.signs 32 0xb194b983b372b832b432b13242b14251431054bab563b263b372b1729362b4324251405154bab1a5a1949283b563b263b1635163b37291729362653271325132927142109286b2767683728353829172863250322130)) = box12112_15_gram182_run0 := by decide +kernel

private def box12112_15_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram182_run0.bind (run row12112Orientation.signs 11 0xb194b983b372b832b432b13242b14251431054bab563))).map Grid.toRows)
private def box12112_15_gram182_run32 : Option (Grid 12) := box12112_15_gram182_run32Rows.map Grid.ofRows
private theorem box12112_15_gram182_run32_eq : (box12112_15_gram182_run0.bind (run row12112Orientation.signs 11 0xb194b983b372b832b432b13242b14251431054bab563)) = box12112_15_gram182_run32 := by decide +kernel

private theorem box12112_15_gram182_run : box12112_15_gram181_left.bind (run row12112Orientation.signs 43 0xb194b983b372b832b432b13242b14251431054bab563b263b372b1729362b4324251405154bab1a5a1949283b563b263b1635163b37291729362653271325132927142109286b2767683728353829172863250322130) = box12112_15_gram182_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xb194b983b372b832b432b13242b14251431054bab563b263b372b1729362b4324251405154bab1a5a1949283b563b263b1635163b37291729362653271325132927142109286b2767683728353829172863250322130 box12112_15_gram182_run0_eq (box12112_15_gram182_run32_eq)

def box12112_15_gram182 : Tree 12 := .close 43 0xb194b983b372b832b432b13242b14251431054bab563b263b372b1729362b4324251405154bab1a5a1949283b563b263b1635163b37291729362653271325132927142109286b2767683728353829172863250322130
private theorem box12112_15_gram182_checked : box12112_15_gram182.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram181_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram182_run (by decide +kernel)

private def box12112_15_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram181_right.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a194b563b372b172a172a251a941a7219183b263b372a172936271329271a2519286b276a194728391839362b162863276326532813271326132513292712130))).map Grid.toRows)
private def box12112_15_gram183_run0 : Option (Grid 12) := box12112_15_gram183_run0Rows.map Grid.ofRows
private theorem box12112_15_gram183_run0_eq : (box12112_15_gram181_right.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a194b563b372b172a172a251a941a7219183b263b372a172936271329271a2519286b276a194728391839362b162863276326532813271326132513292712130)) = box12112_15_gram183_run0 := by decide +kernel

private def box12112_15_gram183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram183_run0.bind (run row12112Orientation.signs 3 0x51baa1b7b1a5))).map Grid.toRows)
private def box12112_15_gram183_run32 : Option (Grid 12) := box12112_15_gram183_run32Rows.map Grid.ofRows
private theorem box12112_15_gram183_run32_eq : (box12112_15_gram183_run0.bind (run row12112Orientation.signs 3 0x51baa1b7b1a5)) = box12112_15_gram183_run32 := by decide +kernel

private theorem box12112_15_gram183_run : box12112_15_gram181_right.bind (run row12112Orientation.signs 35 0x51baa1b7b1a5a194b563b372b172a172a251a941a7219183b263b372a172936271329271a2519286b276a194728391839362b162863276326532813271326132513292712130) = box12112_15_gram183_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x51baa1b7b1a5a194b563b372b172a172a251a941a7219183b263b372a172936271329271a2519286b276a194728391839362b162863276326532813271326132513292712130 box12112_15_gram183_run0_eq (box12112_15_gram183_run32_eq)

def box12112_15_gram183 : Tree 12 := .close 35 0x51baa1b7b1a5a194b563b372b172a172a251a941a7219183b263b372a172936271329271a2519286b276a194728391839362b162863276326532813271326132513292712130
private theorem box12112_15_gram183_checked : box12112_15_gram183.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram181_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram183_run (by decide +kernel)

def box12112_15_gram181 : Tree 12 := .split 1 0x7283 2 3 (28693373318102) box12112_15_gram182 box12112_15_gram183
private theorem box12112_15_gram181_checked : box12112_15_gram181.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram180_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram181_run box12112_15_gram181_left_eq box12112_15_gram181_right_eq box12112_15_gram182_checked box12112_15_gram183_checked

private def box12112_15_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram180_right.bind (run row12112Orientation.signs 32 0x51bab1a5b132a132a34143b2425154baa152b432425154baa2b8a8b5a3b5b873b263b372b832b532b263b372a3b6a285b263b372b263b1635163b37265325132b2767683728353828632))).map Grid.toRows)
private def box12112_15_gram184_run0 : Option (Grid 12) := box12112_15_gram184_run0Rows.map Grid.ofRows
private theorem box12112_15_gram184_run0_eq : (box12112_15_gram180_right.bind (run row12112Orientation.signs 32 0x51bab1a5b132a132a34143b2425154baa152b432425154baa2b8a8b5a3b5b873b263b372b832b532b263b372a3b6a285b263b372b263b1635163b37265325132b2767683728353828632)) = box12112_15_gram184_run0 := by decide +kernel

private def box12112_15_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram184_run0.bind (run row12112Orientation.signs 5 0x51bab1a5b132a132a341))).map Grid.toRows)
private def box12112_15_gram184_run32 : Option (Grid 12) := box12112_15_gram184_run32Rows.map Grid.ofRows
private theorem box12112_15_gram184_run32_eq : (box12112_15_gram184_run0.bind (run row12112Orientation.signs 5 0x51bab1a5b132a132a341)) = box12112_15_gram184_run32 := by decide +kernel

private theorem box12112_15_gram184_run : box12112_15_gram180_right.bind (run row12112Orientation.signs 37 0x51bab1a5b132a132a34143b2425154baa152b432425154baa2b8a8b5a3b5b873b263b372b832b532b263b372a3b6a285b263b372b263b1635163b37265325132b2767683728353828632) = box12112_15_gram184_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x51bab1a5b132a132a34143b2425154baa152b432425154baa2b8a8b5a3b5b873b263b372b832b532b263b372a3b6a285b263b372b263b1635163b37265325132b2767683728353828632 box12112_15_gram184_run0_eq (box12112_15_gram184_run32_eq)

def box12112_15_gram184 : Tree 12 := .close 37 0x51bab1a5b132a132a34143b2425154baa152b432425154baa2b8a8b5a3b5b873b263b372b832b532b263b372a3b6a285b263b372b263b1635163b37265325132b2767683728353828632
private theorem box12112_15_gram184_checked : box12112_15_gram184.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram180_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram184_run (by decide +kernel)

def box12112_15_gram180 : Tree 12 := .split 6 0x728575327563726376326132 2 8 (-148913746987459) box12112_15_gram181 box12112_15_gram184
private theorem box12112_15_gram180_checked : box12112_15_gram180.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram179_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram180_run box12112_15_gram180_left_eq box12112_15_gram180_right_eq box12112_15_gram181_checked box12112_15_gram184_checked

private def box12112_15_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram179_right.bind (run row12112Orientation.signs 7 0x7285753272857563865265326132))).map Grid.toRows)
private def box12112_15_gram185_run0 : Option (Grid 12) := box12112_15_gram185_run0Rows.map Grid.ofRows
private theorem box12112_15_gram185_run0_eq : (box12112_15_gram179_right.bind (run row12112Orientation.signs 7 0x7285753272857563865265326132)) = box12112_15_gram185_run0 := by decide +kernel

private theorem box12112_15_gram185_run : box12112_15_gram179_right.bind (run row12112Orientation.signs 7 0x7285753272857563865265326132) = box12112_15_gram185_run0 :=
  box12112_15_gram185_run0_eq

private def box12112_15_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram185_run0 0 0 2 8 (-148913746987459) false).map Grid.toRows)
private def box12112_15_gram185_left : Option (Grid 12) := box12112_15_gram185_leftRows.map Grid.ofRows
private theorem box12112_15_gram185_left_eq : splitChild? row12112Orientation.signs box12112_15_gram185_run0 0 0 2 8 (-148913746987459) false = box12112_15_gram185_left := by decide +kernel

private def box12112_15_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram185_run0 0 0 2 8 (-148913746987459) true).map Grid.toRows)
private def box12112_15_gram185_right : Option (Grid 12) := box12112_15_gram185_rightRows.map Grid.ofRows
private theorem box12112_15_gram185_right_eq : splitChild? row12112Orientation.signs box12112_15_gram185_run0 0 0 2 8 (-148913746987459) true = box12112_15_gram185_right := by decide +kernel

private def box12112_15_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram185_left.bind (run row12112Orientation.signs 10 0xb372b263b372b263b165b372b276768372838632))).map Grid.toRows)
private def box12112_15_gram186_run0 : Option (Grid 12) := box12112_15_gram186_run0Rows.map Grid.ofRows
private theorem box12112_15_gram186_run0_eq : (box12112_15_gram185_left.bind (run row12112Orientation.signs 10 0xb372b263b372b263b165b372b276768372838632)) = box12112_15_gram186_run0 := by decide +kernel

private theorem box12112_15_gram186_run : box12112_15_gram185_left.bind (run row12112Orientation.signs 10 0xb372b263b372b263b165b372b276768372838632) = box12112_15_gram186_run0 :=
  box12112_15_gram186_run0_eq

private def box12112_15_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram186_run0 0 0 2 3 (28693373318102) false).map Grid.toRows)
private def box12112_15_gram186_left : Option (Grid 12) := box12112_15_gram186_leftRows.map Grid.ofRows
private theorem box12112_15_gram186_left_eq : splitChild? row12112Orientation.signs box12112_15_gram186_run0 0 0 2 3 (28693373318102) false = box12112_15_gram186_left := by decide +kernel

private def box12112_15_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram186_run0 0 0 2 3 (28693373318102) true).map Grid.toRows)
private def box12112_15_gram186_right : Option (Grid 12) := box12112_15_gram186_rightRows.map Grid.ofRows
private theorem box12112_15_gram186_right_eq : splitChild? row12112Orientation.signs box12112_15_gram186_run0 0 0 2 3 (28693373318102) true = box12112_15_gram186_right := by decide +kernel

private def box12112_15_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram186_left.bind (run row12112Orientation.signs 27 0xb194b983b873b3729362b832b432b1324231b26343b2b372917271324251421054ba92867283b563b263516353828632653261322130))).map Grid.toRows)
private def box12112_15_gram187_run0 : Option (Grid 12) := box12112_15_gram187_run0Rows.map Grid.ofRows
private theorem box12112_15_gram187_run0_eq : (box12112_15_gram186_left.bind (run row12112Orientation.signs 27 0xb194b983b873b3729362b832b432b1324231b26343b2b372917271324251421054ba92867283b563b263516353828632653261322130)) = box12112_15_gram187_run0 := by decide +kernel

private theorem box12112_15_gram187_run : box12112_15_gram186_left.bind (run row12112Orientation.signs 27 0xb194b983b873b3729362b832b432b1324231b26343b2b372917271324251421054ba92867283b563b263516353828632653261322130) = box12112_15_gram187_run0 :=
  box12112_15_gram187_run0_eq

def box12112_15_gram187 : Tree 12 := .close 27 0xb194b983b873b3729362b832b432b1324231b26343b2b372917271324251421054ba92867283b563b263516353828632653261322130
private theorem box12112_15_gram187_checked : box12112_15_gram187.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram186_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram187_run (by decide +kernel)

private def box12112_15_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram186_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130))).map Grid.toRows)
private def box12112_15_gram188_run0 : Option (Grid 12) := box12112_15_gram188_run0Rows.map Grid.ofRows
private theorem box12112_15_gram188_run0_eq : (box12112_15_gram186_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130)) = box12112_15_gram188_run0 := by decide +kernel

private theorem box12112_15_gram188_run : box12112_15_gram186_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130) = box12112_15_gram188_run0 :=
  box12112_15_gram188_run0_eq

def box12112_15_gram188 : Tree 12 := .close 10 0xb1a5a1949183b5639362b1328132513292712130
private theorem box12112_15_gram188_checked : box12112_15_gram188.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram186_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram188_run (by decide +kernel)

def box12112_15_gram186 : Tree 12 := .split 10 0xb372b263b372b263b165b372b276768372838632 2 3 (28693373318102) box12112_15_gram187 box12112_15_gram188
private theorem box12112_15_gram186_checked : box12112_15_gram186.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram185_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram186_run box12112_15_gram186_left_eq box12112_15_gram186_right_eq box12112_15_gram187_checked box12112_15_gram188_checked

private def box12112_15_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram185_right.bind (run row12112Orientation.signs 27 0x51baa1b8b1a5a152b832b532b1325132a2b85386a8b5b873b863b563b2635163b372b263b163b3726532b27676837283816353828632))).map Grid.toRows)
private def box12112_15_gram189_run0 : Option (Grid 12) := box12112_15_gram189_run0Rows.map Grid.ofRows
private theorem box12112_15_gram189_run0_eq : (box12112_15_gram185_right.bind (run row12112Orientation.signs 27 0x51baa1b8b1a5a152b832b532b1325132a2b85386a8b5b873b863b563b2635163b372b263b163b3726532b27676837283816353828632)) = box12112_15_gram189_run0 := by decide +kernel

private theorem box12112_15_gram189_run : box12112_15_gram185_right.bind (run row12112Orientation.signs 27 0x51baa1b8b1a5a152b832b532b1325132a2b85386a8b5b873b863b563b2635163b372b263b163b3726532b27676837283816353828632) = box12112_15_gram189_run0 :=
  box12112_15_gram189_run0_eq

def box12112_15_gram189 : Tree 12 := .close 27 0x51baa1b8b1a5a152b832b532b1325132a2b85386a8b5b873b863b563b2635163b372b263b163b3726532b27676837283816353828632
private theorem box12112_15_gram189_checked : box12112_15_gram189.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram185_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram189_run (by decide +kernel)

def box12112_15_gram185 : Tree 12 := .split 7 0x7285753272857563865265326132 2 8 (-148913746987459) box12112_15_gram186 box12112_15_gram189
private theorem box12112_15_gram185_checked : box12112_15_gram185.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram179_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram185_run box12112_15_gram185_left_eq box12112_15_gram185_right_eq box12112_15_gram186_checked box12112_15_gram189_checked

def box12112_15_gram179 : Tree 12 := .split 7 0x4210768372838652863265322130 3 6 (-20338269811481) box12112_15_gram180 box12112_15_gram185
private theorem box12112_15_gram179_checked : box12112_15_gram179.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram178_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram179_run box12112_15_gram179_left_eq box12112_15_gram179_right_eq box12112_15_gram180_checked box12112_15_gram185_checked

private def box12112_15_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram178_right.bind (run row12112Orientation.signs 16 0x7532713292717285753272857532728575217283726386528632653251322130))).map Grid.toRows)
private def box12112_15_gram190_run0 : Option (Grid 12) := box12112_15_gram190_run0Rows.map Grid.ofRows
private theorem box12112_15_gram190_run0_eq : (box12112_15_gram178_right.bind (run row12112Orientation.signs 16 0x7532713292717285753272857532728575217283726386528632653251322130)) = box12112_15_gram190_run0 := by decide +kernel

private theorem box12112_15_gram190_run : box12112_15_gram178_right.bind (run row12112Orientation.signs 16 0x7532713292717285753272857532728575217283726386528632653251322130) = box12112_15_gram190_run0 :=
  box12112_15_gram190_run0_eq

private def box12112_15_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram190_run0 0 0 3 6 (-20338269811481) false).map Grid.toRows)
private def box12112_15_gram190_left : Option (Grid 12) := box12112_15_gram190_leftRows.map Grid.ofRows
private theorem box12112_15_gram190_left_eq : splitChild? row12112Orientation.signs box12112_15_gram190_run0 0 0 3 6 (-20338269811481) false = box12112_15_gram190_left := by decide +kernel

private def box12112_15_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram190_run0 0 0 3 6 (-20338269811481) true).map Grid.toRows)
private def box12112_15_gram190_right : Option (Grid 12) := box12112_15_gram190_rightRows.map Grid.ofRows
private theorem box12112_15_gram190_right_eq : splitChild? row12112Orientation.signs box12112_15_gram190_run0 0 0 3 6 (-20338269811481) true = box12112_15_gram190_right := by decide +kernel

private def box12112_15_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram190_left.bind (run row12112Orientation.signs 5 0xb1659362906261326032))).map Grid.toRows)
private def box12112_15_gram191_run0 : Option (Grid 12) := box12112_15_gram191_run0Rows.map Grid.ofRows
private theorem box12112_15_gram191_run0_eq : (box12112_15_gram190_left.bind (run row12112Orientation.signs 5 0xb1659362906261326032)) = box12112_15_gram191_run0 := by decide +kernel

private theorem box12112_15_gram191_run : box12112_15_gram190_left.bind (run row12112Orientation.signs 5 0xb1659362906261326032) = box12112_15_gram191_run0 :=
  box12112_15_gram191_run0_eq

private def box12112_15_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram191_run0 0 0 2 8 (-148913746987459) false).map Grid.toRows)
private def box12112_15_gram191_left : Option (Grid 12) := box12112_15_gram191_leftRows.map Grid.ofRows
private theorem box12112_15_gram191_left_eq : splitChild? row12112Orientation.signs box12112_15_gram191_run0 0 0 2 8 (-148913746987459) false = box12112_15_gram191_left := by decide +kernel

private def box12112_15_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram191_run0 0 0 2 8 (-148913746987459) true).map Grid.toRows)
private def box12112_15_gram191_right : Option (Grid 12) := box12112_15_gram191_rightRows.map Grid.ofRows
private theorem box12112_15_gram191_right_eq : splitChild? row12112Orientation.signs box12112_15_gram191_run0 0 0 2 8 (-148913746987459) true = box12112_15_gram191_right := by decide +kernel

private def box12112_15_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram191_left.bind (run row12112Orientation.signs 17 0x63212130329861988296819681939183869293629271928672857283918386328132))).map Grid.toRows)
private def box12112_15_gram192_run0 : Option (Grid 12) := box12112_15_gram192_run0Rows.map Grid.ofRows
private theorem box12112_15_gram192_run0_eq : (box12112_15_gram191_left.bind (run row12112Orientation.signs 17 0x63212130329861988296819681939183869293629271928672857283918386328132)) = box12112_15_gram192_run0 := by decide +kernel

private theorem box12112_15_gram192_run : box12112_15_gram191_left.bind (run row12112Orientation.signs 17 0x63212130329861988296819681939183869293629271928672857283918386328132) = box12112_15_gram192_run0 :=
  box12112_15_gram192_run0_eq

def box12112_15_gram192 : Tree 12 := .close 17 0x63212130329861988296819681939183869293629271928672857283918386328132
private theorem box12112_15_gram192_checked : box12112_15_gram192.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram191_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram192_run (by decide +kernel)

private def box12112_15_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram191_right.bind (run row12112Orientation.signs 7 0x9071713270327283918386528132))).map Grid.toRows)
private def box12112_15_gram193_run0 : Option (Grid 12) := box12112_15_gram193_run0Rows.map Grid.ofRows
private theorem box12112_15_gram193_run0_eq : (box12112_15_gram191_right.bind (run row12112Orientation.signs 7 0x9071713270327283918386528132)) = box12112_15_gram193_run0 := by decide +kernel

private theorem box12112_15_gram193_run : box12112_15_gram191_right.bind (run row12112Orientation.signs 7 0x9071713270327283918386528132) = box12112_15_gram193_run0 :=
  box12112_15_gram193_run0_eq

private def box12112_15_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram193_run0 0 0 2 3 (42702968968066) false).map Grid.toRows)
private def box12112_15_gram193_left : Option (Grid 12) := box12112_15_gram193_leftRows.map Grid.ofRows
private theorem box12112_15_gram193_left_eq : splitChild? row12112Orientation.signs box12112_15_gram193_run0 0 0 2 3 (42702968968066) false = box12112_15_gram193_left := by decide +kernel

private def box12112_15_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram193_run0 0 0 2 3 (42702968968066) true).map Grid.toRows)
private def box12112_15_gram193_right : Option (Grid 12) := box12112_15_gram193_rightRows.map Grid.ofRows
private theorem box12112_15_gram193_right_eq : splitChild? row12112Orientation.signs box12112_15_gram193_run0 0 0 2 3 (42702968968066) true = box12112_15_gram193_right := by decide +kernel

private def box12112_15_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram193_left.bind (run row12112Orientation.signs 18 0x71b6b1a5b563b372b172653271325132b276a19476837283918353829362863261322130))).map Grid.toRows)
private def box12112_15_gram194_run0 : Option (Grid 12) := box12112_15_gram194_run0Rows.map Grid.ofRows
private theorem box12112_15_gram194_run0_eq : (box12112_15_gram193_left.bind (run row12112Orientation.signs 18 0x71b6b1a5b563b372b172653271325132b276a19476837283918353829362863261322130)) = box12112_15_gram194_run0 := by decide +kernel

private theorem box12112_15_gram194_run : box12112_15_gram193_left.bind (run row12112Orientation.signs 18 0x71b6b1a5b563b372b172653271325132b276a19476837283918353829362863261322130) = box12112_15_gram194_run0 :=
  box12112_15_gram194_run0_eq

def box12112_15_gram194 : Tree 12 := .close 18 0x71b6b1a5b563b372b172653271325132b276a19476837283918353829362863261322130
private theorem box12112_15_gram194_checked : box12112_15_gram194.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram193_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram194_run (by decide +kernel)

private def box12112_15_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram193_right.bind (run row12112Orientation.signs 17 0x84918461869081206198829681969286918390628152863281326132603292712130))).map Grid.toRows)
private def box12112_15_gram195_run0 : Option (Grid 12) := box12112_15_gram195_run0Rows.map Grid.ofRows
private theorem box12112_15_gram195_run0_eq : (box12112_15_gram193_right.bind (run row12112Orientation.signs 17 0x84918461869081206198829681969286918390628152863281326132603292712130)) = box12112_15_gram195_run0 := by decide +kernel

private theorem box12112_15_gram195_run : box12112_15_gram193_right.bind (run row12112Orientation.signs 17 0x84918461869081206198829681969286918390628152863281326132603292712130) = box12112_15_gram195_run0 :=
  box12112_15_gram195_run0_eq

def box12112_15_gram195 : Tree 12 := .close 17 0x84918461869081206198829681969286918390628152863281326132603292712130
private theorem box12112_15_gram195_checked : box12112_15_gram195.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram193_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram195_run (by decide +kernel)

def box12112_15_gram193 : Tree 12 := .split 7 0x9071713270327283918386528132 2 3 (42702968968066) box12112_15_gram194 box12112_15_gram195
private theorem box12112_15_gram193_checked : box12112_15_gram193.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram191_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram193_run box12112_15_gram193_left_eq box12112_15_gram193_right_eq box12112_15_gram194_checked box12112_15_gram195_checked

def box12112_15_gram191 : Tree 12 := .split 5 0xb1659362906261326032 2 8 (-148913746987459) box12112_15_gram192 box12112_15_gram193
private theorem box12112_15_gram191_checked : box12112_15_gram191.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram190_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram191_run box12112_15_gram191_left_eq box12112_15_gram191_right_eq box12112_15_gram192_checked box12112_15_gram193_checked

private def box12112_15_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram190_right.bind (run row12112Orientation.signs 6 0xb16593628652653261326032))).map Grid.toRows)
private def box12112_15_gram196_run0 : Option (Grid 12) := box12112_15_gram196_run0Rows.map Grid.ofRows
private theorem box12112_15_gram196_run0_eq : (box12112_15_gram190_right.bind (run row12112Orientation.signs 6 0xb16593628652653261326032)) = box12112_15_gram196_run0 := by decide +kernel

private theorem box12112_15_gram196_run : box12112_15_gram190_right.bind (run row12112Orientation.signs 6 0xb16593628652653261326032) = box12112_15_gram196_run0 :=
  box12112_15_gram196_run0_eq

private def box12112_15_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram196_run0 0 0 2 8 (-148913746987459) false).map Grid.toRows)
private def box12112_15_gram196_left : Option (Grid 12) := box12112_15_gram196_leftRows.map Grid.ofRows
private theorem box12112_15_gram196_left_eq : splitChild? row12112Orientation.signs box12112_15_gram196_run0 0 0 2 8 (-148913746987459) false = box12112_15_gram196_left := by decide +kernel

private def box12112_15_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram196_run0 0 0 2 8 (-148913746987459) true).map Grid.toRows)
private def box12112_15_gram196_right : Option (Grid 12) := box12112_15_gram196_rightRows.map Grid.ofRows
private theorem box12112_15_gram196_right_eq : splitChild? row12112Orientation.signs box12112_15_gram196_run0 0 0 2 8 (-148913746987459) true = box12112_15_gram196_right := by decide +kernel

private def box12112_15_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram196_left.bind (run row12112Orientation.signs 23 0x61946481869064806198869284919271907181967285819391839362906275327132703292719286728386328132))).map Grid.toRows)
private def box12112_15_gram197_run0 : Option (Grid 12) := box12112_15_gram197_run0Rows.map Grid.ofRows
private theorem box12112_15_gram197_run0_eq : (box12112_15_gram196_left.bind (run row12112Orientation.signs 23 0x61946481869064806198869284919271907181967285819391839362906275327132703292719286728386328132)) = box12112_15_gram197_run0 := by decide +kernel

private theorem box12112_15_gram197_run : box12112_15_gram196_left.bind (run row12112Orientation.signs 23 0x61946481869064806198869284919271907181967285819391839362906275327132703292719286728386328132) = box12112_15_gram197_run0 :=
  box12112_15_gram197_run0_eq

def box12112_15_gram197 : Tree 12 := .close 23 0x61946481869064806198869284919271907181967285819391839362906275327132703292719286728386328132
private theorem box12112_15_gram197_checked : box12112_15_gram197.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram196_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram197_run (by decide +kernel)

private def box12112_15_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram196_right.bind (run row12112Orientation.signs 30 0x51bab1a5a152a2b1a152b132a2b1b1a5b563b263b372b132b263b372b263b372b263b372b263b372b263b372b263b3767632a1947683728391838132))).map Grid.toRows)
private def box12112_15_gram198_run0 : Option (Grid 12) := box12112_15_gram198_run0Rows.map Grid.ofRows
private theorem box12112_15_gram198_run0_eq : (box12112_15_gram196_right.bind (run row12112Orientation.signs 30 0x51bab1a5a152a2b1a152b132a2b1b1a5b563b263b372b132b263b372b263b372b263b372b263b372b263b372b263b3767632a1947683728391838132)) = box12112_15_gram198_run0 := by decide +kernel

private theorem box12112_15_gram198_run : box12112_15_gram196_right.bind (run row12112Orientation.signs 30 0x51bab1a5a152a2b1a152b132a2b1b1a5b563b263b372b132b263b372b263b372b263b372b263b372b263b372b263b3767632a1947683728391838132) = box12112_15_gram198_run0 :=
  box12112_15_gram198_run0_eq

def box12112_15_gram198 : Tree 12 := .close 30 0x51bab1a5a152a2b1a152b132a2b1b1a5b563b263b372b132b263b372b263b372b263b372b263b372b263b372b263b3767632a1947683728391838132
private theorem box12112_15_gram198_checked : box12112_15_gram198.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram196_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram198_run (by decide +kernel)

def box12112_15_gram196 : Tree 12 := .split 6 0xb16593628652653261326032 2 8 (-148913746987459) box12112_15_gram197 box12112_15_gram198
private theorem box12112_15_gram196_checked : box12112_15_gram196.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram190_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram196_run box12112_15_gram196_left_eq box12112_15_gram196_right_eq box12112_15_gram197_checked box12112_15_gram198_checked

def box12112_15_gram190 : Tree 12 := .split 16 0x7532713292717285753272857532728575217283726386528632653251322130 3 6 (-20338269811481) box12112_15_gram191 box12112_15_gram196
private theorem box12112_15_gram190_checked : box12112_15_gram190.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram178_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram190_run box12112_15_gram190_left_eq box12112_15_gram190_right_eq box12112_15_gram191_checked box12112_15_gram196_checked

def box12112_15_gram178 : Tree 12 := .split 0 0x0 2 3 (35698171143084) box12112_15_gram179 box12112_15_gram190
private theorem box12112_15_gram178_checked : box12112_15_gram178.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram177_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram178_run box12112_15_gram178_left_eq box12112_15_gram178_right_eq box12112_15_gram179_checked box12112_15_gram190_checked

private def box12112_15_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram177_right.bind (run row12112Orientation.signs 2 0x72638652))).map Grid.toRows)
private def box12112_15_gram199_run0 : Option (Grid 12) := box12112_15_gram199_run0Rows.map Grid.ofRows
private theorem box12112_15_gram199_run0_eq : (box12112_15_gram177_right.bind (run row12112Orientation.signs 2 0x72638652)) = box12112_15_gram199_run0 := by decide +kernel

private theorem box12112_15_gram199_run : box12112_15_gram177_right.bind (run row12112Orientation.signs 2 0x72638652) = box12112_15_gram199_run0 :=
  box12112_15_gram199_run0_eq

private def box12112_15_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram199_run0 0 0 2 3 (35698171143084) false).map Grid.toRows)
private def box12112_15_gram199_left : Option (Grid 12) := box12112_15_gram199_leftRows.map Grid.ofRows
private theorem box12112_15_gram199_left_eq : splitChild? row12112Orientation.signs box12112_15_gram199_run0 0 0 2 3 (35698171143084) false = box12112_15_gram199_left := by decide +kernel

private def box12112_15_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram199_run0 0 0 2 3 (35698171143084) true).map Grid.toRows)
private def box12112_15_gram199_right : Option (Grid 12) := box12112_15_gram199_rightRows.map Grid.ofRows
private theorem box12112_15_gram199_right_eq : splitChild? row12112Orientation.signs box12112_15_gram199_run0 0 0 2 3 (35698171143084) true = box12112_15_gram199_right := by decide +kernel

private def box12112_15_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram199_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5b873b832b532b1325132a7b8b3875386a8b586b3b873b563b2635163b8326532b3875386b832b873b263b372b263b3728132b276b1657683728381638632653261322130))).map Grid.toRows)
private def box12112_15_gram200_run0 : Option (Grid 12) := box12112_15_gram200_run0Rows.map Grid.ofRows
private theorem box12112_15_gram200_run0_eq : (box12112_15_gram199_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5b873b832b532b1325132a7b8b3875386a8b586b3b873b563b2635163b8326532b3875386b832b873b263b372b263b3728132b276b1657683728381638632653261322130)) = box12112_15_gram200_run0 := by decide +kernel

private def box12112_15_gram200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram200_run0.bind (run row12112Orientation.signs 6 0x51baa1b8a187a8b5b873b832))).map Grid.toRows)
private def box12112_15_gram200_run32 : Option (Grid 12) := box12112_15_gram200_run32Rows.map Grid.ofRows
private theorem box12112_15_gram200_run32_eq : (box12112_15_gram200_run0.bind (run row12112Orientation.signs 6 0x51baa1b8a187a8b5b873b832)) = box12112_15_gram200_run32 := by decide +kernel

private theorem box12112_15_gram200_run : box12112_15_gram199_left.bind (run row12112Orientation.signs 38 0x51baa1b8a187a8b5b873b832b532b1325132a7b8b3875386a8b586b3b873b563b2635163b8326532b3875386b832b873b263b372b263b3728132b276b1657683728381638632653261322130) = box12112_15_gram200_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x51baa1b8a187a8b5b873b832b532b1325132a7b8b3875386a8b586b3b873b563b2635163b8326532b3875386b832b873b263b372b263b3728132b276b1657683728381638632653261322130 box12112_15_gram200_run0_eq (box12112_15_gram200_run32_eq)

def box12112_15_gram200 : Tree 12 := .close 38 0x51baa1b8a187a8b5b873b832b532b1325132a7b8b3875386a8b586b3b873b563b2635163b8326532b3875386b832b873b263b372b263b3728132b276b1657683728381638632653261322130
private theorem box12112_15_gram200_checked : box12112_15_gram200.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram199_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram200_run (by decide +kernel)

private def box12112_15_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram199_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b3727132b276b165768372837263816386322130))).map Grid.toRows)
private def box12112_15_gram201_run0 : Option (Grid 12) := box12112_15_gram201_run0Rows.map Grid.ofRows
private theorem box12112_15_gram201_run0_eq : (box12112_15_gram199_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b3727132b276b165768372837263816386322130)) = box12112_15_gram201_run0 := by decide +kernel

private theorem box12112_15_gram201_run : box12112_15_gram199_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b3727132b276b165768372837263816386322130) = box12112_15_gram201_run0 :=
  box12112_15_gram201_run0_eq

private def box12112_15_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram201_run0 0 0 3 6 (-20338269811481) false).map Grid.toRows)
private def box12112_15_gram201_left : Option (Grid 12) := box12112_15_gram201_leftRows.map Grid.ofRows
private theorem box12112_15_gram201_left_eq : splitChild? row12112Orientation.signs box12112_15_gram201_run0 0 0 3 6 (-20338269811481) false = box12112_15_gram201_left := by decide +kernel

private def box12112_15_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram201_run0 0 0 3 6 (-20338269811481) true).map Grid.toRows)
private def box12112_15_gram201_right : Option (Grid 12) := box12112_15_gram201_rightRows.map Grid.ofRows
private theorem box12112_15_gram201_right_eq : splitChild? row12112Orientation.signs box12112_15_gram201_run0 0 0 3 6 (-20338269811481) true = box12112_15_gram201_right := by decide +kernel

private def box12112_15_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram201_left.bind (run row12112Orientation.signs 5 0x6532b132b873b263b372))).map Grid.toRows)
private def box12112_15_gram202_run0 : Option (Grid 12) := box12112_15_gram202_run0Rows.map Grid.ofRows
private theorem box12112_15_gram202_run0_eq : (box12112_15_gram201_left.bind (run row12112Orientation.signs 5 0x6532b132b873b263b372)) = box12112_15_gram202_run0 := by decide +kernel

private theorem box12112_15_gram202_run : box12112_15_gram201_left.bind (run row12112Orientation.signs 5 0x6532b132b873b263b372) = box12112_15_gram202_run0 :=
  box12112_15_gram202_run0_eq

private def box12112_15_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram202_run0 0 0 2 8 (-125781897624852) false).map Grid.toRows)
private def box12112_15_gram202_left : Option (Grid 12) := box12112_15_gram202_leftRows.map Grid.ofRows
private theorem box12112_15_gram202_left_eq : splitChild? row12112Orientation.signs box12112_15_gram202_run0 0 0 2 8 (-125781897624852) false = box12112_15_gram202_left := by decide +kernel

private def box12112_15_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram202_run0 0 0 2 8 (-125781897624852) true).map Grid.toRows)
private def box12112_15_gram202_right : Option (Grid 12) := box12112_15_gram202_rightRows.map Grid.ofRows
private theorem box12112_15_gram202_right_eq : splitChild? row12112Orientation.signs box12112_15_gram202_run0 0 0 2 8 (-125781897624852) true = box12112_15_gram202_right := by decide +kernel

private def box12112_15_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram202_left.bind (run row12112Orientation.signs 21 0xb1a5a1949183b563a182b37293626532513292719286a8b5a2857283b563658253829182b83286328132))).map Grid.toRows)
private def box12112_15_gram203_run0 : Option (Grid 12) := box12112_15_gram203_run0Rows.map Grid.ofRows
private theorem box12112_15_gram203_run0_eq : (box12112_15_gram202_left.bind (run row12112Orientation.signs 21 0xb1a5a1949183b563a182b37293626532513292719286a8b5a2857283b563658253829182b83286328132)) = box12112_15_gram203_run0 := by decide +kernel

private theorem box12112_15_gram203_run : box12112_15_gram202_left.bind (run row12112Orientation.signs 21 0xb1a5a1949183b563a182b37293626532513292719286a8b5a2857283b563658253829182b83286328132) = box12112_15_gram203_run0 :=
  box12112_15_gram203_run0_eq

def box12112_15_gram203 : Tree 12 := .close 21 0xb1a5a1949183b563a182b37293626532513292719286a8b5a2857283b563658253829182b83286328132
private theorem box12112_15_gram203_checked : box12112_15_gram203.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram202_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram203_run (by decide +kernel)

private def box12112_15_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram202_right.bind (run row12112Orientation.signs 15 0xb1a5b563a1826532b1325132b387a8b5a285b56365825382b83286328132))).map Grid.toRows)
private def box12112_15_gram204_run0 : Option (Grid 12) := box12112_15_gram204_run0Rows.map Grid.ofRows
private theorem box12112_15_gram204_run0_eq : (box12112_15_gram202_right.bind (run row12112Orientation.signs 15 0xb1a5b563a1826532b1325132b387a8b5a285b56365825382b83286328132)) = box12112_15_gram204_run0 := by decide +kernel

private theorem box12112_15_gram204_run : box12112_15_gram202_right.bind (run row12112Orientation.signs 15 0xb1a5b563a1826532b1325132b387a8b5a285b56365825382b83286328132) = box12112_15_gram204_run0 :=
  box12112_15_gram204_run0_eq

def box12112_15_gram204 : Tree 12 := .close 15 0xb1a5b563a1826532b1325132b387a8b5a285b56365825382b83286328132
private theorem box12112_15_gram204_checked : box12112_15_gram204.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram202_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram204_run (by decide +kernel)

def box12112_15_gram202 : Tree 12 := .split 5 0x6532b132b873b263b372 2 8 (-125781897624852) box12112_15_gram203 box12112_15_gram204
private theorem box12112_15_gram202_checked : box12112_15_gram202.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram201_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram202_run box12112_15_gram202_left_eq box12112_15_gram202_right_eq box12112_15_gram203_checked box12112_15_gram204_checked

private def box12112_15_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram201_right.bind (run row12112Orientation.signs 26 0x51bab1a5b563b372a1526532b1325132a2b85386a8b5a285b8738673b563b2637263b372b8326532538676b3b263b37286326532))).map Grid.toRows)
private def box12112_15_gram205_run0 : Option (Grid 12) := box12112_15_gram205_run0Rows.map Grid.ofRows
private theorem box12112_15_gram205_run0_eq : (box12112_15_gram201_right.bind (run row12112Orientation.signs 26 0x51bab1a5b563b372a1526532b1325132a2b85386a8b5a285b8738673b563b2637263b372b8326532538676b3b263b37286326532)) = box12112_15_gram205_run0 := by decide +kernel

private theorem box12112_15_gram205_run : box12112_15_gram201_right.bind (run row12112Orientation.signs 26 0x51bab1a5b563b372a1526532b1325132a2b85386a8b5a285b8738673b563b2637263b372b8326532538676b3b263b37286326532) = box12112_15_gram205_run0 :=
  box12112_15_gram205_run0_eq

def box12112_15_gram205 : Tree 12 := .close 26 0x51bab1a5b563b372a1526532b1325132a2b85386a8b5a285b8738673b563b2637263b372b8326532538676b3b263b37286326532
private theorem box12112_15_gram205_checked : box12112_15_gram205.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram201_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram205_run (by decide +kernel)

def box12112_15_gram201 : Tree 12 := .split 17 0xb263b372b263b372b263b372b263b3727132b276b165768372837263816386322130 3 6 (-20338269811481) box12112_15_gram202 box12112_15_gram205
private theorem box12112_15_gram201_checked : box12112_15_gram201.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram199_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram201_run box12112_15_gram201_left_eq box12112_15_gram201_right_eq box12112_15_gram202_checked box12112_15_gram205_checked

def box12112_15_gram199 : Tree 12 := .split 2 0x72638652 2 3 (35698171143084) box12112_15_gram200 box12112_15_gram201
private theorem box12112_15_gram199_checked : box12112_15_gram199.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram177_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram199_run box12112_15_gram199_left_eq box12112_15_gram199_right_eq box12112_15_gram200_checked box12112_15_gram201_checked

def box12112_15_gram177 : Tree 12 := .split 4 0x5163516265326132 2 8 (-137347822306155) box12112_15_gram178 box12112_15_gram199
theorem box12112_15_gram177_checked : box12112_15_gram177.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram176_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram177_run box12112_15_gram177_left_eq box12112_15_gram177_right_eq box12112_15_gram178_checked box12112_15_gram199_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
