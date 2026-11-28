module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.Bounds

/-! # Gram checks for row 30328 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_16_gram219_run : box30328_16_gram201_right.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram201_right :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram201_right

private def box30328_16_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram201_right 0 0 0 5 (183840956603773) false).map Grid.toRows)
private def box30328_16_gram219_left : Option (Grid 12) := box30328_16_gram219_leftRows.map Grid.ofRows
private theorem box30328_16_gram219_left_eq : splitChild? row30328Orientation.signs box30328_16_gram201_right 0 0 0 5 (183840956603773) false = box30328_16_gram219_left := by decide +kernel

private def box30328_16_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram201_right 0 0 0 5 (183840956603773) true).map Grid.toRows)
private def box30328_16_gram219_right : Option (Grid 12) := box30328_16_gram219_rightRows.map Grid.ofRows
private theorem box30328_16_gram219_right_eq : splitChild? row30328Orientation.signs box30328_16_gram201_right 0 0 0 5 (183840956603773) true = box30328_16_gram219_right := by decide +kernel

private def box30328_16_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram219_left.bind (run row30328Orientation.signs 10 0x72a0a07272a0a051712072b571a5a152b2512150))).map Grid.toRows)
private def box30328_16_gram220_run0 : Option (Grid 12) := box30328_16_gram220_run0Rows.map Grid.ofRows
private theorem box30328_16_gram220_run0_eq : (box30328_16_gram219_left.bind (run row30328Orientation.signs 10 0x72a0a07272a0a051712072b571a5a152b2512150)) = box30328_16_gram220_run0 := by decide +kernel

private theorem box30328_16_gram220_run : box30328_16_gram219_left.bind (run row30328Orientation.signs 10 0x72a0a07272a0a051712072b571a5a152b2512150) = box30328_16_gram220_run0 :=
  box30328_16_gram220_run0_eq

private def box30328_16_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram220_run0 0 0 0 7 (45318166141760) false).map Grid.toRows)
private def box30328_16_gram220_left : Option (Grid 12) := box30328_16_gram220_leftRows.map Grid.ofRows
private theorem box30328_16_gram220_left_eq : splitChild? row30328Orientation.signs box30328_16_gram220_run0 0 0 0 7 (45318166141760) false = box30328_16_gram220_left := by decide +kernel

private def box30328_16_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram220_run0 0 0 0 7 (45318166141760) true).map Grid.toRows)
private def box30328_16_gram220_right : Option (Grid 12) := box30328_16_gram220_rightRows.map Grid.ofRows
private theorem box30328_16_gram220_right_eq : splitChild? row30328Orientation.signs box30328_16_gram220_run0 0 0 0 7 (45318166141760) true = box30328_16_gram220_right := by decide +kernel

private def box30328_16_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram220_left.bind (run row30328Orientation.signs 17 0x2170725071507520721072b571a5a172b2717120721072b571a5a172b27172a07120))).map Grid.toRows)
private def box30328_16_gram221_run0 : Option (Grid 12) := box30328_16_gram221_run0Rows.map Grid.ofRows
private theorem box30328_16_gram221_run0_eq : (box30328_16_gram220_left.bind (run row30328Orientation.signs 17 0x2170725071507520721072b571a5a172b2717120721072b571a5a172b27172a07120)) = box30328_16_gram221_run0 := by decide +kernel

private theorem box30328_16_gram221_run : box30328_16_gram220_left.bind (run row30328Orientation.signs 17 0x2170725071507520721072b571a5a172b2717120721072b571a5a172b27172a07120) = box30328_16_gram221_run0 :=
  box30328_16_gram221_run0_eq

def box30328_16_gram221 : Tree 12 := .close 17 0x2170725071507520721072b571a5a172b2717120721072b571a5a172b27172a07120
private theorem box30328_16_gram221_checked : box30328_16_gram221.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram220_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram221_run (by decide +kernel)

private theorem box30328_16_gram222_run : box30328_16_gram220_right.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram220_right :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram220_right

private def box30328_16_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram220_right 0 0 5 7 (-142113432226200) false).map Grid.toRows)
private def box30328_16_gram222_left : Option (Grid 12) := box30328_16_gram222_leftRows.map Grid.ofRows
private theorem box30328_16_gram222_left_eq : splitChild? row30328Orientation.signs box30328_16_gram220_right 0 0 5 7 (-142113432226200) false = box30328_16_gram222_left := by decide +kernel

private def box30328_16_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram220_right 0 0 5 7 (-142113432226200) true).map Grid.toRows)
private def box30328_16_gram222_right : Option (Grid 12) := box30328_16_gram222_rightRows.map Grid.ofRows
private theorem box30328_16_gram222_right_eq : splitChild? row30328Orientation.signs box30328_16_gram220_right 0 0 5 7 (-142113432226200) true = box30328_16_gram222_right := by decide +kernel

private def box30328_16_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram222_left.bind (run row30328Orientation.signs 32 0x6583865365726372537276b053a072a032a0a37070a2a0726072b052b271b071a051a1b071b072a0ba70a270b170217072b571a5a072b052b271b071a051a1b071b02170721072b571a5a172a072b052b271b071a0517210a1b771a5b0a5a051712072b5a1b5b2a5ba755370))).map Grid.toRows)
private def box30328_16_gram223_run0 : Option (Grid 12) := box30328_16_gram223_run0Rows.map Grid.ofRows
private theorem box30328_16_gram223_run0_eq : (box30328_16_gram222_left.bind (run row30328Orientation.signs 32 0x6583865365726372537276b053a072a032a0a37070a2a0726072b052b271b071a051a1b071b072a0ba70a270b170217072b571a5a072b052b271b071a051a1b071b02170721072b571a5a172a072b052b271b071a0517210a1b771a5b0a5a051712072b5a1b5b2a5ba755370)) = box30328_16_gram223_run0 := by decide +kernel

private def box30328_16_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram223_run0.bind (run row30328Orientation.signs 22 0x6583865365726372537276b053a072a032a0a37070a2a0726072b052b271b071a051a1b071b072a0ba70a270))).map Grid.toRows)
private def box30328_16_gram223_run32 : Option (Grid 12) := box30328_16_gram223_run32Rows.map Grid.ofRows
private theorem box30328_16_gram223_run32_eq : (box30328_16_gram223_run0.bind (run row30328Orientation.signs 22 0x6583865365726372537276b053a072a032a0a37070a2a0726072b052b271b071a051a1b071b072a0ba70a270)) = box30328_16_gram223_run32 := by decide +kernel

private theorem box30328_16_gram223_run : box30328_16_gram222_left.bind (run row30328Orientation.signs 54 0x6583865365726372537276b053a072a032a0a37070a2a0726072b052b271b071a051a1b071b072a0ba70a270b170217072b571a5a072b052b271b071a051a1b071b02170721072b571a5a172a072b052b271b071a0517210a1b771a5b0a5a051712072b5a1b5b2a5ba755370) = box30328_16_gram223_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x6583865365726372537276b053a072a032a0a37070a2a0726072b052b271b071a051a1b071b072a0ba70a270b170217072b571a5a072b052b271b071a051a1b071b02170721072b571a5a172a072b052b271b071a0517210a1b771a5b0a5a051712072b5a1b5b2a5ba755370 box30328_16_gram223_run0_eq (box30328_16_gram223_run32_eq)

def box30328_16_gram223 : Tree 12 := .close 54 0x6583865365726372537276b053a072a032a0a37070a2a0726072b052b271b071a051a1b071b072a0ba70a270b170217072b571a5a072b052b271b071a051a1b071b02170721072b571a5a172a072b052b271b071a0517210a1b771a5b0a5a051712072b5a1b5b2a5ba755370
private theorem box30328_16_gram223_checked : box30328_16_gram223.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram222_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram223_run (by decide +kernel)

private def box30328_16_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram222_right.bind (run row30328Orientation.signs 12 0x21707250715072b571a5a1b7b2a77120721072b571a5ba75))).map Grid.toRows)
private def box30328_16_gram224_run0 : Option (Grid 12) := box30328_16_gram224_run0Rows.map Grid.ofRows
private theorem box30328_16_gram224_run0_eq : (box30328_16_gram222_right.bind (run row30328Orientation.signs 12 0x21707250715072b571a5a1b7b2a77120721072b571a5ba75)) = box30328_16_gram224_run0 := by decide +kernel

private theorem box30328_16_gram224_run : box30328_16_gram222_right.bind (run row30328Orientation.signs 12 0x21707250715072b571a5a1b7b2a77120721072b571a5ba75) = box30328_16_gram224_run0 :=
  box30328_16_gram224_run0_eq

def box30328_16_gram224 : Tree 12 := .close 12 0x21707250715072b571a5a1b7b2a77120721072b571a5ba75
private theorem box30328_16_gram224_checked : box30328_16_gram224.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram222_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram224_run (by decide +kernel)

def box30328_16_gram222 : Tree 12 := .split 0 0x0 5 7 (-142113432226200) box30328_16_gram223 box30328_16_gram224
private theorem box30328_16_gram222_checked : box30328_16_gram222.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram220_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram222_run box30328_16_gram222_left_eq box30328_16_gram222_right_eq box30328_16_gram223_checked box30328_16_gram224_checked

def box30328_16_gram220 : Tree 12 := .split 10 0x72a0a07272a0a051712072b571a5a152b2512150 0 7 (45318166141760) box30328_16_gram221 box30328_16_gram222
private theorem box30328_16_gram220_checked : box30328_16_gram220.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram219_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram220_run box30328_16_gram220_left_eq box30328_16_gram220_right_eq box30328_16_gram221_checked box30328_16_gram222_checked

private def box30328_16_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram219_right.bind (run row30328Orientation.signs 4 0x6120a152b2512150))).map Grid.toRows)
private def box30328_16_gram225_run0 : Option (Grid 12) := box30328_16_gram225_run0Rows.map Grid.ofRows
private theorem box30328_16_gram225_run0_eq : (box30328_16_gram219_right.bind (run row30328Orientation.signs 4 0x6120a152b2512150)) = box30328_16_gram225_run0 := by decide +kernel

private theorem box30328_16_gram225_run : box30328_16_gram219_right.bind (run row30328Orientation.signs 4 0x6120a152b2512150) = box30328_16_gram225_run0 :=
  box30328_16_gram225_run0_eq

private def box30328_16_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram225_run0 0 0 0 7 (45318166141760) false).map Grid.toRows)
private def box30328_16_gram225_left : Option (Grid 12) := box30328_16_gram225_leftRows.map Grid.ofRows
private theorem box30328_16_gram225_left_eq : splitChild? row30328Orientation.signs box30328_16_gram225_run0 0 0 0 7 (45318166141760) false = box30328_16_gram225_left := by decide +kernel

private def box30328_16_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram225_run0 0 0 0 7 (45318166141760) true).map Grid.toRows)
private def box30328_16_gram225_right : Option (Grid 12) := box30328_16_gram225_rightRows.map Grid.ofRows
private theorem box30328_16_gram225_right_eq : splitChild? row30328Orientation.signs box30328_16_gram225_run0 0 0 0 7 (45318166141760) true = box30328_16_gram225_right := by decide +kernel

private theorem box30328_16_gram226_run : box30328_16_gram225_left.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram225_left :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram225_left

private def box30328_16_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram225_left 0 0 5 7 (-142113432226200) false).map Grid.toRows)
private def box30328_16_gram226_left : Option (Grid 12) := box30328_16_gram226_leftRows.map Grid.ofRows
private theorem box30328_16_gram226_left_eq : splitChild? row30328Orientation.signs box30328_16_gram225_left 0 0 5 7 (-142113432226200) false = box30328_16_gram226_left := by decide +kernel

private def box30328_16_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram225_left 0 0 5 7 (-142113432226200) true).map Grid.toRows)
private def box30328_16_gram226_right : Option (Grid 12) := box30328_16_gram226_rightRows.map Grid.ofRows
private theorem box30328_16_gram226_right_eq : splitChild? row30328Orientation.signs box30328_16_gram225_left 0 0 5 7 (-142113432226200) true = box30328_16_gram226_right := by decide +kernel

private def box30328_16_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram226_left.bind (run row30328Orientation.signs 32 0x61a9a672a17291726172a2b172b1b2717251a1b071b0a670b170217097a692a672b571a5a672a0726072b052b271b071a051a1b071b072a02170712072b571a5a072b052b071b251a051a1b02170712072b571a5a072a152b052b071b251a05172a02170712072b571a5b0a5a1b2a072b2a1a051217072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_16_gram227_run0 : Option (Grid 12) := box30328_16_gram227_run0Rows.map Grid.ofRows
private theorem box30328_16_gram227_run0_eq : (box30328_16_gram226_left.bind (run row30328Orientation.signs 32 0x61a9a672a17291726172a2b172b1b2717251a1b071b0a670b170217097a692a672b571a5a672a0726072b052b271b071a051a1b071b072a02170712072b571a5a072b052b071b251a051a1b02170712072b571a5a072a152b052b071b251a05172a02170712072b571a5b0a5a1b2a072b2a1a051217072b5a1b5b2a571a5ba75)) = box30328_16_gram227_run0 := by decide +kernel

private def box30328_16_gram227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram227_run0.bind (run row30328Orientation.signs 32 0x61a9a672a17291726172a2b172b1b2717251a1b071b0a670b170217097a692a672b571a5a672a0726072b052b271b071a051a1b071b072a02170712072b571a5))).map Grid.toRows)
private def box30328_16_gram227_run32 : Option (Grid 12) := box30328_16_gram227_run32Rows.map Grid.ofRows
private theorem box30328_16_gram227_run32_eq : (box30328_16_gram227_run0.bind (run row30328Orientation.signs 32 0x61a9a672a17291726172a2b172b1b2717251a1b071b0a670b170217097a692a672b571a5a672a0726072b052b271b071a051a1b071b072a02170712072b571a5)) = box30328_16_gram227_run32 := by decide +kernel

private theorem box30328_16_gram227_run : box30328_16_gram226_left.bind (run row30328Orientation.signs 64 0x61a9a672a17291726172a2b172b1b2717251a1b071b0a670b170217097a692a672b571a5a672a0726072b052b271b071a051a1b071b072a02170712072b571a5a072b052b071b251a051a1b02170712072b571a5a072a152b052b071b251a05172a02170712072b571a5b0a5a1b2a072b2a1a051217072b5a1b5b2a571a5ba75) = box30328_16_gram227_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x61a9a672a17291726172a2b172b1b2717251a1b071b0a670b170217097a692a672b571a5a672a0726072b052b271b071a051a1b071b072a02170712072b571a5a072b052b071b251a051a1b02170712072b571a5a072a152b052b071b251a05172a02170712072b571a5b0a5a1b2a072b2a1a051217072b5a1b5b2a571a5ba75 box30328_16_gram227_run0_eq (box30328_16_gram227_run32_eq)

def box30328_16_gram227 : Tree 12 := .close 64 0x61a9a672a17291726172a2b172b1b2717251a1b071b0a670b170217097a692a672b571a5a672a0726072b052b271b071a051a1b071b072a02170712072b571a5a072b052b071b251a051a1b02170712072b571a5a072a152b052b071b251a05172a02170712072b571a5b0a5a1b2a072b2a1a051217072b5a1b5b2a571a5ba75
private theorem box30328_16_gram227_checked : box30328_16_gram227.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram226_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram227_run (by decide +kernel)

private def box30328_16_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram226_right.bind (run row30328Orientation.signs 16 0x5021217072507150712072b571a5a152b251217071a5a1522170712072b571a5))).map Grid.toRows)
private def box30328_16_gram228_run0 : Option (Grid 12) := box30328_16_gram228_run0Rows.map Grid.ofRows
private theorem box30328_16_gram228_run0_eq : (box30328_16_gram226_right.bind (run row30328Orientation.signs 16 0x5021217072507150712072b571a5a152b251217071a5a1522170712072b571a5)) = box30328_16_gram228_run0 := by decide +kernel

private theorem box30328_16_gram228_run : box30328_16_gram226_right.bind (run row30328Orientation.signs 16 0x5021217072507150712072b571a5a152b251217071a5a1522170712072b571a5) = box30328_16_gram228_run0 :=
  box30328_16_gram228_run0_eq

def box30328_16_gram228 : Tree 12 := .close 16 0x5021217072507150712072b571a5a152b251217071a5a1522170712072b571a5
private theorem box30328_16_gram228_checked : box30328_16_gram228.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram226_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram228_run (by decide +kernel)

def box30328_16_gram226 : Tree 12 := .split 0 0x0 5 7 (-142113432226200) box30328_16_gram227 box30328_16_gram228
private theorem box30328_16_gram226_checked : box30328_16_gram226.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram225_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram226_run box30328_16_gram226_left_eq box30328_16_gram226_right_eq box30328_16_gram227_checked box30328_16_gram228_checked

private theorem box30328_16_gram229_run : box30328_16_gram225_right.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram225_right :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram225_right

private def box30328_16_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram225_right 0 0 5 7 (-142113432226200) false).map Grid.toRows)
private def box30328_16_gram229_left : Option (Grid 12) := box30328_16_gram229_leftRows.map Grid.ofRows
private theorem box30328_16_gram229_left_eq : splitChild? row30328Orientation.signs box30328_16_gram225_right 0 0 5 7 (-142113432226200) false = box30328_16_gram229_left := by decide +kernel

private def box30328_16_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram225_right 0 0 5 7 (-142113432226200) true).map Grid.toRows)
private def box30328_16_gram229_right : Option (Grid 12) := box30328_16_gram229_rightRows.map Grid.ofRows
private theorem box30328_16_gram229_right_eq : splitChild? row30328Orientation.signs box30328_16_gram225_right 0 0 5 7 (-142113432226200) true = box30328_16_gram229_right := by decide +kernel

private def box30328_16_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram229_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_16_gram230_run0 : Option (Grid 12) := box30328_16_gram230_run0Rows.map Grid.ofRows
private theorem box30328_16_gram230_run0_eq : (box30328_16_gram229_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_16_gram230_run0 := by decide +kernel

private theorem box30328_16_gram230_run : box30328_16_gram229_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_16_gram230_run0 :=
  box30328_16_gram230_run0_eq

private def box30328_16_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram230_run0 0 0 0 5 (195384522475607) false).map Grid.toRows)
private def box30328_16_gram230_left : Option (Grid 12) := box30328_16_gram230_leftRows.map Grid.ofRows
private theorem box30328_16_gram230_left_eq : splitChild? row30328Orientation.signs box30328_16_gram230_run0 0 0 0 5 (195384522475607) false = box30328_16_gram230_left := by decide +kernel

private def box30328_16_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram230_run0 0 0 0 5 (195384522475607) true).map Grid.toRows)
private def box30328_16_gram230_right : Option (Grid 12) := box30328_16_gram230_rightRows.map Grid.ofRows
private theorem box30328_16_gram230_right_eq : splitChild? row30328Orientation.signs box30328_16_gram230_run0 0 0 0 5 (195384522475607) true = box30328_16_gram230_right := by decide +kernel

private def box30328_16_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram230_left.bind (run row30328Orientation.signs 32 0x631061a963b831b7b1a58653a6726572a1729172607271b072a0a6706370b310531063b831b792a6a2b5b1a5b05286b1b271b071a051ba21a1b071b072a0a670b31097a6b1a5a6726372a17261723172a0726072b052b271b071a051327021707120721072b5b1a571a5a172b2717120721072b571a5b0a5a1b2b2512150))).map Grid.toRows)
private def box30328_16_gram231_run0 : Option (Grid 12) := box30328_16_gram231_run0Rows.map Grid.ofRows
private theorem box30328_16_gram231_run0_eq : (box30328_16_gram230_left.bind (run row30328Orientation.signs 32 0x631061a963b831b7b1a58653a6726572a1729172607271b072a0a6706370b310531063b831b792a6a2b5b1a5b05286b1b271b071a051ba21a1b071b072a0a670b31097a6b1a5a6726372a17261723172a0726072b052b271b071a051327021707120721072b5b1a571a5a172b2717120721072b571a5b0a5a1b2b2512150)) = box30328_16_gram231_run0 := by decide +kernel

private def box30328_16_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram231_run0.bind (run row30328Orientation.signs 31 0x631061a963b831b7b1a58653a6726572a1729172607271b072a0a6706370b310531063b831b792a6a2b5b1a5b05286b1b271b071a051ba21a1b071b072a0))).map Grid.toRows)
private def box30328_16_gram231_run32 : Option (Grid 12) := box30328_16_gram231_run32Rows.map Grid.ofRows
private theorem box30328_16_gram231_run32_eq : (box30328_16_gram231_run0.bind (run row30328Orientation.signs 31 0x631061a963b831b7b1a58653a6726572a1729172607271b072a0a6706370b310531063b831b792a6a2b5b1a5b05286b1b271b071a051ba21a1b071b072a0)) = box30328_16_gram231_run32 := by decide +kernel

private theorem box30328_16_gram231_run : box30328_16_gram230_left.bind (run row30328Orientation.signs 63 0x631061a963b831b7b1a58653a6726572a1729172607271b072a0a6706370b310531063b831b792a6a2b5b1a5b05286b1b271b071a051ba21a1b071b072a0a670b31097a6b1a5a6726372a17261723172a0726072b052b271b071a051327021707120721072b5b1a571a5a172b2717120721072b571a5b0a5a1b2b2512150) = box30328_16_gram231_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x631061a963b831b7b1a58653a6726572a1729172607271b072a0a6706370b310531063b831b792a6a2b5b1a5b05286b1b271b071a051ba21a1b071b072a0a670b31097a6b1a5a6726372a17261723172a0726072b052b271b071a051327021707120721072b5b1a571a5a172b2717120721072b571a5b0a5a1b2b2512150 box30328_16_gram231_run0_eq (box30328_16_gram231_run32_eq)

def box30328_16_gram231 : Tree 12 := .close 63 0x631061a963b831b7b1a58653a6726572a1729172607271b072a0a6706370b310531063b831b792a6a2b5b1a5b05286b1b271b071a051ba21a1b071b072a0a670b31097a6b1a5a6726372a17261723172a0726072b052b271b071a051327021707120721072b5b1a571a5a172b2717120721072b571a5b0a5a1b2b2512150
private theorem box30328_16_gram231_checked : box30328_16_gram231.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram230_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram231_run (by decide +kernel)

private def box30328_16_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram230_right.bind (run row30328Orientation.signs 32 0x97a280a2a0726072b052a832b271b071a05171b082a072a0327082b692a6a2b5b1a586738073a853a672a372a172a072b052b271a051ba2171b072a0a67063703270531063b8a8b731b7a2b5b1a5876586736572a172a0726072b052b271b071a051ba2171b072a063706520b31063b8a2b5b1a587656572a1723172a0726072b052b271b071a051ba2171b072a032706520b310a2b5b1a58673a1723172a0726072b052b271b071a051ba21a1b071b072a063703270a2b5b1a5a0726072b052b271b071a051ba21a1b071b072a0a2b5b1a58765a172a072b052b271b071a051ba21a1b071b072a0a2b5b1a56372a172a072b052b271b071a051ba21a1b071b072a0a2b5b1a5b071a051ba21a1b071b0a072b052b271b071a051a1b0327065207120721072b571a5a172a0726072b052b271b071a0517120721072b571a5b0a5a152b2512150))).map Grid.toRows)
private def box30328_16_gram232_run0 : Option (Grid 12) := box30328_16_gram232_run0Rows.map Grid.ofRows
private theorem box30328_16_gram232_run0_eq : (box30328_16_gram230_right.bind (run row30328Orientation.signs 32 0x97a280a2a0726072b052a832b271b071a05171b082a072a0327082b692a6a2b5b1a586738073a853a672a372a172a072b052b271a051ba2171b072a0a67063703270531063b8a8b731b7a2b5b1a5876586736572a172a0726072b052b271b071a051ba2171b072a063706520b31063b8a2b5b1a587656572a1723172a0726072b052b271b071a051ba2171b072a032706520b310a2b5b1a58673a1723172a0726072b052b271b071a051ba21a1b071b072a063703270a2b5b1a5a0726072b052b271b071a051ba21a1b071b072a0a2b5b1a58765a172a072b052b271b071a051ba21a1b071b072a0a2b5b1a56372a172a072b052b271b071a051ba21a1b071b072a0a2b5b1a5b071a051ba21a1b071b0a072b052b271b071a051a1b0327065207120721072b571a5a172a0726072b052b271b071a0517120721072b571a5b0a5a152b2512150)) = box30328_16_gram232_run0 := by decide +kernel

private def box30328_16_gram232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram232_run0.bind (run row30328Orientation.signs 32 0x97a280a2a0726072b052a832b271b071a05171b082a072a0327082b692a6a2b5b1a586738073a853a672a372a172a072b052b271a051ba2171b072a0a67063703270531063b8a8b731b7a2b5b1a5876586736572a172a0726072b052b271b071a051ba2171b072a063706520b31063b8a2b5b1a587656572a1723172a0726072b052b271b071a051ba2171b072a032706520b310a2b5b1a58673a1723172a0726072b052b271b071a051ba21a1b071b072a063703270a2b5b1a5a0726072b052b271b071a051ba21a1b071b072a0a2b5b1a58765a172a072b052b271b071a051ba21a1b071b072a0a2b5b1a56372a172a072b052b271b071a051ba21a1b071b072a0a2b5b1a5))).map Grid.toRows)
private def box30328_16_gram232_run32 : Option (Grid 12) := box30328_16_gram232_run32Rows.map Grid.ofRows
private theorem box30328_16_gram232_run32_eq : (box30328_16_gram232_run0.bind (run row30328Orientation.signs 32 0x97a280a2a0726072b052a832b271b071a05171b082a072a0327082b692a6a2b5b1a586738073a853a672a372a172a072b052b271a051ba2171b072a0a67063703270531063b8a8b731b7a2b5b1a5876586736572a172a0726072b052b271b071a051ba2171b072a063706520b31063b8a2b5b1a587656572a1723172a0726072b052b271b071a051ba2171b072a032706520b310a2b5b1a58673a1723172a0726072b052b271b071a051ba21a1b071b072a063703270a2b5b1a5a0726072b052b271b071a051ba21a1b071b072a0a2b5b1a58765a172a072b052b271b071a051ba21a1b071b072a0a2b5b1a56372a172a072b052b271b071a051ba21a1b071b072a0a2b5b1a5)) = box30328_16_gram232_run32 := by decide +kernel

private def box30328_16_gram232_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram232_run32.bind (run row30328Orientation.signs 32 0x97a280a2a0726072b052a832b271b071a05171b082a072a0327082b692a6a2b5b1a586738073a853a672a372a172a072b052b271a051ba2171b072a0a67063703270531063b8a8b731b7a2b5b1a5876586736572a172a0726072b052b271b071a051ba2171b072a063706520b31063b8a2b5b1a587656572a1723172a0726072b052b271b071a051ba2171b072a032706520b310a2b5b1a58673a1723172a0726072b052b271b071a051ba21a1b071b072a063703270a2b5b1a5a0726072b052b271b071a051))).map Grid.toRows)
private def box30328_16_gram232_run64 : Option (Grid 12) := box30328_16_gram232_run64Rows.map Grid.ofRows
private theorem box30328_16_gram232_run64_eq : (box30328_16_gram232_run32.bind (run row30328Orientation.signs 32 0x97a280a2a0726072b052a832b271b071a05171b082a072a0327082b692a6a2b5b1a586738073a853a672a372a172a072b052b271a051ba2171b072a0a67063703270531063b8a8b731b7a2b5b1a5876586736572a172a0726072b052b271b071a051ba2171b072a063706520b31063b8a2b5b1a587656572a1723172a0726072b052b271b071a051ba2171b072a032706520b310a2b5b1a58673a1723172a0726072b052b271b071a051ba21a1b071b072a063703270a2b5b1a5a0726072b052b271b071a051)) = box30328_16_gram232_run64 := by decide +kernel

private def box30328_16_gram232_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram232_run64.bind (run row30328Orientation.signs 32 0x97a280a2a0726072b052a832b271b071a05171b082a072a0327082b692a6a2b5b1a586738073a853a672a372a172a072b052b271a051ba2171b072a0a67063703270531063b8a8b731b7a2b5b1a5876586736572a172a0726072b052b271b071a051ba2171b072a063706520b31063b8a2b5b1a587656572a1723172a0726072b052b271b071))).map Grid.toRows)
private def box30328_16_gram232_run96 : Option (Grid 12) := box30328_16_gram232_run96Rows.map Grid.ofRows
private theorem box30328_16_gram232_run96_eq : (box30328_16_gram232_run64.bind (run row30328Orientation.signs 32 0x97a280a2a0726072b052a832b271b071a05171b082a072a0327082b692a6a2b5b1a586738073a853a672a372a172a072b052b271a051ba2171b072a0a67063703270531063b8a8b731b7a2b5b1a5876586736572a172a0726072b052b271b071a051ba2171b072a063706520b31063b8a2b5b1a587656572a1723172a0726072b052b271b071)) = box30328_16_gram232_run96 := by decide +kernel

private def box30328_16_gram232_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram232_run96.bind (run row30328Orientation.signs 32 0x97a280a2a0726072b052a832b271b071a05171b082a072a0327082b692a6a2b5b1a586738073a853a672a372a172a072b052b271a051ba2171b072a0a67063703270531063b8))).map Grid.toRows)
private def box30328_16_gram232_run128 : Option (Grid 12) := box30328_16_gram232_run128Rows.map Grid.ofRows
private theorem box30328_16_gram232_run128_eq : (box30328_16_gram232_run96.bind (run row30328Orientation.signs 32 0x97a280a2a0726072b052a832b271b071a05171b082a072a0327082b692a6a2b5b1a586738073a853a672a372a172a072b052b271a051ba2171b072a0a67063703270531063b8)) = box30328_16_gram232_run128 := by decide +kernel

private def box30328_16_gram232_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram232_run128.bind (run row30328Orientation.signs 3 0x97a280a2a072))).map Grid.toRows)
private def box30328_16_gram232_run160 : Option (Grid 12) := box30328_16_gram232_run160Rows.map Grid.ofRows
private theorem box30328_16_gram232_run160_eq : (box30328_16_gram232_run128.bind (run row30328Orientation.signs 3 0x97a280a2a072)) = box30328_16_gram232_run160 := by decide +kernel

private theorem box30328_16_gram232_run : box30328_16_gram230_right.bind (run row30328Orientation.signs 163 0x97a280a2a0726072b052a832b271b071a05171b082a072a0327082b692a6a2b5b1a586738073a853a672a372a172a072b052b271a051ba2171b072a0a67063703270531063b8a8b731b7a2b5b1a5876586736572a172a0726072b052b271b071a051ba2171b072a063706520b31063b8a2b5b1a587656572a1723172a0726072b052b271b071a051ba2171b072a032706520b310a2b5b1a58673a1723172a0726072b052b271b071a051ba21a1b071b072a063703270a2b5b1a5a0726072b052b271b071a051ba21a1b071b072a0a2b5b1a58765a172a072b052b271b071a051ba21a1b071b072a0a2b5b1a56372a172a072b052b271b071a051ba21a1b071b072a0a2b5b1a5b071a051ba21a1b071b0a072b052b271b071a051a1b0327065207120721072b571a5a172a0726072b052b271b071a0517120721072b571a5b0a5a152b2512150) = box30328_16_gram232_run160 :=
  run_from_eq row30328Orientation.signs 32 131 0x97a280a2a0726072b052a832b271b071a05171b082a072a0327082b692a6a2b5b1a586738073a853a672a372a172a072b052b271a051ba2171b072a0a67063703270531063b8a8b731b7a2b5b1a5876586736572a172a0726072b052b271b071a051ba2171b072a063706520b31063b8a2b5b1a587656572a1723172a0726072b052b271b071a051ba2171b072a032706520b310a2b5b1a58673a1723172a0726072b052b271b071a051ba21a1b071b072a063703270a2b5b1a5a0726072b052b271b071a051ba21a1b071b072a0a2b5b1a58765a172a072b052b271b071a051ba21a1b071b072a0a2b5b1a56372a172a072b052b271b071a051ba21a1b071b072a0a2b5b1a5b071a051ba21a1b071b0a072b052b271b071a051a1b0327065207120721072b571a5a172a0726072b052b271b071a0517120721072b571a5b0a5a152b2512150 box30328_16_gram232_run0_eq (run_from_eq row30328Orientation.signs 32 99 0x97a280a2a0726072b052a832b271b071a05171b082a072a0327082b692a6a2b5b1a586738073a853a672a372a172a072b052b271a051ba2171b072a0a67063703270531063b8a8b731b7a2b5b1a5876586736572a172a0726072b052b271b071a051ba2171b072a063706520b31063b8a2b5b1a587656572a1723172a0726072b052b271b071a051ba2171b072a032706520b310a2b5b1a58673a1723172a0726072b052b271b071a051ba21a1b071b072a063703270a2b5b1a5a0726072b052b271b071a051ba21a1b071b072a0a2b5b1a58765a172a072b052b271b071a051ba21a1b071b072a0a2b5b1a56372a172a072b052b271b071a051ba21a1b071b072a0a2b5b1a5 box30328_16_gram232_run32_eq (run_from_eq row30328Orientation.signs 32 67 0x97a280a2a0726072b052a832b271b071a05171b082a072a0327082b692a6a2b5b1a586738073a853a672a372a172a072b052b271a051ba2171b072a0a67063703270531063b8a8b731b7a2b5b1a5876586736572a172a0726072b052b271b071a051ba2171b072a063706520b31063b8a2b5b1a587656572a1723172a0726072b052b271b071a051ba2171b072a032706520b310a2b5b1a58673a1723172a0726072b052b271b071a051ba21a1b071b072a063703270a2b5b1a5a0726072b052b271b071a051 box30328_16_gram232_run64_eq (run_from_eq row30328Orientation.signs 32 35 0x97a280a2a0726072b052a832b271b071a05171b082a072a0327082b692a6a2b5b1a586738073a853a672a372a172a072b052b271a051ba2171b072a0a67063703270531063b8a8b731b7a2b5b1a5876586736572a172a0726072b052b271b071a051ba2171b072a063706520b31063b8a2b5b1a587656572a1723172a0726072b052b271b071 box30328_16_gram232_run96_eq (run_from_eq row30328Orientation.signs 32 3 0x97a280a2a0726072b052a832b271b071a05171b082a072a0327082b692a6a2b5b1a586738073a853a672a372a172a072b052b271a051ba2171b072a0a67063703270531063b8 box30328_16_gram232_run128_eq (box30328_16_gram232_run160_eq)))))

private def box30328_16_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram232_run160 0 0 0 7 (56861732013594) false).map Grid.toRows)
private def box30328_16_gram232_left : Option (Grid 12) := box30328_16_gram232_leftRows.map Grid.ofRows
private theorem box30328_16_gram232_left_eq : splitChild? row30328Orientation.signs box30328_16_gram232_run160 0 0 0 7 (56861732013594) false = box30328_16_gram232_left := by decide +kernel

private def box30328_16_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram232_run160 0 0 0 7 (56861732013594) true).map Grid.toRows)
private def box30328_16_gram232_right : Option (Grid 12) := box30328_16_gram232_rightRows.map Grid.ofRows
private theorem box30328_16_gram232_right_eq : splitChild? row30328Orientation.signs box30328_16_gram232_run160 0 0 0 7 (56861732013594) true = box30328_16_gram232_right := by decide +kernel

private def box30328_16_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram232_left.bind (run row30328Orientation.signs 9 0x61a9a672a1729172617271b072a0a6702170))).map Grid.toRows)
private def box30328_16_gram233_run0 : Option (Grid 12) := box30328_16_gram233_run0Rows.map Grid.ofRows
private theorem box30328_16_gram233_run0_eq : (box30328_16_gram232_left.bind (run row30328Orientation.signs 9 0x61a9a672a1729172617271b072a0a6702170)) = box30328_16_gram233_run0 := by decide +kernel

private theorem box30328_16_gram233_run : box30328_16_gram232_left.bind (run row30328Orientation.signs 9 0x61a9a672a1729172617271b072a0a6702170) = box30328_16_gram233_run0 :=
  box30328_16_gram233_run0_eq

def box30328_16_gram233 : Tree 12 := .close 9 0x61a9a672a1729172617271b072a0a6702170
private theorem box30328_16_gram233_checked : box30328_16_gram233.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram232_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram233_run (by decide +kernel)

private def box30328_16_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram232_right.bind (run row30328Orientation.signs 9 0x9184987291728172873282a072a032708730))).map Grid.toRows)
private def box30328_16_gram234_run0 : Option (Grid 12) := box30328_16_gram234_run0Rows.map Grid.ofRows
private theorem box30328_16_gram234_run0_eq : (box30328_16_gram232_right.bind (run row30328Orientation.signs 9 0x9184987291728172873282a072a032708730)) = box30328_16_gram234_run0 := by decide +kernel

private theorem box30328_16_gram234_run : box30328_16_gram232_right.bind (run row30328Orientation.signs 9 0x9184987291728172873282a072a032708730) = box30328_16_gram234_run0 :=
  box30328_16_gram234_run0_eq

def box30328_16_gram234 : Tree 12 := .close 9 0x9184987291728172873282a072a032708730
private theorem box30328_16_gram234_checked : box30328_16_gram234.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram232_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram234_run (by decide +kernel)

def box30328_16_gram232 : Tree 12 := .split 163 0x97a280a2a0726072b052a832b271b071a05171b082a072a0327082b692a6a2b5b1a586738073a853a672a372a172a072b052b271a051ba2171b072a0a67063703270531063b8a8b731b7a2b5b1a5876586736572a172a0726072b052b271b071a051ba2171b072a063706520b31063b8a2b5b1a587656572a1723172a0726072b052b271b071a051ba2171b072a032706520b310a2b5b1a58673a1723172a0726072b052b271b071a051ba21a1b071b072a063703270a2b5b1a5a0726072b052b271b071a051ba21a1b071b072a0a2b5b1a58765a172a072b052b271b071a051ba21a1b071b072a0a2b5b1a56372a172a072b052b271b071a051ba21a1b071b072a0a2b5b1a5b071a051ba21a1b071b0a072b052b271b071a051a1b0327065207120721072b571a5a172a0726072b052b271b071a0517120721072b571a5b0a5a152b2512150 0 7 (56861732013594) box30328_16_gram233 box30328_16_gram234
private theorem box30328_16_gram232_checked : box30328_16_gram232.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram230_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram232_run box30328_16_gram232_left_eq box30328_16_gram232_right_eq box30328_16_gram233_checked box30328_16_gram234_checked

def box30328_16_gram230 : Tree 12 := .split 1 0xba75 0 5 (195384522475607) box30328_16_gram231 box30328_16_gram232
private theorem box30328_16_gram230_checked : box30328_16_gram230.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram229_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram230_run box30328_16_gram230_left_eq box30328_16_gram230_right_eq box30328_16_gram231_checked box30328_16_gram232_checked

private def box30328_16_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram229_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_16_gram235_run0 : Option (Grid 12) := box30328_16_gram235_run0Rows.map Grid.ofRows
private theorem box30328_16_gram235_run0_eq : (box30328_16_gram229_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_16_gram235_run0 := by decide +kernel

private theorem box30328_16_gram235_run : box30328_16_gram229_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_16_gram235_run0 :=
  box30328_16_gram235_run0_eq

private def box30328_16_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram235_run0 0 0 0 5 (195384522475607) false).map Grid.toRows)
private def box30328_16_gram235_left : Option (Grid 12) := box30328_16_gram235_leftRows.map Grid.ofRows
private theorem box30328_16_gram235_left_eq : splitChild? row30328Orientation.signs box30328_16_gram235_run0 0 0 0 5 (195384522475607) false = box30328_16_gram235_left := by decide +kernel

private def box30328_16_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram235_run0 0 0 0 5 (195384522475607) true).map Grid.toRows)
private def box30328_16_gram235_right : Option (Grid 12) := box30328_16_gram235_rightRows.map Grid.ofRows
private theorem box30328_16_gram235_right_eq : splitChild? row30328Orientation.signs box30328_16_gram235_run0 0 0 0 5 (195384522475607) true = box30328_16_gram235_right := by decide +kernel

private def box30328_16_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram235_left.bind (run row30328Orientation.signs 21 0xb075b052b271b071217071507210b1a571a5a175a17272a0712072b5a0b571a5b0a5a152b251a0512150))).map Grid.toRows)
private def box30328_16_gram236_run0 : Option (Grid 12) := box30328_16_gram236_run0Rows.map Grid.ofRows
private theorem box30328_16_gram236_run0_eq : (box30328_16_gram235_left.bind (run row30328Orientation.signs 21 0xb075b052b271b071217071507210b1a571a5a175a17272a0712072b5a0b571a5b0a5a152b251a0512150)) = box30328_16_gram236_run0 := by decide +kernel

private theorem box30328_16_gram236_run : box30328_16_gram235_left.bind (run row30328Orientation.signs 21 0xb075b052b271b071217071507210b1a571a5a175a17272a0712072b5a0b571a5b0a5a152b251a0512150) = box30328_16_gram236_run0 :=
  box30328_16_gram236_run0_eq

def box30328_16_gram236 : Tree 12 := .close 21 0xb075b052b271b071217071507210b1a571a5a175a17272a0712072b5a0b571a5b0a5a152b251a0512150
private theorem box30328_16_gram236_checked : box30328_16_gram236.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram235_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram236_run (by decide +kernel)

private def box30328_16_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram235_right.bind (run row30328Orientation.signs 32 0x807387a280a2a892a87298729271a051984171b082a072a0a8708170873081949184807397a280a2a17291728172a0728752b052b271a051a82171b082a072a08730a8b781b782b680b692a6876581948673807397a2a6726572a1729172b052b271a05171b072a0637063b88765867397a26572a172a0726072b052b271b071a05171b072a063702170b31092a6a2b572b5b1a5b275a1758765a672657263723172a0726072b052b271b071a051327065207120721072b5b1a571a5a175a172b2717251712072b571a5b0a5a1526052b2512150))).map Grid.toRows)
private def box30328_16_gram237_run0 : Option (Grid 12) := box30328_16_gram237_run0Rows.map Grid.ofRows
private theorem box30328_16_gram237_run0_eq : (box30328_16_gram235_right.bind (run row30328Orientation.signs 32 0x807387a280a2a892a87298729271a051984171b082a072a0a8708170873081949184807397a280a2a17291728172a0728752b052b271a051a82171b082a072a08730a8b781b782b680b692a6876581948673807397a2a6726572a1729172b052b271a05171b072a0637063b88765867397a26572a172a0726072b052b271b071a05171b072a063702170b31092a6a2b572b5b1a5b275a1758765a672657263723172a0726072b052b271b071a051327065207120721072b5b1a571a5a175a172b2717251712072b571a5b0a5a1526052b2512150)) = box30328_16_gram237_run0 := by decide +kernel

private def box30328_16_gram237_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram237_run0.bind (run row30328Orientation.signs 32 0x807387a280a2a892a87298729271a051984171b082a072a0a8708170873081949184807397a280a2a17291728172a0728752b052b271a051a82171b082a072a08730a8b781b782b680b692a6876581948673807397a2a6726572a1729172b052b271a05171b072a0637063b88765867397a26572a172a0726072b052b271b071a05171b072a063702170b31092a6a2b572b5b1a5))).map Grid.toRows)
private def box30328_16_gram237_run32 : Option (Grid 12) := box30328_16_gram237_run32Rows.map Grid.ofRows
private theorem box30328_16_gram237_run32_eq : (box30328_16_gram237_run0.bind (run row30328Orientation.signs 32 0x807387a280a2a892a87298729271a051984171b082a072a0a8708170873081949184807397a280a2a17291728172a0728752b052b271a051a82171b082a072a08730a8b781b782b680b692a6876581948673807397a2a6726572a1729172b052b271a05171b072a0637063b88765867397a26572a172a0726072b052b271b071a05171b072a063702170b31092a6a2b572b5b1a5)) = box30328_16_gram237_run32 := by decide +kernel

private def box30328_16_gram237_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram237_run32.bind (run row30328Orientation.signs 32 0x807387a280a2a892a87298729271a051984171b082a072a0a8708170873081949184807397a280a2a17291728172a0728752b052b271a051a82171b082a072a08730a8b781b782b680b692a68765819486738073))).map Grid.toRows)
private def box30328_16_gram237_run64 : Option (Grid 12) := box30328_16_gram237_run64Rows.map Grid.ofRows
private theorem box30328_16_gram237_run64_eq : (box30328_16_gram237_run32.bind (run row30328Orientation.signs 32 0x807387a280a2a892a87298729271a051984171b082a072a0a8708170873081949184807397a280a2a17291728172a0728752b052b271a051a82171b082a072a08730a8b781b782b680b692a68765819486738073)) = box30328_16_gram237_run64 := by decide +kernel

private def box30328_16_gram237_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram237_run64.bind (run row30328Orientation.signs 10 0x807387a280a2a892a87298729271a051984171b0))).map Grid.toRows)
private def box30328_16_gram237_run96 : Option (Grid 12) := box30328_16_gram237_run96Rows.map Grid.ofRows
private theorem box30328_16_gram237_run96_eq : (box30328_16_gram237_run64.bind (run row30328Orientation.signs 10 0x807387a280a2a892a87298729271a051984171b0)) = box30328_16_gram237_run96 := by decide +kernel

private theorem box30328_16_gram237_run : box30328_16_gram235_right.bind (run row30328Orientation.signs 106 0x807387a280a2a892a87298729271a051984171b082a072a0a8708170873081949184807397a280a2a17291728172a0728752b052b271a051a82171b082a072a08730a8b781b782b680b692a6876581948673807397a2a6726572a1729172b052b271a05171b072a0637063b88765867397a26572a172a0726072b052b271b071a05171b072a063702170b31092a6a2b572b5b1a5b275a1758765a672657263723172a0726072b052b271b071a051327065207120721072b5b1a571a5a175a172b2717251712072b571a5b0a5a1526052b2512150) = box30328_16_gram237_run96 :=
  run_from_eq row30328Orientation.signs 32 74 0x807387a280a2a892a87298729271a051984171b082a072a0a8708170873081949184807397a280a2a17291728172a0728752b052b271a051a82171b082a072a08730a8b781b782b680b692a6876581948673807397a2a6726572a1729172b052b271a05171b072a0637063b88765867397a26572a172a0726072b052b271b071a05171b072a063702170b31092a6a2b572b5b1a5b275a1758765a672657263723172a0726072b052b271b071a051327065207120721072b5b1a571a5a175a172b2717251712072b571a5b0a5a1526052b2512150 box30328_16_gram237_run0_eq (run_from_eq row30328Orientation.signs 32 42 0x807387a280a2a892a87298729271a051984171b082a072a0a8708170873081949184807397a280a2a17291728172a0728752b052b271a051a82171b082a072a08730a8b781b782b680b692a6876581948673807397a2a6726572a1729172b052b271a05171b072a0637063b88765867397a26572a172a0726072b052b271b071a05171b072a063702170b31092a6a2b572b5b1a5 box30328_16_gram237_run32_eq (run_from_eq row30328Orientation.signs 32 10 0x807387a280a2a892a87298729271a051984171b082a072a0a8708170873081949184807397a280a2a17291728172a0728752b052b271a051a82171b082a072a08730a8b781b782b680b692a68765819486738073 box30328_16_gram237_run64_eq (box30328_16_gram237_run96_eq)))

def box30328_16_gram237 : Tree 12 := .close 106 0x807387a280a2a892a87298729271a051984171b082a072a0a8708170873081949184807397a280a2a17291728172a0728752b052b271a051a82171b082a072a08730a8b781b782b680b692a6876581948673807397a2a6726572a1729172b052b271a05171b072a0637063b88765867397a26572a172a0726072b052b271b071a05171b072a063702170b31092a6a2b572b5b1a5b275a1758765a672657263723172a0726072b052b271b071a051327065207120721072b5b1a571a5a175a172b2717251712072b571a5b0a5a1526052b2512150
private theorem box30328_16_gram237_checked : box30328_16_gram237.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram235_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram237_run (by decide +kernel)

def box30328_16_gram235 : Tree 12 := .split 1 0xba75 0 5 (195384522475607) box30328_16_gram236 box30328_16_gram237
private theorem box30328_16_gram235_checked : box30328_16_gram235.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram229_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram235_run box30328_16_gram235_left_eq box30328_16_gram235_right_eq box30328_16_gram236_checked box30328_16_gram237_checked

def box30328_16_gram229 : Tree 12 := .split 0 0x0 5 7 (-142113432226200) box30328_16_gram230 box30328_16_gram235
private theorem box30328_16_gram229_checked : box30328_16_gram229.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram225_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram229_run box30328_16_gram229_left_eq box30328_16_gram229_right_eq box30328_16_gram230_checked box30328_16_gram235_checked

def box30328_16_gram225 : Tree 12 := .split 4 0x6120a152b2512150 0 7 (45318166141760) box30328_16_gram226 box30328_16_gram229
private theorem box30328_16_gram225_checked : box30328_16_gram225.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram219_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram225_run box30328_16_gram225_left_eq box30328_16_gram225_right_eq box30328_16_gram226_checked box30328_16_gram229_checked

def box30328_16_gram219 : Tree 12 := .split 0 0x0 0 5 (183840956603773) box30328_16_gram220 box30328_16_gram225
theorem box30328_16_gram219_checked : box30328_16_gram219.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram201_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram219_run box30328_16_gram219_left_eq box30328_16_gram219_right_eq box30328_16_gram220_checked box30328_16_gram225_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
