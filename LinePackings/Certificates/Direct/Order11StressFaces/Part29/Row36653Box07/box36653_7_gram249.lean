module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box07.Bounds

/-! # Gram checks for row 36653 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_7_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram227_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_7_gram249_run0 : Option (Grid 11) := box36653_7_gram249_run0Rows.map Grid.ofRows
private theorem box36653_7_gram249_run0_eq : (box36653_7_gram227_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_7_gram249_run0 := by decide +kernel

private theorem box36653_7_gram249_run : box36653_7_gram227_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_7_gram249_run0 :=
  box36653_7_gram249_run0_eq

private def box36653_7_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram249_run0 0 0 5 8 (-45600282120600) false).map Grid.toRows)
private def box36653_7_gram249_left : Option (Grid 11) := box36653_7_gram249_leftRows.map Grid.ofRows
private theorem box36653_7_gram249_left_eq : splitChild? row36653Orientation.signs box36653_7_gram249_run0 0 0 5 8 (-45600282120600) false = box36653_7_gram249_left := by decide +kernel

private def box36653_7_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram249_run0 0 0 5 8 (-45600282120600) true).map Grid.toRows)
private def box36653_7_gram249_right : Option (Grid 11) := box36653_7_gram249_rightRows.map Grid.ofRows
private theorem box36653_7_gram249_right_eq : splitChild? row36653Orientation.signs box36653_7_gram249_run0 0 0 5 8 (-45600282120600) true = box36653_7_gram249_right := by decide +kernel

private theorem box36653_7_gram250_run : box36653_7_gram249_left.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram249_left :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram249_left

private def box36653_7_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram249_left 0 0 0 8 (45600282120599) false).map Grid.toRows)
private def box36653_7_gram250_left : Option (Grid 11) := box36653_7_gram250_leftRows.map Grid.ofRows
private theorem box36653_7_gram250_left_eq : splitChild? row36653Orientation.signs box36653_7_gram249_left 0 0 0 8 (45600282120599) false = box36653_7_gram250_left := by decide +kernel

private def box36653_7_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram249_left 0 0 0 8 (45600282120599) true).map Grid.toRows)
private def box36653_7_gram250_right : Option (Grid 11) := box36653_7_gram250_rightRows.map Grid.ofRows
private theorem box36653_7_gram250_right_eq : splitChild? row36653Orientation.signs box36653_7_gram249_left 0 0 0 8 (45600282120599) true = box36653_7_gram250_right := by decide +kernel

private theorem box36653_7_gram251_run : box36653_7_gram250_left.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram250_left :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram250_left

private def box36653_7_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram250_left 0 0 0 5 (172313925735362) false).map Grid.toRows)
private def box36653_7_gram251_left : Option (Grid 11) := box36653_7_gram251_leftRows.map Grid.ofRows
private theorem box36653_7_gram251_left_eq : splitChild? row36653Orientation.signs box36653_7_gram250_left 0 0 0 5 (172313925735362) false = box36653_7_gram251_left := by decide +kernel

private def box36653_7_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram250_left 0 0 0 5 (172313925735362) true).map Grid.toRows)
private def box36653_7_gram251_right : Option (Grid 11) := box36653_7_gram251_rightRows.map Grid.ofRows
private theorem box36653_7_gram251_right_eq : splitChild? row36653Orientation.signs box36653_7_gram250_left 0 0 0 5 (172313925735362) true = box36653_7_gram251_right := by decide +kernel

private def box36653_7_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram251_left.bind (run row36653Orientation.signs 8 0xa365a685652060854051652054a1a180a0856085a052605265205310a285608565823180825081502150))).map Grid.toRows)
private def box36653_7_gram252_run0 : Option (Grid 11) := box36653_7_gram252_run0Rows.map Grid.ofRows
private theorem box36653_7_gram252_run0_eq : (box36653_7_gram251_left.bind (run row36653Orientation.signs 8 0xa365a685652060854051652054a1a180a0856085a052605265205310a285608565823180825081502150)) = box36653_7_gram252_run0 := by decide +kernel

private def box36653_7_gram252_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram252_run0.bind (run row36653Orientation.signs 8 0xa365a685652060854051652054a1a180a0856085a05260526520))).map Grid.toRows)
private def box36653_7_gram252_run8 : Option (Grid 11) := box36653_7_gram252_run8Rows.map Grid.ofRows
private theorem box36653_7_gram252_run8_eq : (box36653_7_gram252_run0.bind (run row36653Orientation.signs 8 0xa365a685652060854051652054a1a180a0856085a05260526520)) = box36653_7_gram252_run8 := by decide +kernel

private def box36653_7_gram252_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram252_run8.bind (run row36653Orientation.signs 5 0xa365a685652060854051))).map Grid.toRows)
private def box36653_7_gram252_run16 : Option (Grid 11) := box36653_7_gram252_run16Rows.map Grid.ofRows
private theorem box36653_7_gram252_run16_eq : (box36653_7_gram252_run8.bind (run row36653Orientation.signs 5 0xa365a685652060854051)) = box36653_7_gram252_run16 := by decide +kernel

private theorem box36653_7_gram252_run : box36653_7_gram251_left.bind (run row36653Orientation.signs 21 0xa365a685652060854051652054a1a180a0856085a052605265205310a285608565823180825081502150) = box36653_7_gram252_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0xa365a685652060854051652054a1a180a0856085a052605265205310a285608565823180825081502150 box36653_7_gram252_run0_eq (run_from_eq row36653Orientation.signs 8 5 0xa365a685652060854051652054a1a180a0856085a05260526520 box36653_7_gram252_run8_eq (box36653_7_gram252_run16_eq))

private def box36653_7_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram252_run16 0 0 0 8 (20257553397646) false).map Grid.toRows)
private def box36653_7_gram252_left : Option (Grid 11) := box36653_7_gram252_leftRows.map Grid.ofRows
private theorem box36653_7_gram252_left_eq : splitChild? row36653Orientation.signs box36653_7_gram252_run16 0 0 0 8 (20257553397646) false = box36653_7_gram252_left := by decide +kernel

private def box36653_7_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram252_run16 0 0 0 8 (20257553397646) true).map Grid.toRows)
private def box36653_7_gram252_right : Option (Grid 11) := box36653_7_gram252_rightRows.map Grid.ofRows
private theorem box36653_7_gram252_right_eq : splitChild? row36653Orientation.signs box36653_7_gram252_run16 0 0 0 8 (20257553397646) true = box36653_7_gram252_right := by decide +kernel

private def box36653_7_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram252_left.bind (run row36653Orientation.signs 8 0x806460524051648054806450652060a4a083605254a14051a68065805480a180))).map Grid.toRows)
private def box36653_7_gram253_run0 : Option (Grid 11) := box36653_7_gram253_run0Rows.map Grid.ofRows
private theorem box36653_7_gram253_run0_eq : (box36653_7_gram252_left.bind (run row36653Orientation.signs 8 0x806460524051648054806450652060a4a083605254a14051a68065805480a180)) = box36653_7_gram253_run0 := by decide +kernel

private def box36653_7_gram253_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram253_run0.bind (run row36653Orientation.signs 8 0x806460524051648054806450652060a4))).map Grid.toRows)
private def box36653_7_gram253_run8 : Option (Grid 11) := box36653_7_gram253_run8Rows.map Grid.ofRows
private theorem box36653_7_gram253_run8_eq : (box36653_7_gram253_run0.bind (run row36653Orientation.signs 8 0x806460524051648054806450652060a4)) = box36653_7_gram253_run8 := by decide +kernel

private theorem box36653_7_gram253_run : box36653_7_gram252_left.bind (run row36653Orientation.signs 16 0x806460524051648054806450652060a4a083605254a14051a68065805480a180) = box36653_7_gram253_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x806460524051648054806450652060a4a083605254a14051a68065805480a180 box36653_7_gram253_run0_eq (box36653_7_gram253_run8_eq)

def box36653_7_gram253 : Tree 11 := .close 16 0x806460524051648054806450652060a4a083605254a14051a68065805480a180
private theorem box36653_7_gram253_checked : box36653_7_gram253.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram252_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram253_run (by decide +kernel)

private def box36653_7_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram252_right.bind (run row36653Orientation.signs 8 0x42104286408660846052405164a0a6805480a085a08340515480))).map Grid.toRows)
private def box36653_7_gram254_run0 : Option (Grid 11) := box36653_7_gram254_run0Rows.map Grid.ofRows
private theorem box36653_7_gram254_run0_eq : (box36653_7_gram252_right.bind (run row36653Orientation.signs 8 0x42104286408660846052405164a0a6805480a085a08340515480)) = box36653_7_gram254_run0 := by decide +kernel

private def box36653_7_gram254_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram254_run0.bind (run row36653Orientation.signs 5 0x42104286408660846052))).map Grid.toRows)
private def box36653_7_gram254_run8 : Option (Grid 11) := box36653_7_gram254_run8Rows.map Grid.ofRows
private theorem box36653_7_gram254_run8_eq : (box36653_7_gram254_run0.bind (run row36653Orientation.signs 5 0x42104286408660846052)) = box36653_7_gram254_run8 := by decide +kernel

private theorem box36653_7_gram254_run : box36653_7_gram252_right.bind (run row36653Orientation.signs 13 0x42104286408660846052405164a0a6805480a085a08340515480) = box36653_7_gram254_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x42104286408660846052405164a0a6805480a085a08340515480 box36653_7_gram254_run0_eq (box36653_7_gram254_run8_eq)

def box36653_7_gram254 : Tree 11 := .close 13 0x42104286408660846052405164a0a6805480a085a08340515480
private theorem box36653_7_gram254_checked : box36653_7_gram254.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram252_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram254_run (by decide +kernel)

def box36653_7_gram252 : Tree 11 := .split 21 0xa365a685652060854051652054a1a180a0856085a052605265205310a285608565823180825081502150 0 8 (20257553397646) box36653_7_gram253 box36653_7_gram254
private theorem box36653_7_gram252_checked : box36653_7_gram252.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram251_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram252_run box36653_7_gram252_left_eq box36653_7_gram252_right_eq box36653_7_gram253_checked box36653_7_gram254_checked

private def box36653_7_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram251_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_7_gram255_run0 : Option (Grid 11) := box36653_7_gram255_run0Rows.map Grid.ofRows
private theorem box36653_7_gram255_run0_eq : (box36653_7_gram251_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_7_gram255_run0 := by decide +kernel

private theorem box36653_7_gram255_run : box36653_7_gram251_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_7_gram255_run0 :=
  box36653_7_gram255_run0_eq

private def box36653_7_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram255_run0 0 0 0 8 (20257553397646) false).map Grid.toRows)
private def box36653_7_gram255_left : Option (Grid 11) := box36653_7_gram255_leftRows.map Grid.ofRows
private theorem box36653_7_gram255_left_eq : splitChild? row36653Orientation.signs box36653_7_gram255_run0 0 0 0 8 (20257553397646) false = box36653_7_gram255_left := by decide +kernel

private def box36653_7_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram255_run0 0 0 0 8 (20257553397646) true).map Grid.toRows)
private def box36653_7_gram255_right : Option (Grid 11) := box36653_7_gram255_rightRows.map Grid.ofRows
private theorem box36653_7_gram255_right_eq : splitChild? row36653Orientation.signs box36653_7_gram255_run0 0 0 0 8 (20257553397646) true = box36653_7_gram255_right := by decide +kernel

private def box36653_7_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram255_left.bind (run row36653Orientation.signs 8 0x5410408660846052405164a054806520a685a085a0526052405154806520a2856083405154808250))).map Grid.toRows)
private def box36653_7_gram256_run0 : Option (Grid 11) := box36653_7_gram256_run0Rows.map Grid.ofRows
private theorem box36653_7_gram256_run0_eq : (box36653_7_gram255_left.bind (run row36653Orientation.signs 8 0x5410408660846052405164a054806520a685a085a0526052405154806520a2856083405154808250)) = box36653_7_gram256_run0 := by decide +kernel

private def box36653_7_gram256_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram256_run0.bind (run row36653Orientation.signs 8 0x5410408660846052405164a054806520a685a085a0526052))).map Grid.toRows)
private def box36653_7_gram256_run8 : Option (Grid 11) := box36653_7_gram256_run8Rows.map Grid.ofRows
private theorem box36653_7_gram256_run8_eq : (box36653_7_gram256_run0.bind (run row36653Orientation.signs 8 0x5410408660846052405164a054806520a685a085a0526052)) = box36653_7_gram256_run8 := by decide +kernel

private def box36653_7_gram256_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram256_run8.bind (run row36653Orientation.signs 4 0x5410408660846052))).map Grid.toRows)
private def box36653_7_gram256_run16 : Option (Grid 11) := box36653_7_gram256_run16Rows.map Grid.ofRows
private theorem box36653_7_gram256_run16_eq : (box36653_7_gram256_run8.bind (run row36653Orientation.signs 4 0x5410408660846052)) = box36653_7_gram256_run16 := by decide +kernel

private theorem box36653_7_gram256_run : box36653_7_gram255_left.bind (run row36653Orientation.signs 20 0x5410408660846052405164a054806520a685a085a0526052405154806520a2856083405154808250) = box36653_7_gram256_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x5410408660846052405164a054806520a685a085a0526052405154806520a2856083405154808250 box36653_7_gram256_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x5410408660846052405164a054806520a685a085a0526052 box36653_7_gram256_run8_eq (box36653_7_gram256_run16_eq))

def box36653_7_gram256 : Tree 11 := .close 20 0x5410408660846052405164a054806520a685a085a0526052405154806520a2856083405154808250
private theorem box36653_7_gram256_checked : box36653_7_gram256.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram255_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram256_run (by decide +kernel)

private def box36653_7_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram255_right.bind (run row36653Orientation.signs 4 0x5310408131808150))).map Grid.toRows)
private def box36653_7_gram257_run0 : Option (Grid 11) := box36653_7_gram257_run0Rows.map Grid.ofRows
private theorem box36653_7_gram257_run0_eq : (box36653_7_gram255_right.bind (run row36653Orientation.signs 4 0x5310408131808150)) = box36653_7_gram257_run0 := by decide +kernel

private theorem box36653_7_gram257_run : box36653_7_gram255_right.bind (run row36653Orientation.signs 4 0x5310408131808150) = box36653_7_gram257_run0 :=
  box36653_7_gram257_run0_eq

private def box36653_7_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram257_run0 0 0 5 8 (-70943010843553) false).map Grid.toRows)
private def box36653_7_gram257_left : Option (Grid 11) := box36653_7_gram257_leftRows.map Grid.ofRows
private theorem box36653_7_gram257_left_eq : splitChild? row36653Orientation.signs box36653_7_gram257_run0 0 0 5 8 (-70943010843553) false = box36653_7_gram257_left := by decide +kernel

private def box36653_7_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram257_run0 0 0 5 8 (-70943010843553) true).map Grid.toRows)
private def box36653_7_gram257_right : Option (Grid 11) := box36653_7_gram257_rightRows.map Grid.ofRows
private theorem box36653_7_gram257_right_eq : splitChild? row36653Orientation.signs box36653_7_gram257_run0 0 0 5 8 (-70943010843553) true = box36653_7_gram257_right := by decide +kernel

private def box36653_7_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram257_left.bind (run row36653Orientation.signs 8 0x618464a0a083a680a085a365a0526052a685a28565828250))).map Grid.toRows)
private def box36653_7_gram258_run0 : Option (Grid 11) := box36653_7_gram258_run0Rows.map Grid.ofRows
private theorem box36653_7_gram258_run0_eq : (box36653_7_gram257_left.bind (run row36653Orientation.signs 8 0x618464a0a083a680a085a365a0526052a685a28565828250)) = box36653_7_gram258_run0 := by decide +kernel

private def box36653_7_gram258_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram258_run0.bind (run row36653Orientation.signs 4 0x618464a0a083a680))).map Grid.toRows)
private def box36653_7_gram258_run8 : Option (Grid 11) := box36653_7_gram258_run8Rows.map Grid.ofRows
private theorem box36653_7_gram258_run8_eq : (box36653_7_gram258_run0.bind (run row36653Orientation.signs 4 0x618464a0a083a680)) = box36653_7_gram258_run8 := by decide +kernel

private theorem box36653_7_gram258_run : box36653_7_gram257_left.bind (run row36653Orientation.signs 12 0x618464a0a083a680a085a365a0526052a685a28565828250) = box36653_7_gram258_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x618464a0a083a680a085a365a0526052a685a28565828250 box36653_7_gram258_run0_eq (box36653_7_gram258_run8_eq)

private def box36653_7_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram258_run8 0 0 0 5 (184985290096838) false).map Grid.toRows)
private def box36653_7_gram258_left : Option (Grid 11) := box36653_7_gram258_leftRows.map Grid.ofRows
private theorem box36653_7_gram258_left_eq : splitChild? row36653Orientation.signs box36653_7_gram258_run8 0 0 0 5 (184985290096838) false = box36653_7_gram258_left := by decide +kernel

private def box36653_7_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram258_run8 0 0 0 5 (184985290096838) true).map Grid.toRows)
private def box36653_7_gram258_right : Option (Grid 11) := box36653_7_gram258_rightRows.map Grid.ofRows
private theorem box36653_7_gram258_right_eq : splitChild? row36653Orientation.signs box36653_7_gram258_run8 0 0 0 5 (184985290096838) true = box36653_7_gram258_right := by decide +kernel

private def box36653_7_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram258_left.bind (run row36653Orientation.signs 8 0x63216120321060a4618440515480318081502150))).map Grid.toRows)
private def box36653_7_gram259_run0 : Option (Grid 11) := box36653_7_gram259_run0Rows.map Grid.ofRows
private theorem box36653_7_gram259_run0_eq : (box36653_7_gram258_left.bind (run row36653Orientation.signs 8 0x63216120321060a4618440515480318081502150)) = box36653_7_gram259_run0 := by decide +kernel

private def box36653_7_gram259_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram259_run0.bind (run row36653Orientation.signs 2 0x63216120))).map Grid.toRows)
private def box36653_7_gram259_run8 : Option (Grid 11) := box36653_7_gram259_run8Rows.map Grid.ofRows
private theorem box36653_7_gram259_run8_eq : (box36653_7_gram259_run0.bind (run row36653Orientation.signs 2 0x63216120)) = box36653_7_gram259_run8 := by decide +kernel

private theorem box36653_7_gram259_run : box36653_7_gram258_left.bind (run row36653Orientation.signs 10 0x63216120321060a4618440515480318081502150) = box36653_7_gram259_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x63216120321060a4618440515480318081502150 box36653_7_gram259_run0_eq (box36653_7_gram259_run8_eq)

def box36653_7_gram259 : Tree 11 := .close 10 0x63216120321060a4618440515480318081502150
private theorem box36653_7_gram259_checked : box36653_7_gram259.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram258_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram259_run (by decide +kernel)

private def box36653_7_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram258_right.bind (run row36653Orientation.signs 8 0x63216120321060a461843162615240813280825081502150))).map Grid.toRows)
private def box36653_7_gram260_run0 : Option (Grid 11) := box36653_7_gram260_run0Rows.map Grid.ofRows
private theorem box36653_7_gram260_run0_eq : (box36653_7_gram258_right.bind (run row36653Orientation.signs 8 0x63216120321060a461843162615240813280825081502150)) = box36653_7_gram260_run0 := by decide +kernel

private def box36653_7_gram260_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram260_run0.bind (run row36653Orientation.signs 4 0x63216120321060a4))).map Grid.toRows)
private def box36653_7_gram260_run8 : Option (Grid 11) := box36653_7_gram260_run8Rows.map Grid.ofRows
private theorem box36653_7_gram260_run8_eq : (box36653_7_gram260_run0.bind (run row36653Orientation.signs 4 0x63216120321060a4)) = box36653_7_gram260_run8 := by decide +kernel

private theorem box36653_7_gram260_run : box36653_7_gram258_right.bind (run row36653Orientation.signs 12 0x63216120321060a461843162615240813280825081502150) = box36653_7_gram260_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x63216120321060a461843162615240813280825081502150 box36653_7_gram260_run0_eq (box36653_7_gram260_run8_eq)

def box36653_7_gram260 : Tree 11 := .close 12 0x63216120321060a461843162615240813280825081502150
private theorem box36653_7_gram260_checked : box36653_7_gram260.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram258_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram260_run (by decide +kernel)

def box36653_7_gram258 : Tree 11 := .split 12 0x618464a0a083a680a085a365a0526052a685a28565828250 0 5 (184985290096838) box36653_7_gram259 box36653_7_gram260
private theorem box36653_7_gram258_checked : box36653_7_gram258.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram257_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram258_run box36653_7_gram258_left_eq box36653_7_gram258_right_eq box36653_7_gram259_checked box36653_7_gram260_checked

private def box36653_7_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram257_right.bind (run row36653Orientation.signs 8 0x605250616051615065206120618460846453605254a140515480438081406520a1856085658240515480538082508150))).map Grid.toRows)
private def box36653_7_gram261_run0 : Option (Grid 11) := box36653_7_gram261_run0Rows.map Grid.ofRows
private theorem box36653_7_gram261_run0_eq : (box36653_7_gram257_right.bind (run row36653Orientation.signs 8 0x605250616051615065206120618460846453605254a140515480438081406520a1856085658240515480538082508150)) = box36653_7_gram261_run0 := by decide +kernel

private def box36653_7_gram261_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram261_run0.bind (run row36653Orientation.signs 8 0x605250616051615065206120618460846453605254a140515480438081406520))).map Grid.toRows)
private def box36653_7_gram261_run8 : Option (Grid 11) := box36653_7_gram261_run8Rows.map Grid.ofRows
private theorem box36653_7_gram261_run8_eq : (box36653_7_gram261_run0.bind (run row36653Orientation.signs 8 0x605250616051615065206120618460846453605254a140515480438081406520)) = box36653_7_gram261_run8 := by decide +kernel

private def box36653_7_gram261_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram261_run8.bind (run row36653Orientation.signs 8 0x60525061605161506520612061846084))).map Grid.toRows)
private def box36653_7_gram261_run16 : Option (Grid 11) := box36653_7_gram261_run16Rows.map Grid.ofRows
private theorem box36653_7_gram261_run16_eq : (box36653_7_gram261_run8.bind (run row36653Orientation.signs 8 0x60525061605161506520612061846084)) = box36653_7_gram261_run16 := by decide +kernel

private theorem box36653_7_gram261_run : box36653_7_gram257_right.bind (run row36653Orientation.signs 24 0x605250616051615065206120618460846453605254a140515480438081406520a1856085658240515480538082508150) = box36653_7_gram261_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x605250616051615065206120618460846453605254a140515480438081406520a1856085658240515480538082508150 box36653_7_gram261_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x605250616051615065206120618460846453605254a140515480438081406520 box36653_7_gram261_run8_eq (box36653_7_gram261_run16_eq))

def box36653_7_gram261 : Tree 11 := .close 24 0x605250616051615065206120618460846453605254a140515480438081406520a1856085658240515480538082508150
private theorem box36653_7_gram261_checked : box36653_7_gram261.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram257_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram261_run (by decide +kernel)

def box36653_7_gram257 : Tree 11 := .split 4 0x5310408131808150 5 8 (-70943010843553) box36653_7_gram258 box36653_7_gram261
private theorem box36653_7_gram257_checked : box36653_7_gram257.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram255_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram257_run box36653_7_gram257_left_eq box36653_7_gram257_right_eq box36653_7_gram258_checked box36653_7_gram261_checked

def box36653_7_gram255 : Tree 11 := .split 1 0x2150 0 8 (20257553397646) box36653_7_gram256 box36653_7_gram257
private theorem box36653_7_gram255_checked : box36653_7_gram255.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram251_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram255_run box36653_7_gram255_left_eq box36653_7_gram255_right_eq box36653_7_gram256_checked box36653_7_gram257_checked

def box36653_7_gram251 : Tree 11 := .split 0 0x0 0 5 (172313925735362) box36653_7_gram252 box36653_7_gram255
private theorem box36653_7_gram251_checked : box36653_7_gram251.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram250_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram251_run box36653_7_gram251_left_eq box36653_7_gram251_right_eq box36653_7_gram252_checked box36653_7_gram255_checked

private theorem box36653_7_gram262_run : box36653_7_gram250_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram250_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram250_right

private def box36653_7_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram250_right 0 0 0 5 (172313925735362) false).map Grid.toRows)
private def box36653_7_gram262_left : Option (Grid 11) := box36653_7_gram262_leftRows.map Grid.ofRows
private theorem box36653_7_gram262_left_eq : splitChild? row36653Orientation.signs box36653_7_gram250_right 0 0 0 5 (172313925735362) false = box36653_7_gram262_left := by decide +kernel

private def box36653_7_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram250_right 0 0 0 5 (172313925735362) true).map Grid.toRows)
private def box36653_7_gram262_right : Option (Grid 11) := box36653_7_gram262_rightRows.map Grid.ofRows
private theorem box36653_7_gram262_right_eq : splitChild? row36653Orientation.signs box36653_7_gram250_right 0 0 0 5 (172313925735362) true = box36653_7_gram262_right := by decide +kernel

private theorem box36653_7_gram263_run : box36653_7_gram262_left.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram262_left :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram262_left

private def box36653_7_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram262_left 0 0 0 8 (70943010843551) false).map Grid.toRows)
private def box36653_7_gram263_left : Option (Grid 11) := box36653_7_gram263_leftRows.map Grid.ofRows
private theorem box36653_7_gram263_left_eq : splitChild? row36653Orientation.signs box36653_7_gram262_left 0 0 0 8 (70943010843551) false = box36653_7_gram263_left := by decide +kernel

private def box36653_7_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram262_left 0 0 0 8 (70943010843551) true).map Grid.toRows)
private def box36653_7_gram263_right : Option (Grid 11) := box36653_7_gram263_rightRows.map Grid.ofRows
private theorem box36653_7_gram263_right_eq : splitChild? row36653Orientation.signs box36653_7_gram262_left 0 0 0 8 (70943010843551) true = box36653_7_gram263_right := by decide +kernel

private def box36653_7_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram263_left.bind (run row36653Orientation.signs 7 0x4380a0525310a285318082508150))).map Grid.toRows)
private def box36653_7_gram264_run0 : Option (Grid 11) := box36653_7_gram264_run0Rows.map Grid.ofRows
private theorem box36653_7_gram264_run0_eq : (box36653_7_gram263_left.bind (run row36653Orientation.signs 7 0x4380a0525310a285318082508150)) = box36653_7_gram264_run0 := by decide +kernel

private theorem box36653_7_gram264_run : box36653_7_gram263_left.bind (run row36653Orientation.signs 7 0x4380a0525310a285318082508150) = box36653_7_gram264_run0 :=
  box36653_7_gram264_run0_eq

private def box36653_7_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram264_run0 0 0 5 8 (-70943010843553) false).map Grid.toRows)
private def box36653_7_gram264_left : Option (Grid 11) := box36653_7_gram264_leftRows.map Grid.ofRows
private theorem box36653_7_gram264_left_eq : splitChild? row36653Orientation.signs box36653_7_gram264_run0 0 0 5 8 (-70943010843553) false = box36653_7_gram264_left := by decide +kernel

private def box36653_7_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram264_run0 0 0 5 8 (-70943010843553) true).map Grid.toRows)
private def box36653_7_gram264_right : Option (Grid 11) := box36653_7_gram264_rightRows.map Grid.ofRows
private theorem box36653_7_gram264_right_eq : splitChild? row36653Orientation.signs box36653_7_gram264_run0 0 0 5 8 (-70943010843553) true = box36653_7_gram264_right := by decide +kernel

private def box36653_7_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram264_left.bind (run row36653Orientation.signs 8 0xa853a3805380853053a850a880a5a385a365a08353a8a36553a8a386a685a085658253808250))).map Grid.toRows)
private def box36653_7_gram265_run0 : Option (Grid 11) := box36653_7_gram265_run0Rows.map Grid.ofRows
private theorem box36653_7_gram265_run0_eq : (box36653_7_gram264_left.bind (run row36653Orientation.signs 8 0xa853a3805380853053a850a880a5a385a365a08353a8a36553a8a386a685a085658253808250)) = box36653_7_gram265_run0 := by decide +kernel

private def box36653_7_gram265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram265_run0.bind (run row36653Orientation.signs 8 0xa853a3805380853053a850a880a5a385a365a08353a8))).map Grid.toRows)
private def box36653_7_gram265_run8 : Option (Grid 11) := box36653_7_gram265_run8Rows.map Grid.ofRows
private theorem box36653_7_gram265_run8_eq : (box36653_7_gram265_run0.bind (run row36653Orientation.signs 8 0xa853a3805380853053a850a880a5a385a365a08353a8)) = box36653_7_gram265_run8 := by decide +kernel

private def box36653_7_gram265_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram265_run8.bind (run row36653Orientation.signs 3 0xa853a3805380))).map Grid.toRows)
private def box36653_7_gram265_run16 : Option (Grid 11) := box36653_7_gram265_run16Rows.map Grid.ofRows
private theorem box36653_7_gram265_run16_eq : (box36653_7_gram265_run8.bind (run row36653Orientation.signs 3 0xa853a3805380)) = box36653_7_gram265_run16 := by decide +kernel

private theorem box36653_7_gram265_run : box36653_7_gram264_left.bind (run row36653Orientation.signs 19 0xa853a3805380853053a850a880a5a385a365a08353a8a36553a8a386a685a085658253808250) = box36653_7_gram265_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0xa853a3805380853053a850a880a5a385a365a08353a8a36553a8a386a685a085658253808250 box36653_7_gram265_run0_eq (run_from_eq row36653Orientation.signs 8 3 0xa853a3805380853053a850a880a5a385a365a08353a8 box36653_7_gram265_run8_eq (box36653_7_gram265_run16_eq))

def box36653_7_gram265 : Tree 11 := .close 19 0xa853a3805380853053a850a880a5a385a365a08353a8a36553a8a386a685a085658253808250
private theorem box36653_7_gram265_checked : box36653_7_gram265.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram264_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram265_run (by decide +kernel)

private def box36653_7_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram264_right.bind (run row36653Orientation.signs 8 0x6052652065a860a4a083a643405154804380a340a685a0856582405154808250))).map Grid.toRows)
private def box36653_7_gram266_run0 : Option (Grid 11) := box36653_7_gram266_run0Rows.map Grid.ofRows
private theorem box36653_7_gram266_run0_eq : (box36653_7_gram264_right.bind (run row36653Orientation.signs 8 0x6052652065a860a4a083a643405154804380a340a685a0856582405154808250)) = box36653_7_gram266_run0 := by decide +kernel

private def box36653_7_gram266_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram266_run0.bind (run row36653Orientation.signs 8 0x6052652065a860a4a083a64340515480))).map Grid.toRows)
private def box36653_7_gram266_run8 : Option (Grid 11) := box36653_7_gram266_run8Rows.map Grid.ofRows
private theorem box36653_7_gram266_run8_eq : (box36653_7_gram266_run0.bind (run row36653Orientation.signs 8 0x6052652065a860a4a083a64340515480)) = box36653_7_gram266_run8 := by decide +kernel

private theorem box36653_7_gram266_run : box36653_7_gram264_right.bind (run row36653Orientation.signs 16 0x6052652065a860a4a083a643405154804380a340a685a0856582405154808250) = box36653_7_gram266_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x6052652065a860a4a083a643405154804380a340a685a0856582405154808250 box36653_7_gram266_run0_eq (box36653_7_gram266_run8_eq)

def box36653_7_gram266 : Tree 11 := .close 16 0x6052652065a860a4a083a643405154804380a340a685a0856582405154808250
private theorem box36653_7_gram266_checked : box36653_7_gram266.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram264_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram266_run (by decide +kernel)

def box36653_7_gram264 : Tree 11 := .split 7 0x4380a0525310a285318082508150 5 8 (-70943010843553) box36653_7_gram265 box36653_7_gram266
private theorem box36653_7_gram264_checked : box36653_7_gram264.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram263_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram264_run box36653_7_gram264_left_eq box36653_7_gram264_right_eq box36653_7_gram265_checked box36653_7_gram266_checked

private theorem box36653_7_gram267_run : box36653_7_gram263_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram263_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram263_right

private def box36653_7_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram263_right 0 0 5 8 (-70943010843553) false).map Grid.toRows)
private def box36653_7_gram267_left : Option (Grid 11) := box36653_7_gram267_leftRows.map Grid.ofRows
private theorem box36653_7_gram267_left_eq : splitChild? row36653Orientation.signs box36653_7_gram263_right 0 0 5 8 (-70943010843553) false = box36653_7_gram267_left := by decide +kernel

private def box36653_7_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram263_right 0 0 5 8 (-70943010843553) true).map Grid.toRows)
private def box36653_7_gram267_right : Option (Grid 11) := box36653_7_gram267_rightRows.map Grid.ofRows
private theorem box36653_7_gram267_right_eq : splitChild? row36653Orientation.signs box36653_7_gram263_right 0 0 5 8 (-70943010843553) true = box36653_7_gram267_right := by decide +kernel

private def box36653_7_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram267_left.bind (run row36653Orientation.signs 5 0xa08343804051a2858250))).map Grid.toRows)
private def box36653_7_gram268_run0 : Option (Grid 11) := box36653_7_gram268_run0Rows.map Grid.ofRows
private theorem box36653_7_gram268_run0_eq : (box36653_7_gram267_left.bind (run row36653Orientation.signs 5 0xa08343804051a2858250)) = box36653_7_gram268_run0 := by decide +kernel

private theorem box36653_7_gram268_run : box36653_7_gram267_left.bind (run row36653Orientation.signs 5 0xa08343804051a2858250) = box36653_7_gram268_run0 :=
  box36653_7_gram268_run0_eq

private def box36653_7_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram268_run0 0 0 0 5 (159642561373885) false).map Grid.toRows)
private def box36653_7_gram268_left : Option (Grid 11) := box36653_7_gram268_leftRows.map Grid.ofRows
private theorem box36653_7_gram268_left_eq : splitChild? row36653Orientation.signs box36653_7_gram268_run0 0 0 0 5 (159642561373885) false = box36653_7_gram268_left := by decide +kernel

private def box36653_7_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram268_run0 0 0 0 5 (159642561373885) true).map Grid.toRows)
private def box36653_7_gram268_right : Option (Grid 11) := box36653_7_gram268_rightRows.map Grid.ofRows
private theorem box36653_7_gram268_right_eq : splitChild? row36653Orientation.signs box36653_7_gram268_run0 0 0 0 5 (159642561373885) true = box36653_7_gram268_right := by decide +kernel

private def box36653_7_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram268_left.bind (run row36653Orientation.signs 6 0xa083a340a085a05240818150))).map Grid.toRows)
private def box36653_7_gram269_run0 : Option (Grid 11) := box36653_7_gram269_run0Rows.map Grid.ofRows
private theorem box36653_7_gram269_run0_eq : (box36653_7_gram268_left.bind (run row36653Orientation.signs 6 0xa083a340a085a05240818150)) = box36653_7_gram269_run0 := by decide +kernel

private theorem box36653_7_gram269_run : box36653_7_gram268_left.bind (run row36653Orientation.signs 6 0xa083a340a085a05240818150) = box36653_7_gram269_run0 :=
  box36653_7_gram269_run0_eq

def box36653_7_gram269 : Tree 11 := .close 6 0xa083a340a085a05240818150
private theorem box36653_7_gram269_checked : box36653_7_gram269.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram268_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram269_run (by decide +kernel)

private def box36653_7_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram268_right.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a0524380a285408182508150))).map Grid.toRows)
private def box36653_7_gram270_run0 : Option (Grid 11) := box36653_7_gram270_run0Rows.map Grid.ofRows
private theorem box36653_7_gram270_run0_eq : (box36653_7_gram268_right.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a0524380a285408182508150)) = box36653_7_gram270_run0 := by decide +kernel

private def box36653_7_gram270_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram270_run0.bind (run row36653Orientation.signs 2 0x80a5a083))).map Grid.toRows)
private def box36653_7_gram270_run8 : Option (Grid 11) := box36653_7_gram270_run8Rows.map Grid.ofRows
private theorem box36653_7_gram270_run8_eq : (box36653_7_gram270_run0.bind (run row36653Orientation.signs 2 0x80a5a083)) = box36653_7_gram270_run8 := by decide +kernel

private theorem box36653_7_gram270_run : box36653_7_gram268_right.bind (run row36653Orientation.signs 10 0x80a5a083a340a085a0524380a285408182508150) = box36653_7_gram270_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x80a5a083a340a085a0524380a285408182508150 box36653_7_gram270_run0_eq (box36653_7_gram270_run8_eq)

def box36653_7_gram270 : Tree 11 := .close 10 0x80a5a083a340a085a0524380a285408182508150
private theorem box36653_7_gram270_checked : box36653_7_gram270.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram268_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram270_run (by decide +kernel)

def box36653_7_gram268 : Tree 11 := .split 5 0xa08343804051a2858250 0 5 (159642561373885) box36653_7_gram269 box36653_7_gram270
private theorem box36653_7_gram268_checked : box36653_7_gram268.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram267_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram268_run box36653_7_gram268_left_eq box36653_7_gram268_right_eq box36653_7_gram269_checked box36653_7_gram270_checked

private def box36653_7_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram267_right.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a052405154804380a2858250))).map Grid.toRows)
private def box36653_7_gram271_run0 : Option (Grid 11) := box36653_7_gram271_run0Rows.map Grid.ofRows
private theorem box36653_7_gram271_run0_eq : (box36653_7_gram267_right.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a052405154804380a2858250)) = box36653_7_gram271_run0 := by decide +kernel

private def box36653_7_gram271_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram271_run0.bind (run row36653Orientation.signs 2 0x80a5a083))).map Grid.toRows)
private def box36653_7_gram271_run8 : Option (Grid 11) := box36653_7_gram271_run8Rows.map Grid.ofRows
private theorem box36653_7_gram271_run8_eq : (box36653_7_gram271_run0.bind (run row36653Orientation.signs 2 0x80a5a083)) = box36653_7_gram271_run8 := by decide +kernel

private theorem box36653_7_gram271_run : box36653_7_gram267_right.bind (run row36653Orientation.signs 10 0x80a5a083a340a085a052405154804380a2858250) = box36653_7_gram271_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x80a5a083a340a085a052405154804380a2858250 box36653_7_gram271_run0_eq (box36653_7_gram271_run8_eq)

def box36653_7_gram271 : Tree 11 := .close 10 0x80a5a083a340a085a052405154804380a2858250
private theorem box36653_7_gram271_checked : box36653_7_gram271.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram267_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram271_run (by decide +kernel)

def box36653_7_gram267 : Tree 11 := .split 0 0x0 5 8 (-70943010843553) box36653_7_gram268 box36653_7_gram271
private theorem box36653_7_gram267_checked : box36653_7_gram267.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram263_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram267_run box36653_7_gram267_left_eq box36653_7_gram267_right_eq box36653_7_gram268_checked box36653_7_gram271_checked

def box36653_7_gram263 : Tree 11 := .split 0 0x0 0 8 (70943010843551) box36653_7_gram264 box36653_7_gram267
private theorem box36653_7_gram263_checked : box36653_7_gram263.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram262_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram263_run box36653_7_gram263_left_eq box36653_7_gram263_right_eq box36653_7_gram264_checked box36653_7_gram267_checked

private def box36653_7_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram262_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_7_gram272_run0 : Option (Grid 11) := box36653_7_gram272_run0Rows.map Grid.ofRows
private theorem box36653_7_gram272_run0_eq : (box36653_7_gram262_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_7_gram272_run0 := by decide +kernel

private theorem box36653_7_gram272_run : box36653_7_gram262_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_7_gram272_run0 :=
  box36653_7_gram272_run0_eq

private def box36653_7_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram272_run0 0 0 0 8 (70943010843551) false).map Grid.toRows)
private def box36653_7_gram272_left : Option (Grid 11) := box36653_7_gram272_leftRows.map Grid.ofRows
private theorem box36653_7_gram272_left_eq : splitChild? row36653Orientation.signs box36653_7_gram272_run0 0 0 0 8 (70943010843551) false = box36653_7_gram272_left := by decide +kernel

private def box36653_7_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram272_run0 0 0 0 8 (70943010843551) true).map Grid.toRows)
private def box36653_7_gram272_right : Option (Grid 11) := box36653_7_gram272_rightRows.map Grid.ofRows
private theorem box36653_7_gram272_right_eq : splitChild? row36653Orientation.signs box36653_7_gram272_run0 0 0 0 8 (70943010843551) true = box36653_7_gram272_right := by decide +kernel

private def box36653_7_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram272_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_7_gram273_run0 : Option (Grid 11) := box36653_7_gram273_run0Rows.map Grid.ofRows
private theorem box36653_7_gram273_run0_eq : (box36653_7_gram272_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_7_gram273_run0 := by decide +kernel

private theorem box36653_7_gram273_run : box36653_7_gram272_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_7_gram273_run0 :=
  box36653_7_gram273_run0_eq

private def box36653_7_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram273_run0 0 0 5 8 (-70943010843553) false).map Grid.toRows)
private def box36653_7_gram273_left : Option (Grid 11) := box36653_7_gram273_leftRows.map Grid.ofRows
private theorem box36653_7_gram273_left_eq : splitChild? row36653Orientation.signs box36653_7_gram273_run0 0 0 5 8 (-70943010843553) false = box36653_7_gram273_left := by decide +kernel

private def box36653_7_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram273_run0 0 0 5 8 (-70943010843553) true).map Grid.toRows)
private def box36653_7_gram273_right : Option (Grid 11) := box36653_7_gram273_rightRows.map Grid.ofRows
private theorem box36653_7_gram273_right_eq : splitChild? row36653Orientation.signs box36653_7_gram273_run0 0 0 5 8 (-70943010843553) true = box36653_7_gram273_right := by decide +kernel

private def box36653_7_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram273_left.bind (run row36653Orientation.signs 2 0xa2858250))).map Grid.toRows)
private def box36653_7_gram274_run0 : Option (Grid 11) := box36653_7_gram274_run0Rows.map Grid.ofRows
private theorem box36653_7_gram274_run0_eq : (box36653_7_gram273_left.bind (run row36653Orientation.signs 2 0xa2858250)) = box36653_7_gram274_run0 := by decide +kernel

private theorem box36653_7_gram274_run : box36653_7_gram273_left.bind (run row36653Orientation.signs 2 0xa2858250) = box36653_7_gram274_run0 :=
  box36653_7_gram274_run0_eq

private def box36653_7_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram274_run0 0 0 0 5 (184985290096838) false).map Grid.toRows)
private def box36653_7_gram274_left : Option (Grid 11) := box36653_7_gram274_leftRows.map Grid.ofRows
private theorem box36653_7_gram274_left_eq : splitChild? row36653Orientation.signs box36653_7_gram274_run0 0 0 0 5 (184985290096838) false = box36653_7_gram274_left := by decide +kernel

private def box36653_7_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram274_run0 0 0 0 5 (184985290096838) true).map Grid.toRows)
private def box36653_7_gram274_right : Option (Grid 11) := box36653_7_gram274_rightRows.map Grid.ofRows
private theorem box36653_7_gram274_right_eq : splitChild? row36653Orientation.signs box36653_7_gram274_run0 0 0 0 5 (184985290096838) true = box36653_7_gram274_right := by decide +kernel

private def box36653_7_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram274_left.bind (run row36653Orientation.signs 8 0x63216120321060a46184a0836453316253a8a3656184615264a043803210a685a0856582a052408153803180825081502150))).map Grid.toRows)
private def box36653_7_gram275_run0 : Option (Grid 11) := box36653_7_gram275_run0Rows.map Grid.ofRows
private theorem box36653_7_gram275_run0_eq : (box36653_7_gram274_left.bind (run row36653Orientation.signs 8 0x63216120321060a46184a0836453316253a8a3656184615264a043803210a685a0856582a052408153803180825081502150)) = box36653_7_gram275_run0 := by decide +kernel

private def box36653_7_gram275_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram275_run0.bind (run row36653Orientation.signs 8 0x63216120321060a46184a0836453316253a8a3656184615264a043803210a685a085))).map Grid.toRows)
private def box36653_7_gram275_run8 : Option (Grid 11) := box36653_7_gram275_run8Rows.map Grid.ofRows
private theorem box36653_7_gram275_run8_eq : (box36653_7_gram275_run0.bind (run row36653Orientation.signs 8 0x63216120321060a46184a0836453316253a8a3656184615264a043803210a685a085)) = box36653_7_gram275_run8 := by decide +kernel

private def box36653_7_gram275_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram275_run8.bind (run row36653Orientation.signs 8 0x63216120321060a46184a0836453316253a8))).map Grid.toRows)
private def box36653_7_gram275_run16 : Option (Grid 11) := box36653_7_gram275_run16Rows.map Grid.ofRows
private theorem box36653_7_gram275_run16_eq : (box36653_7_gram275_run8.bind (run row36653Orientation.signs 8 0x63216120321060a46184a0836453316253a8)) = box36653_7_gram275_run16 := by decide +kernel

private def box36653_7_gram275_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram275_run16.bind (run row36653Orientation.signs 1 0x6321))).map Grid.toRows)
private def box36653_7_gram275_run24 : Option (Grid 11) := box36653_7_gram275_run24Rows.map Grid.ofRows
private theorem box36653_7_gram275_run24_eq : (box36653_7_gram275_run16.bind (run row36653Orientation.signs 1 0x6321)) = box36653_7_gram275_run24 := by decide +kernel

private theorem box36653_7_gram275_run : box36653_7_gram274_left.bind (run row36653Orientation.signs 25 0x63216120321060a46184a0836453316253a8a3656184615264a043803210a685a0856582a052408153803180825081502150) = box36653_7_gram275_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x63216120321060a46184a0836453316253a8a3656184615264a043803210a685a0856582a052408153803180825081502150 box36653_7_gram275_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x63216120321060a46184a0836453316253a8a3656184615264a043803210a685a085 box36653_7_gram275_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x63216120321060a46184a0836453316253a8 box36653_7_gram275_run16_eq (box36653_7_gram275_run24_eq)))

def box36653_7_gram275 : Tree 11 := .close 25 0x63216120321060a46184a0836453316253a8a3656184615264a043803210a685a0856582a052408153803180825081502150
private theorem box36653_7_gram275_checked : box36653_7_gram275.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram274_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram275_run (by decide +kernel)

private def box36653_7_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram274_right.bind (run row36653Orientation.signs 8 0x803282613261824142314380318031608130612031206184816260323261405164a081a031806120428660a46184a14254a1408164a081a04210a14240514210428664a0a08354a14051a180a085a365a052605254a13210a685a285a185658253803180825081502150))).map Grid.toRows)
private def box36653_7_gram276_run0 : Option (Grid 11) := box36653_7_gram276_run0Rows.map Grid.ofRows
private theorem box36653_7_gram276_run0_eq : (box36653_7_gram274_right.bind (run row36653Orientation.signs 8 0x803282613261824142314380318031608130612031206184816260323261405164a081a031806120428660a46184a14254a1408164a081a04210a14240514210428664a0a08354a14051a180a085a365a052605254a13210a685a285a185658253803180825081502150)) = box36653_7_gram276_run0 := by decide +kernel

private def box36653_7_gram276_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram276_run0.bind (run row36653Orientation.signs 8 0x803282613261824142314380318031608130612031206184816260323261405164a081a031806120428660a46184a14254a1408164a081a04210a14240514210428664a0a08354a14051a180a085a365a052605254a13210a685))).map Grid.toRows)
private def box36653_7_gram276_run8 : Option (Grid 11) := box36653_7_gram276_run8Rows.map Grid.ofRows
private theorem box36653_7_gram276_run8_eq : (box36653_7_gram276_run0.bind (run row36653Orientation.signs 8 0x803282613261824142314380318031608130612031206184816260323261405164a081a031806120428660a46184a14254a1408164a081a04210a14240514210428664a0a08354a14051a180a085a365a052605254a13210a685)) = box36653_7_gram276_run8 := by decide +kernel

private def box36653_7_gram276_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram276_run8.bind (run row36653Orientation.signs 8 0x803282613261824142314380318031608130612031206184816260323261405164a081a031806120428660a46184a14254a1408164a081a04210a14240514210428664a0a08354a14051))).map Grid.toRows)
private def box36653_7_gram276_run16 : Option (Grid 11) := box36653_7_gram276_run16Rows.map Grid.ofRows
private theorem box36653_7_gram276_run16_eq : (box36653_7_gram276_run8.bind (run row36653Orientation.signs 8 0x803282613261824142314380318031608130612031206184816260323261405164a081a031806120428660a46184a14254a1408164a081a04210a14240514210428664a0a08354a14051)) = box36653_7_gram276_run16 := by decide +kernel

private def box36653_7_gram276_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram276_run16.bind (run row36653Orientation.signs 8 0x803282613261824142314380318031608130612031206184816260323261405164a081a031806120428660a46184a14254a1408164a081a04210))).map Grid.toRows)
private def box36653_7_gram276_run24 : Option (Grid 11) := box36653_7_gram276_run24Rows.map Grid.ofRows
private theorem box36653_7_gram276_run24_eq : (box36653_7_gram276_run16.bind (run row36653Orientation.signs 8 0x803282613261824142314380318031608130612031206184816260323261405164a081a031806120428660a46184a14254a1408164a081a04210)) = box36653_7_gram276_run24 := by decide +kernel

private def box36653_7_gram276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram276_run24.bind (run row36653Orientation.signs 8 0x803282613261824142314380318031608130612031206184816260323261405164a081a0318061204286))).map Grid.toRows)
private def box36653_7_gram276_run32 : Option (Grid 11) := box36653_7_gram276_run32Rows.map Grid.ofRows
private theorem box36653_7_gram276_run32_eq : (box36653_7_gram276_run24.bind (run row36653Orientation.signs 8 0x803282613261824142314380318031608130612031206184816260323261405164a081a0318061204286)) = box36653_7_gram276_run32 := by decide +kernel

private def box36653_7_gram276_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram276_run32.bind (run row36653Orientation.signs 8 0x8032826132618241423143803180316081306120312061848162))).map Grid.toRows)
private def box36653_7_gram276_run40 : Option (Grid 11) := box36653_7_gram276_run40Rows.map Grid.ofRows
private theorem box36653_7_gram276_run40_eq : (box36653_7_gram276_run32.bind (run row36653Orientation.signs 8 0x8032826132618241423143803180316081306120312061848162)) = box36653_7_gram276_run40 := by decide +kernel

private def box36653_7_gram276_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram276_run40.bind (run row36653Orientation.signs 5 0x80328261326182414231))).map Grid.toRows)
private def box36653_7_gram276_run48 : Option (Grid 11) := box36653_7_gram276_run48Rows.map Grid.ofRows
private theorem box36653_7_gram276_run48_eq : (box36653_7_gram276_run40.bind (run row36653Orientation.signs 5 0x80328261326182414231)) = box36653_7_gram276_run48 := by decide +kernel

private theorem box36653_7_gram276_run : box36653_7_gram274_right.bind (run row36653Orientation.signs 53 0x803282613261824142314380318031608130612031206184816260323261405164a081a031806120428660a46184a14254a1408164a081a04210a14240514210428664a0a08354a14051a180a085a365a052605254a13210a685a285a185658253803180825081502150) = box36653_7_gram276_run48 :=
  run_from_eq row36653Orientation.signs 8 45 0x803282613261824142314380318031608130612031206184816260323261405164a081a031806120428660a46184a14254a1408164a081a04210a14240514210428664a0a08354a14051a180a085a365a052605254a13210a685a285a185658253803180825081502150 box36653_7_gram276_run0_eq (run_from_eq row36653Orientation.signs 8 37 0x803282613261824142314380318031608130612031206184816260323261405164a081a031806120428660a46184a14254a1408164a081a04210a14240514210428664a0a08354a14051a180a085a365a052605254a13210a685 box36653_7_gram276_run8_eq (run_from_eq row36653Orientation.signs 8 29 0x803282613261824142314380318031608130612031206184816260323261405164a081a031806120428660a46184a14254a1408164a081a04210a14240514210428664a0a08354a14051 box36653_7_gram276_run16_eq (run_from_eq row36653Orientation.signs 8 21 0x803282613261824142314380318031608130612031206184816260323261405164a081a031806120428660a46184a14254a1408164a081a04210 box36653_7_gram276_run24_eq (run_from_eq row36653Orientation.signs 8 13 0x803282613261824142314380318031608130612031206184816260323261405164a081a0318061204286 box36653_7_gram276_run32_eq (run_from_eq row36653Orientation.signs 8 5 0x8032826132618241423143803180316081306120312061848162 box36653_7_gram276_run40_eq (box36653_7_gram276_run48_eq))))))

def box36653_7_gram276 : Tree 11 := .close 53 0x803282613261824142314380318031608130612031206184816260323261405164a081a031806120428660a46184a14254a1408164a081a04210a14240514210428664a0a08354a14051a180a085a365a052605254a13210a685a285a185658253803180825081502150
private theorem box36653_7_gram276_checked : box36653_7_gram276.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram274_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram276_run (by decide +kernel)

def box36653_7_gram274 : Tree 11 := .split 2 0xa2858250 0 5 (184985290096838) box36653_7_gram275 box36653_7_gram276
private theorem box36653_7_gram274_checked : box36653_7_gram274.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram273_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram274_run box36653_7_gram274_left_eq box36653_7_gram274_right_eq box36653_7_gram275_checked box36653_7_gram276_checked

private def box36653_7_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram273_right.bind (run row36653Orientation.signs 8 0x408660846453605265324051324054204286654354a1405164a054804380a180421053a8a08340515480a34054a1405154804380a180a085a052605254a140515480a685a285a18465824081538082508150))).map Grid.toRows)
private def box36653_7_gram277_run0 : Option (Grid 11) := box36653_7_gram277_run0Rows.map Grid.ofRows
private theorem box36653_7_gram277_run0_eq : (box36653_7_gram273_right.bind (run row36653Orientation.signs 8 0x408660846453605265324051324054204286654354a1405164a054804380a180421053a8a08340515480a34054a1405154804380a180a085a052605254a140515480a685a285a18465824081538082508150)) = box36653_7_gram277_run0 := by decide +kernel

private def box36653_7_gram277_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram277_run0.bind (run row36653Orientation.signs 8 0x408660846453605265324051324054204286654354a1405164a054804380a180421053a8a08340515480a34054a1405154804380a180a085a052605254a140515480))).map Grid.toRows)
private def box36653_7_gram277_run8 : Option (Grid 11) := box36653_7_gram277_run8Rows.map Grid.ofRows
private theorem box36653_7_gram277_run8_eq : (box36653_7_gram277_run0.bind (run row36653Orientation.signs 8 0x408660846453605265324051324054204286654354a1405164a054804380a180421053a8a08340515480a34054a1405154804380a180a085a052605254a140515480)) = box36653_7_gram277_run8 := by decide +kernel

private def box36653_7_gram277_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram277_run8.bind (run row36653Orientation.signs 8 0x408660846453605265324051324054204286654354a1405164a054804380a180421053a8a08340515480a34054a140515480))).map Grid.toRows)
private def box36653_7_gram277_run16 : Option (Grid 11) := box36653_7_gram277_run16Rows.map Grid.ofRows
private theorem box36653_7_gram277_run16_eq : (box36653_7_gram277_run8.bind (run row36653Orientation.signs 8 0x408660846453605265324051324054204286654354a1405164a054804380a180421053a8a08340515480a34054a140515480)) = box36653_7_gram277_run16 := by decide +kernel

private def box36653_7_gram277_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram277_run16.bind (run row36653Orientation.signs 8 0x408660846453605265324051324054204286654354a1405164a054804380a1804210))).map Grid.toRows)
private def box36653_7_gram277_run24 : Option (Grid 11) := box36653_7_gram277_run24Rows.map Grid.ofRows
private theorem box36653_7_gram277_run24_eq : (box36653_7_gram277_run16.bind (run row36653Orientation.signs 8 0x408660846453605265324051324054204286654354a1405164a054804380a1804210)) = box36653_7_gram277_run24 := by decide +kernel

private def box36653_7_gram277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram277_run24.bind (run row36653Orientation.signs 8 0x408660846453605265324051324054204286))).map Grid.toRows)
private def box36653_7_gram277_run32 : Option (Grid 11) := box36653_7_gram277_run32Rows.map Grid.ofRows
private theorem box36653_7_gram277_run32_eq : (box36653_7_gram277_run24.bind (run row36653Orientation.signs 8 0x408660846453605265324051324054204286)) = box36653_7_gram277_run32 := by decide +kernel

private def box36653_7_gram277_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram277_run32.bind (run row36653Orientation.signs 1 0x4086))).map Grid.toRows)
private def box36653_7_gram277_run40 : Option (Grid 11) := box36653_7_gram277_run40Rows.map Grid.ofRows
private theorem box36653_7_gram277_run40_eq : (box36653_7_gram277_run32.bind (run row36653Orientation.signs 1 0x4086)) = box36653_7_gram277_run40 := by decide +kernel

private theorem box36653_7_gram277_run : box36653_7_gram273_right.bind (run row36653Orientation.signs 41 0x408660846453605265324051324054204286654354a1405164a054804380a180421053a8a08340515480a34054a1405154804380a180a085a052605254a140515480a685a285a18465824081538082508150) = box36653_7_gram277_run40 :=
  run_from_eq row36653Orientation.signs 8 33 0x408660846453605265324051324054204286654354a1405164a054804380a180421053a8a08340515480a34054a1405154804380a180a085a052605254a140515480a685a285a18465824081538082508150 box36653_7_gram277_run0_eq (run_from_eq row36653Orientation.signs 8 25 0x408660846453605265324051324054204286654354a1405164a054804380a180421053a8a08340515480a34054a1405154804380a180a085a052605254a140515480 box36653_7_gram277_run8_eq (run_from_eq row36653Orientation.signs 8 17 0x408660846453605265324051324054204286654354a1405164a054804380a180421053a8a08340515480a34054a140515480 box36653_7_gram277_run16_eq (run_from_eq row36653Orientation.signs 8 9 0x408660846453605265324051324054204286654354a1405164a054804380a1804210 box36653_7_gram277_run24_eq (run_from_eq row36653Orientation.signs 8 1 0x408660846453605265324051324054204286 box36653_7_gram277_run32_eq (box36653_7_gram277_run40_eq)))))

def box36653_7_gram277 : Tree 11 := .close 41 0x408660846453605265324051324054204286654354a1405164a054804380a180421053a8a08340515480a34054a1405154804380a180a085a052605254a140515480a685a285a18465824081538082508150
private theorem box36653_7_gram277_checked : box36653_7_gram277.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram273_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram277_run (by decide +kernel)

def box36653_7_gram273 : Tree 11 := .split 3 0x531031808150 5 8 (-70943010843553) box36653_7_gram274 box36653_7_gram277
private theorem box36653_7_gram273_checked : box36653_7_gram273.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram272_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram273_run box36653_7_gram273_left_eq box36653_7_gram273_right_eq box36653_7_gram274_checked box36653_7_gram277_checked

private theorem box36653_7_gram278_run : box36653_7_gram272_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram272_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram272_right

private def box36653_7_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram272_right 0 0 5 8 (-70943010843553) false).map Grid.toRows)
private def box36653_7_gram278_left : Option (Grid 11) := box36653_7_gram278_leftRows.map Grid.ofRows
private theorem box36653_7_gram278_left_eq : splitChild? row36653Orientation.signs box36653_7_gram272_right 0 0 5 8 (-70943010843553) false = box36653_7_gram278_left := by decide +kernel

private def box36653_7_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram272_right 0 0 5 8 (-70943010843553) true).map Grid.toRows)
private def box36653_7_gram278_right : Option (Grid 11) := box36653_7_gram278_rightRows.map Grid.ofRows
private theorem box36653_7_gram278_right_eq : splitChild? row36653Orientation.signs box36653_7_gram272_right 0 0 5 8 (-70943010843553) true = box36653_7_gram278_right := by decide +kernel

private theorem box36653_7_gram279_run : box36653_7_gram278_left.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram278_left :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram278_left

private def box36653_7_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram278_left 0 0 0 5 (184985290096838) false).map Grid.toRows)
private def box36653_7_gram279_left : Option (Grid 11) := box36653_7_gram279_leftRows.map Grid.ofRows
private theorem box36653_7_gram279_left_eq : splitChild? row36653Orientation.signs box36653_7_gram278_left 0 0 0 5 (184985290096838) false = box36653_7_gram279_left := by decide +kernel

private def box36653_7_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram278_left 0 0 0 5 (184985290096838) true).map Grid.toRows)
private def box36653_7_gram279_right : Option (Grid 11) := box36653_7_gram279_rightRows.map Grid.ofRows
private theorem box36653_7_gram279_right_eq : splitChild? row36653Orientation.signs box36653_7_gram278_left 0 0 0 5 (184985290096838) true = box36653_7_gram279_right := by decide +kernel

private def box36653_7_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram279_left.bind (run row36653Orientation.signs 8 0x4210405154a15310a185318081502150))).map Grid.toRows)
private def box36653_7_gram280_run0 : Option (Grid 11) := box36653_7_gram280_run0Rows.map Grid.ofRows
private theorem box36653_7_gram280_run0_eq : (box36653_7_gram279_left.bind (run row36653Orientation.signs 8 0x4210405154a15310a185318081502150)) = box36653_7_gram280_run0 := by decide +kernel

private theorem box36653_7_gram280_run : box36653_7_gram279_left.bind (run row36653Orientation.signs 8 0x4210405154a15310a185318081502150) = box36653_7_gram280_run0 :=
  box36653_7_gram280_run0_eq

private def box36653_7_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram280_run0 0 0 0 8 (83614375205027) false).map Grid.toRows)
private def box36653_7_gram280_left : Option (Grid 11) := box36653_7_gram280_leftRows.map Grid.ofRows
private theorem box36653_7_gram280_left_eq : splitChild? row36653Orientation.signs box36653_7_gram280_run0 0 0 0 8 (83614375205027) false = box36653_7_gram280_left := by decide +kernel

private def box36653_7_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram280_run0 0 0 0 8 (83614375205027) true).map Grid.toRows)
private def box36653_7_gram280_right : Option (Grid 11) := box36653_7_gram280_rightRows.map Grid.ofRows
private theorem box36653_7_gram280_right_eq : splitChild? row36653Orientation.signs box36653_7_gram280_run0 0 0 0 8 (83614375205027) true = box36653_7_gram280_right := by decide +kernel

private def box36653_7_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram280_left.bind (run row36653Orientation.signs 8 0x32103162615232414380321043a64286a685618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_7_gram281_run0 : Option (Grid 11) := box36653_7_gram281_run0Rows.map Grid.ofRows
private theorem box36653_7_gram281_run0_eq : (box36653_7_gram280_left.bind (run row36653Orientation.signs 8 0x32103162615232414380321043a64286a685618464536582408153804380318082508150)) = box36653_7_gram281_run0 := by decide +kernel

private def box36653_7_gram281_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram281_run0.bind (run row36653Orientation.signs 8 0x32103162615232414380321043a64286a6856184))).map Grid.toRows)
private def box36653_7_gram281_run8 : Option (Grid 11) := box36653_7_gram281_run8Rows.map Grid.ofRows
private theorem box36653_7_gram281_run8_eq : (box36653_7_gram281_run0.bind (run row36653Orientation.signs 8 0x32103162615232414380321043a64286a6856184)) = box36653_7_gram281_run8 := by decide +kernel

private def box36653_7_gram281_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram281_run8.bind (run row36653Orientation.signs 2 0x32103162))).map Grid.toRows)
private def box36653_7_gram281_run16 : Option (Grid 11) := box36653_7_gram281_run16Rows.map Grid.ofRows
private theorem box36653_7_gram281_run16_eq : (box36653_7_gram281_run8.bind (run row36653Orientation.signs 2 0x32103162)) = box36653_7_gram281_run16 := by decide +kernel

private theorem box36653_7_gram281_run : box36653_7_gram280_left.bind (run row36653Orientation.signs 18 0x32103162615232414380321043a64286a685618464536582408153804380318082508150) = box36653_7_gram281_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x32103162615232414380321043a64286a685618464536582408153804380318082508150 box36653_7_gram281_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x32103162615232414380321043a64286a6856184 box36653_7_gram281_run8_eq (box36653_7_gram281_run16_eq))

def box36653_7_gram281 : Tree 11 := .close 18 0x32103162615232414380321043a64286a685618464536582408153804380318082508150
private theorem box36653_7_gram281_checked : box36653_7_gram281.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram280_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram281_run (by decide +kernel)

private def box36653_7_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram280_right.bind (run row36653Orientation.signs 8 0x61a5a6856184a15454636453a64365436582a14282415431423154804380321053a84286a285a38464536582408153804380318082508150))).map Grid.toRows)
private def box36653_7_gram282_run0 : Option (Grid 11) := box36653_7_gram282_run0Rows.map Grid.ofRows
private theorem box36653_7_gram282_run0_eq : (box36653_7_gram280_right.bind (run row36653Orientation.signs 8 0x61a5a6856184a15454636453a64365436582a14282415431423154804380321053a84286a285a38464536582408153804380318082508150)) = box36653_7_gram282_run0 := by decide +kernel

private def box36653_7_gram282_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram282_run0.bind (run row36653Orientation.signs 8 0x61a5a6856184a15454636453a64365436582a14282415431423154804380321053a84286a285a384))).map Grid.toRows)
private def box36653_7_gram282_run8 : Option (Grid 11) := box36653_7_gram282_run8Rows.map Grid.ofRows
private theorem box36653_7_gram282_run8_eq : (box36653_7_gram282_run0.bind (run row36653Orientation.signs 8 0x61a5a6856184a15454636453a64365436582a14282415431423154804380321053a84286a285a384)) = box36653_7_gram282_run8 := by decide +kernel

private def box36653_7_gram282_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram282_run8.bind (run row36653Orientation.signs 8 0x61a5a6856184a15454636453a64365436582a14282415431))).map Grid.toRows)
private def box36653_7_gram282_run16 : Option (Grid 11) := box36653_7_gram282_run16Rows.map Grid.ofRows
private theorem box36653_7_gram282_run16_eq : (box36653_7_gram282_run8.bind (run row36653Orientation.signs 8 0x61a5a6856184a15454636453a64365436582a14282415431)) = box36653_7_gram282_run16 := by decide +kernel

private def box36653_7_gram282_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram282_run16.bind (run row36653Orientation.signs 4 0x61a5a6856184a154))).map Grid.toRows)
private def box36653_7_gram282_run24 : Option (Grid 11) := box36653_7_gram282_run24Rows.map Grid.ofRows
private theorem box36653_7_gram282_run24_eq : (box36653_7_gram282_run16.bind (run row36653Orientation.signs 4 0x61a5a6856184a154)) = box36653_7_gram282_run24 := by decide +kernel

private theorem box36653_7_gram282_run : box36653_7_gram280_right.bind (run row36653Orientation.signs 28 0x61a5a6856184a15454636453a64365436582a14282415431423154804380321053a84286a285a38464536582408153804380318082508150) = box36653_7_gram282_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x61a5a6856184a15454636453a64365436582a14282415431423154804380321053a84286a285a38464536582408153804380318082508150 box36653_7_gram282_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x61a5a6856184a15454636453a64365436582a14282415431423154804380321053a84286a285a384 box36653_7_gram282_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x61a5a6856184a15454636453a64365436582a14282415431 box36653_7_gram282_run16_eq (box36653_7_gram282_run24_eq)))

def box36653_7_gram282 : Tree 11 := .close 28 0x61a5a6856184a15454636453a64365436582a14282415431423154804380321053a84286a285a38464536582408153804380318082508150
private theorem box36653_7_gram282_checked : box36653_7_gram282.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram280_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram282_run (by decide +kernel)

def box36653_7_gram280 : Tree 11 := .split 8 0x4210405154a15310a185318081502150 0 8 (83614375205027) box36653_7_gram281 box36653_7_gram282
private theorem box36653_7_gram280_checked : box36653_7_gram280.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram279_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram280_run box36653_7_gram280_left_eq box36653_7_gram280_right_eq box36653_7_gram281_checked box36653_7_gram282_checked

private def box36653_7_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram279_right.bind (run row36653Orientation.signs 7 0x6120603253104251318081502150))).map Grid.toRows)
private def box36653_7_gram283_run0 : Option (Grid 11) := box36653_7_gram283_run0Rows.map Grid.ofRows
private theorem box36653_7_gram283_run0_eq : (box36653_7_gram279_right.bind (run row36653Orientation.signs 7 0x6120603253104251318081502150)) = box36653_7_gram283_run0 := by decide +kernel

private theorem box36653_7_gram283_run : box36653_7_gram279_right.bind (run row36653Orientation.signs 7 0x6120603253104251318081502150) = box36653_7_gram283_run0 :=
  box36653_7_gram283_run0_eq

private def box36653_7_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram283_run0 0 0 0 8 (83614375205027) false).map Grid.toRows)
private def box36653_7_gram283_left : Option (Grid 11) := box36653_7_gram283_leftRows.map Grid.ofRows
private theorem box36653_7_gram283_left_eq : splitChild? row36653Orientation.signs box36653_7_gram283_run0 0 0 0 8 (83614375205027) false = box36653_7_gram283_left := by decide +kernel

private def box36653_7_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram283_run0 0 0 0 8 (83614375205027) true).map Grid.toRows)
private def box36653_7_gram283_right : Option (Grid 11) := box36653_7_gram283_rightRows.map Grid.ofRows
private theorem box36653_7_gram283_right_eq : splitChild? row36653Orientation.signs box36653_7_gram283_run0 0 0 0 8 (83614375205027) true = box36653_7_gram283_right := by decide +kernel

private def box36653_7_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram283_left.bind (run row36653Orientation.signs 8 0x108481644063645381436582816240526132603232614051824154314321326082306120312042866184603232616431423161206184645360323261548043803210618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_7_gram284_run0 : Option (Grid 11) := box36653_7_gram284_run0Rows.map Grid.ofRows
private theorem box36653_7_gram284_run0_eq : (box36653_7_gram283_left.bind (run row36653Orientation.signs 8 0x108481644063645381436582816240526132603232614051824154314321326082306120312042866184603232616431423161206184645360323261548043803210618464536582408153804380318082508150)) = box36653_7_gram284_run0 := by decide +kernel

private def box36653_7_gram284_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram284_run0.bind (run row36653Orientation.signs 8 0x1084816440636453814365828162405261326032326140518241543143213260823061203120428661846032326164314231612061846453603232615480438032106184))).map Grid.toRows)
private def box36653_7_gram284_run8 : Option (Grid 11) := box36653_7_gram284_run8Rows.map Grid.ofRows
private theorem box36653_7_gram284_run8_eq : (box36653_7_gram284_run0.bind (run row36653Orientation.signs 8 0x1084816440636453814365828162405261326032326140518241543143213260823061203120428661846032326164314231612061846453603232615480438032106184)) = box36653_7_gram284_run8 := by decide +kernel

private def box36653_7_gram284_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram284_run8.bind (run row36653Orientation.signs 8 0x10848164406364538143658281624052613260323261405182415431432132608230612031204286618460323261643142316120))).map Grid.toRows)
private def box36653_7_gram284_run16 : Option (Grid 11) := box36653_7_gram284_run16Rows.map Grid.ofRows
private theorem box36653_7_gram284_run16_eq : (box36653_7_gram284_run8.bind (run row36653Orientation.signs 8 0x10848164406364538143658281624052613260323261405182415431432132608230612031204286618460323261643142316120)) = box36653_7_gram284_run16 := by decide +kernel

private def box36653_7_gram284_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram284_run16.bind (run row36653Orientation.signs 8 0x108481644063645381436582816240526132603232614051824154314321326082306120))).map Grid.toRows)
private def box36653_7_gram284_run24 : Option (Grid 11) := box36653_7_gram284_run24Rows.map Grid.ofRows
private theorem box36653_7_gram284_run24_eq : (box36653_7_gram284_run16.bind (run row36653Orientation.signs 8 0x108481644063645381436582816240526132603232614051824154314321326082306120)) = box36653_7_gram284_run24 := by decide +kernel

private def box36653_7_gram284_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram284_run24.bind (run row36653Orientation.signs 8 0x1084816440636453814365828162405261326032))).map Grid.toRows)
private def box36653_7_gram284_run32 : Option (Grid 11) := box36653_7_gram284_run32Rows.map Grid.ofRows
private theorem box36653_7_gram284_run32_eq : (box36653_7_gram284_run24.bind (run row36653Orientation.signs 8 0x1084816440636453814365828162405261326032)) = box36653_7_gram284_run32 := by decide +kernel

private def box36653_7_gram284_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram284_run32.bind (run row36653Orientation.signs 2 0x10848164))).map Grid.toRows)
private def box36653_7_gram284_run40 : Option (Grid 11) := box36653_7_gram284_run40Rows.map Grid.ofRows
private theorem box36653_7_gram284_run40_eq : (box36653_7_gram284_run32.bind (run row36653Orientation.signs 2 0x10848164)) = box36653_7_gram284_run40 := by decide +kernel

private theorem box36653_7_gram284_run : box36653_7_gram283_left.bind (run row36653Orientation.signs 42 0x108481644063645381436582816240526132603232614051824154314321326082306120312042866184603232616431423161206184645360323261548043803210618464536582408153804380318082508150) = box36653_7_gram284_run40 :=
  run_from_eq row36653Orientation.signs 8 34 0x108481644063645381436582816240526132603232614051824154314321326082306120312042866184603232616431423161206184645360323261548043803210618464536582408153804380318082508150 box36653_7_gram284_run0_eq (run_from_eq row36653Orientation.signs 8 26 0x1084816440636453814365828162405261326032326140518241543143213260823061203120428661846032326164314231612061846453603232615480438032106184 box36653_7_gram284_run8_eq (run_from_eq row36653Orientation.signs 8 18 0x10848164406364538143658281624052613260323261405182415431432132608230612031204286618460323261643142316120 box36653_7_gram284_run16_eq (run_from_eq row36653Orientation.signs 8 10 0x108481644063645381436582816240526132603232614051824154314321326082306120 box36653_7_gram284_run24_eq (run_from_eq row36653Orientation.signs 8 2 0x1084816440636453814365828162405261326032 box36653_7_gram284_run32_eq (box36653_7_gram284_run40_eq)))))

def box36653_7_gram284 : Tree 11 := .close 42 0x108481644063645381436582816240526132603232614051824154314321326082306120312042866184603232616431423161206184645360323261548043803210618464536582408153804380318082508150
private theorem box36653_7_gram284_checked : box36653_7_gram284.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram283_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram284_run (by decide +kernel)

private def box36653_7_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram283_right.bind (run row36653Orientation.signs 8 0x40324251405132415431432153203120428654636453658232618241423143803260612042866184603240516431548043803210618464834051548053804380318082508150))).map Grid.toRows)
private def box36653_7_gram285_run0 : Option (Grid 11) := box36653_7_gram285_run0Rows.map Grid.ofRows
private theorem box36653_7_gram285_run0_eq : (box36653_7_gram283_right.bind (run row36653Orientation.signs 8 0x40324251405132415431432153203120428654636453658232618241423143803260612042866184603240516431548043803210618464834051548053804380318082508150)) = box36653_7_gram285_run0 := by decide +kernel

private def box36653_7_gram285_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram285_run0.bind (run row36653Orientation.signs 8 0x403242514051324154314321532031204286546364536582326182414231438032606120428661846032405164315480438032106184))).map Grid.toRows)
private def box36653_7_gram285_run8 : Option (Grid 11) := box36653_7_gram285_run8Rows.map Grid.ofRows
private theorem box36653_7_gram285_run8_eq : (box36653_7_gram285_run0.bind (run row36653Orientation.signs 8 0x403242514051324154314321532031204286546364536582326182414231438032606120428661846032405164315480438032106184)) = box36653_7_gram285_run8 := by decide +kernel

private def box36653_7_gram285_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram285_run8.bind (run row36653Orientation.signs 8 0x4032425140513241543143215320312042865463645365823261824142314380326061204286))).map Grid.toRows)
private def box36653_7_gram285_run16 : Option (Grid 11) := box36653_7_gram285_run16Rows.map Grid.ofRows
private theorem box36653_7_gram285_run16_eq : (box36653_7_gram285_run8.bind (run row36653Orientation.signs 8 0x4032425140513241543143215320312042865463645365823261824142314380326061204286)) = box36653_7_gram285_run16 := by decide +kernel

private def box36653_7_gram285_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram285_run16.bind (run row36653Orientation.signs 8 0x40324251405132415431432153203120428654636453))).map Grid.toRows)
private def box36653_7_gram285_run24 : Option (Grid 11) := box36653_7_gram285_run24Rows.map Grid.ofRows
private theorem box36653_7_gram285_run24_eq : (box36653_7_gram285_run16.bind (run row36653Orientation.signs 8 0x40324251405132415431432153203120428654636453)) = box36653_7_gram285_run24 := by decide +kernel

private def box36653_7_gram285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram285_run24.bind (run row36653Orientation.signs 3 0x403242514051))).map Grid.toRows)
private def box36653_7_gram285_run32 : Option (Grid 11) := box36653_7_gram285_run32Rows.map Grid.ofRows
private theorem box36653_7_gram285_run32_eq : (box36653_7_gram285_run24.bind (run row36653Orientation.signs 3 0x403242514051)) = box36653_7_gram285_run32 := by decide +kernel

private theorem box36653_7_gram285_run : box36653_7_gram283_right.bind (run row36653Orientation.signs 35 0x40324251405132415431432153203120428654636453658232618241423143803260612042866184603240516431548043803210618464834051548053804380318082508150) = box36653_7_gram285_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0x40324251405132415431432153203120428654636453658232618241423143803260612042866184603240516431548043803210618464834051548053804380318082508150 box36653_7_gram285_run0_eq (run_from_eq row36653Orientation.signs 8 19 0x403242514051324154314321532031204286546364536582326182414231438032606120428661846032405164315480438032106184 box36653_7_gram285_run8_eq (run_from_eq row36653Orientation.signs 8 11 0x4032425140513241543143215320312042865463645365823261824142314380326061204286 box36653_7_gram285_run16_eq (run_from_eq row36653Orientation.signs 8 3 0x40324251405132415431432153203120428654636453 box36653_7_gram285_run24_eq (box36653_7_gram285_run32_eq))))

def box36653_7_gram285 : Tree 11 := .close 35 0x40324251405132415431432153203120428654636453658232618241423143803260612042866184603240516431548043803210618464834051548053804380318082508150
private theorem box36653_7_gram285_checked : box36653_7_gram285.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram283_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram285_run (by decide +kernel)

def box36653_7_gram283 : Tree 11 := .split 7 0x6120603253104251318081502150 0 8 (83614375205027) box36653_7_gram284 box36653_7_gram285
private theorem box36653_7_gram283_checked : box36653_7_gram283.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram279_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram283_run box36653_7_gram283_left_eq box36653_7_gram283_right_eq box36653_7_gram284_checked box36653_7_gram285_checked

def box36653_7_gram279 : Tree 11 := .split 0 0x0 0 5 (184985290096838) box36653_7_gram280 box36653_7_gram283
private theorem box36653_7_gram279_checked : box36653_7_gram279.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram278_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram279_run box36653_7_gram279_left_eq box36653_7_gram279_right_eq box36653_7_gram280_checked box36653_7_gram283_checked

private theorem box36653_7_gram286_run : box36653_7_gram278_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram278_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram278_right

private def box36653_7_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram278_right 0 0 0 5 (184985290096838) false).map Grid.toRows)
private def box36653_7_gram286_left : Option (Grid 11) := box36653_7_gram286_leftRows.map Grid.ofRows
private theorem box36653_7_gram286_left_eq : splitChild? row36653Orientation.signs box36653_7_gram278_right 0 0 0 5 (184985290096838) false = box36653_7_gram286_left := by decide +kernel

private def box36653_7_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram278_right 0 0 0 5 (184985290096838) true).map Grid.toRows)
private def box36653_7_gram286_right : Option (Grid 11) := box36653_7_gram286_rightRows.map Grid.ofRows
private theorem box36653_7_gram286_right_eq : splitChild? row36653Orientation.signs box36653_7_gram278_right 0 0 0 5 (184985290096838) true = box36653_7_gram286_right := by decide +kernel

private def box36653_7_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram286_left.bind (run row36653Orientation.signs 8 0x632161a03180a1508150321060a880a5a68563856184a08364536543658253804380a18031808250815053a880a5a083a340a085a05243805310a28540813180825081502150))).map Grid.toRows)
private def box36653_7_gram287_run0 : Option (Grid 11) := box36653_7_gram287_run0Rows.map Grid.ofRows
private theorem box36653_7_gram287_run0_eq : (box36653_7_gram286_left.bind (run row36653Orientation.signs 8 0x632161a03180a1508150321060a880a5a68563856184a08364536543658253804380a18031808250815053a880a5a083a340a085a05243805310a28540813180825081502150)) = box36653_7_gram287_run0 := by decide +kernel

private def box36653_7_gram287_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram287_run0.bind (run row36653Orientation.signs 8 0x632161a03180a1508150321060a880a5a68563856184a08364536543658253804380a18031808250815053a880a5a083a340a085a052))).map Grid.toRows)
private def box36653_7_gram287_run8 : Option (Grid 11) := box36653_7_gram287_run8Rows.map Grid.ofRows
private theorem box36653_7_gram287_run8_eq : (box36653_7_gram287_run0.bind (run row36653Orientation.signs 8 0x632161a03180a1508150321060a880a5a68563856184a08364536543658253804380a18031808250815053a880a5a083a340a085a052)) = box36653_7_gram287_run8 := by decide +kernel

private def box36653_7_gram287_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram287_run8.bind (run row36653Orientation.signs 8 0x632161a03180a1508150321060a880a5a68563856184a08364536543658253804380a1803180))).map Grid.toRows)
private def box36653_7_gram287_run16 : Option (Grid 11) := box36653_7_gram287_run16Rows.map Grid.ofRows
private theorem box36653_7_gram287_run16_eq : (box36653_7_gram287_run8.bind (run row36653Orientation.signs 8 0x632161a03180a1508150321060a880a5a68563856184a08364536543658253804380a1803180)) = box36653_7_gram287_run16 := by decide +kernel

private def box36653_7_gram287_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram287_run16.bind (run row36653Orientation.signs 8 0x632161a03180a1508150321060a880a5a68563856184))).map Grid.toRows)
private def box36653_7_gram287_run24 : Option (Grid 11) := box36653_7_gram287_run24Rows.map Grid.ofRows
private theorem box36653_7_gram287_run24_eq : (box36653_7_gram287_run16.bind (run row36653Orientation.signs 8 0x632161a03180a1508150321060a880a5a68563856184)) = box36653_7_gram287_run24 := by decide +kernel

private def box36653_7_gram287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram287_run24.bind (run row36653Orientation.signs 3 0x632161a03180))).map Grid.toRows)
private def box36653_7_gram287_run32 : Option (Grid 11) := box36653_7_gram287_run32Rows.map Grid.ofRows
private theorem box36653_7_gram287_run32_eq : (box36653_7_gram287_run24.bind (run row36653Orientation.signs 3 0x632161a03180)) = box36653_7_gram287_run32 := by decide +kernel

private theorem box36653_7_gram287_run : box36653_7_gram286_left.bind (run row36653Orientation.signs 35 0x632161a03180a1508150321060a880a5a68563856184a08364536543658253804380a18031808250815053a880a5a083a340a085a05243805310a28540813180825081502150) = box36653_7_gram287_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0x632161a03180a1508150321060a880a5a68563856184a08364536543658253804380a18031808250815053a880a5a083a340a085a05243805310a28540813180825081502150 box36653_7_gram287_run0_eq (run_from_eq row36653Orientation.signs 8 19 0x632161a03180a1508150321060a880a5a68563856184a08364536543658253804380a18031808250815053a880a5a083a340a085a052 box36653_7_gram287_run8_eq (run_from_eq row36653Orientation.signs 8 11 0x632161a03180a1508150321060a880a5a68563856184a08364536543658253804380a1803180 box36653_7_gram287_run16_eq (run_from_eq row36653Orientation.signs 8 3 0x632161a03180a1508150321060a880a5a68563856184 box36653_7_gram287_run24_eq (box36653_7_gram287_run32_eq))))

def box36653_7_gram287 : Tree 11 := .close 35 0x632161a03180a1508150321060a880a5a68563856184a08364536543658253804380a18031808250815053a880a5a083a340a085a05243805310a28540813180825081502150
private theorem box36653_7_gram287_checked : box36653_7_gram287.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram286_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram287_run (by decide +kernel)

private def box36653_7_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram286_right.bind (run row36653Orientation.signs 6 0x531042104081318081502150))).map Grid.toRows)
private def box36653_7_gram288_run0 : Option (Grid 11) := box36653_7_gram288_run0Rows.map Grid.ofRows
private theorem box36653_7_gram288_run0_eq : (box36653_7_gram286_right.bind (run row36653Orientation.signs 6 0x531042104081318081502150)) = box36653_7_gram288_run0 := by decide +kernel

private theorem box36653_7_gram288_run : box36653_7_gram286_right.bind (run row36653Orientation.signs 6 0x531042104081318081502150) = box36653_7_gram288_run0 :=
  box36653_7_gram288_run0_eq

private def box36653_7_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram288_run0 0 0 0 8 (83614375205027) false).map Grid.toRows)
private def box36653_7_gram288_left : Option (Grid 11) := box36653_7_gram288_leftRows.map Grid.ofRows
private theorem box36653_7_gram288_left_eq : splitChild? row36653Orientation.signs box36653_7_gram288_run0 0 0 0 8 (83614375205027) false = box36653_7_gram288_left := by decide +kernel

private def box36653_7_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram288_run0 0 0 0 8 (83614375205027) true).map Grid.toRows)
private def box36653_7_gram288_right : Option (Grid 11) := box36653_7_gram288_rightRows.map Grid.ofRows
private theorem box36653_7_gram288_right_eq : splitChild? row36653Orientation.signs box36653_7_gram288_run0 0 0 0 8 (83614375205027) true = box36653_7_gram288_right := by decide +kernel

private def box36653_7_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram288_left.bind (run row36653Orientation.signs 8 0x40866084406360323261405143806120321061846084546364536582408153804380318082508150))).map Grid.toRows)
private def box36653_7_gram289_run0 : Option (Grid 11) := box36653_7_gram289_run0Rows.map Grid.ofRows
private theorem box36653_7_gram289_run0_eq : (box36653_7_gram288_left.bind (run row36653Orientation.signs 8 0x40866084406360323261405143806120321061846084546364536582408153804380318082508150)) = box36653_7_gram289_run0 := by decide +kernel

private def box36653_7_gram289_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram289_run0.bind (run row36653Orientation.signs 8 0x408660844063603232614051438061203210618460845463))).map Grid.toRows)
private def box36653_7_gram289_run8 : Option (Grid 11) := box36653_7_gram289_run8Rows.map Grid.ofRows
private theorem box36653_7_gram289_run8_eq : (box36653_7_gram289_run0.bind (run row36653Orientation.signs 8 0x408660844063603232614051438061203210618460845463)) = box36653_7_gram289_run8 := by decide +kernel

private def box36653_7_gram289_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram289_run8.bind (run row36653Orientation.signs 4 0x4086608440636032))).map Grid.toRows)
private def box36653_7_gram289_run16 : Option (Grid 11) := box36653_7_gram289_run16Rows.map Grid.ofRows
private theorem box36653_7_gram289_run16_eq : (box36653_7_gram289_run8.bind (run row36653Orientation.signs 4 0x4086608440636032)) = box36653_7_gram289_run16 := by decide +kernel

private theorem box36653_7_gram289_run : box36653_7_gram288_left.bind (run row36653Orientation.signs 20 0x40866084406360323261405143806120321061846084546364536582408153804380318082508150) = box36653_7_gram289_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x40866084406360323261405143806120321061846084546364536582408153804380318082508150 box36653_7_gram289_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x408660844063603232614051438061203210618460845463 box36653_7_gram289_run8_eq (box36653_7_gram289_run16_eq))

def box36653_7_gram289 : Tree 11 := .close 20 0x40866084406360323261405143806120321061846084546364536582408153804380318082508150
private theorem box36653_7_gram289_checked : box36653_7_gram289.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram288_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram289_run (by decide +kernel)

private def box36653_7_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram288_right.bind (run row36653Orientation.signs 8 0x21a521a4a152a142a2414286a285a18564536582423153804380318082508150))).map Grid.toRows)
private def box36653_7_gram290_run0 : Option (Grid 11) := box36653_7_gram290_run0Rows.map Grid.ofRows
private theorem box36653_7_gram290_run0_eq : (box36653_7_gram288_right.bind (run row36653Orientation.signs 8 0x21a521a4a152a142a2414286a285a18564536582423153804380318082508150)) = box36653_7_gram290_run0 := by decide +kernel

private def box36653_7_gram290_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram290_run0.bind (run row36653Orientation.signs 8 0x21a521a4a152a142a2414286a285a185))).map Grid.toRows)
private def box36653_7_gram290_run8 : Option (Grid 11) := box36653_7_gram290_run8Rows.map Grid.ofRows
private theorem box36653_7_gram290_run8_eq : (box36653_7_gram290_run0.bind (run row36653Orientation.signs 8 0x21a521a4a152a142a2414286a285a185)) = box36653_7_gram290_run8 := by decide +kernel

private theorem box36653_7_gram290_run : box36653_7_gram288_right.bind (run row36653Orientation.signs 16 0x21a521a4a152a142a2414286a285a18564536582423153804380318082508150) = box36653_7_gram290_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x21a521a4a152a142a2414286a285a18564536582423153804380318082508150 box36653_7_gram290_run0_eq (box36653_7_gram290_run8_eq)

def box36653_7_gram290 : Tree 11 := .close 16 0x21a521a4a152a142a2414286a285a18564536582423153804380318082508150
private theorem box36653_7_gram290_checked : box36653_7_gram290.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram288_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram290_run (by decide +kernel)

def box36653_7_gram288 : Tree 11 := .split 6 0x531042104081318081502150 0 8 (83614375205027) box36653_7_gram289 box36653_7_gram290
private theorem box36653_7_gram288_checked : box36653_7_gram288.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram286_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram288_run box36653_7_gram288_left_eq box36653_7_gram288_right_eq box36653_7_gram289_checked box36653_7_gram290_checked

def box36653_7_gram286 : Tree 11 := .split 0 0x0 0 5 (184985290096838) box36653_7_gram287 box36653_7_gram288
private theorem box36653_7_gram286_checked : box36653_7_gram286.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram278_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram286_run box36653_7_gram286_left_eq box36653_7_gram286_right_eq box36653_7_gram287_checked box36653_7_gram288_checked

def box36653_7_gram278 : Tree 11 := .split 0 0x0 5 8 (-70943010843553) box36653_7_gram279 box36653_7_gram286
private theorem box36653_7_gram278_checked : box36653_7_gram278.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram272_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram278_run box36653_7_gram278_left_eq box36653_7_gram278_right_eq box36653_7_gram279_checked box36653_7_gram286_checked

def box36653_7_gram272 : Tree 11 := .split 1 0x2150 0 8 (70943010843551) box36653_7_gram273 box36653_7_gram278
private theorem box36653_7_gram272_checked : box36653_7_gram272.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram262_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram272_run box36653_7_gram272_left_eq box36653_7_gram272_right_eq box36653_7_gram273_checked box36653_7_gram278_checked

def box36653_7_gram262 : Tree 11 := .split 0 0x0 0 5 (172313925735362) box36653_7_gram263 box36653_7_gram272
private theorem box36653_7_gram262_checked : box36653_7_gram262.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram250_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram262_run box36653_7_gram262_left_eq box36653_7_gram262_right_eq box36653_7_gram263_checked box36653_7_gram272_checked

def box36653_7_gram250 : Tree 11 := .split 0 0x0 0 8 (45600282120599) box36653_7_gram251 box36653_7_gram262
private theorem box36653_7_gram250_checked : box36653_7_gram250.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram249_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram250_run box36653_7_gram250_left_eq box36653_7_gram250_right_eq box36653_7_gram251_checked box36653_7_gram262_checked

private theorem box36653_7_gram291_run : box36653_7_gram249_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram249_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram249_right

private def box36653_7_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram249_right 0 0 0 8 (45600282120599) false).map Grid.toRows)
private def box36653_7_gram291_left : Option (Grid 11) := box36653_7_gram291_leftRows.map Grid.ofRows
private theorem box36653_7_gram291_left_eq : splitChild? row36653Orientation.signs box36653_7_gram249_right 0 0 0 8 (45600282120599) false = box36653_7_gram291_left := by decide +kernel

private def box36653_7_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram249_right 0 0 0 8 (45600282120599) true).map Grid.toRows)
private def box36653_7_gram291_right : Option (Grid 11) := box36653_7_gram291_rightRows.map Grid.ofRows
private theorem box36653_7_gram291_right_eq : splitChild? row36653Orientation.signs box36653_7_gram249_right 0 0 0 8 (45600282120599) true = box36653_7_gram291_right := by decide +kernel

private theorem box36653_7_gram292_run : box36653_7_gram291_left.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram291_left :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram291_left

private def box36653_7_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram291_left 0 0 0 5 (172313925735362) false).map Grid.toRows)
private def box36653_7_gram292_left : Option (Grid 11) := box36653_7_gram292_leftRows.map Grid.ofRows
private theorem box36653_7_gram292_left_eq : splitChild? row36653Orientation.signs box36653_7_gram291_left 0 0 0 5 (172313925735362) false = box36653_7_gram292_left := by decide +kernel

private def box36653_7_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram291_left 0 0 0 5 (172313925735362) true).map Grid.toRows)
private def box36653_7_gram292_right : Option (Grid 11) := box36653_7_gram292_rightRows.map Grid.ofRows
private theorem box36653_7_gram292_right_eq : splitChild? row36653Orientation.signs box36653_7_gram291_left 0 0 0 5 (172313925735362) true = box36653_7_gram292_right := by decide +kernel

private def box36653_7_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram292_left.bind (run row36653Orientation.signs 8 0x80646052405164805480645065206085605240515480652060856582408182508150))).map Grid.toRows)
private def box36653_7_gram293_run0 : Option (Grid 11) := box36653_7_gram293_run0Rows.map Grid.ofRows
private theorem box36653_7_gram293_run0_eq : (box36653_7_gram292_left.bind (run row36653Orientation.signs 8 0x80646052405164805480645065206085605240515480652060856582408182508150)) = box36653_7_gram293_run0 := by decide +kernel

private def box36653_7_gram293_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram293_run0.bind (run row36653Orientation.signs 8 0x806460524051648054806450652060856052))).map Grid.toRows)
private def box36653_7_gram293_run8 : Option (Grid 11) := box36653_7_gram293_run8Rows.map Grid.ofRows
private theorem box36653_7_gram293_run8_eq : (box36653_7_gram293_run0.bind (run row36653Orientation.signs 8 0x806460524051648054806450652060856052)) = box36653_7_gram293_run8 := by decide +kernel

private def box36653_7_gram293_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram293_run8.bind (run row36653Orientation.signs 1 0x8064))).map Grid.toRows)
private def box36653_7_gram293_run16 : Option (Grid 11) := box36653_7_gram293_run16Rows.map Grid.ofRows
private theorem box36653_7_gram293_run16_eq : (box36653_7_gram293_run8.bind (run row36653Orientation.signs 1 0x8064)) = box36653_7_gram293_run16 := by decide +kernel

private theorem box36653_7_gram293_run : box36653_7_gram292_left.bind (run row36653Orientation.signs 17 0x80646052405164805480645065206085605240515480652060856582408182508150) = box36653_7_gram293_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x80646052405164805480645065206085605240515480652060856582408182508150 box36653_7_gram293_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x806460524051648054806450652060856052 box36653_7_gram293_run8_eq (box36653_7_gram293_run16_eq))

def box36653_7_gram293 : Tree 11 := .close 17 0x80646052405164805480645065206085605240515480652060856582408182508150
private theorem box36653_7_gram293_checked : box36653_7_gram293.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram292_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram293_run (by decide +kernel)

private def box36653_7_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram292_right.bind (run row36653Orientation.signs 8 0xa05253103210a285658240813180825081502150))).map Grid.toRows)
private def box36653_7_gram294_run0 : Option (Grid 11) := box36653_7_gram294_run0Rows.map Grid.ofRows
private theorem box36653_7_gram294_run0_eq : (box36653_7_gram292_right.bind (run row36653Orientation.signs 8 0xa05253103210a285658240813180825081502150)) = box36653_7_gram294_run0 := by decide +kernel

private def box36653_7_gram294_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram294_run0.bind (run row36653Orientation.signs 2 0xa0525310))).map Grid.toRows)
private def box36653_7_gram294_run8 : Option (Grid 11) := box36653_7_gram294_run8Rows.map Grid.ofRows
private theorem box36653_7_gram294_run8_eq : (box36653_7_gram294_run0.bind (run row36653Orientation.signs 2 0xa0525310)) = box36653_7_gram294_run8 := by decide +kernel

private theorem box36653_7_gram294_run : box36653_7_gram292_right.bind (run row36653Orientation.signs 10 0xa05253103210a285658240813180825081502150) = box36653_7_gram294_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa05253103210a285658240813180825081502150 box36653_7_gram294_run0_eq (box36653_7_gram294_run8_eq)

private def box36653_7_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram294_run8 0 0 5 8 (-20257553397647) false).map Grid.toRows)
private def box36653_7_gram294_left : Option (Grid 11) := box36653_7_gram294_leftRows.map Grid.ofRows
private theorem box36653_7_gram294_left_eq : splitChild? row36653Orientation.signs box36653_7_gram294_run8 0 0 5 8 (-20257553397647) false = box36653_7_gram294_left := by decide +kernel

private def box36653_7_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram294_run8 0 0 5 8 (-20257553397647) true).map Grid.toRows)
private def box36653_7_gram294_right : Option (Grid 11) := box36653_7_gram294_rightRows.map Grid.ofRows
private theorem box36653_7_gram294_right_eq : splitChild? row36653Orientation.signs box36653_7_gram294_run8 0 0 5 8 (-20257553397647) true = box36653_7_gram294_right := by decide +kernel

private def box36653_7_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram294_left.bind (run row36653Orientation.signs 8 0x408660846052405164a054806520a685a0856085658240515480))).map Grid.toRows)
private def box36653_7_gram295_run0 : Option (Grid 11) := box36653_7_gram295_run0Rows.map Grid.ofRows
private theorem box36653_7_gram295_run0_eq : (box36653_7_gram294_left.bind (run row36653Orientation.signs 8 0x408660846052405164a054806520a685a0856085658240515480)) = box36653_7_gram295_run0 := by decide +kernel

private def box36653_7_gram295_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram295_run0.bind (run row36653Orientation.signs 5 0x408660846052405164a0))).map Grid.toRows)
private def box36653_7_gram295_run8 : Option (Grid 11) := box36653_7_gram295_run8Rows.map Grid.ofRows
private theorem box36653_7_gram295_run8_eq : (box36653_7_gram295_run0.bind (run row36653Orientation.signs 5 0x408660846052405164a0)) = box36653_7_gram295_run8 := by decide +kernel

private theorem box36653_7_gram295_run : box36653_7_gram294_left.bind (run row36653Orientation.signs 13 0x408660846052405164a054806520a685a0856085658240515480) = box36653_7_gram295_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x408660846052405164a054806520a685a0856085658240515480 box36653_7_gram295_run0_eq (box36653_7_gram295_run8_eq)

def box36653_7_gram295 : Tree 11 := .close 13 0x408660846052405164a054806520a685a0856085658240515480
private theorem box36653_7_gram295_checked : box36653_7_gram295.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram294_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram295_run (by decide +kernel)

private def box36653_7_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram294_right.bind (run row36653Orientation.signs 8 0x206565846084546354a1405164a0a68065805480652054a8a6854385a185a085608560526532408153808150))).map Grid.toRows)
private def box36653_7_gram296_run0 : Option (Grid 11) := box36653_7_gram296_run0Rows.map Grid.ofRows
private theorem box36653_7_gram296_run0_eq : (box36653_7_gram294_right.bind (run row36653Orientation.signs 8 0x206565846084546354a1405164a0a68065805480652054a8a6854385a185a085608560526532408153808150)) = box36653_7_gram296_run0 := by decide +kernel

private def box36653_7_gram296_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram296_run0.bind (run row36653Orientation.signs 8 0x206565846084546354a1405164a0a68065805480652054a8a6854385))).map Grid.toRows)
private def box36653_7_gram296_run8 : Option (Grid 11) := box36653_7_gram296_run8Rows.map Grid.ofRows
private theorem box36653_7_gram296_run8_eq : (box36653_7_gram296_run0.bind (run row36653Orientation.signs 8 0x206565846084546354a1405164a0a68065805480652054a8a6854385)) = box36653_7_gram296_run8 := by decide +kernel

private def box36653_7_gram296_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram296_run8.bind (run row36653Orientation.signs 6 0x206565846084546354a14051))).map Grid.toRows)
private def box36653_7_gram296_run16 : Option (Grid 11) := box36653_7_gram296_run16Rows.map Grid.ofRows
private theorem box36653_7_gram296_run16_eq : (box36653_7_gram296_run8.bind (run row36653Orientation.signs 6 0x206565846084546354a14051)) = box36653_7_gram296_run16 := by decide +kernel

private theorem box36653_7_gram296_run : box36653_7_gram294_right.bind (run row36653Orientation.signs 22 0x206565846084546354a1405164a0a68065805480652054a8a6854385a185a085608560526532408153808150) = box36653_7_gram296_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x206565846084546354a1405164a0a68065805480652054a8a6854385a185a085608560526532408153808150 box36653_7_gram296_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x206565846084546354a1405164a0a68065805480652054a8a6854385 box36653_7_gram296_run8_eq (box36653_7_gram296_run16_eq))

def box36653_7_gram296 : Tree 11 := .close 22 0x206565846084546354a1405164a0a68065805480652054a8a6854385a185a085608560526532408153808150
private theorem box36653_7_gram296_checked : box36653_7_gram296.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram294_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram296_run (by decide +kernel)

def box36653_7_gram294 : Tree 11 := .split 10 0xa05253103210a285658240813180825081502150 5 8 (-20257553397647) box36653_7_gram295 box36653_7_gram296
private theorem box36653_7_gram294_checked : box36653_7_gram294.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram292_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram294_run box36653_7_gram294_left_eq box36653_7_gram294_right_eq box36653_7_gram295_checked box36653_7_gram296_checked

def box36653_7_gram292 : Tree 11 := .split 0 0x0 0 5 (172313925735362) box36653_7_gram293 box36653_7_gram294
private theorem box36653_7_gram292_checked : box36653_7_gram292.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram291_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram292_run box36653_7_gram292_left_eq box36653_7_gram292_right_eq box36653_7_gram293_checked box36653_7_gram294_checked

private theorem box36653_7_gram297_run : box36653_7_gram291_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram291_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram291_right

private def box36653_7_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram291_right 0 0 0 5 (172313925735362) false).map Grid.toRows)
private def box36653_7_gram297_left : Option (Grid 11) := box36653_7_gram297_leftRows.map Grid.ofRows
private theorem box36653_7_gram297_left_eq : splitChild? row36653Orientation.signs box36653_7_gram291_right 0 0 0 5 (172313925735362) false = box36653_7_gram297_left := by decide +kernel

private def box36653_7_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram291_right 0 0 0 5 (172313925735362) true).map Grid.toRows)
private def box36653_7_gram297_right : Option (Grid 11) := box36653_7_gram297_rightRows.map Grid.ofRows
private theorem box36653_7_gram297_right_eq : splitChild? row36653Orientation.signs box36653_7_gram291_right 0 0 0 5 (172313925735362) true = box36653_7_gram297_right := by decide +kernel

private def box36653_7_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram297_left.bind (run row36653Orientation.signs 8 0x5042425140515420426364323240421042866453438053406520604354a1405154804380a185405154808250815021505310))).map Grid.toRows)
private def box36653_7_gram298_run0 : Option (Grid 11) := box36653_7_gram298_run0Rows.map Grid.ofRows
private theorem box36653_7_gram298_run0_eq : (box36653_7_gram297_left.bind (run row36653Orientation.signs 8 0x5042425140515420426364323240421042866453438053406520604354a1405154804380a185405154808250815021505310)) = box36653_7_gram298_run0 := by decide +kernel

private def box36653_7_gram298_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram298_run0.bind (run row36653Orientation.signs 8 0x5042425140515420426364323240421042866453438053406520604354a140515480))).map Grid.toRows)
private def box36653_7_gram298_run8 : Option (Grid 11) := box36653_7_gram298_run8Rows.map Grid.ofRows
private theorem box36653_7_gram298_run8_eq : (box36653_7_gram298_run0.bind (run row36653Orientation.signs 8 0x5042425140515420426364323240421042866453438053406520604354a140515480)) = box36653_7_gram298_run8 := by decide +kernel

private def box36653_7_gram298_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram298_run8.bind (run row36653Orientation.signs 8 0x504242514051542042636432324042104286))).map Grid.toRows)
private def box36653_7_gram298_run16 : Option (Grid 11) := box36653_7_gram298_run16Rows.map Grid.ofRows
private theorem box36653_7_gram298_run16_eq : (box36653_7_gram298_run8.bind (run row36653Orientation.signs 8 0x504242514051542042636432324042104286)) = box36653_7_gram298_run16 := by decide +kernel

private def box36653_7_gram298_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram298_run16.bind (run row36653Orientation.signs 1 0x5042))).map Grid.toRows)
private def box36653_7_gram298_run24 : Option (Grid 11) := box36653_7_gram298_run24Rows.map Grid.ofRows
private theorem box36653_7_gram298_run24_eq : (box36653_7_gram298_run16.bind (run row36653Orientation.signs 1 0x5042)) = box36653_7_gram298_run24 := by decide +kernel

private theorem box36653_7_gram298_run : box36653_7_gram297_left.bind (run row36653Orientation.signs 25 0x5042425140515420426364323240421042866453438053406520604354a1405154804380a185405154808250815021505310) = box36653_7_gram298_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x5042425140515420426364323240421042866453438053406520604354a1405154804380a185405154808250815021505310 box36653_7_gram298_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x5042425140515420426364323240421042866453438053406520604354a140515480 box36653_7_gram298_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x504242514051542042636432324042104286 box36653_7_gram298_run16_eq (box36653_7_gram298_run24_eq)))

def box36653_7_gram298 : Tree 11 := .close 25 0x5042425140515420426364323240421042866453438053406520604354a1405154804380a185405154808250815021505310
private theorem box36653_7_gram298_checked : box36653_7_gram298.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram297_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram298_run (by decide +kernel)

private def box36653_7_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram297_right.bind (run row36653Orientation.signs 6 0x54a15310a185318081502150))).map Grid.toRows)
private def box36653_7_gram299_run0 : Option (Grid 11) := box36653_7_gram299_run0Rows.map Grid.ofRows
private theorem box36653_7_gram299_run0_eq : (box36653_7_gram297_right.bind (run row36653Orientation.signs 6 0x54a15310a185318081502150)) = box36653_7_gram299_run0 := by decide +kernel

private theorem box36653_7_gram299_run : box36653_7_gram297_right.bind (run row36653Orientation.signs 6 0x54a15310a185318081502150) = box36653_7_gram299_run0 :=
  box36653_7_gram299_run0_eq

private def box36653_7_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram299_run0 0 0 5 8 (-20257553397647) false).map Grid.toRows)
private def box36653_7_gram299_left : Option (Grid 11) := box36653_7_gram299_leftRows.map Grid.ofRows
private theorem box36653_7_gram299_left_eq : splitChild? row36653Orientation.signs box36653_7_gram299_run0 0 0 5 8 (-20257553397647) false = box36653_7_gram299_left := by decide +kernel

private def box36653_7_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram299_run0 0 0 5 8 (-20257553397647) true).map Grid.toRows)
private def box36653_7_gram299_right : Option (Grid 11) := box36653_7_gram299_rightRows.map Grid.ofRows
private theorem box36653_7_gram299_right_eq : splitChild? row36653Orientation.signs box36653_7_gram299_run0 0 0 5 8 (-20257553397647) true = box36653_7_gram299_right := by decide +kernel

private def box36653_7_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram299_left.bind (run row36653Orientation.signs 8 0x40515480a05254a140515480a285a185405154808250))).map Grid.toRows)
private def box36653_7_gram300_run0 : Option (Grid 11) := box36653_7_gram300_run0Rows.map Grid.ofRows
private theorem box36653_7_gram300_run0_eq : (box36653_7_gram299_left.bind (run row36653Orientation.signs 8 0x40515480a05254a140515480a285a185405154808250)) = box36653_7_gram300_run0 := by decide +kernel

private def box36653_7_gram300_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram300_run0.bind (run row36653Orientation.signs 3 0x40515480a052))).map Grid.toRows)
private def box36653_7_gram300_run8 : Option (Grid 11) := box36653_7_gram300_run8Rows.map Grid.ofRows
private theorem box36653_7_gram300_run8_eq : (box36653_7_gram300_run0.bind (run row36653Orientation.signs 3 0x40515480a052)) = box36653_7_gram300_run8 := by decide +kernel

private theorem box36653_7_gram300_run : box36653_7_gram299_left.bind (run row36653Orientation.signs 11 0x40515480a05254a140515480a285a185405154808250) = box36653_7_gram300_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x40515480a05254a140515480a285a185405154808250 box36653_7_gram300_run0_eq (box36653_7_gram300_run8_eq)

private def box36653_7_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram300_run8 0 0 0 8 (70943010843551) false).map Grid.toRows)
private def box36653_7_gram300_left : Option (Grid 11) := box36653_7_gram300_leftRows.map Grid.ofRows
private theorem box36653_7_gram300_left_eq : splitChild? row36653Orientation.signs box36653_7_gram300_run8 0 0 0 8 (70943010843551) false = box36653_7_gram300_left := by decide +kernel

private def box36653_7_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram300_run8 0 0 0 8 (70943010843551) true).map Grid.toRows)
private def box36653_7_gram300_right : Option (Grid 11) := box36653_7_gram300_rightRows.map Grid.ofRows
private theorem box36653_7_gram300_right_eq : splitChild? row36653Orientation.signs box36653_7_gram300_run8 0 0 0 8 (70943010843551) true = box36653_7_gram300_right := by decide +kernel

private def box36653_7_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram300_left.bind (run row36653Orientation.signs 8 0x21a4a1542154546342636532438032405410421042866453658240515480538043808250))).map Grid.toRows)
private def box36653_7_gram301_run0 : Option (Grid 11) := box36653_7_gram301_run0Rows.map Grid.ofRows
private theorem box36653_7_gram301_run0_eq : (box36653_7_gram300_left.bind (run row36653Orientation.signs 8 0x21a4a1542154546342636532438032405410421042866453658240515480538043808250)) = box36653_7_gram301_run0 := by decide +kernel

private def box36653_7_gram301_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram301_run0.bind (run row36653Orientation.signs 8 0x21a4a15421545463426365324380324054104210))).map Grid.toRows)
private def box36653_7_gram301_run8 : Option (Grid 11) := box36653_7_gram301_run8Rows.map Grid.ofRows
private theorem box36653_7_gram301_run8_eq : (box36653_7_gram301_run0.bind (run row36653Orientation.signs 8 0x21a4a15421545463426365324380324054104210)) = box36653_7_gram301_run8 := by decide +kernel

private def box36653_7_gram301_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram301_run8.bind (run row36653Orientation.signs 2 0x21a4a154))).map Grid.toRows)
private def box36653_7_gram301_run16 : Option (Grid 11) := box36653_7_gram301_run16Rows.map Grid.ofRows
private theorem box36653_7_gram301_run16_eq : (box36653_7_gram301_run8.bind (run row36653Orientation.signs 2 0x21a4a154)) = box36653_7_gram301_run16 := by decide +kernel

private theorem box36653_7_gram301_run : box36653_7_gram300_left.bind (run row36653Orientation.signs 18 0x21a4a1542154546342636532438032405410421042866453658240515480538043808250) = box36653_7_gram301_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x21a4a1542154546342636532438032405410421042866453658240515480538043808250 box36653_7_gram301_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x21a4a15421545463426365324380324054104210 box36653_7_gram301_run8_eq (box36653_7_gram301_run16_eq))

def box36653_7_gram301 : Tree 11 := .close 18 0x21a4a1542154546342636532438032405410421042866453658240515480538043808250
private theorem box36653_7_gram301_checked : box36653_7_gram301.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram300_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram301_run (by decide +kernel)

private def box36653_7_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram300_right.bind (run row36653Orientation.signs 8 0x4032326140514231316032405420612061844263645360526532324053a842866453654354a143803260a340421053a8a185a384604365824051548053804380318082508150))).map Grid.toRows)
private def box36653_7_gram302_run0 : Option (Grid 11) := box36653_7_gram302_run0Rows.map Grid.ofRows
private theorem box36653_7_gram302_run0_eq : (box36653_7_gram300_right.bind (run row36653Orientation.signs 8 0x4032326140514231316032405420612061844263645360526532324053a842866453654354a143803260a340421053a8a185a384604365824051548053804380318082508150)) = box36653_7_gram302_run0 := by decide +kernel

private def box36653_7_gram302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram302_run0.bind (run row36653Orientation.signs 8 0x4032326140514231316032405420612061844263645360526532324053a842866453654354a143803260a340421053a8a185a3846043))).map Grid.toRows)
private def box36653_7_gram302_run8 : Option (Grid 11) := box36653_7_gram302_run8Rows.map Grid.ofRows
private theorem box36653_7_gram302_run8_eq : (box36653_7_gram302_run0.bind (run row36653Orientation.signs 8 0x4032326140514231316032405420612061844263645360526532324053a842866453654354a143803260a340421053a8a185a3846043)) = box36653_7_gram302_run8 := by decide +kernel

private def box36653_7_gram302_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram302_run8.bind (run row36653Orientation.signs 8 0x4032326140514231316032405420612061844263645360526532324053a842866453654354a1))).map Grid.toRows)
private def box36653_7_gram302_run16 : Option (Grid 11) := box36653_7_gram302_run16Rows.map Grid.ofRows
private theorem box36653_7_gram302_run16_eq : (box36653_7_gram302_run8.bind (run row36653Orientation.signs 8 0x4032326140514231316032405420612061844263645360526532324053a842866453654354a1)) = box36653_7_gram302_run16 := by decide +kernel

private def box36653_7_gram302_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram302_run16.bind (run row36653Orientation.signs 8 0x40323261405142313160324054206120618442636453))).map Grid.toRows)
private def box36653_7_gram302_run24 : Option (Grid 11) := box36653_7_gram302_run24Rows.map Grid.ofRows
private theorem box36653_7_gram302_run24_eq : (box36653_7_gram302_run16.bind (run row36653Orientation.signs 8 0x40323261405142313160324054206120618442636453)) = box36653_7_gram302_run24 := by decide +kernel

private def box36653_7_gram302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram302_run24.bind (run row36653Orientation.signs 3 0x403232614051))).map Grid.toRows)
private def box36653_7_gram302_run32 : Option (Grid 11) := box36653_7_gram302_run32Rows.map Grid.ofRows
private theorem box36653_7_gram302_run32_eq : (box36653_7_gram302_run24.bind (run row36653Orientation.signs 3 0x403232614051)) = box36653_7_gram302_run32 := by decide +kernel

private theorem box36653_7_gram302_run : box36653_7_gram300_right.bind (run row36653Orientation.signs 35 0x4032326140514231316032405420612061844263645360526532324053a842866453654354a143803260a340421053a8a185a384604365824051548053804380318082508150) = box36653_7_gram302_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0x4032326140514231316032405420612061844263645360526532324053a842866453654354a143803260a340421053a8a185a384604365824051548053804380318082508150 box36653_7_gram302_run0_eq (run_from_eq row36653Orientation.signs 8 19 0x4032326140514231316032405420612061844263645360526532324053a842866453654354a143803260a340421053a8a185a3846043 box36653_7_gram302_run8_eq (run_from_eq row36653Orientation.signs 8 11 0x4032326140514231316032405420612061844263645360526532324053a842866453654354a1 box36653_7_gram302_run16_eq (run_from_eq row36653Orientation.signs 8 3 0x40323261405142313160324054206120618442636453 box36653_7_gram302_run24_eq (box36653_7_gram302_run32_eq))))

def box36653_7_gram302 : Tree 11 := .close 35 0x4032326140514231316032405420612061844263645360526532324053a842866453654354a143803260a340421053a8a185a384604365824051548053804380318082508150
private theorem box36653_7_gram302_checked : box36653_7_gram302.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram300_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram302_run (by decide +kernel)

def box36653_7_gram300 : Tree 11 := .split 11 0x40515480a05254a140515480a285a185405154808250 0 8 (70943010843551) box36653_7_gram301 box36653_7_gram302
private theorem box36653_7_gram300_checked : box36653_7_gram300.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram299_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram300_run box36653_7_gram300_left_eq box36653_7_gram300_right_eq box36653_7_gram301_checked box36653_7_gram302_checked

private def box36653_7_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram299_right.bind (run row36653Orientation.signs 8 0x6052605161506520658461846043405164a043805410a05260524051612054a8a285a08565828250))).map Grid.toRows)
private def box36653_7_gram303_run0 : Option (Grid 11) := box36653_7_gram303_run0Rows.map Grid.ofRows
private theorem box36653_7_gram303_run0_eq : (box36653_7_gram299_right.bind (run row36653Orientation.signs 8 0x6052605161506520658461846043405164a043805410a05260524051612054a8a285a08565828250)) = box36653_7_gram303_run0 := by decide +kernel

private def box36653_7_gram303_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram303_run0.bind (run row36653Orientation.signs 8 0x6052605161506520658461846043405164a043805410a052))).map Grid.toRows)
private def box36653_7_gram303_run8 : Option (Grid 11) := box36653_7_gram303_run8Rows.map Grid.ofRows
private theorem box36653_7_gram303_run8_eq : (box36653_7_gram303_run0.bind (run row36653Orientation.signs 8 0x6052605161506520658461846043405164a043805410a052)) = box36653_7_gram303_run8 := by decide +kernel

private def box36653_7_gram303_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram303_run8.bind (run row36653Orientation.signs 4 0x6052605161506520))).map Grid.toRows)
private def box36653_7_gram303_run16 : Option (Grid 11) := box36653_7_gram303_run16Rows.map Grid.ofRows
private theorem box36653_7_gram303_run16_eq : (box36653_7_gram303_run8.bind (run row36653Orientation.signs 4 0x6052605161506520)) = box36653_7_gram303_run16 := by decide +kernel

private theorem box36653_7_gram303_run : box36653_7_gram299_right.bind (run row36653Orientation.signs 20 0x6052605161506520658461846043405164a043805410a05260524051612054a8a285a08565828250) = box36653_7_gram303_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x6052605161506520658461846043405164a043805410a05260524051612054a8a285a08565828250 box36653_7_gram303_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x6052605161506520658461846043405164a043805410a052 box36653_7_gram303_run8_eq (box36653_7_gram303_run16_eq))

def box36653_7_gram303 : Tree 11 := .close 20 0x6052605161506520658461846043405164a043805410a05260524051612054a8a285a08565828250
private theorem box36653_7_gram303_checked : box36653_7_gram303.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram299_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram303_run (by decide +kernel)

def box36653_7_gram299 : Tree 11 := .split 6 0x54a15310a185318081502150 5 8 (-20257553397647) box36653_7_gram300 box36653_7_gram303
private theorem box36653_7_gram299_checked : box36653_7_gram299.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram297_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram299_run box36653_7_gram299_left_eq box36653_7_gram299_right_eq box36653_7_gram300_checked box36653_7_gram303_checked

def box36653_7_gram297 : Tree 11 := .split 0 0x0 0 5 (172313925735362) box36653_7_gram298 box36653_7_gram299
private theorem box36653_7_gram297_checked : box36653_7_gram297.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram291_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram297_run box36653_7_gram297_left_eq box36653_7_gram297_right_eq box36653_7_gram298_checked box36653_7_gram299_checked

def box36653_7_gram291 : Tree 11 := .split 0 0x0 0 8 (45600282120599) box36653_7_gram292 box36653_7_gram297
private theorem box36653_7_gram291_checked : box36653_7_gram291.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram249_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram291_run box36653_7_gram291_left_eq box36653_7_gram291_right_eq box36653_7_gram292_checked box36653_7_gram297_checked

def box36653_7_gram249 : Tree 11 := .split 1 0x4051 5 8 (-45600282120600) box36653_7_gram250 box36653_7_gram291
theorem box36653_7_gram249_checked : box36653_7_gram249.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram227_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram249_run box36653_7_gram249_left_eq box36653_7_gram249_right_eq box36653_7_gram250_checked box36653_7_gram291_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
