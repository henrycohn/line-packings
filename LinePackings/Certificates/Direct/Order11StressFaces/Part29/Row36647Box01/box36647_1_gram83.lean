module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.Bounds

/-! # Gram checks for row 36647 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_1_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram82_left.bind (run row36647Orientation.signs 1 0xa451))).map Grid.toRows)
private def box36647_1_gram83_run0 : Option (Grid 11) := box36647_1_gram83_run0Rows.map Grid.ofRows
private theorem box36647_1_gram83_run0_eq : (box36647_1_gram82_left.bind (run row36647Orientation.signs 1 0xa451)) = box36647_1_gram83_run0 := by decide +kernel

private theorem box36647_1_gram83_run : box36647_1_gram82_left.bind (run row36647Orientation.signs 1 0xa451) = box36647_1_gram83_run0 :=
  box36647_1_gram83_run0_eq

private def box36647_1_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram83_run0 0 0 4 6 (-169159435637610) false).map Grid.toRows)
private def box36647_1_gram83_left : Option (Grid 11) := box36647_1_gram83_leftRows.map Grid.ofRows
private theorem box36647_1_gram83_left_eq : splitChild? row36647Orientation.signs box36647_1_gram83_run0 0 0 4 6 (-169159435637610) false = box36647_1_gram83_left := by decide +kernel

private def box36647_1_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram83_run0 0 0 4 6 (-169159435637610) true).map Grid.toRows)
private def box36647_1_gram83_right : Option (Grid 11) := box36647_1_gram83_rightRows.map Grid.ofRows
private theorem box36647_1_gram83_right_eq : splitChild? row36647Orientation.signs box36647_1_gram83_run0 0 0 4 6 (-169159435637610) true = box36647_1_gram83_right := by decide +kernel

private def box36647_1_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram83_left.bind (run row36647Orientation.signs 3 0x8694a9649864))).map Grid.toRows)
private def box36647_1_gram84_run0 : Option (Grid 11) := box36647_1_gram84_run0Rows.map Grid.ofRows
private theorem box36647_1_gram84_run0_eq : (box36647_1_gram83_left.bind (run row36647Orientation.signs 3 0x8694a9649864)) = box36647_1_gram84_run0 := by decide +kernel

private theorem box36647_1_gram84_run : box36647_1_gram83_left.bind (run row36647Orientation.signs 3 0x8694a9649864) = box36647_1_gram84_run0 :=
  box36647_1_gram84_run0_eq

private def box36647_1_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram84_run0 0 0 5 6 (169159435637610) false).map Grid.toRows)
private def box36647_1_gram84_left : Option (Grid 11) := box36647_1_gram84_leftRows.map Grid.ofRows
private theorem box36647_1_gram84_left_eq : splitChild? row36647Orientation.signs box36647_1_gram84_run0 0 0 5 6 (169159435637610) false = box36647_1_gram84_left := by decide +kernel

private def box36647_1_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram84_run0 0 0 5 6 (169159435637610) true).map Grid.toRows)
private def box36647_1_gram84_right : Option (Grid 11) := box36647_1_gram84_rightRows.map Grid.ofRows
private theorem box36647_1_gram84_right_eq : splitChild? row36647Orientation.signs box36647_1_gram84_run0 0 0 5 6 (169159435637610) true = box36647_1_gram84_right := by decide +kernel

private def box36647_1_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram84_left.bind (run row36647Orientation.signs 4 0x85a682a642a6a265))).map Grid.toRows)
private def box36647_1_gram85_run0 : Option (Grid 11) := box36647_1_gram85_run0Rows.map Grid.ofRows
private theorem box36647_1_gram85_run0_eq : (box36647_1_gram84_left.bind (run row36647Orientation.signs 4 0x85a682a642a6a265)) = box36647_1_gram85_run0 := by decide +kernel

private theorem box36647_1_gram85_run : box36647_1_gram84_left.bind (run row36647Orientation.signs 4 0x85a682a642a6a265) = box36647_1_gram85_run0 :=
  box36647_1_gram85_run0_eq

private def box36647_1_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram85_run0 0 0 4 5 (692250876852) false).map Grid.toRows)
private def box36647_1_gram85_left : Option (Grid 11) := box36647_1_gram85_leftRows.map Grid.ofRows
private theorem box36647_1_gram85_left_eq : splitChild? row36647Orientation.signs box36647_1_gram85_run0 0 0 4 5 (692250876852) false = box36647_1_gram85_left := by decide +kernel

private def box36647_1_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram85_run0 0 0 4 5 (692250876852) true).map Grid.toRows)
private def box36647_1_gram85_right : Option (Grid 11) := box36647_1_gram85_rightRows.map Grid.ofRows
private theorem box36647_1_gram85_right_eq : splitChild? row36647Orientation.signs box36647_1_gram85_run0 0 0 4 5 (692250876852) true = box36647_1_gram85_right := by decide +kernel

private def box36647_1_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram85_left.bind (run row36647Orientation.signs 8 0xa28686a582a5865285428210421085a681a68654805485a680658194865491542154405185a686a542658594619495649154506260525041))).map Grid.toRows)
private def box36647_1_gram86_run0 : Option (Grid 11) := box36647_1_gram86_run0Rows.map Grid.ofRows
private theorem box36647_1_gram86_run0_eq : (box36647_1_gram85_left.bind (run row36647Orientation.signs 8 0xa28686a582a5865285428210421085a681a68654805485a680658194865491542154405185a686a542658594619495649154506260525041)) = box36647_1_gram86_run0 := by decide +kernel

private def box36647_1_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram86_run0.bind (run row36647Orientation.signs 8 0xa28686a582a5865285428210421085a681a68654805485a680658194865491542154405185a686a5))).map Grid.toRows)
private def box36647_1_gram86_run8 : Option (Grid 11) := box36647_1_gram86_run8Rows.map Grid.ofRows
private theorem box36647_1_gram86_run8_eq : (box36647_1_gram86_run0.bind (run row36647Orientation.signs 8 0xa28686a582a5865285428210421085a681a68654805485a680658194865491542154405185a686a5)) = box36647_1_gram86_run8 := by decide +kernel

private def box36647_1_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram86_run8.bind (run row36647Orientation.signs 8 0xa28686a582a5865285428210421085a681a68654805485a6))).map Grid.toRows)
private def box36647_1_gram86_run16 : Option (Grid 11) := box36647_1_gram86_run16Rows.map Grid.ofRows
private theorem box36647_1_gram86_run16_eq : (box36647_1_gram86_run8.bind (run row36647Orientation.signs 8 0xa28686a582a5865285428210421085a681a68654805485a6)) = box36647_1_gram86_run16 := by decide +kernel

private def box36647_1_gram86_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram86_run16.bind (run row36647Orientation.signs 4 0xa28686a582a58652))).map Grid.toRows)
private def box36647_1_gram86_run24 : Option (Grid 11) := box36647_1_gram86_run24Rows.map Grid.ofRows
private theorem box36647_1_gram86_run24_eq : (box36647_1_gram86_run16.bind (run row36647Orientation.signs 4 0xa28686a582a58652)) = box36647_1_gram86_run24 := by decide +kernel

private theorem box36647_1_gram86_run : box36647_1_gram85_left.bind (run row36647Orientation.signs 28 0xa28686a582a5865285428210421085a681a68654805485a680658194865491542154405185a686a542658594619495649154506260525041) = box36647_1_gram86_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0xa28686a582a5865285428210421085a681a68654805485a680658194865491542154405185a686a542658594619495649154506260525041 box36647_1_gram86_run0_eq (run_from_eq row36647Orientation.signs 8 12 0xa28686a582a5865285428210421085a681a68654805485a680658194865491542154405185a686a5 box36647_1_gram86_run8_eq (run_from_eq row36647Orientation.signs 8 4 0xa28686a582a5865285428210421085a681a68654805485a6 box36647_1_gram86_run16_eq (box36647_1_gram86_run24_eq)))

def box36647_1_gram86 : Tree 11 := .close 28 0xa28686a582a5865285428210421085a681a68654805485a680658194865491542154405185a686a542658594619495649154506260525041
private theorem box36647_1_gram86_checked : box36647_1_gram86.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram85_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram86_run (by decide +kernel)

private def box36647_1_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram85_right.bind (run row36647Orientation.signs 6 0x4051a4654265506260525041))).map Grid.toRows)
private def box36647_1_gram87_run0 : Option (Grid 11) := box36647_1_gram87_run0Rows.map Grid.ofRows
private theorem box36647_1_gram87_run0_eq : (box36647_1_gram85_right.bind (run row36647Orientation.signs 6 0x4051a4654265506260525041)) = box36647_1_gram87_run0 := by decide +kernel

private theorem box36647_1_gram87_run : box36647_1_gram85_right.bind (run row36647Orientation.signs 6 0x4051a4654265506260525041) = box36647_1_gram87_run0 :=
  box36647_1_gram87_run0_eq

private def box36647_1_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram87_run0 0 0 4 6 (-182118449849976) false).map Grid.toRows)
private def box36647_1_gram87_left : Option (Grid 11) := box36647_1_gram87_leftRows.map Grid.ofRows
private theorem box36647_1_gram87_left_eq : splitChild? row36647Orientation.signs box36647_1_gram87_run0 0 0 4 6 (-182118449849976) false = box36647_1_gram87_left := by decide +kernel

private def box36647_1_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram87_run0 0 0 4 6 (-182118449849976) true).map Grid.toRows)
private def box36647_1_gram87_right : Option (Grid 11) := box36647_1_gram87_rightRows.map Grid.ofRows
private theorem box36647_1_gram87_right_eq : splitChild? row36647Orientation.signs box36647_1_gram87_run0 0 0 4 6 (-182118449849976) true = box36647_1_gram87_right := by decide +kernel

private def box36647_1_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram87_left.bind (run row36647Orientation.signs 8 0x80544052504240818120821081a650848254805485a686544251804185a681a621a686a461949154a46586949564))).map Grid.toRows)
private def box36647_1_gram88_run0 : Option (Grid 11) := box36647_1_gram88_run0Rows.map Grid.ofRows
private theorem box36647_1_gram88_run0_eq : (box36647_1_gram87_left.bind (run row36647Orientation.signs 8 0x80544052504240818120821081a650848254805485a686544251804185a681a621a686a461949154a46586949564)) = box36647_1_gram88_run0 := by decide +kernel

private def box36647_1_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram88_run0.bind (run row36647Orientation.signs 8 0x80544052504240818120821081a650848254805485a686544251804185a6))).map Grid.toRows)
private def box36647_1_gram88_run8 : Option (Grid 11) := box36647_1_gram88_run8Rows.map Grid.ofRows
private theorem box36647_1_gram88_run8_eq : (box36647_1_gram88_run0.bind (run row36647Orientation.signs 8 0x80544052504240818120821081a650848254805485a686544251804185a6)) = box36647_1_gram88_run8 := by decide +kernel

private def box36647_1_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram88_run8.bind (run row36647Orientation.signs 7 0x80544052504240818120821081a6))).map Grid.toRows)
private def box36647_1_gram88_run16 : Option (Grid 11) := box36647_1_gram88_run16Rows.map Grid.ofRows
private theorem box36647_1_gram88_run16_eq : (box36647_1_gram88_run8.bind (run row36647Orientation.signs 7 0x80544052504240818120821081a6)) = box36647_1_gram88_run16 := by decide +kernel

private theorem box36647_1_gram88_run : box36647_1_gram87_left.bind (run row36647Orientation.signs 23 0x80544052504240818120821081a650848254805485a686544251804185a681a621a686a461949154a46586949564) = box36647_1_gram88_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x80544052504240818120821081a650848254805485a686544251804185a681a621a686a461949154a46586949564 box36647_1_gram88_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x80544052504240818120821081a650848254805485a686544251804185a6 box36647_1_gram88_run8_eq (box36647_1_gram88_run16_eq))

def box36647_1_gram88 : Tree 11 := .close 23 0x80544052504240818120821081a650848254805485a686544251804185a681a621a686a461949154a46586949564
private theorem box36647_1_gram88_checked : box36647_1_gram88.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram87_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram88_run (by decide +kernel)

private def box36647_1_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram87_right.bind (run row36647Orientation.signs 8 0x10545042408181208210825480544251804185a681a621a661948654915485a6426586a49564))).map Grid.toRows)
private def box36647_1_gram89_run0 : Option (Grid 11) := box36647_1_gram89_run0Rows.map Grid.ofRows
private theorem box36647_1_gram89_run0_eq : (box36647_1_gram87_right.bind (run row36647Orientation.signs 8 0x10545042408181208210825480544251804185a681a621a661948654915485a6426586a49564)) = box36647_1_gram89_run0 := by decide +kernel

private def box36647_1_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram89_run0.bind (run row36647Orientation.signs 8 0x10545042408181208210825480544251804185a681a6))).map Grid.toRows)
private def box36647_1_gram89_run8 : Option (Grid 11) := box36647_1_gram89_run8Rows.map Grid.ofRows
private theorem box36647_1_gram89_run8_eq : (box36647_1_gram89_run0.bind (run row36647Orientation.signs 8 0x10545042408181208210825480544251804185a681a6)) = box36647_1_gram89_run8 := by decide +kernel

private def box36647_1_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram89_run8.bind (run row36647Orientation.signs 3 0x105450424081))).map Grid.toRows)
private def box36647_1_gram89_run16 : Option (Grid 11) := box36647_1_gram89_run16Rows.map Grid.ofRows
private theorem box36647_1_gram89_run16_eq : (box36647_1_gram89_run8.bind (run row36647Orientation.signs 3 0x105450424081)) = box36647_1_gram89_run16 := by decide +kernel

private theorem box36647_1_gram89_run : box36647_1_gram87_right.bind (run row36647Orientation.signs 19 0x10545042408181208210825480544251804185a681a621a661948654915485a6426586a49564) = box36647_1_gram89_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x10545042408181208210825480544251804185a681a621a661948654915485a6426586a49564 box36647_1_gram89_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x10545042408181208210825480544251804185a681a6 box36647_1_gram89_run8_eq (box36647_1_gram89_run16_eq))

def box36647_1_gram89 : Tree 11 := .close 19 0x10545042408181208210825480544251804185a681a621a661948654915485a6426586a49564
private theorem box36647_1_gram89_checked : box36647_1_gram89.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram87_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram89_run (by decide +kernel)

def box36647_1_gram87 : Tree 11 := .split 6 0x4051a4654265506260525041 4 6 (-182118449849976) box36647_1_gram88 box36647_1_gram89
private theorem box36647_1_gram87_checked : box36647_1_gram87.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram85_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram87_run box36647_1_gram87_left_eq box36647_1_gram87_right_eq box36647_1_gram88_checked box36647_1_gram89_checked

def box36647_1_gram85 : Tree 11 := .split 4 0x85a682a642a6a265 4 5 (692250876852) box36647_1_gram86 box36647_1_gram87
private theorem box36647_1_gram85_checked : box36647_1_gram85.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram84_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram85_run box36647_1_gram85_left_eq box36647_1_gram85_right_eq box36647_1_gram86_checked box36647_1_gram87_checked

private def box36647_1_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram84_right.bind (run row36647Orientation.signs 8 0x76a582a5a75285a692a6927621a5a2657652))).map Grid.toRows)
private def box36647_1_gram90_run0 : Option (Grid 11) := box36647_1_gram90_run0Rows.map Grid.ofRows
private theorem box36647_1_gram90_run0_eq : (box36647_1_gram84_right.bind (run row36647Orientation.signs 8 0x76a582a5a75285a692a6927621a5a2657652)) = box36647_1_gram90_run0 := by decide +kernel

private def box36647_1_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram90_run0.bind (run row36647Orientation.signs 1 0x76a5))).map Grid.toRows)
private def box36647_1_gram90_run8 : Option (Grid 11) := box36647_1_gram90_run8Rows.map Grid.ofRows
private theorem box36647_1_gram90_run8_eq : (box36647_1_gram90_run0.bind (run row36647Orientation.signs 1 0x76a5)) = box36647_1_gram90_run8 := by decide +kernel

private theorem box36647_1_gram90_run : box36647_1_gram84_right.bind (run row36647Orientation.signs 9 0x76a582a5a75285a692a6927621a5a2657652) = box36647_1_gram90_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x76a582a5a75285a692a6927621a5a2657652 box36647_1_gram90_run0_eq (box36647_1_gram90_run8_eq)

private def box36647_1_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram90_run8 0 0 4 5 (692250876852) false).map Grid.toRows)
private def box36647_1_gram90_left : Option (Grid 11) := box36647_1_gram90_leftRows.map Grid.ofRows
private theorem box36647_1_gram90_left_eq : splitChild? row36647Orientation.signs box36647_1_gram90_run8 0 0 4 5 (692250876852) false = box36647_1_gram90_left := by decide +kernel

private def box36647_1_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram90_run8 0 0 4 5 (692250876852) true).map Grid.toRows)
private def box36647_1_gram90_right : Option (Grid 11) := box36647_1_gram90_rightRows.map Grid.ofRows
private theorem box36647_1_gram90_right_eq : splitChild? row36647Orientation.signs box36647_1_gram90_run8 0 0 4 5 (692250876852) true = box36647_1_gram90_right := by decide +kernel

private def box36647_1_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram90_left.bind (run row36647Orientation.signs 8 0x40512150985450626052a465819495649154a06250626052a4515041))).map Grid.toRows)
private def box36647_1_gram91_run0 : Option (Grid 11) := box36647_1_gram91_run0Rows.map Grid.ofRows
private theorem box36647_1_gram91_run0_eq : (box36647_1_gram90_left.bind (run row36647Orientation.signs 8 0x40512150985450626052a465819495649154a06250626052a4515041)) = box36647_1_gram91_run0 := by decide +kernel

private def box36647_1_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram91_run0.bind (run row36647Orientation.signs 6 0x40512150985450626052a465))).map Grid.toRows)
private def box36647_1_gram91_run8 : Option (Grid 11) := box36647_1_gram91_run8Rows.map Grid.ofRows
private theorem box36647_1_gram91_run8_eq : (box36647_1_gram91_run0.bind (run row36647Orientation.signs 6 0x40512150985450626052a465)) = box36647_1_gram91_run8 := by decide +kernel

private theorem box36647_1_gram91_run : box36647_1_gram90_left.bind (run row36647Orientation.signs 14 0x40512150985450626052a465819495649154a06250626052a4515041) = box36647_1_gram91_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x40512150985450626052a465819495649154a06250626052a4515041 box36647_1_gram91_run0_eq (box36647_1_gram91_run8_eq)

private def box36647_1_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram91_run8 0 0 4 6 (-182118449849976) false).map Grid.toRows)
private def box36647_1_gram91_left : Option (Grid 11) := box36647_1_gram91_leftRows.map Grid.ofRows
private theorem box36647_1_gram91_left_eq : splitChild? row36647Orientation.signs box36647_1_gram91_run8 0 0 4 6 (-182118449849976) false = box36647_1_gram91_left := by decide +kernel

private def box36647_1_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram91_run8 0 0 4 6 (-182118449849976) true).map Grid.toRows)
private def box36647_1_gram91_right : Option (Grid 11) := box36647_1_gram91_rightRows.map Grid.ofRows
private theorem box36647_1_gram91_right_eq : splitChild? row36647Orientation.signs box36647_1_gram91_run8 0 0 4 6 (-182118449849976) true = box36647_1_gram91_right := by decide +kernel

private def box36647_1_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram91_left.bind (run row36647Orientation.signs 8 0x508285625062605286a180418140821085a982a940a886a55084a96498548054a061804185a981a6a46586946194a9649564))).map Grid.toRows)
private def box36647_1_gram92_run0 : Option (Grid 11) := box36647_1_gram92_run0Rows.map Grid.ofRows
private theorem box36647_1_gram92_run0_eq : (box36647_1_gram91_left.bind (run row36647Orientation.signs 8 0x508285625062605286a180418140821085a982a940a886a55084a96498548054a061804185a981a6a46586946194a9649564)) = box36647_1_gram92_run0 := by decide +kernel

private def box36647_1_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram92_run0.bind (run row36647Orientation.signs 8 0x508285625062605286a180418140821085a982a940a886a55084a96498548054a061))).map Grid.toRows)
private def box36647_1_gram92_run8 : Option (Grid 11) := box36647_1_gram92_run8Rows.map Grid.ofRows
private theorem box36647_1_gram92_run8_eq : (box36647_1_gram92_run0.bind (run row36647Orientation.signs 8 0x508285625062605286a180418140821085a982a940a886a55084a96498548054a061)) = box36647_1_gram92_run8 := by decide +kernel

private def box36647_1_gram92_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram92_run8.bind (run row36647Orientation.signs 8 0x508285625062605286a180418140821085a9))).map Grid.toRows)
private def box36647_1_gram92_run16 : Option (Grid 11) := box36647_1_gram92_run16Rows.map Grid.ofRows
private theorem box36647_1_gram92_run16_eq : (box36647_1_gram92_run8.bind (run row36647Orientation.signs 8 0x508285625062605286a180418140821085a9)) = box36647_1_gram92_run16 := by decide +kernel

private def box36647_1_gram92_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram92_run16.bind (run row36647Orientation.signs 1 0x5082))).map Grid.toRows)
private def box36647_1_gram92_run24 : Option (Grid 11) := box36647_1_gram92_run24Rows.map Grid.ofRows
private theorem box36647_1_gram92_run24_eq : (box36647_1_gram92_run16.bind (run row36647Orientation.signs 1 0x5082)) = box36647_1_gram92_run24 := by decide +kernel

private theorem box36647_1_gram92_run : box36647_1_gram91_left.bind (run row36647Orientation.signs 25 0x508285625062605286a180418140821085a982a940a886a55084a96498548054a061804185a981a6a46586946194a9649564) = box36647_1_gram92_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x508285625062605286a180418140821085a982a940a886a55084a96498548054a061804185a981a6a46586946194a9649564 box36647_1_gram92_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x508285625062605286a180418140821085a982a940a886a55084a96498548054a061 box36647_1_gram92_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x508285625062605286a180418140821085a9 box36647_1_gram92_run16_eq (box36647_1_gram92_run24_eq)))

def box36647_1_gram92 : Tree 11 := .close 25 0x508285625062605286a180418140821085a982a940a886a55084a96498548054a061804185a981a6a46586946194a9649564
private theorem box36647_1_gram92_checked : box36647_1_gram92.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram91_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram92_run (by decide +kernel)

private def box36647_1_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram91_right.bind (run row36647Orientation.signs 8 0x6582856286a18140821085a982a940a886a4a084a9648054a061804185a981a6a4656194a9649564))).map Grid.toRows)
private def box36647_1_gram93_run0 : Option (Grid 11) := box36647_1_gram93_run0Rows.map Grid.ofRows
private theorem box36647_1_gram93_run0_eq : (box36647_1_gram91_right.bind (run row36647Orientation.signs 8 0x6582856286a18140821085a982a940a886a4a084a9648054a061804185a981a6a4656194a9649564)) = box36647_1_gram93_run0 := by decide +kernel

private def box36647_1_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram93_run0.bind (run row36647Orientation.signs 8 0x6582856286a18140821085a982a940a886a4a084a9648054))).map Grid.toRows)
private def box36647_1_gram93_run8 : Option (Grid 11) := box36647_1_gram93_run8Rows.map Grid.ofRows
private theorem box36647_1_gram93_run8_eq : (box36647_1_gram93_run0.bind (run row36647Orientation.signs 8 0x6582856286a18140821085a982a940a886a4a084a9648054)) = box36647_1_gram93_run8 := by decide +kernel

private def box36647_1_gram93_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram93_run8.bind (run row36647Orientation.signs 4 0x6582856286a18140))).map Grid.toRows)
private def box36647_1_gram93_run16 : Option (Grid 11) := box36647_1_gram93_run16Rows.map Grid.ofRows
private theorem box36647_1_gram93_run16_eq : (box36647_1_gram93_run8.bind (run row36647Orientation.signs 4 0x6582856286a18140)) = box36647_1_gram93_run16 := by decide +kernel

private theorem box36647_1_gram93_run : box36647_1_gram91_right.bind (run row36647Orientation.signs 20 0x6582856286a18140821085a982a940a886a4a084a9648054a061804185a981a6a4656194a9649564) = box36647_1_gram93_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x6582856286a18140821085a982a940a886a4a084a9648054a061804185a981a6a4656194a9649564 box36647_1_gram93_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x6582856286a18140821085a982a940a886a4a084a9648054 box36647_1_gram93_run8_eq (box36647_1_gram93_run16_eq))

def box36647_1_gram93 : Tree 11 := .close 20 0x6582856286a18140821085a982a940a886a4a084a9648054a061804185a981a6a4656194a9649564
private theorem box36647_1_gram93_checked : box36647_1_gram93.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram91_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram93_run (by decide +kernel)

def box36647_1_gram91 : Tree 11 := .split 14 0x40512150985450626052a465819495649154a06250626052a4515041 4 6 (-182118449849976) box36647_1_gram92 box36647_1_gram93
private theorem box36647_1_gram91_checked : box36647_1_gram91.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram90_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram91_run box36647_1_gram91_left_eq box36647_1_gram91_right_eq box36647_1_gram92_checked box36647_1_gram93_checked

private def box36647_1_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram90_right.bind (run row36647Orientation.signs 8 0x40519154506260529564506260525041))).map Grid.toRows)
private def box36647_1_gram94_run0 : Option (Grid 11) := box36647_1_gram94_run0Rows.map Grid.ofRows
private theorem box36647_1_gram94_run0_eq : (box36647_1_gram90_right.bind (run row36647Orientation.signs 8 0x40519154506260529564506260525041)) = box36647_1_gram94_run0 := by decide +kernel

private theorem box36647_1_gram94_run : box36647_1_gram90_right.bind (run row36647Orientation.signs 8 0x40519154506260529564506260525041) = box36647_1_gram94_run0 :=
  box36647_1_gram94_run0_eq

private def box36647_1_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram94_run0 0 0 4 6 (-182118449849976) false).map Grid.toRows)
private def box36647_1_gram94_left : Option (Grid 11) := box36647_1_gram94_leftRows.map Grid.ofRows
private theorem box36647_1_gram94_left_eq : splitChild? row36647Orientation.signs box36647_1_gram94_run0 0 0 4 6 (-182118449849976) false = box36647_1_gram94_left := by decide +kernel

private def box36647_1_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram94_run0 0 0 4 6 (-182118449849976) true).map Grid.toRows)
private def box36647_1_gram94_right : Option (Grid 11) := box36647_1_gram94_rightRows.map Grid.ofRows
private theorem box36647_1_gram94_right_eq : splitChild? row36647Orientation.signs box36647_1_gram94_run0 0 0 4 6 (-182118449849976) true = box36647_1_gram94_right := by decide +kernel

private def box36647_1_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram94_left.bind (run row36647Orientation.signs 8 0x40a8a495a065a0845084605250424081854180418120821082a981a6429686a5a96498549254805485a6429686a5a495a964925485a6429686a5a495a9649254425185a64296217686a5a4956194a9649154804185a681a6a496869461949564))).map Grid.toRows)
private def box36647_1_gram95_run0 : Option (Grid 11) := box36647_1_gram95_run0Rows.map Grid.ofRows
private theorem box36647_1_gram95_run0_eq : (box36647_1_gram94_left.bind (run row36647Orientation.signs 8 0x40a8a495a065a0845084605250424081854180418120821082a981a6429686a5a96498549254805485a6429686a5a495a964925485a6429686a5a495a9649254425185a64296217686a5a4956194a9649154804185a681a6a496869461949564)) = box36647_1_gram95_run0 := by decide +kernel

private def box36647_1_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram95_run0.bind (run row36647Orientation.signs 8 0x40a8a495a065a0845084605250424081854180418120821082a981a6429686a5a96498549254805485a6429686a5a495a964925485a6429686a5a495a9649254425185a64296217686a5a4956194a964))).map Grid.toRows)
private def box36647_1_gram95_run8 : Option (Grid 11) := box36647_1_gram95_run8Rows.map Grid.ofRows
private theorem box36647_1_gram95_run8_eq : (box36647_1_gram95_run0.bind (run row36647Orientation.signs 8 0x40a8a495a065a0845084605250424081854180418120821082a981a6429686a5a96498549254805485a6429686a5a495a964925485a6429686a5a495a9649254425185a64296217686a5a4956194a964)) = box36647_1_gram95_run8 := by decide +kernel

private def box36647_1_gram95_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram95_run8.bind (run row36647Orientation.signs 8 0x40a8a495a065a0845084605250424081854180418120821082a981a6429686a5a96498549254805485a6429686a5a495a964925485a6429686a5a495a9649254))).map Grid.toRows)
private def box36647_1_gram95_run16 : Option (Grid 11) := box36647_1_gram95_run16Rows.map Grid.ofRows
private theorem box36647_1_gram95_run16_eq : (box36647_1_gram95_run8.bind (run row36647Orientation.signs 8 0x40a8a495a065a0845084605250424081854180418120821082a981a6429686a5a96498549254805485a6429686a5a495a964925485a6429686a5a495a9649254)) = box36647_1_gram95_run16 := by decide +kernel

private def box36647_1_gram95_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram95_run16.bind (run row36647Orientation.signs 8 0x40a8a495a065a0845084605250424081854180418120821082a981a6429686a5a96498549254805485a6429686a5a495))).map Grid.toRows)
private def box36647_1_gram95_run24 : Option (Grid 11) := box36647_1_gram95_run24Rows.map Grid.ofRows
private theorem box36647_1_gram95_run24_eq : (box36647_1_gram95_run16.bind (run row36647Orientation.signs 8 0x40a8a495a065a0845084605250424081854180418120821082a981a6429686a5a96498549254805485a6429686a5a495)) = box36647_1_gram95_run24 := by decide +kernel

private def box36647_1_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram95_run24.bind (run row36647Orientation.signs 8 0x40a8a495a065a0845084605250424081854180418120821082a981a6429686a5))).map Grid.toRows)
private def box36647_1_gram95_run32 : Option (Grid 11) := box36647_1_gram95_run32Rows.map Grid.ofRows
private theorem box36647_1_gram95_run32_eq : (box36647_1_gram95_run24.bind (run row36647Orientation.signs 8 0x40a8a495a065a0845084605250424081854180418120821082a981a6429686a5)) = box36647_1_gram95_run32 := by decide +kernel

private def box36647_1_gram95_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram95_run32.bind (run row36647Orientation.signs 8 0x40a8a495a065a0845084605250424081))).map Grid.toRows)
private def box36647_1_gram95_run40 : Option (Grid 11) := box36647_1_gram95_run40Rows.map Grid.ofRows
private theorem box36647_1_gram95_run40_eq : (box36647_1_gram95_run32.bind (run row36647Orientation.signs 8 0x40a8a495a065a0845084605250424081)) = box36647_1_gram95_run40 := by decide +kernel

private theorem box36647_1_gram95_run : box36647_1_gram94_left.bind (run row36647Orientation.signs 48 0x40a8a495a065a0845084605250424081854180418120821082a981a6429686a5a96498549254805485a6429686a5a495a964925485a6429686a5a495a9649254425185a64296217686a5a4956194a9649154804185a681a6a496869461949564) = box36647_1_gram95_run40 :=
  run_from_eq row36647Orientation.signs 8 40 0x40a8a495a065a0845084605250424081854180418120821082a981a6429686a5a96498549254805485a6429686a5a495a964925485a6429686a5a495a9649254425185a64296217686a5a4956194a9649154804185a681a6a496869461949564 box36647_1_gram95_run0_eq (run_from_eq row36647Orientation.signs 8 32 0x40a8a495a065a0845084605250424081854180418120821082a981a6429686a5a96498549254805485a6429686a5a495a964925485a6429686a5a495a9649254425185a64296217686a5a4956194a964 box36647_1_gram95_run8_eq (run_from_eq row36647Orientation.signs 8 24 0x40a8a495a065a0845084605250424081854180418120821082a981a6429686a5a96498549254805485a6429686a5a495a964925485a6429686a5a495a9649254 box36647_1_gram95_run16_eq (run_from_eq row36647Orientation.signs 8 16 0x40a8a495a065a0845084605250424081854180418120821082a981a6429686a5a96498549254805485a6429686a5a495 box36647_1_gram95_run24_eq (run_from_eq row36647Orientation.signs 8 8 0x40a8a495a065a0845084605250424081854180418120821082a981a6429686a5 box36647_1_gram95_run32_eq (box36647_1_gram95_run40_eq)))))

def box36647_1_gram95 : Tree 11 := .close 48 0x40a8a495a065a0845084605250424081854180418120821082a981a6429686a5a96498549254805485a6429686a5a495a964925485a6429686a5a495a9649254425185a64296217686a5a4956194a9649154804185a681a6a496869461949564
private theorem box36647_1_gram95_checked : box36647_1_gram95.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram94_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram95_run (by decide +kernel)

private def box36647_1_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram94_right.bind (run row36647Orientation.signs 8 0x105450424081812082a981a9a98686a58542821042969854925480544251804185a981a9429621766194a96498549254915442514296a4659564))).map Grid.toRows)
private def box36647_1_gram96_run0 : Option (Grid 11) := box36647_1_gram96_run0Rows.map Grid.ofRows
private theorem box36647_1_gram96_run0_eq : (box36647_1_gram94_right.bind (run row36647Orientation.signs 8 0x105450424081812082a981a9a98686a58542821042969854925480544251804185a981a9429621766194a96498549254915442514296a4659564)) = box36647_1_gram96_run0 := by decide +kernel

private def box36647_1_gram96_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram96_run0.bind (run row36647Orientation.signs 8 0x105450424081812082a981a9a98686a58542821042969854925480544251804185a981a9429621766194))).map Grid.toRows)
private def box36647_1_gram96_run8 : Option (Grid 11) := box36647_1_gram96_run8Rows.map Grid.ofRows
private theorem box36647_1_gram96_run8_eq : (box36647_1_gram96_run0.bind (run row36647Orientation.signs 8 0x105450424081812082a981a9a98686a58542821042969854925480544251804185a981a9429621766194)) = box36647_1_gram96_run8 := by decide +kernel

private def box36647_1_gram96_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram96_run8.bind (run row36647Orientation.signs 8 0x105450424081812082a981a9a98686a585428210429698549254))).map Grid.toRows)
private def box36647_1_gram96_run16 : Option (Grid 11) := box36647_1_gram96_run16Rows.map Grid.ofRows
private theorem box36647_1_gram96_run16_eq : (box36647_1_gram96_run8.bind (run row36647Orientation.signs 8 0x105450424081812082a981a9a98686a585428210429698549254)) = box36647_1_gram96_run16 := by decide +kernel

private def box36647_1_gram96_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram96_run16.bind (run row36647Orientation.signs 5 0x105450424081812082a9))).map Grid.toRows)
private def box36647_1_gram96_run24 : Option (Grid 11) := box36647_1_gram96_run24Rows.map Grid.ofRows
private theorem box36647_1_gram96_run24_eq : (box36647_1_gram96_run16.bind (run row36647Orientation.signs 5 0x105450424081812082a9)) = box36647_1_gram96_run24 := by decide +kernel

private theorem box36647_1_gram96_run : box36647_1_gram94_right.bind (run row36647Orientation.signs 29 0x105450424081812082a981a9a98686a58542821042969854925480544251804185a981a9429621766194a96498549254915442514296a4659564) = box36647_1_gram96_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x105450424081812082a981a9a98686a58542821042969854925480544251804185a981a9429621766194a96498549254915442514296a4659564 box36647_1_gram96_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x105450424081812082a981a9a98686a58542821042969854925480544251804185a981a9429621766194 box36647_1_gram96_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x105450424081812082a981a9a98686a585428210429698549254 box36647_1_gram96_run16_eq (box36647_1_gram96_run24_eq)))

def box36647_1_gram96 : Tree 11 := .close 29 0x105450424081812082a981a9a98686a58542821042969854925480544251804185a981a9429621766194a96498549254915442514296a4659564
private theorem box36647_1_gram96_checked : box36647_1_gram96.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram94_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram96_run (by decide +kernel)

def box36647_1_gram94 : Tree 11 := .split 8 0x40519154506260529564506260525041 4 6 (-182118449849976) box36647_1_gram95 box36647_1_gram96
private theorem box36647_1_gram94_checked : box36647_1_gram94.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram90_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram94_run box36647_1_gram94_left_eq box36647_1_gram94_right_eq box36647_1_gram95_checked box36647_1_gram96_checked

def box36647_1_gram90 : Tree 11 := .split 9 0x76a582a5a75285a692a6927621a5a2657652 4 5 (692250876852) box36647_1_gram91 box36647_1_gram94
private theorem box36647_1_gram90_checked : box36647_1_gram90.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram84_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram90_run box36647_1_gram90_left_eq box36647_1_gram90_right_eq box36647_1_gram91_checked box36647_1_gram94_checked

def box36647_1_gram84 : Tree 11 := .split 3 0x8694a9649864 5 6 (169159435637610) box36647_1_gram85 box36647_1_gram90
private theorem box36647_1_gram84_checked : box36647_1_gram84.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram83_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram84_run box36647_1_gram84_left_eq box36647_1_gram84_right_eq box36647_1_gram85_checked box36647_1_gram90_checked

private def box36647_1_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram83_right.bind (run row36647Orientation.signs 1 0x9864))).map Grid.toRows)
private def box36647_1_gram97_run0 : Option (Grid 11) := box36647_1_gram97_run0Rows.map Grid.ofRows
private theorem box36647_1_gram97_run0_eq : (box36647_1_gram83_right.bind (run row36647Orientation.signs 1 0x9864)) = box36647_1_gram97_run0 := by decide +kernel

private theorem box36647_1_gram97_run : box36647_1_gram83_right.bind (run row36647Orientation.signs 1 0x9864) = box36647_1_gram97_run0 :=
  box36647_1_gram97_run0_eq

private def box36647_1_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram97_run0 0 0 5 6 (169159435637610) false).map Grid.toRows)
private def box36647_1_gram97_left : Option (Grid 11) := box36647_1_gram97_leftRows.map Grid.ofRows
private theorem box36647_1_gram97_left_eq : splitChild? row36647Orientation.signs box36647_1_gram97_run0 0 0 5 6 (169159435637610) false = box36647_1_gram97_left := by decide +kernel

private def box36647_1_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram97_run0 0 0 5 6 (169159435637610) true).map Grid.toRows)
private def box36647_1_gram97_right : Option (Grid 11) := box36647_1_gram97_rightRows.map Grid.ofRows
private theorem box36647_1_gram97_right_eq : splitChild? row36647Orientation.signs box36647_1_gram97_run0 0 0 5 6 (169159435637610) true = box36647_1_gram97_right := by decide +kernel

private def box36647_1_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram97_left.bind (run row36647Orientation.signs 8 0x85a682a621a6426586a4619491545062615242a621a5a465a2659564))).map Grid.toRows)
private def box36647_1_gram98_run0 : Option (Grid 11) := box36647_1_gram98_run0Rows.map Grid.ofRows
private theorem box36647_1_gram98_run0_eq : (box36647_1_gram97_left.bind (run row36647Orientation.signs 8 0x85a682a621a6426586a4619491545062615242a621a5a465a2659564)) = box36647_1_gram98_run0 := by decide +kernel

private def box36647_1_gram98_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram98_run0.bind (run row36647Orientation.signs 6 0x85a682a621a6426586a46194))).map Grid.toRows)
private def box36647_1_gram98_run8 : Option (Grid 11) := box36647_1_gram98_run8Rows.map Grid.ofRows
private theorem box36647_1_gram98_run8_eq : (box36647_1_gram98_run0.bind (run row36647Orientation.signs 6 0x85a682a621a6426586a46194)) = box36647_1_gram98_run8 := by decide +kernel

private theorem box36647_1_gram98_run : box36647_1_gram97_left.bind (run row36647Orientation.signs 14 0x85a682a621a6426586a4619491545062615242a621a5a465a2659564) = box36647_1_gram98_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x85a682a621a6426586a4619491545062615242a621a5a465a2659564 box36647_1_gram98_run0_eq (box36647_1_gram98_run8_eq)

private def box36647_1_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram98_run8 0 0 4 5 (692250876852) false).map Grid.toRows)
private def box36647_1_gram98_left : Option (Grid 11) := box36647_1_gram98_leftRows.map Grid.ofRows
private theorem box36647_1_gram98_left_eq : splitChild? row36647Orientation.signs box36647_1_gram98_run8 0 0 4 5 (692250876852) false = box36647_1_gram98_left := by decide +kernel

private def box36647_1_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram98_run8 0 0 4 5 (692250876852) true).map Grid.toRows)
private def box36647_1_gram98_right : Option (Grid 11) := box36647_1_gram98_rightRows.map Grid.ofRows
private theorem box36647_1_gram98_right_eq : splitChild? row36647Orientation.signs box36647_1_gram98_run8 0 0 4 5 (692250876852) true = box36647_1_gram98_right := by decide +kernel

private def box36647_1_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram98_left.bind (run row36647Orientation.signs 8 0xa120a09821656194a084a9649854805464528542504290418210421081a940a885a6809686a48194a084a96491649054615260524052a06190414210a46542652165806561949564985491542154a06250626052405240515041))).map Grid.toRows)
private def box36647_1_gram99_run0 : Option (Grid 11) := box36647_1_gram99_run0Rows.map Grid.ofRows
private theorem box36647_1_gram99_run0_eq : (box36647_1_gram98_left.bind (run row36647Orientation.signs 8 0xa120a09821656194a084a9649854805464528542504290418210421081a940a885a6809686a48194a084a96491649054615260524052a06190414210a46542652165806561949564985491542154a06250626052405240515041)) = box36647_1_gram99_run0 := by decide +kernel

private def box36647_1_gram99_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram99_run0.bind (run row36647Orientation.signs 8 0xa120a09821656194a084a9649854805464528542504290418210421081a940a885a6809686a48194a084a96491649054615260524052a06190414210a465426521658065619495649854))).map Grid.toRows)
private def box36647_1_gram99_run8 : Option (Grid 11) := box36647_1_gram99_run8Rows.map Grid.ofRows
private theorem box36647_1_gram99_run8_eq : (box36647_1_gram99_run0.bind (run row36647Orientation.signs 8 0xa120a09821656194a084a9649854805464528542504290418210421081a940a885a6809686a48194a084a96491649054615260524052a06190414210a465426521658065619495649854)) = box36647_1_gram99_run8 := by decide +kernel

private def box36647_1_gram99_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram99_run8.bind (run row36647Orientation.signs 8 0xa120a09821656194a084a9649854805464528542504290418210421081a940a885a6809686a48194a084a96491649054615260524052a0619041))).map Grid.toRows)
private def box36647_1_gram99_run16 : Option (Grid 11) := box36647_1_gram99_run16Rows.map Grid.ofRows
private theorem box36647_1_gram99_run16_eq : (box36647_1_gram99_run8.bind (run row36647Orientation.signs 8 0xa120a09821656194a084a9649854805464528542504290418210421081a940a885a6809686a48194a084a96491649054615260524052a0619041)) = box36647_1_gram99_run16 := by decide +kernel

private def box36647_1_gram99_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram99_run16.bind (run row36647Orientation.signs 8 0xa120a09821656194a084a9649854805464528542504290418210421081a940a885a6809686a48194a084))).map Grid.toRows)
private def box36647_1_gram99_run24 : Option (Grid 11) := box36647_1_gram99_run24Rows.map Grid.ofRows
private theorem box36647_1_gram99_run24_eq : (box36647_1_gram99_run16.bind (run row36647Orientation.signs 8 0xa120a09821656194a084a9649854805464528542504290418210421081a940a885a6809686a48194a084)) = box36647_1_gram99_run24 := by decide +kernel

private def box36647_1_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram99_run24.bind (run row36647Orientation.signs 8 0xa120a09821656194a084a9649854805464528542504290418210))).map Grid.toRows)
private def box36647_1_gram99_run32 : Option (Grid 11) := box36647_1_gram99_run32Rows.map Grid.ofRows
private theorem box36647_1_gram99_run32_eq : (box36647_1_gram99_run24.bind (run row36647Orientation.signs 8 0xa120a09821656194a084a9649854805464528542504290418210)) = box36647_1_gram99_run32 := by decide +kernel

private def box36647_1_gram99_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram99_run32.bind (run row36647Orientation.signs 5 0xa120a09821656194a084))).map Grid.toRows)
private def box36647_1_gram99_run40 : Option (Grid 11) := box36647_1_gram99_run40Rows.map Grid.ofRows
private theorem box36647_1_gram99_run40_eq : (box36647_1_gram99_run32.bind (run row36647Orientation.signs 5 0xa120a09821656194a084)) = box36647_1_gram99_run40 := by decide +kernel

private theorem box36647_1_gram99_run : box36647_1_gram98_left.bind (run row36647Orientation.signs 45 0xa120a09821656194a084a9649854805464528542504290418210421081a940a885a6809686a48194a084a96491649054615260524052a06190414210a46542652165806561949564985491542154a06250626052405240515041) = box36647_1_gram99_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0xa120a09821656194a084a9649854805464528542504290418210421081a940a885a6809686a48194a084a96491649054615260524052a06190414210a46542652165806561949564985491542154a06250626052405240515041 box36647_1_gram99_run0_eq (run_from_eq row36647Orientation.signs 8 29 0xa120a09821656194a084a9649854805464528542504290418210421081a940a885a6809686a48194a084a96491649054615260524052a06190414210a465426521658065619495649854 box36647_1_gram99_run8_eq (run_from_eq row36647Orientation.signs 8 21 0xa120a09821656194a084a9649854805464528542504290418210421081a940a885a6809686a48194a084a96491649054615260524052a0619041 box36647_1_gram99_run16_eq (run_from_eq row36647Orientation.signs 8 13 0xa120a09821656194a084a9649854805464528542504290418210421081a940a885a6809686a48194a084 box36647_1_gram99_run24_eq (run_from_eq row36647Orientation.signs 8 5 0xa120a09821656194a084a9649854805464528542504290418210 box36647_1_gram99_run32_eq (box36647_1_gram99_run40_eq)))))

def box36647_1_gram99 : Tree 11 := .close 45 0xa120a09821656194a084a9649854805464528542504290418210421081a940a885a6809686a48194a084a96491649054615260524052a06190414210a46542652165806561949564985491542154a06250626052405240515041
private theorem box36647_1_gram99_checked : box36647_1_gram99.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram98_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram99_run (by decide +kernel)

private def box36647_1_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram98_right.bind (run row36647Orientation.signs 4 0x5264645265424251))).map Grid.toRows)
private def box36647_1_gram100_run0 : Option (Grid 11) := box36647_1_gram100_run0Rows.map Grid.ofRows
private theorem box36647_1_gram100_run0_eq : (box36647_1_gram98_right.bind (run row36647Orientation.signs 4 0x5264645265424251)) = box36647_1_gram100_run0 := by decide +kernel

private theorem box36647_1_gram100_run : box36647_1_gram98_right.bind (run row36647Orientation.signs 4 0x5264645265424251) = box36647_1_gram100_run0 :=
  box36647_1_gram100_run0_eq

def box36647_1_gram100 : Tree 11 := .close 4 0x5264645265424251
private theorem box36647_1_gram100_checked : box36647_1_gram100.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram98_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram100_run (by decide +kernel)

def box36647_1_gram98 : Tree 11 := .split 14 0x85a682a621a6426586a4619491545062615242a621a5a465a2659564 4 5 (692250876852) box36647_1_gram99 box36647_1_gram100
private theorem box36647_1_gram98_checked : box36647_1_gram98.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram97_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram98_run box36647_1_gram98_left_eq box36647_1_gram98_right_eq box36647_1_gram99_checked box36647_1_gram100_checked

private def box36647_1_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram97_right.bind (run row36647Orientation.signs 6 0x76a5a75242a621a5a465a265))).map Grid.toRows)
private def box36647_1_gram101_run0 : Option (Grid 11) := box36647_1_gram101_run0Rows.map Grid.ofRows
private theorem box36647_1_gram101_run0_eq : (box36647_1_gram97_right.bind (run row36647Orientation.signs 6 0x76a5a75242a621a5a465a265)) = box36647_1_gram101_run0 := by decide +kernel

private theorem box36647_1_gram101_run : box36647_1_gram97_right.bind (run row36647Orientation.signs 6 0x76a5a75242a621a5a465a265) = box36647_1_gram101_run0 :=
  box36647_1_gram101_run0_eq

private def box36647_1_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram101_run0 0 0 4 5 (692250876852) false).map Grid.toRows)
private def box36647_1_gram101_left : Option (Grid 11) := box36647_1_gram101_leftRows.map Grid.ofRows
private theorem box36647_1_gram101_left_eq : splitChild? row36647Orientation.signs box36647_1_gram101_run0 0 0 4 5 (692250876852) false = box36647_1_gram101_left := by decide +kernel

private def box36647_1_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram101_run0 0 0 4 5 (692250876852) true).map Grid.toRows)
private def box36647_1_gram101_right : Option (Grid 11) := box36647_1_gram101_rightRows.map Grid.ofRows
private theorem box36647_1_gram101_right_eq : splitChild? row36647Orientation.signs box36647_1_gram101_run0 0 0 4 5 (692250876852) true = box36647_1_gram101_right := by decide +kernel

private def box36647_1_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram101_left.bind (run row36647Orientation.signs 8 0x98545062605240529041421085a682a686a42154506260524052a4654265819495649154a052425140515041))).map Grid.toRows)
private def box36647_1_gram102_run0 : Option (Grid 11) := box36647_1_gram102_run0Rows.map Grid.ofRows
private theorem box36647_1_gram102_run0_eq : (box36647_1_gram101_left.bind (run row36647Orientation.signs 8 0x98545062605240529041421085a682a686a42154506260524052a4654265819495649154a052425140515041)) = box36647_1_gram102_run0 := by decide +kernel

private def box36647_1_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram102_run0.bind (run row36647Orientation.signs 8 0x98545062605240529041421085a682a686a42154506260524052a465))).map Grid.toRows)
private def box36647_1_gram102_run8 : Option (Grid 11) := box36647_1_gram102_run8Rows.map Grid.ofRows
private theorem box36647_1_gram102_run8_eq : (box36647_1_gram102_run0.bind (run row36647Orientation.signs 8 0x98545062605240529041421085a682a686a42154506260524052a465)) = box36647_1_gram102_run8 := by decide +kernel

private def box36647_1_gram102_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram102_run8.bind (run row36647Orientation.signs 6 0x985450626052405290414210))).map Grid.toRows)
private def box36647_1_gram102_run16 : Option (Grid 11) := box36647_1_gram102_run16Rows.map Grid.ofRows
private theorem box36647_1_gram102_run16_eq : (box36647_1_gram102_run8.bind (run row36647Orientation.signs 6 0x985450626052405290414210)) = box36647_1_gram102_run16 := by decide +kernel

private theorem box36647_1_gram102_run : box36647_1_gram101_left.bind (run row36647Orientation.signs 22 0x98545062605240529041421085a682a686a42154506260524052a4654265819495649154a052425140515041) = box36647_1_gram102_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x98545062605240529041421085a682a686a42154506260524052a4654265819495649154a052425140515041 box36647_1_gram102_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x98545062605240529041421085a682a686a42154506260524052a465 box36647_1_gram102_run8_eq (box36647_1_gram102_run16_eq))

private def box36647_1_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram102_run16 0 0 4 6 (-156200421425244) false).map Grid.toRows)
private def box36647_1_gram102_left : Option (Grid 11) := box36647_1_gram102_leftRows.map Grid.ofRows
private theorem box36647_1_gram102_left_eq : splitChild? row36647Orientation.signs box36647_1_gram102_run16 0 0 4 6 (-156200421425244) false = box36647_1_gram102_left := by decide +kernel

private def box36647_1_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram102_run16 0 0 4 6 (-156200421425244) true).map Grid.toRows)
private def box36647_1_gram102_right : Option (Grid 11) := box36647_1_gram102_rightRows.map Grid.ofRows
private theorem box36647_1_gram102_right_eq : splitChild? row36647Orientation.signs box36647_1_gram102_run16 0 0 4 6 (-156200421425244) true = box36647_1_gram102_right := by decide +kernel

private def box36647_1_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram102_left.bind (run row36647Orientation.signs 8 0xa864a482865285428210421040a88095a0849854825481549054a061804185a981a96194a9649564))).map Grid.toRows)
private def box36647_1_gram103_run0 : Option (Grid 11) := box36647_1_gram103_run0Rows.map Grid.ofRows
private theorem box36647_1_gram103_run0_eq : (box36647_1_gram102_left.bind (run row36647Orientation.signs 8 0xa864a482865285428210421040a88095a0849854825481549054a061804185a981a96194a9649564)) = box36647_1_gram103_run0 := by decide +kernel

private def box36647_1_gram103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram103_run0.bind (run row36647Orientation.signs 8 0xa864a482865285428210421040a88095a084985482548154))).map Grid.toRows)
private def box36647_1_gram103_run8 : Option (Grid 11) := box36647_1_gram103_run8Rows.map Grid.ofRows
private theorem box36647_1_gram103_run8_eq : (box36647_1_gram103_run0.bind (run row36647Orientation.signs 8 0xa864a482865285428210421040a88095a084985482548154)) = box36647_1_gram103_run8 := by decide +kernel

private def box36647_1_gram103_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram103_run8.bind (run row36647Orientation.signs 4 0xa864a48286528542))).map Grid.toRows)
private def box36647_1_gram103_run16 : Option (Grid 11) := box36647_1_gram103_run16Rows.map Grid.ofRows
private theorem box36647_1_gram103_run16_eq : (box36647_1_gram103_run8.bind (run row36647Orientation.signs 4 0xa864a48286528542)) = box36647_1_gram103_run16 := by decide +kernel

private theorem box36647_1_gram103_run : box36647_1_gram102_left.bind (run row36647Orientation.signs 20 0xa864a482865285428210421040a88095a0849854825481549054a061804185a981a96194a9649564) = box36647_1_gram103_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0xa864a482865285428210421040a88095a0849854825481549054a061804185a981a96194a9649564 box36647_1_gram103_run0_eq (run_from_eq row36647Orientation.signs 8 4 0xa864a482865285428210421040a88095a084985482548154 box36647_1_gram103_run8_eq (box36647_1_gram103_run16_eq))

def box36647_1_gram103 : Tree 11 := .close 20 0xa864a482865285428210421040a88095a0849854825481549054a061804185a981a96194a9649564
private theorem box36647_1_gram103_checked : box36647_1_gram103.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram102_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram103_run (by decide +kernel)

private def box36647_1_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram102_right.bind (run row36647Orientation.signs 8 0x4096908660a590854085a065a084508498548654805460524052504285a98096a465426586a4a9649564))).map Grid.toRows)
private def box36647_1_gram104_run0 : Option (Grid 11) := box36647_1_gram104_run0Rows.map Grid.ofRows
private theorem box36647_1_gram104_run0_eq : (box36647_1_gram102_right.bind (run row36647Orientation.signs 8 0x4096908660a590854085a065a084508498548654805460524052504285a98096a465426586a4a9649564)) = box36647_1_gram104_run0 := by decide +kernel

private def box36647_1_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram104_run0.bind (run row36647Orientation.signs 8 0x4096908660a590854085a065a084508498548654805460524052))).map Grid.toRows)
private def box36647_1_gram104_run8 : Option (Grid 11) := box36647_1_gram104_run8Rows.map Grid.ofRows
private theorem box36647_1_gram104_run8_eq : (box36647_1_gram104_run0.bind (run row36647Orientation.signs 8 0x4096908660a590854085a065a084508498548654805460524052)) = box36647_1_gram104_run8 := by decide +kernel

private def box36647_1_gram104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram104_run8.bind (run row36647Orientation.signs 5 0x4096908660a590854085))).map Grid.toRows)
private def box36647_1_gram104_run16 : Option (Grid 11) := box36647_1_gram104_run16Rows.map Grid.ofRows
private theorem box36647_1_gram104_run16_eq : (box36647_1_gram104_run8.bind (run row36647Orientation.signs 5 0x4096908660a590854085)) = box36647_1_gram104_run16 := by decide +kernel

private theorem box36647_1_gram104_run : box36647_1_gram102_right.bind (run row36647Orientation.signs 21 0x4096908660a590854085a065a084508498548654805460524052504285a98096a465426586a4a9649564) = box36647_1_gram104_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x4096908660a590854085a065a084508498548654805460524052504285a98096a465426586a4a9649564 box36647_1_gram104_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x4096908660a590854085a065a084508498548654805460524052 box36647_1_gram104_run8_eq (box36647_1_gram104_run16_eq))

def box36647_1_gram104 : Tree 11 := .close 21 0x4096908660a590854085a065a084508498548654805460524052504285a98096a465426586a4a9649564
private theorem box36647_1_gram104_checked : box36647_1_gram104.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram102_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram104_run (by decide +kernel)

def box36647_1_gram102 : Tree 11 := .split 22 0x98545062605240529041421085a682a686a42154506260524052a4654265819495649154a052425140515041 4 6 (-156200421425244) box36647_1_gram103 box36647_1_gram104
private theorem box36647_1_gram102_checked : box36647_1_gram102.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram101_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram102_run box36647_1_gram102_left_eq box36647_1_gram102_right_eq box36647_1_gram103_checked box36647_1_gram104_checked

private def box36647_1_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram101_right.bind (run row36647Orientation.signs 8 0x2176a465619491546152405185a6217661949564915464526152426586a49564a06242515041))).map Grid.toRows)
private def box36647_1_gram105_run0 : Option (Grid 11) := box36647_1_gram105_run0Rows.map Grid.ofRows
private theorem box36647_1_gram105_run0_eq : (box36647_1_gram101_right.bind (run row36647Orientation.signs 8 0x2176a465619491546152405185a6217661949564915464526152426586a49564a06242515041)) = box36647_1_gram105_run0 := by decide +kernel

private def box36647_1_gram105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram105_run0.bind (run row36647Orientation.signs 8 0x2176a465619491546152405185a62176619495649154))).map Grid.toRows)
private def box36647_1_gram105_run8 : Option (Grid 11) := box36647_1_gram105_run8Rows.map Grid.ofRows
private theorem box36647_1_gram105_run8_eq : (box36647_1_gram105_run0.bind (run row36647Orientation.signs 8 0x2176a465619491546152405185a62176619495649154)) = box36647_1_gram105_run8 := by decide +kernel

private def box36647_1_gram105_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram105_run8.bind (run row36647Orientation.signs 3 0x2176a4656194))).map Grid.toRows)
private def box36647_1_gram105_run16 : Option (Grid 11) := box36647_1_gram105_run16Rows.map Grid.ofRows
private theorem box36647_1_gram105_run16_eq : (box36647_1_gram105_run8.bind (run row36647Orientation.signs 3 0x2176a4656194)) = box36647_1_gram105_run16 := by decide +kernel

private theorem box36647_1_gram105_run : box36647_1_gram101_right.bind (run row36647Orientation.signs 19 0x2176a465619491546152405185a6217661949564915464526152426586a49564a06242515041) = box36647_1_gram105_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x2176a465619491546152405185a6217661949564915464526152426586a49564a06242515041 box36647_1_gram105_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x2176a465619491546152405185a62176619495649154 box36647_1_gram105_run8_eq (box36647_1_gram105_run16_eq))

private def box36647_1_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram105_run16 0 0 5 6 (182118449849976) false).map Grid.toRows)
private def box36647_1_gram105_left : Option (Grid 11) := box36647_1_gram105_leftRows.map Grid.ofRows
private theorem box36647_1_gram105_left_eq : splitChild? row36647Orientation.signs box36647_1_gram105_run16 0 0 5 6 (182118449849976) false = box36647_1_gram105_left := by decide +kernel

private def box36647_1_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram105_run16 0 0 5 6 (182118449849976) true).map Grid.toRows)
private def box36647_1_gram105_right : Option (Grid 11) := box36647_1_gram105_rightRows.map Grid.ofRows
private theorem box36647_1_gram105_right_eq : splitChild? row36647Orientation.signs box36647_1_gram105_run16 0 0 5 6 (182118449849976) true = box36647_1_gram105_right := by decide +kernel

private def box36647_1_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram105_left.bind (run row36647Orientation.signs 3 0x526464524251))).map Grid.toRows)
private def box36647_1_gram106_run0 : Option (Grid 11) := box36647_1_gram106_run0Rows.map Grid.ofRows
private theorem box36647_1_gram106_run0_eq : (box36647_1_gram105_left.bind (run row36647Orientation.signs 3 0x526464524251)) = box36647_1_gram106_run0 := by decide +kernel

private theorem box36647_1_gram106_run : box36647_1_gram105_left.bind (run row36647Orientation.signs 3 0x526464524251) = box36647_1_gram106_run0 :=
  box36647_1_gram106_run0_eq

def box36647_1_gram106 : Tree 11 := .close 3 0x526464524251
private theorem box36647_1_gram106_checked : box36647_1_gram106.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram105_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram106_run (by decide +kernel)

private def box36647_1_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram105_right.bind (run row36647Orientation.signs 8 0x40a8809540959085a065a0845084985490548054956260525042405185a94296927676a58095a96495649264985492549054a75264525042425185a985a62176a265426586a48694a964956498547652645242519041))).map Grid.toRows)
private def box36647_1_gram107_run0 : Option (Grid 11) := box36647_1_gram107_run0Rows.map Grid.ofRows
private theorem box36647_1_gram107_run0_eq : (box36647_1_gram105_right.bind (run row36647Orientation.signs 8 0x40a8809540959085a065a0845084985490548054956260525042405185a94296927676a58095a96495649264985492549054a75264525042425185a985a62176a265426586a48694a964956498547652645242519041)) = box36647_1_gram107_run0 := by decide +kernel

private def box36647_1_gram107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram107_run0.bind (run row36647Orientation.signs 8 0x40a8809540959085a065a0845084985490548054956260525042405185a94296927676a58095a96495649264985492549054a75264525042425185a985a62176a265426586a4))).map Grid.toRows)
private def box36647_1_gram107_run8 : Option (Grid 11) := box36647_1_gram107_run8Rows.map Grid.ofRows
private theorem box36647_1_gram107_run8_eq : (box36647_1_gram107_run0.bind (run row36647Orientation.signs 8 0x40a8809540959085a065a0845084985490548054956260525042405185a94296927676a58095a96495649264985492549054a75264525042425185a985a62176a265426586a4)) = box36647_1_gram107_run8 := by decide +kernel

private def box36647_1_gram107_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram107_run8.bind (run row36647Orientation.signs 8 0x40a8809540959085a065a0845084985490548054956260525042405185a94296927676a58095a96495649264985492549054a7526452))).map Grid.toRows)
private def box36647_1_gram107_run16 : Option (Grid 11) := box36647_1_gram107_run16Rows.map Grid.ofRows
private theorem box36647_1_gram107_run16_eq : (box36647_1_gram107_run8.bind (run row36647Orientation.signs 8 0x40a8809540959085a065a0845084985490548054956260525042405185a94296927676a58095a96495649264985492549054a7526452)) = box36647_1_gram107_run16 := by decide +kernel

private def box36647_1_gram107_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram107_run16.bind (run row36647Orientation.signs 8 0x40a8809540959085a065a0845084985490548054956260525042405185a94296927676a58095))).map Grid.toRows)
private def box36647_1_gram107_run24 : Option (Grid 11) := box36647_1_gram107_run24Rows.map Grid.ofRows
private theorem box36647_1_gram107_run24_eq : (box36647_1_gram107_run16.bind (run row36647Orientation.signs 8 0x40a8809540959085a065a0845084985490548054956260525042405185a94296927676a58095)) = box36647_1_gram107_run24 := by decide +kernel

private def box36647_1_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram107_run24.bind (run row36647Orientation.signs 8 0x40a8809540959085a065a08450849854905480549562))).map Grid.toRows)
private def box36647_1_gram107_run32 : Option (Grid 11) := box36647_1_gram107_run32Rows.map Grid.ofRows
private theorem box36647_1_gram107_run32_eq : (box36647_1_gram107_run24.bind (run row36647Orientation.signs 8 0x40a8809540959085a065a08450849854905480549562)) = box36647_1_gram107_run32 := by decide +kernel

private def box36647_1_gram107_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram107_run32.bind (run row36647Orientation.signs 3 0x40a880954095))).map Grid.toRows)
private def box36647_1_gram107_run40 : Option (Grid 11) := box36647_1_gram107_run40Rows.map Grid.ofRows
private theorem box36647_1_gram107_run40_eq : (box36647_1_gram107_run32.bind (run row36647Orientation.signs 3 0x40a880954095)) = box36647_1_gram107_run40 := by decide +kernel

private theorem box36647_1_gram107_run : box36647_1_gram105_right.bind (run row36647Orientation.signs 43 0x40a8809540959085a065a0845084985490548054956260525042405185a94296927676a58095a96495649264985492549054a75264525042425185a985a62176a265426586a48694a964956498547652645242519041) = box36647_1_gram107_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x40a8809540959085a065a0845084985490548054956260525042405185a94296927676a58095a96495649264985492549054a75264525042425185a985a62176a265426586a48694a964956498547652645242519041 box36647_1_gram107_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x40a8809540959085a065a0845084985490548054956260525042405185a94296927676a58095a96495649264985492549054a75264525042425185a985a62176a265426586a4 box36647_1_gram107_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x40a8809540959085a065a0845084985490548054956260525042405185a94296927676a58095a96495649264985492549054a7526452 box36647_1_gram107_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x40a8809540959085a065a0845084985490548054956260525042405185a94296927676a58095 box36647_1_gram107_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x40a8809540959085a065a08450849854905480549562 box36647_1_gram107_run32_eq (box36647_1_gram107_run40_eq)))))

def box36647_1_gram107 : Tree 11 := .close 43 0x40a8809540959085a065a0845084985490548054956260525042405185a94296927676a58095a96495649264985492549054a75264525042425185a985a62176a265426586a48694a964956498547652645242519041
private theorem box36647_1_gram107_checked : box36647_1_gram107.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram105_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram107_run (by decide +kernel)

def box36647_1_gram105 : Tree 11 := .split 19 0x2176a465619491546152405185a6217661949564915464526152426586a49564a06242515041 5 6 (182118449849976) box36647_1_gram106 box36647_1_gram107
private theorem box36647_1_gram105_checked : box36647_1_gram105.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram101_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram105_run box36647_1_gram105_left_eq box36647_1_gram105_right_eq box36647_1_gram106_checked box36647_1_gram107_checked

def box36647_1_gram101 : Tree 11 := .split 6 0x76a5a75242a621a5a465a265 4 5 (692250876852) box36647_1_gram102 box36647_1_gram105
private theorem box36647_1_gram101_checked : box36647_1_gram101.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram97_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram101_run box36647_1_gram101_left_eq box36647_1_gram101_right_eq box36647_1_gram102_checked box36647_1_gram105_checked

def box36647_1_gram97 : Tree 11 := .split 1 0x9864 5 6 (169159435637610) box36647_1_gram98 box36647_1_gram101
private theorem box36647_1_gram97_checked : box36647_1_gram97.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram83_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram97_run box36647_1_gram97_left_eq box36647_1_gram97_right_eq box36647_1_gram98_checked box36647_1_gram101_checked

def box36647_1_gram83 : Tree 11 := .split 1 0xa451 4 6 (-169159435637610) box36647_1_gram84 box36647_1_gram97
theorem box36647_1_gram83_checked : box36647_1_gram83.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram82_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram83_run box36647_1_gram83_left_eq box36647_1_gram83_right_eq box36647_1_gram84_checked box36647_1_gram97_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
