module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box14.Bounds

/-! # Gram checks for row 27031 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_14_gram425_run : box27031_14_gram345_right.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram345_right :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram345_right

private def box27031_14_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram345_right 0 0 0 7 (93784632980847) false).map Grid.toRows)
private def box27031_14_gram425_left : Option (Grid 12) := box27031_14_gram425_leftRows.map Grid.ofRows
private theorem box27031_14_gram425_left_eq : splitChild? row27031Orientation.signs box27031_14_gram345_right 0 0 0 7 (93784632980847) false = box27031_14_gram425_left := by decide +kernel

private def box27031_14_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram345_right 0 0 0 7 (93784632980847) true).map Grid.toRows)
private def box27031_14_gram425_right : Option (Grid 12) := box27031_14_gram425_rightRows.map Grid.ofRows
private theorem box27031_14_gram425_right_eq : splitChild? row27031Orientation.signs box27031_14_gram345_right 0 0 0 7 (93784632980847) true = box27031_14_gram425_right := by decide +kernel

private def box27031_14_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram425_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_14_gram426_run0 : Option (Grid 12) := box27031_14_gram426_run0Rows.map Grid.ofRows
private theorem box27031_14_gram426_run0_eq : (box27031_14_gram425_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_14_gram426_run0 := by decide +kernel

private theorem box27031_14_gram426_run : box27031_14_gram425_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_14_gram426_run0 :=
  box27031_14_gram426_run0_eq

private def box27031_14_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram426_run0 0 0 0 10 (22973718288039) false).map Grid.toRows)
private def box27031_14_gram426_left : Option (Grid 12) := box27031_14_gram426_leftRows.map Grid.ofRows
private theorem box27031_14_gram426_left_eq : splitChild? row27031Orientation.signs box27031_14_gram426_run0 0 0 0 10 (22973718288039) false = box27031_14_gram426_left := by decide +kernel

private def box27031_14_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram426_run0 0 0 0 10 (22973718288039) true).map Grid.toRows)
private def box27031_14_gram426_right : Option (Grid 12) := box27031_14_gram426_rightRows.map Grid.ofRows
private theorem box27031_14_gram426_right_eq : splitChild? row27031Orientation.signs box27031_14_gram426_run0 0 0 0 10 (22973718288039) true = box27031_14_gram426_right := by decide +kernel

private def box27031_14_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram426_left.bind (run row27031Orientation.signs 8 0x87a0713080a373a0a430a130a410a310))).map Grid.toRows)
private def box27031_14_gram427_run0 : Option (Grid 12) := box27031_14_gram427_run0Rows.map Grid.ofRows
private theorem box27031_14_gram427_run0_eq : (box27031_14_gram426_left.bind (run row27031Orientation.signs 8 0x87a0713080a373a0a430a130a410a310)) = box27031_14_gram427_run0 := by decide +kernel

private theorem box27031_14_gram427_run : box27031_14_gram426_left.bind (run row27031Orientation.signs 8 0x87a0713080a373a0a430a130a410a310) = box27031_14_gram427_run0 :=
  box27031_14_gram427_run0_eq

private def box27031_14_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram427_run0 0 0 4 7 (-73916127129659) false).map Grid.toRows)
private def box27031_14_gram427_left : Option (Grid 12) := box27031_14_gram427_leftRows.map Grid.ofRows
private theorem box27031_14_gram427_left_eq : splitChild? row27031Orientation.signs box27031_14_gram427_run0 0 0 4 7 (-73916127129659) false = box27031_14_gram427_left := by decide +kernel

private def box27031_14_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram427_run0 0 0 4 7 (-73916127129659) true).map Grid.toRows)
private def box27031_14_gram427_right : Option (Grid 12) := box27031_14_gram427_rightRows.map Grid.ofRows
private theorem box27031_14_gram427_right_eq : splitChild? row27031Orientation.signs box27031_14_gram427_run0 0 0 4 7 (-73916127129659) true = box27031_14_gram427_right := by decide +kernel

private def box27031_14_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram427_left.bind (run row27031Orientation.signs 15 0x21303210213032102130734187a07140713080a373a032a0a340a497a470))).map Grid.toRows)
private def box27031_14_gram428_run0 : Option (Grid 12) := box27031_14_gram428_run0Rows.map Grid.ofRows
private theorem box27031_14_gram428_run0_eq : (box27031_14_gram427_left.bind (run row27031Orientation.signs 15 0x21303210213032102130734187a07140713080a373a032a0a340a497a470)) = box27031_14_gram428_run0 := by decide +kernel

private theorem box27031_14_gram428_run : box27031_14_gram427_left.bind (run row27031Orientation.signs 15 0x21303210213032102130734187a07140713080a373a032a0a340a497a470) = box27031_14_gram428_run0 :=
  box27031_14_gram428_run0_eq

private def box27031_14_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram428_run0 0 0 0 7 (61281497619778) false).map Grid.toRows)
private def box27031_14_gram428_left : Option (Grid 12) := box27031_14_gram428_leftRows.map Grid.ofRows
private theorem box27031_14_gram428_left_eq : splitChild? row27031Orientation.signs box27031_14_gram428_run0 0 0 0 7 (61281497619778) false = box27031_14_gram428_left := by decide +kernel

private def box27031_14_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram428_run0 0 0 0 7 (61281497619778) true).map Grid.toRows)
private def box27031_14_gram428_right : Option (Grid 12) := box27031_14_gram428_rightRows.map Grid.ofRows
private theorem box27031_14_gram428_right_eq : splitChild? row27031Orientation.signs box27031_14_gram428_run0 0 0 0 7 (61281497619778) true = box27031_14_gram428_right := by decide +kernel

private def box27031_14_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram428_left.bind (run row27031Orientation.signs 32 0x914391a29372a9429341423192a0a480a970a2403240a14021404230732032104297a287a08790a4a97491748273804392a187a084a074a0a480a1807180847082708740a2404230213073203210a97490438043934187a084a0a480a140213090a791748073423187a084a0a470847042703270734071403210))).map Grid.toRows)
private def box27031_14_gram429_run0 : Option (Grid 12) := box27031_14_gram429_run0Rows.map Grid.ofRows
private theorem box27031_14_gram429_run0_eq : (box27031_14_gram428_left.bind (run row27031Orientation.signs 32 0x914391a29372a9429341423192a0a480a970a2403240a14021404230732032104297a287a08790a4a97491748273804392a187a084a074a0a480a1807180847082708740a2404230213073203210a97490438043934187a084a0a480a140213090a791748073423187a084a0a470847042703270734071403210)) = box27031_14_gram429_run0 := by decide +kernel

private def box27031_14_gram429_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram429_run0.bind (run row27031Orientation.signs 29 0x914391a29372a9429341423192a0a480a970a2403240a14021404230732032104297a287a08790a4a97491748273804392a187a084a074a0a480))).map Grid.toRows)
private def box27031_14_gram429_run32 : Option (Grid 12) := box27031_14_gram429_run32Rows.map Grid.ofRows
private theorem box27031_14_gram429_run32_eq : (box27031_14_gram429_run0.bind (run row27031Orientation.signs 29 0x914391a29372a9429341423192a0a480a970a2403240a14021404230732032104297a287a08790a4a97491748273804392a187a084a074a0a480)) = box27031_14_gram429_run32 := by decide +kernel

private theorem box27031_14_gram429_run : box27031_14_gram428_left.bind (run row27031Orientation.signs 61 0x914391a29372a9429341423192a0a480a970a2403240a14021404230732032104297a287a08790a4a97491748273804392a187a084a074a0a480a1807180847082708740a2404230213073203210a97490438043934187a084a0a480a140213090a791748073423187a084a0a470847042703270734071403210) = box27031_14_gram429_run32 :=
  run_from_eq row27031Orientation.signs 32 29 0x914391a29372a9429341423192a0a480a970a2403240a14021404230732032104297a287a08790a4a97491748273804392a187a084a074a0a480a1807180847082708740a2404230213073203210a97490438043934187a084a0a480a140213090a791748073423187a084a0a470847042703270734071403210 box27031_14_gram429_run0_eq (box27031_14_gram429_run32_eq)

def box27031_14_gram429 : Tree 12 := .close 61 0x914391a29372a9429341423192a0a480a970a2403240a14021404230732032104297a287a08790a4a97491748273804392a187a084a074a0a480a1807180847082708740a2404230213073203210a97490438043934187a084a0a480a140213090a791748073423187a084a0a470847042703270734071403210
private theorem box27031_14_gram429_checked : box27031_14_gram429.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram428_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram429_run (by decide +kernel)

private def box27031_14_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram428_right.bind (run row27031Orientation.signs 32 0x91a4a9748043907284a0a480a180a94092a790a7a9748043907284a0a48092a7a974804384a0a480804384a0a480804384a0804384a0a480804384a0a480804384a0a480804384a091748073a470a27073407140))).map Grid.toRows)
private def box27031_14_gram430_run0 : Option (Grid 12) := box27031_14_gram430_run0Rows.map Grid.ofRows
private theorem box27031_14_gram430_run0_eq : (box27031_14_gram428_right.bind (run row27031Orientation.signs 32 0x91a4a9748043907284a0a480a180a94092a790a7a9748043907284a0a48092a7a974804384a0a480804384a0a480804384a0804384a0a480804384a0a480804384a0a480804384a091748073a470a27073407140)) = box27031_14_gram430_run0 := by decide +kernel

private def box27031_14_gram430_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram430_run0.bind (run row27031Orientation.signs 10 0x91a4a9748043907284a0a480a180a94092a790a7))).map Grid.toRows)
private def box27031_14_gram430_run32 : Option (Grid 12) := box27031_14_gram430_run32Rows.map Grid.ofRows
private theorem box27031_14_gram430_run32_eq : (box27031_14_gram430_run0.bind (run row27031Orientation.signs 10 0x91a4a9748043907284a0a480a180a94092a790a7)) = box27031_14_gram430_run32 := by decide +kernel

private theorem box27031_14_gram430_run : box27031_14_gram428_right.bind (run row27031Orientation.signs 42 0x91a4a9748043907284a0a480a180a94092a790a7a9748043907284a0a48092a7a974804384a0a480804384a0a480804384a0804384a0a480804384a0a480804384a0a480804384a091748073a470a27073407140) = box27031_14_gram430_run32 :=
  run_from_eq row27031Orientation.signs 32 10 0x91a4a9748043907284a0a480a180a94092a790a7a9748043907284a0a48092a7a974804384a0a480804384a0a480804384a0804384a0a480804384a0a480804384a0a480804384a091748073a470a27073407140 box27031_14_gram430_run0_eq (box27031_14_gram430_run32_eq)

private def box27031_14_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram430_run32 0 0 0 10 (-256595715016) false).map Grid.toRows)
private def box27031_14_gram430_left : Option (Grid 12) := box27031_14_gram430_leftRows.map Grid.ofRows
private theorem box27031_14_gram430_left_eq : splitChild? row27031Orientation.signs box27031_14_gram430_run32 0 0 0 10 (-256595715016) false = box27031_14_gram430_left := by decide +kernel

private def box27031_14_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram430_run32 0 0 0 10 (-256595715016) true).map Grid.toRows)
private def box27031_14_gram430_right : Option (Grid 12) := box27031_14_gram430_rightRows.map Grid.ofRows
private theorem box27031_14_gram430_right_eq : splitChild? row27031Orientation.signs box27031_14_gram430_run32 0 0 0 10 (-256595715016) true = box27031_14_gram430_right := by decide +kernel

private def box27031_14_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram430_left.bind (run row27031Orientation.signs 12 0xa094a974907292a174a021a0a480a180a470a270a940a140))).map Grid.toRows)
private def box27031_14_gram431_run0 : Option (Grid 12) := box27031_14_gram431_run0Rows.map Grid.ofRows
private theorem box27031_14_gram431_run0_eq : (box27031_14_gram430_left.bind (run row27031Orientation.signs 12 0xa094a974907292a174a021a0a480a180a470a270a940a140)) = box27031_14_gram431_run0 := by decide +kernel

private theorem box27031_14_gram431_run : box27031_14_gram430_left.bind (run row27031Orientation.signs 12 0xa094a974907292a174a021a0a480a180a470a270a940a140) = box27031_14_gram431_run0 :=
  box27031_14_gram431_run0_eq

def box27031_14_gram431 : Tree 12 := .close 12 0xa094a974907292a174a021a0a480a180a470a270a940a140
private theorem box27031_14_gram431_checked : box27031_14_gram431.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram430_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram431_run (by decide +kernel)

private def box27031_14_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram430_right.bind (run row27031Orientation.signs 32 0x9074907270429081924198a091a0a18021808270a94087408240742090a7429791a4a97481438043907292a187a084a082a042a021a0a480a180a270a940a140))).map Grid.toRows)
private def box27031_14_gram432_run0 : Option (Grid 12) := box27031_14_gram432_run0Rows.map Grid.ofRows
private theorem box27031_14_gram432_run0_eq : (box27031_14_gram430_right.bind (run row27031Orientation.signs 32 0x9074907270429081924198a091a0a18021808270a94087408240742090a7429791a4a97481438043907292a187a084a082a042a021a0a480a180a270a940a140)) = box27031_14_gram432_run0 := by decide +kernel

private theorem box27031_14_gram432_run : box27031_14_gram430_right.bind (run row27031Orientation.signs 32 0x9074907270429081924198a091a0a18021808270a94087408240742090a7429791a4a97481438043907292a187a084a082a042a021a0a480a180a270a940a140) = box27031_14_gram432_run0 :=
  box27031_14_gram432_run0_eq

def box27031_14_gram432 : Tree 12 := .close 32 0x9074907270429081924198a091a0a18021808270a94087408240742090a7429791a4a97481438043907292a187a084a082a042a021a0a480a180a270a940a140
private theorem box27031_14_gram432_checked : box27031_14_gram432.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram430_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram432_run (by decide +kernel)

def box27031_14_gram430 : Tree 12 := .split 42 0x91a4a9748043907284a0a480a180a94092a790a7a9748043907284a0a48092a7a974804384a0a480804384a0a480804384a0804384a0a480804384a0a480804384a0a480804384a091748073a470a27073407140 0 10 (-256595715016) box27031_14_gram431 box27031_14_gram432
private theorem box27031_14_gram430_checked : box27031_14_gram430.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram428_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram430_run box27031_14_gram430_left_eq box27031_14_gram430_right_eq box27031_14_gram431_checked box27031_14_gram432_checked

def box27031_14_gram428 : Tree 12 := .split 15 0x21303210213032102130734187a07140713080a373a032a0a340a497a470 0 7 (61281497619778) box27031_14_gram429 box27031_14_gram430
private theorem box27031_14_gram428_checked : box27031_14_gram428.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram427_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram428_run box27031_14_gram428_left_eq box27031_14_gram428_right_eq box27031_14_gram429_checked box27031_14_gram430_checked

private def box27031_14_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram427_right.bind (run row27031Orientation.signs 16 0x40a8a483804384a0a483807387a0847080a3a3407340735454a17341a4707140))).map Grid.toRows)
private def box27031_14_gram433_run0 : Option (Grid 12) := box27031_14_gram433_run0Rows.map Grid.ofRows
private theorem box27031_14_gram433_run0_eq : (box27031_14_gram427_right.bind (run row27031Orientation.signs 16 0x40a8a483804384a0a483807387a0847080a3a3407340735454a17341a4707140)) = box27031_14_gram433_run0 := by decide +kernel

private theorem box27031_14_gram433_run : box27031_14_gram427_right.bind (run row27031Orientation.signs 16 0x40a8a483804384a0a483807387a0847080a3a3407340735454a17341a4707140) = box27031_14_gram433_run0 :=
  box27031_14_gram433_run0_eq

def box27031_14_gram433 : Tree 12 := .close 16 0x40a8a483804384a0a483807387a0847080a3a3407340735454a17341a4707140
private theorem box27031_14_gram433_checked : box27031_14_gram433.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram427_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram433_run (by decide +kernel)

def box27031_14_gram427 : Tree 12 := .split 8 0x87a0713080a373a0a430a130a410a310 4 7 (-73916127129659) box27031_14_gram428 box27031_14_gram433
private theorem box27031_14_gram427_checked : box27031_14_gram427.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram426_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram427_run box27031_14_gram427_left_eq box27031_14_gram427_right_eq box27031_14_gram428_checked box27031_14_gram433_checked

private def box27031_14_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram426_right.bind (run row27031Orientation.signs 6 0x42107130213073a032a0a430))).map Grid.toRows)
private def box27031_14_gram434_run0 : Option (Grid 12) := box27031_14_gram434_run0Rows.map Grid.ofRows
private theorem box27031_14_gram434_run0_eq : (box27031_14_gram426_right.bind (run row27031Orientation.signs 6 0x42107130213073a032a0a430)) = box27031_14_gram434_run0 := by decide +kernel

private theorem box27031_14_gram434_run : box27031_14_gram426_right.bind (run row27031Orientation.signs 6 0x42107130213073a032a0a430) = box27031_14_gram434_run0 :=
  box27031_14_gram434_run0_eq

private def box27031_14_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram434_run0 0 0 4 7 (-73916127129659) false).map Grid.toRows)
private def box27031_14_gram434_left : Option (Grid 12) := box27031_14_gram434_leftRows.map Grid.ofRows
private theorem box27031_14_gram434_left_eq : splitChild? row27031Orientation.signs box27031_14_gram434_run0 0 0 4 7 (-73916127129659) false = box27031_14_gram434_left := by decide +kernel

private def box27031_14_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram434_run0 0 0 4 7 (-73916127129659) true).map Grid.toRows)
private def box27031_14_gram434_right : Option (Grid 12) := box27031_14_gram434_rightRows.map Grid.ofRows
private theorem box27031_14_gram434_right_eq : splitChild? row27031Orientation.signs box27031_14_gram434_run0 0 0 4 7 (-73916127129659) true = box27031_14_gram434_right := by decide +kernel

private theorem box27031_14_gram435_run : box27031_14_gram434_left.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram434_left :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram434_left

private def box27031_14_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram434_left 0 0 0 7 (61281497619778) false).map Grid.toRows)
private def box27031_14_gram435_left : Option (Grid 12) := box27031_14_gram435_leftRows.map Grid.ofRows
private theorem box27031_14_gram435_left_eq : splitChild? row27031Orientation.signs box27031_14_gram434_left 0 0 0 7 (61281497619778) false = box27031_14_gram435_left := by decide +kernel

private def box27031_14_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram434_left 0 0 0 7 (61281497619778) true).map Grid.toRows)
private def box27031_14_gram435_right : Option (Grid 12) := box27031_14_gram435_rightRows.map Grid.ofRows
private theorem box27031_14_gram435_right_eq : splitChild? row27031Orientation.signs box27031_14_gram434_left 0 0 0 7 (61281497619778) true = box27031_14_gram435_right := by decide +kernel

private def box27031_14_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram435_left.bind (run row27031Orientation.signs 24 0x54715231423121303210917480a3756371302130a320732063203210632160212130321021303210a470327073407140))).map Grid.toRows)
private def box27031_14_gram436_run0 : Option (Grid 12) := box27031_14_gram436_run0Rows.map Grid.ofRows
private theorem box27031_14_gram436_run0_eq : (box27031_14_gram435_left.bind (run row27031Orientation.signs 24 0x54715231423121303210917480a3756371302130a320732063203210632160212130321021303210a470327073407140)) = box27031_14_gram436_run0 := by decide +kernel

private theorem box27031_14_gram436_run : box27031_14_gram435_left.bind (run row27031Orientation.signs 24 0x54715231423121303210917480a3756371302130a320732063203210632160212130321021303210a470327073407140) = box27031_14_gram436_run0 :=
  box27031_14_gram436_run0_eq

private def box27031_14_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram436_run0 0 0 0 10 (46204032291093) false).map Grid.toRows)
private def box27031_14_gram436_left : Option (Grid 12) := box27031_14_gram436_leftRows.map Grid.ofRows
private theorem box27031_14_gram436_left_eq : splitChild? row27031Orientation.signs box27031_14_gram436_run0 0 0 0 10 (46204032291093) false = box27031_14_gram436_left := by decide +kernel

private def box27031_14_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram436_run0 0 0 0 10 (46204032291093) true).map Grid.toRows)
private def box27031_14_gram436_right : Option (Grid 12) := box27031_14_gram436_rightRows.map Grid.ofRows
private theorem box27031_14_gram436_right_eq : splitChild? row27031Orientation.signs box27031_14_gram436_run0 0 0 0 10 (46204032291093) true = box27031_14_gram436_right := by decide +kernel

private def box27031_14_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram436_left.bind (run row27031Orientation.signs 32 0x809498438043987293729072703292a184a0a48087408240324021404297a9748273804392a187a084a0a480a180a974807387a0a480807387a084a0807387a0a240a140807387a0a470))).map Grid.toRows)
private def box27031_14_gram437_run0 : Option (Grid 12) := box27031_14_gram437_run0Rows.map Grid.ofRows
private theorem box27031_14_gram437_run0_eq : (box27031_14_gram436_left.bind (run row27031Orientation.signs 32 0x809498438043987293729072703292a184a0a48087408240324021404297a9748273804392a187a084a0a480a180a974807387a0a480807387a084a0807387a0a240a140807387a0a470)) = box27031_14_gram437_run0 := by decide +kernel

private def box27031_14_gram437_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram437_run0.bind (run row27031Orientation.signs 5 0x80949843804398729372))).map Grid.toRows)
private def box27031_14_gram437_run32 : Option (Grid 12) := box27031_14_gram437_run32Rows.map Grid.ofRows
private theorem box27031_14_gram437_run32_eq : (box27031_14_gram437_run0.bind (run row27031Orientation.signs 5 0x80949843804398729372)) = box27031_14_gram437_run32 := by decide +kernel

private theorem box27031_14_gram437_run : box27031_14_gram436_left.bind (run row27031Orientation.signs 37 0x809498438043987293729072703292a184a0a48087408240324021404297a9748273804392a187a084a0a480a180a974807387a0a480807387a084a0807387a0a240a140807387a0a470) = box27031_14_gram437_run32 :=
  run_from_eq row27031Orientation.signs 32 5 0x809498438043987293729072703292a184a0a48087408240324021404297a9748273804392a187a084a0a480a180a974807387a0a480807387a084a0807387a0a240a140807387a0a470 box27031_14_gram437_run0_eq (box27031_14_gram437_run32_eq)

def box27031_14_gram437 : Tree 12 := .close 37 0x809498438043987293729072703292a184a0a48087408240324021404297a9748273804392a187a084a0a480a180a974807387a0a480807387a084a0807387a0a240a140807387a0a470
private theorem box27031_14_gram437_checked : box27031_14_gram437.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram436_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram437_run (by decide +kernel)

private def box27031_14_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram436_right.bind (run row27031Orientation.signs 14 0x10a550a4a054a451504154a0541050a150a4a451542142a0a140a120))).map Grid.toRows)
private def box27031_14_gram438_run0 : Option (Grid 12) := box27031_14_gram438_run0Rows.map Grid.ofRows
private theorem box27031_14_gram438_run0_eq : (box27031_14_gram436_right.bind (run row27031Orientation.signs 14 0x10a550a4a054a451504154a0541050a150a4a451542142a0a140a120)) = box27031_14_gram438_run0 := by decide +kernel

private theorem box27031_14_gram438_run : box27031_14_gram436_right.bind (run row27031Orientation.signs 14 0x10a550a4a054a451504154a0541050a150a4a451542142a0a140a120) = box27031_14_gram438_run0 :=
  box27031_14_gram438_run0_eq

def box27031_14_gram438 : Tree 12 := .close 14 0x10a550a4a054a451504154a0541050a150a4a451542142a0a140a120
private theorem box27031_14_gram438_checked : box27031_14_gram438.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram436_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram438_run (by decide +kernel)

def box27031_14_gram436 : Tree 12 := .split 24 0x54715231423121303210917480a3756371302130a320732063203210632160212130321021303210a470327073407140 0 10 (46204032291093) box27031_14_gram437 box27031_14_gram438
private theorem box27031_14_gram436_checked : box27031_14_gram436.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram435_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram436_run box27031_14_gram436_left_eq box27031_14_gram436_right_eq box27031_14_gram437_checked box27031_14_gram438_checked

private theorem box27031_14_gram439_run : box27031_14_gram435_right.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram435_right :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram435_right

private def box27031_14_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram435_right 0 0 0 10 (46204032291093) false).map Grid.toRows)
private def box27031_14_gram439_left : Option (Grid 12) := box27031_14_gram439_leftRows.map Grid.ofRows
private theorem box27031_14_gram439_left_eq : splitChild? row27031Orientation.signs box27031_14_gram435_right 0 0 0 10 (46204032291093) false = box27031_14_gram439_left := by decide +kernel

private def box27031_14_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram435_right 0 0 0 10 (46204032291093) true).map Grid.toRows)
private def box27031_14_gram439_right : Option (Grid 12) := box27031_14_gram439_rightRows.map Grid.ofRows
private theorem box27031_14_gram439_right_eq : splitChild? row27031Orientation.signs box27031_14_gram435_right 0 0 0 10 (46204032291093) true = box27031_14_gram439_right := by decide +kernel

private def box27031_14_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram439_left.bind (run row27031Orientation.signs 6 0x321032a0a34042a0a470a270))).map Grid.toRows)
private def box27031_14_gram440_run0 : Option (Grid 12) := box27031_14_gram440_run0Rows.map Grid.ofRows
private theorem box27031_14_gram440_run0_eq : (box27031_14_gram439_left.bind (run row27031Orientation.signs 6 0x321032a0a34042a0a470a270)) = box27031_14_gram440_run0 := by decide +kernel

private theorem box27031_14_gram440_run : box27031_14_gram439_left.bind (run row27031Orientation.signs 6 0x321032a0a34042a0a470a270) = box27031_14_gram440_run0 :=
  box27031_14_gram440_run0_eq

private def box27031_14_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram440_run0 0 0 4 7 (-96485009565134) false).map Grid.toRows)
private def box27031_14_gram440_left : Option (Grid 12) := box27031_14_gram440_leftRows.map Grid.ofRows
private theorem box27031_14_gram440_left_eq : splitChild? row27031Orientation.signs box27031_14_gram440_run0 0 0 4 7 (-96485009565134) false = box27031_14_gram440_left := by decide +kernel

private def box27031_14_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram440_run0 0 0 4 7 (-96485009565134) true).map Grid.toRows)
private def box27031_14_gram440_right : Option (Grid 12) := box27031_14_gram440_rightRows.map Grid.ofRows
private theorem box27031_14_gram440_right_eq : splitChild? row27031Orientation.signs box27031_14_gram440_run0 0 0 4 7 (-96485009565134) true = box27031_14_gram440_right := by decide +kernel

private def box27031_14_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram440_left.bind (run row27031Orientation.signs 5 0x7420429792a7a974a470))).map Grid.toRows)
private def box27031_14_gram441_run0 : Option (Grid 12) := box27031_14_gram441_run0Rows.map Grid.ofRows
private theorem box27031_14_gram441_run0_eq : (box27031_14_gram440_left.bind (run row27031Orientation.signs 5 0x7420429792a7a974a470)) = box27031_14_gram441_run0 := by decide +kernel

private theorem box27031_14_gram441_run : box27031_14_gram440_left.bind (run row27031Orientation.signs 5 0x7420429792a7a974a470) = box27031_14_gram441_run0 :=
  box27031_14_gram441_run0_eq

def box27031_14_gram441 : Tree 12 := .close 5 0x7420429792a7a974a470
private theorem box27031_14_gram441_checked : box27031_14_gram441.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram440_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram441_run (by decide +kernel)

private def box27031_14_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram440_right.bind (run row27031Orientation.signs 16 0x9074907292a190a1a1402140213090a74297a9749274917442a0a47042707140))).map Grid.toRows)
private def box27031_14_gram442_run0 : Option (Grid 12) := box27031_14_gram442_run0Rows.map Grid.ofRows
private theorem box27031_14_gram442_run0_eq : (box27031_14_gram440_right.bind (run row27031Orientation.signs 16 0x9074907292a190a1a1402140213090a74297a9749274917442a0a47042707140)) = box27031_14_gram442_run0 := by decide +kernel

private theorem box27031_14_gram442_run : box27031_14_gram440_right.bind (run row27031Orientation.signs 16 0x9074907292a190a1a1402140213090a74297a9749274917442a0a47042707140) = box27031_14_gram442_run0 :=
  box27031_14_gram442_run0_eq

def box27031_14_gram442 : Tree 12 := .close 16 0x9074907292a190a1a1402140213090a74297a9749274917442a0a47042707140
private theorem box27031_14_gram442_checked : box27031_14_gram442.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram440_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram442_run (by decide +kernel)

def box27031_14_gram440 : Tree 12 := .split 6 0x321032a0a34042a0a470a270 4 7 (-96485009565134) box27031_14_gram441 box27031_14_gram442
private theorem box27031_14_gram440_checked : box27031_14_gram440.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram439_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram440_run box27031_14_gram440_left_eq box27031_14_gram440_right_eq box27031_14_gram441_checked box27031_14_gram442_checked

private def box27031_14_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram439_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_14_gram443_run0 : Option (Grid 12) := box27031_14_gram443_run0Rows.map Grid.ofRows
private theorem box27031_14_gram443_run0_eq : (box27031_14_gram439_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_14_gram443_run0 := by decide +kernel

private theorem box27031_14_gram443_run : box27031_14_gram439_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_14_gram443_run0 :=
  box27031_14_gram443_run0_eq

private def box27031_14_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram443_run0 0 0 4 7 (-96485009565134) false).map Grid.toRows)
private def box27031_14_gram443_left : Option (Grid 12) := box27031_14_gram443_leftRows.map Grid.ofRows
private theorem box27031_14_gram443_left_eq : splitChild? row27031Orientation.signs box27031_14_gram443_run0 0 0 4 7 (-96485009565134) false = box27031_14_gram443_left := by decide +kernel

private def box27031_14_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram443_run0 0 0 4 7 (-96485009565134) true).map Grid.toRows)
private def box27031_14_gram443_right : Option (Grid 12) := box27031_14_gram443_rightRows.map Grid.ofRows
private theorem box27031_14_gram443_right_eq : splitChild? row27031Orientation.signs box27031_14_gram443_run0 0 0 4 7 (-96485009565134) true = box27031_14_gram443_right := by decide +kernel

private def box27031_14_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram443_left.bind (run row27031Orientation.signs 12 0x709490749072903192a790a7a97493749174a47073407140))).map Grid.toRows)
private def box27031_14_gram444_run0 : Option (Grid 12) := box27031_14_gram444_run0Rows.map Grid.ofRows
private theorem box27031_14_gram444_run0_eq : (box27031_14_gram443_left.bind (run row27031Orientation.signs 12 0x709490749072903192a790a7a97493749174a47073407140)) = box27031_14_gram444_run0 := by decide +kernel

private theorem box27031_14_gram444_run : box27031_14_gram443_left.bind (run row27031Orientation.signs 12 0x709490749072903192a790a7a97493749174a47073407140) = box27031_14_gram444_run0 :=
  box27031_14_gram444_run0_eq

def box27031_14_gram444 : Tree 12 := .close 12 0x709490749072903192a790a7a97493749174a47073407140
private theorem box27031_14_gram444_checked : box27031_14_gram444.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram443_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram444_run (by decide +kernel)

private def box27031_14_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram443_right.bind (run row27031Orientation.signs 11 0x70949074907290a1a14092a790a7a9749174a4707140))).map Grid.toRows)
private def box27031_14_gram445_run0 : Option (Grid 12) := box27031_14_gram445_run0Rows.map Grid.ofRows
private theorem box27031_14_gram445_run0_eq : (box27031_14_gram443_right.bind (run row27031Orientation.signs 11 0x70949074907290a1a14092a790a7a9749174a4707140)) = box27031_14_gram445_run0 := by decide +kernel

private theorem box27031_14_gram445_run : box27031_14_gram443_right.bind (run row27031Orientation.signs 11 0x70949074907290a1a14092a790a7a9749174a4707140) = box27031_14_gram445_run0 :=
  box27031_14_gram445_run0_eq

def box27031_14_gram445 : Tree 12 := .close 11 0x70949074907290a1a14092a790a7a9749174a4707140
private theorem box27031_14_gram445_checked : box27031_14_gram445.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram443_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram445_run (by decide +kernel)

def box27031_14_gram443 : Tree 12 := .split 1 0xa270 4 7 (-96485009565134) box27031_14_gram444 box27031_14_gram445
private theorem box27031_14_gram443_checked : box27031_14_gram443.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram439_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram443_run box27031_14_gram443_left_eq box27031_14_gram443_right_eq box27031_14_gram444_checked box27031_14_gram445_checked

def box27031_14_gram439 : Tree 12 := .split 0 0x0 0 10 (46204032291093) box27031_14_gram440 box27031_14_gram443
private theorem box27031_14_gram439_checked : box27031_14_gram439.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram435_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram439_run box27031_14_gram439_left_eq box27031_14_gram439_right_eq box27031_14_gram440_checked box27031_14_gram443_checked

def box27031_14_gram435 : Tree 12 := .split 0 0x0 0 7 (61281497619778) box27031_14_gram436 box27031_14_gram439
private theorem box27031_14_gram435_checked : box27031_14_gram435.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram434_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram435_run box27031_14_gram435_left_eq box27031_14_gram435_right_eq box27031_14_gram436_checked box27031_14_gram439_checked

private def box27031_14_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram434_right.bind (run row27031Orientation.signs 21 0x914393414231321091439341213091439341321091439043934121309143934132707340917473417140))).map Grid.toRows)
private def box27031_14_gram446_run0 : Option (Grid 12) := box27031_14_gram446_run0Rows.map Grid.ofRows
private theorem box27031_14_gram446_run0_eq : (box27031_14_gram434_right.bind (run row27031Orientation.signs 21 0x914393414231321091439341213091439341321091439043934121309143934132707340917473417140)) = box27031_14_gram446_run0 := by decide +kernel

private theorem box27031_14_gram446_run : box27031_14_gram434_right.bind (run row27031Orientation.signs 21 0x914393414231321091439341213091439341321091439043934121309143934132707340917473417140) = box27031_14_gram446_run0 :=
  box27031_14_gram446_run0_eq

private def box27031_14_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram446_run0 0 0 0 7 (61281497619778) false).map Grid.toRows)
private def box27031_14_gram446_left : Option (Grid 12) := box27031_14_gram446_leftRows.map Grid.ofRows
private theorem box27031_14_gram446_left_eq : splitChild? row27031Orientation.signs box27031_14_gram446_run0 0 0 0 7 (61281497619778) false = box27031_14_gram446_left := by decide +kernel

private def box27031_14_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram446_run0 0 0 0 7 (61281497619778) true).map Grid.toRows)
private def box27031_14_gram446_right : Option (Grid 12) := box27031_14_gram446_rightRows.map Grid.ofRows
private theorem box27031_14_gram446_right_eq : splitChild? row27031Orientation.signs box27031_14_gram446_run0 0 0 0 7 (61281497619778) true = box27031_14_gram446_right := by decide +kernel

private def box27031_14_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram446_left.bind (run row27031Orientation.signs 11 0x31949372924192314230213091743270734071307320))).map Grid.toRows)
private def box27031_14_gram447_run0 : Option (Grid 12) := box27031_14_gram447_run0Rows.map Grid.ofRows
private theorem box27031_14_gram447_run0_eq : (box27031_14_gram446_left.bind (run row27031Orientation.signs 11 0x31949372924192314230213091743270734071307320)) = box27031_14_gram447_run0 := by decide +kernel

private theorem box27031_14_gram447_run : box27031_14_gram446_left.bind (run row27031Orientation.signs 11 0x31949372924192314230213091743270734071307320) = box27031_14_gram447_run0 :=
  box27031_14_gram447_run0_eq

def box27031_14_gram447 : Tree 12 := .close 11 0x31949372924192314230213091743270734071307320
private theorem box27031_14_gram447_checked : box27031_14_gram447.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram446_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram447_run (by decide +kernel)

private def box27031_14_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram446_right.bind (run row27031Orientation.signs 30 0x914393419140913090419031934091439031934091439072934192319031213032109143934121303210914393412130917491439341327073407140))).map Grid.toRows)
private def box27031_14_gram448_run0 : Option (Grid 12) := box27031_14_gram448_run0Rows.map Grid.ofRows
private theorem box27031_14_gram448_run0_eq : (box27031_14_gram446_right.bind (run row27031Orientation.signs 30 0x914393419140913090419031934091439031934091439072934192319031213032109143934121303210914393412130917491439341327073407140)) = box27031_14_gram448_run0 := by decide +kernel

private theorem box27031_14_gram448_run : box27031_14_gram446_right.bind (run row27031Orientation.signs 30 0x914393419140913090419031934091439031934091439072934192319031213032109143934121303210914393412130917491439341327073407140) = box27031_14_gram448_run0 :=
  box27031_14_gram448_run0_eq

def box27031_14_gram448 : Tree 12 := .close 30 0x914393419140913090419031934091439031934091439072934192319031213032109143934121303210914393412130917491439341327073407140
private theorem box27031_14_gram448_checked : box27031_14_gram448.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram446_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram448_run (by decide +kernel)

def box27031_14_gram446 : Tree 12 := .split 21 0x914393414231321091439341213091439341321091439043934121309143934132707340917473417140 0 7 (61281497619778) box27031_14_gram447 box27031_14_gram448
private theorem box27031_14_gram446_checked : box27031_14_gram446.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram434_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram446_run box27031_14_gram446_left_eq box27031_14_gram446_right_eq box27031_14_gram447_checked box27031_14_gram448_checked

def box27031_14_gram434 : Tree 12 := .split 6 0x42107130213073a032a0a430 4 7 (-73916127129659) box27031_14_gram435 box27031_14_gram446
private theorem box27031_14_gram434_checked : box27031_14_gram434.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram426_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram434_run box27031_14_gram434_left_eq box27031_14_gram434_right_eq box27031_14_gram435_checked box27031_14_gram446_checked

def box27031_14_gram426 : Tree 12 := .split 1 0x7340 0 10 (22973718288039) box27031_14_gram427 box27031_14_gram434
private theorem box27031_14_gram426_checked : box27031_14_gram426.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram425_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram426_run box27031_14_gram426_left_eq box27031_14_gram426_right_eq box27031_14_gram427_checked box27031_14_gram434_checked

private theorem box27031_14_gram449_run : box27031_14_gram425_right.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram425_right :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram425_right

private def box27031_14_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram425_right 0 0 0 10 (22973718288039) false).map Grid.toRows)
private def box27031_14_gram449_left : Option (Grid 12) := box27031_14_gram449_leftRows.map Grid.ofRows
private theorem box27031_14_gram449_left_eq : splitChild? row27031Orientation.signs box27031_14_gram425_right 0 0 0 10 (22973718288039) false = box27031_14_gram449_left := by decide +kernel

private def box27031_14_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram425_right 0 0 0 10 (22973718288039) true).map Grid.toRows)
private def box27031_14_gram449_right : Option (Grid 12) := box27031_14_gram449_rightRows.map Grid.ofRows
private theorem box27031_14_gram449_right_eq : splitChild? row27031Orientation.signs box27031_14_gram425_right 0 0 0 10 (22973718288039) true = box27031_14_gram449_right := by decide +kernel

private def box27031_14_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram449_left.bind (run row27031Orientation.signs 6 0x734070a2a27070a273a0a430))).map Grid.toRows)
private def box27031_14_gram450_run0 : Option (Grid 12) := box27031_14_gram450_run0Rows.map Grid.ofRows
private theorem box27031_14_gram450_run0_eq : (box27031_14_gram449_left.bind (run row27031Orientation.signs 6 0x734070a2a27070a273a0a430)) = box27031_14_gram450_run0 := by decide +kernel

private theorem box27031_14_gram450_run : box27031_14_gram449_left.bind (run row27031Orientation.signs 6 0x734070a2a27070a273a0a430) = box27031_14_gram450_run0 :=
  box27031_14_gram450_run0_eq

private def box27031_14_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram450_run0 0 0 4 7 (-73916127129659) false).map Grid.toRows)
private def box27031_14_gram450_left : Option (Grid 12) := box27031_14_gram450_leftRows.map Grid.ofRows
private theorem box27031_14_gram450_left_eq : splitChild? row27031Orientation.signs box27031_14_gram450_run0 0 0 4 7 (-73916127129659) false = box27031_14_gram450_left := by decide +kernel

private def box27031_14_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram450_run0 0 0 4 7 (-73916127129659) true).map Grid.toRows)
private def box27031_14_gram450_right : Option (Grid 12) := box27031_14_gram450_rightRows.map Grid.ofRows
private theorem box27031_14_gram450_right_eq : splitChild? row27031Orientation.signs box27031_14_gram450_run0 0 0 4 7 (-73916127129659) true = box27031_14_gram450_right := by decide +kernel

private def box27031_14_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram450_left.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_14_gram451_run0 : Option (Grid 12) := box27031_14_gram451_run0Rows.map Grid.ofRows
private theorem box27031_14_gram451_run0_eq : (box27031_14_gram450_left.bind (run row27031Orientation.signs 1 0x4297)) = box27031_14_gram451_run0 := by decide +kernel

private theorem box27031_14_gram451_run : box27031_14_gram450_left.bind (run row27031Orientation.signs 1 0x4297) = box27031_14_gram451_run0 :=
  box27031_14_gram451_run0_eq

private def box27031_14_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram451_run0 0 0 0 7 (125740906375447) false).map Grid.toRows)
private def box27031_14_gram451_left : Option (Grid 12) := box27031_14_gram451_leftRows.map Grid.ofRows
private theorem box27031_14_gram451_left_eq : splitChild? row27031Orientation.signs box27031_14_gram451_run0 0 0 0 7 (125740906375447) false = box27031_14_gram451_left := by decide +kernel

private def box27031_14_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram451_run0 0 0 0 7 (125740906375447) true).map Grid.toRows)
private def box27031_14_gram451_right : Option (Grid 12) := box27031_14_gram451_rightRows.map Grid.ofRows
private theorem box27031_14_gram451_right_eq : splitChild? row27031Orientation.signs box27031_14_gram451_run0 0 0 0 7 (125740906375447) true = box27031_14_gram451_right := by decide +kernel

private def box27031_14_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram451_left.bind (run row27031Orientation.signs 3 0x917471407130))).map Grid.toRows)
private def box27031_14_gram452_run0 : Option (Grid 12) := box27031_14_gram452_run0Rows.map Grid.ofRows
private theorem box27031_14_gram452_run0_eq : (box27031_14_gram451_left.bind (run row27031Orientation.signs 3 0x917471407130)) = box27031_14_gram452_run0 := by decide +kernel

private theorem box27031_14_gram452_run : box27031_14_gram451_left.bind (run row27031Orientation.signs 3 0x917471407130) = box27031_14_gram452_run0 :=
  box27031_14_gram452_run0_eq

private def box27031_14_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram452_run0 0 0 0 10 (-256595715016) false).map Grid.toRows)
private def box27031_14_gram452_left : Option (Grid 12) := box27031_14_gram452_leftRows.map Grid.ofRows
private theorem box27031_14_gram452_left_eq : splitChild? row27031Orientation.signs box27031_14_gram452_run0 0 0 0 10 (-256595715016) false = box27031_14_gram452_left := by decide +kernel

private def box27031_14_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram452_run0 0 0 0 10 (-256595715016) true).map Grid.toRows)
private def box27031_14_gram452_right : Option (Grid 12) := box27031_14_gram452_rightRows.map Grid.ofRows
private theorem box27031_14_gram452_right_eq : splitChild? row27031Orientation.signs box27031_14_gram452_run0 0 0 0 10 (-256595715016) true = box27031_14_gram452_right := by decide +kernel

private def box27031_14_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram452_left.bind (run row27031Orientation.signs 9 0x7420429792a1a97142a021a0a140a470a270))).map Grid.toRows)
private def box27031_14_gram453_run0 : Option (Grid 12) := box27031_14_gram453_run0Rows.map Grid.ofRows
private theorem box27031_14_gram453_run0_eq : (box27031_14_gram452_left.bind (run row27031Orientation.signs 9 0x7420429792a1a97142a021a0a140a470a270)) = box27031_14_gram453_run0 := by decide +kernel

private theorem box27031_14_gram453_run : box27031_14_gram452_left.bind (run row27031Orientation.signs 9 0x7420429792a1a97142a021a0a140a470a270) = box27031_14_gram453_run0 :=
  box27031_14_gram453_run0_eq

def box27031_14_gram453 : Tree 12 := .close 9 0x7420429792a1a97142a021a0a140a470a270
private theorem box27031_14_gram453_checked : box27031_14_gram453.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram452_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram453_run (by decide +kernel)

private def box27031_14_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram452_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_14_gram454_run0 : Option (Grid 12) := box27031_14_gram454_run0Rows.map Grid.ofRows
private theorem box27031_14_gram454_run0_eq : (box27031_14_gram452_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_14_gram454_run0 := by decide +kernel

private theorem box27031_14_gram454_run : box27031_14_gram452_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_14_gram454_run0 :=
  box27031_14_gram454_run0_eq

private def box27031_14_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram454_run0 0 0 4 7 (-96485009565134) false).map Grid.toRows)
private def box27031_14_gram454_left : Option (Grid 12) := box27031_14_gram454_leftRows.map Grid.ofRows
private theorem box27031_14_gram454_left_eq : splitChild? row27031Orientation.signs box27031_14_gram454_run0 0 0 4 7 (-96485009565134) false = box27031_14_gram454_left := by decide +kernel

private def box27031_14_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram454_run0 0 0 4 7 (-96485009565134) true).map Grid.toRows)
private def box27031_14_gram454_right : Option (Grid 12) := box27031_14_gram454_rightRows.map Grid.ofRows
private theorem box27031_14_gram454_right_eq : splitChild? row27031Orientation.signs box27031_14_gram454_run0 0 0 4 7 (-96485009565134) true = box27031_14_gram454_right := by decide +kernel

private def box27031_14_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram454_left.bind (run row27031Orientation.signs 10 0x90749072903192a790a7a97493749174a4707340))).map Grid.toRows)
private def box27031_14_gram455_run0 : Option (Grid 12) := box27031_14_gram455_run0Rows.map Grid.ofRows
private theorem box27031_14_gram455_run0_eq : (box27031_14_gram454_left.bind (run row27031Orientation.signs 10 0x90749072903192a790a7a97493749174a4707340)) = box27031_14_gram455_run0 := by decide +kernel

private theorem box27031_14_gram455_run : box27031_14_gram454_left.bind (run row27031Orientation.signs 10 0x90749072903192a790a7a97493749174a4707340) = box27031_14_gram455_run0 :=
  box27031_14_gram455_run0_eq

def box27031_14_gram455 : Tree 12 := .close 10 0x90749072903192a790a7a97493749174a4707340
private theorem box27031_14_gram455_checked : box27031_14_gram455.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram454_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram455_run (by decide +kernel)

private def box27031_14_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram454_right.bind (run row27031Orientation.signs 5 0x74204297927442a0a470))).map Grid.toRows)
private def box27031_14_gram456_run0 : Option (Grid 12) := box27031_14_gram456_run0Rows.map Grid.ofRows
private theorem box27031_14_gram456_run0_eq : (box27031_14_gram454_right.bind (run row27031Orientation.signs 5 0x74204297927442a0a470)) = box27031_14_gram456_run0 := by decide +kernel

private theorem box27031_14_gram456_run : box27031_14_gram454_right.bind (run row27031Orientation.signs 5 0x74204297927442a0a470) = box27031_14_gram456_run0 :=
  box27031_14_gram456_run0_eq

def box27031_14_gram456 : Tree 12 := .close 5 0x74204297927442a0a470
private theorem box27031_14_gram456_checked : box27031_14_gram456.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram454_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram456_run (by decide +kernel)

def box27031_14_gram454 : Tree 12 := .split 1 0xa270 4 7 (-96485009565134) box27031_14_gram455 box27031_14_gram456
private theorem box27031_14_gram454_checked : box27031_14_gram454.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram452_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram454_run box27031_14_gram454_left_eq box27031_14_gram454_right_eq box27031_14_gram455_checked box27031_14_gram456_checked

def box27031_14_gram452 : Tree 12 := .split 3 0x917471407130 0 10 (-256595715016) box27031_14_gram453 box27031_14_gram454
private theorem box27031_14_gram452_checked : box27031_14_gram452.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram451_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram452_run box27031_14_gram452_left_eq box27031_14_gram452_right_eq box27031_14_gram453_checked box27031_14_gram454_checked

private def box27031_14_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram451_right.bind (run row27031Orientation.signs 9 0x42a0a470a27042303270734070a273a0a270))).map Grid.toRows)
private def box27031_14_gram457_run0 : Option (Grid 12) := box27031_14_gram457_run0Rows.map Grid.ofRows
private theorem box27031_14_gram457_run0_eq : (box27031_14_gram451_right.bind (run row27031Orientation.signs 9 0x42a0a470a27042303270734070a273a0a270)) = box27031_14_gram457_run0 := by decide +kernel

private theorem box27031_14_gram457_run : box27031_14_gram451_right.bind (run row27031Orientation.signs 9 0x42a0a470a27042303270734070a273a0a270) = box27031_14_gram457_run0 :=
  box27031_14_gram457_run0_eq

private def box27031_14_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram457_run0 0 0 0 10 (-256595715016) false).map Grid.toRows)
private def box27031_14_gram457_left : Option (Grid 12) := box27031_14_gram457_leftRows.map Grid.ofRows
private theorem box27031_14_gram457_left_eq : splitChild? row27031Orientation.signs box27031_14_gram457_run0 0 0 0 10 (-256595715016) false = box27031_14_gram457_left := by decide +kernel

private def box27031_14_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram457_run0 0 0 0 10 (-256595715016) true).map Grid.toRows)
private def box27031_14_gram457_right : Option (Grid 12) := box27031_14_gram457_rightRows.map Grid.ofRows
private theorem box27031_14_gram457_right_eq : splitChild? row27031Orientation.signs box27031_14_gram457_run0 0 0 0 10 (-256595715016) true = box27031_14_gram457_right := by decide +kernel

private def box27031_14_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram457_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_14_gram458_run0 : Option (Grid 12) := box27031_14_gram458_run0Rows.map Grid.ofRows
private theorem box27031_14_gram458_run0_eq : (box27031_14_gram457_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_14_gram458_run0 := by decide +kernel

private theorem box27031_14_gram458_run : box27031_14_gram457_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_14_gram458_run0 :=
  box27031_14_gram458_run0_eq

private def box27031_14_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram458_run0 0 0 4 7 (-96485009565134) false).map Grid.toRows)
private def box27031_14_gram458_left : Option (Grid 12) := box27031_14_gram458_leftRows.map Grid.ofRows
private theorem box27031_14_gram458_left_eq : splitChild? row27031Orientation.signs box27031_14_gram458_run0 0 0 4 7 (-96485009565134) false = box27031_14_gram458_left := by decide +kernel

private def box27031_14_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram458_run0 0 0 4 7 (-96485009565134) true).map Grid.toRows)
private def box27031_14_gram458_right : Option (Grid 12) := box27031_14_gram458_rightRows.map Grid.ofRows
private theorem box27031_14_gram458_right_eq : splitChild? row27031Orientation.signs box27031_14_gram458_run0 0 0 4 7 (-96485009565134) true = box27031_14_gram458_right := by decide +kernel

private def box27031_14_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram458_left.bind (run row27031Orientation.signs 8 0x704242a0a47074204297927442a0a470))).map Grid.toRows)
private def box27031_14_gram459_run0 : Option (Grid 12) := box27031_14_gram459_run0Rows.map Grid.ofRows
private theorem box27031_14_gram459_run0_eq : (box27031_14_gram458_left.bind (run row27031Orientation.signs 8 0x704242a0a47074204297927442a0a470)) = box27031_14_gram459_run0 := by decide +kernel

private theorem box27031_14_gram459_run : box27031_14_gram458_left.bind (run row27031Orientation.signs 8 0x704242a0a47074204297927442a0a470) = box27031_14_gram459_run0 :=
  box27031_14_gram459_run0_eq

def box27031_14_gram459 : Tree 12 := .close 8 0x704242a0a47074204297927442a0a470
private theorem box27031_14_gram459_checked : box27031_14_gram459.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram458_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram459_run (by decide +kernel)

private def box27031_14_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram458_right.bind (run row27031Orientation.signs 4 0x74204297927442a0))).map Grid.toRows)
private def box27031_14_gram460_run0 : Option (Grid 12) := box27031_14_gram460_run0Rows.map Grid.ofRows
private theorem box27031_14_gram460_run0_eq : (box27031_14_gram458_right.bind (run row27031Orientation.signs 4 0x74204297927442a0)) = box27031_14_gram460_run0 := by decide +kernel

private theorem box27031_14_gram460_run : box27031_14_gram458_right.bind (run row27031Orientation.signs 4 0x74204297927442a0) = box27031_14_gram460_run0 :=
  box27031_14_gram460_run0_eq

def box27031_14_gram460 : Tree 12 := .close 4 0x74204297927442a0
private theorem box27031_14_gram460_checked : box27031_14_gram460.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram458_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram460_run (by decide +kernel)

def box27031_14_gram458 : Tree 12 := .split 1 0xa270 4 7 (-96485009565134) box27031_14_gram459 box27031_14_gram460
private theorem box27031_14_gram458_checked : box27031_14_gram458.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram457_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram458_run box27031_14_gram458_left_eq box27031_14_gram458_right_eq box27031_14_gram459_checked box27031_14_gram460_checked

private def box27031_14_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram457_right.bind (run row27031Orientation.signs 1 0x70a2))).map Grid.toRows)
private def box27031_14_gram461_run0 : Option (Grid 12) := box27031_14_gram461_run0Rows.map Grid.ofRows
private theorem box27031_14_gram461_run0_eq : (box27031_14_gram457_right.bind (run row27031Orientation.signs 1 0x70a2)) = box27031_14_gram461_run0 := by decide +kernel

private theorem box27031_14_gram461_run : box27031_14_gram457_right.bind (run row27031Orientation.signs 1 0x70a2) = box27031_14_gram461_run0 :=
  box27031_14_gram461_run0_eq

private def box27031_14_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram461_run0 0 0 4 7 (-96485009565134) false).map Grid.toRows)
private def box27031_14_gram461_left : Option (Grid 12) := box27031_14_gram461_leftRows.map Grid.ofRows
private theorem box27031_14_gram461_left_eq : splitChild? row27031Orientation.signs box27031_14_gram461_run0 0 0 4 7 (-96485009565134) false = box27031_14_gram461_left := by decide +kernel

private def box27031_14_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram461_run0 0 0 4 7 (-96485009565134) true).map Grid.toRows)
private def box27031_14_gram461_right : Option (Grid 12) := box27031_14_gram461_rightRows.map Grid.ofRows
private theorem box27031_14_gram461_right_eq : splitChild? row27031Orientation.signs box27031_14_gram461_run0 0 0 4 7 (-96485009565134) true = box27031_14_gram461_right := by decide +kernel

private def box27031_14_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram461_left.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_14_gram462_run0 : Option (Grid 12) := box27031_14_gram462_run0Rows.map Grid.ofRows
private theorem box27031_14_gram462_run0_eq : (box27031_14_gram461_left.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_14_gram462_run0 := by decide +kernel

private theorem box27031_14_gram462_run : box27031_14_gram461_left.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_14_gram462_run0 :=
  box27031_14_gram462_run0_eq

def box27031_14_gram462 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_14_gram462_checked : box27031_14_gram462.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram461_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram462_run (by decide +kernel)

private def box27031_14_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram461_right.bind (run row27031Orientation.signs 3 0x429792744270))).map Grid.toRows)
private def box27031_14_gram463_run0 : Option (Grid 12) := box27031_14_gram463_run0Rows.map Grid.ofRows
private theorem box27031_14_gram463_run0_eq : (box27031_14_gram461_right.bind (run row27031Orientation.signs 3 0x429792744270)) = box27031_14_gram463_run0 := by decide +kernel

private theorem box27031_14_gram463_run : box27031_14_gram461_right.bind (run row27031Orientation.signs 3 0x429792744270) = box27031_14_gram463_run0 :=
  box27031_14_gram463_run0_eq

def box27031_14_gram463 : Tree 12 := .close 3 0x429792744270
private theorem box27031_14_gram463_checked : box27031_14_gram463.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram461_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram463_run (by decide +kernel)

def box27031_14_gram461 : Tree 12 := .split 1 0x70a2 4 7 (-96485009565134) box27031_14_gram462 box27031_14_gram463
private theorem box27031_14_gram461_checked : box27031_14_gram461.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram457_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram461_run box27031_14_gram461_left_eq box27031_14_gram461_right_eq box27031_14_gram462_checked box27031_14_gram463_checked

def box27031_14_gram457 : Tree 12 := .split 9 0x42a0a470a27042303270734070a273a0a270 0 10 (-256595715016) box27031_14_gram458 box27031_14_gram461
private theorem box27031_14_gram457_checked : box27031_14_gram457.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram451_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram457_run box27031_14_gram457_left_eq box27031_14_gram457_right_eq box27031_14_gram458_checked box27031_14_gram461_checked

def box27031_14_gram451 : Tree 12 := .split 1 0x4297 0 7 (125740906375447) box27031_14_gram452 box27031_14_gram457
private theorem box27031_14_gram451_checked : box27031_14_gram451.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram450_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram451_run box27031_14_gram451_left_eq box27031_14_gram451_right_eq box27031_14_gram452_checked box27031_14_gram457_checked

private theorem box27031_14_gram464_run : box27031_14_gram450_right.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram450_right :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram450_right

private def box27031_14_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram450_right 0 0 0 7 (125740906375447) false).map Grid.toRows)
private def box27031_14_gram464_left : Option (Grid 12) := box27031_14_gram464_leftRows.map Grid.ofRows
private theorem box27031_14_gram464_left_eq : splitChild? row27031Orientation.signs box27031_14_gram450_right 0 0 0 7 (125740906375447) false = box27031_14_gram464_left := by decide +kernel

private def box27031_14_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram450_right 0 0 0 7 (125740906375447) true).map Grid.toRows)
private def box27031_14_gram464_right : Option (Grid 12) := box27031_14_gram464_rightRows.map Grid.ofRows
private theorem box27031_14_gram464_right_eq : splitChild? row27031Orientation.signs box27031_14_gram450_right 0 0 0 7 (125740906375447) true = box27031_14_gram464_right := by decide +kernel

private def box27031_14_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram464_left.bind (run row27031Orientation.signs 5 0x80a3a340a47071407130))).map Grid.toRows)
private def box27031_14_gram465_run0 : Option (Grid 12) := box27031_14_gram465_run0Rows.map Grid.ofRows
private theorem box27031_14_gram465_run0_eq : (box27031_14_gram464_left.bind (run row27031Orientation.signs 5 0x80a3a340a47071407130)) = box27031_14_gram465_run0 := by decide +kernel

private theorem box27031_14_gram465_run : box27031_14_gram464_left.bind (run row27031Orientation.signs 5 0x80a3a340a47071407130) = box27031_14_gram465_run0 :=
  box27031_14_gram465_run0_eq

private def box27031_14_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram465_run0 0 0 0 10 (-256595715016) false).map Grid.toRows)
private def box27031_14_gram465_left : Option (Grid 12) := box27031_14_gram465_leftRows.map Grid.ofRows
private theorem box27031_14_gram465_left_eq : splitChild? row27031Orientation.signs box27031_14_gram465_run0 0 0 0 10 (-256595715016) false = box27031_14_gram465_left := by decide +kernel

private def box27031_14_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram465_run0 0 0 0 10 (-256595715016) true).map Grid.toRows)
private def box27031_14_gram465_right : Option (Grid 12) := box27031_14_gram465_rightRows.map Grid.ofRows
private theorem box27031_14_gram465_right_eq : splitChild? row27031Orientation.signs box27031_14_gram465_run0 0 0 0 10 (-256595715016) true = box27031_14_gram465_right := by decide +kernel

private def box27031_14_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram465_left.bind (run row27031Orientation.signs 10 0x4297927474a042a0a480804384a0a470a270a410))).map Grid.toRows)
private def box27031_14_gram466_run0 : Option (Grid 12) := box27031_14_gram466_run0Rows.map Grid.ofRows
private theorem box27031_14_gram466_run0_eq : (box27031_14_gram465_left.bind (run row27031Orientation.signs 10 0x4297927474a042a0a480804384a0a470a270a410)) = box27031_14_gram466_run0 := by decide +kernel

private theorem box27031_14_gram466_run : box27031_14_gram465_left.bind (run row27031Orientation.signs 10 0x4297927474a042a0a480804384a0a470a270a410) = box27031_14_gram466_run0 :=
  box27031_14_gram466_run0_eq

def box27031_14_gram466 : Tree 12 := .close 10 0x4297927474a042a0a480804384a0a470a270a410
private theorem box27031_14_gram466_checked : box27031_14_gram466.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram465_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram466_run (by decide +kernel)

private def box27031_14_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram465_right.bind (run row27031Orientation.signs 31 0x3194918098408043907298a084a0a94090a7a974927481438043907284a042a0a4809274804384a042a0a483804384a0847187a080a3a270a340a410a310))).map Grid.toRows)
private def box27031_14_gram467_run0 : Option (Grid 12) := box27031_14_gram467_run0Rows.map Grid.ofRows
private theorem box27031_14_gram467_run0_eq : (box27031_14_gram465_right.bind (run row27031Orientation.signs 31 0x3194918098408043907298a084a0a94090a7a974927481438043907284a042a0a4809274804384a042a0a483804384a0847187a080a3a270a340a410a310)) = box27031_14_gram467_run0 := by decide +kernel

private theorem box27031_14_gram467_run : box27031_14_gram465_right.bind (run row27031Orientation.signs 31 0x3194918098408043907298a084a0a94090a7a974927481438043907284a042a0a4809274804384a042a0a483804384a0847187a080a3a270a340a410a310) = box27031_14_gram467_run0 :=
  box27031_14_gram467_run0_eq

def box27031_14_gram467 : Tree 12 := .close 31 0x3194918098408043907298a084a0a94090a7a974927481438043907284a042a0a4809274804384a042a0a483804384a0847187a080a3a270a340a410a310
private theorem box27031_14_gram467_checked : box27031_14_gram467.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram465_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram467_run (by decide +kernel)

def box27031_14_gram465 : Tree 12 := .split 5 0x80a3a340a47071407130 0 10 (-256595715016) box27031_14_gram466 box27031_14_gram467
private theorem box27031_14_gram465_checked : box27031_14_gram465.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram464_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram465_run box27031_14_gram465_left_eq box27031_14_gram465_right_eq box27031_14_gram466_checked box27031_14_gram467_checked

private def box27031_14_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram464_right.bind (run row27031Orientation.signs 8 0x7340907470a27341a270714071307320))).map Grid.toRows)
private def box27031_14_gram468_run0 : Option (Grid 12) := box27031_14_gram468_run0Rows.map Grid.ofRows
private theorem box27031_14_gram468_run0_eq : (box27031_14_gram464_right.bind (run row27031Orientation.signs 8 0x7340907470a27341a270714071307320)) = box27031_14_gram468_run0 := by decide +kernel

private theorem box27031_14_gram468_run : box27031_14_gram464_right.bind (run row27031Orientation.signs 8 0x7340907470a27341a270714071307320) = box27031_14_gram468_run0 :=
  box27031_14_gram468_run0_eq

private def box27031_14_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram468_run0 0 0 0 10 (-256595715016) false).map Grid.toRows)
private def box27031_14_gram468_left : Option (Grid 12) := box27031_14_gram468_leftRows.map Grid.ofRows
private theorem box27031_14_gram468_left_eq : splitChild? row27031Orientation.signs box27031_14_gram468_run0 0 0 0 10 (-256595715016) false = box27031_14_gram468_left := by decide +kernel

private def box27031_14_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram468_run0 0 0 0 10 (-256595715016) true).map Grid.toRows)
private def box27031_14_gram468_right : Option (Grid 12) := box27031_14_gram468_rightRows.map Grid.ofRows
private theorem box27031_14_gram468_right_eq : splitChild? row27031Orientation.signs box27031_14_gram468_run0 0 0 0 10 (-256595715016) true = box27031_14_gram468_right := by decide +kernel

private def box27031_14_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram468_left.bind (run row27031Orientation.signs 32 0x30919341904191409143907292819341904182a021a09180984091438143804390729081934198a084a091a0a1809180a940a974927481438043907298a084a042a0a480a940a140927491748043907284a042a0a480a470804370a284a09274804384a080a3847142a0a470a370a270a430a410a310))).map Grid.toRows)
private def box27031_14_gram469_run0 : Option (Grid 12) := box27031_14_gram469_run0Rows.map Grid.ofRows
private theorem box27031_14_gram469_run0_eq : (box27031_14_gram468_left.bind (run row27031Orientation.signs 32 0x30919341904191409143907292819341904182a021a09180984091438143804390729081934198a084a091a0a1809180a940a974927481438043907298a084a042a0a480a940a140927491748043907284a042a0a480a470804370a284a09274804384a080a3847142a0a470a370a270a430a410a310)) = box27031_14_gram469_run0 := by decide +kernel

private def box27031_14_gram469_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram469_run0.bind (run row27031Orientation.signs 27 0x30919341904191409143907292819341904182a021a09180984091438143804390729081934198a084a091a0a1809180a940a9749274))).map Grid.toRows)
private def box27031_14_gram469_run32 : Option (Grid 12) := box27031_14_gram469_run32Rows.map Grid.ofRows
private theorem box27031_14_gram469_run32_eq : (box27031_14_gram469_run0.bind (run row27031Orientation.signs 27 0x30919341904191409143907292819341904182a021a09180984091438143804390729081934198a084a091a0a1809180a940a9749274)) = box27031_14_gram469_run32 := by decide +kernel

private theorem box27031_14_gram469_run : box27031_14_gram468_left.bind (run row27031Orientation.signs 59 0x30919341904191409143907292819341904182a021a09180984091438143804390729081934198a084a091a0a1809180a940a974927481438043907298a084a042a0a480a940a140927491748043907284a042a0a480a470804370a284a09274804384a080a3847142a0a470a370a270a430a410a310) = box27031_14_gram469_run32 :=
  run_from_eq row27031Orientation.signs 32 27 0x30919341904191409143907292819341904182a021a09180984091438143804390729081934198a084a091a0a1809180a940a974927481438043907298a084a042a0a480a940a140927491748043907284a042a0a480a470804370a284a09274804384a080a3847142a0a470a370a270a430a410a310 box27031_14_gram469_run0_eq (box27031_14_gram469_run32_eq)

def box27031_14_gram469 : Tree 12 := .close 59 0x30919341904191409143907292819341904182a021a09180984091438143804390729081934198a084a091a0a1809180a940a974927481438043907298a084a042a0a480a940a140927491748043907284a042a0a480a470804370a284a09274804384a080a3847142a0a470a370a270a430a410a310
private theorem box27031_14_gram469_checked : box27031_14_gram469.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram468_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram469_run (by decide +kernel)

private def box27031_14_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram468_right.bind (run row27031Orientation.signs 24 0x804384a0804384a0804384a08043907284a09274804384a04270804384a042a080a3a470a34070a28471a470a27070a2))).map Grid.toRows)
private def box27031_14_gram470_run0 : Option (Grid 12) := box27031_14_gram470_run0Rows.map Grid.ofRows
private theorem box27031_14_gram470_run0_eq : (box27031_14_gram468_right.bind (run row27031Orientation.signs 24 0x804384a0804384a0804384a08043907284a09274804384a04270804384a042a080a3a470a34070a28471a470a27070a2)) = box27031_14_gram470_run0 := by decide +kernel

private theorem box27031_14_gram470_run : box27031_14_gram468_right.bind (run row27031Orientation.signs 24 0x804384a0804384a0804384a08043907284a09274804384a04270804384a042a080a3a470a34070a28471a470a27070a2) = box27031_14_gram470_run0 :=
  box27031_14_gram470_run0_eq

private def box27031_14_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram470_run0 0 0 4 7 (-51347244694185) false).map Grid.toRows)
private def box27031_14_gram470_left : Option (Grid 12) := box27031_14_gram470_leftRows.map Grid.ofRows
private theorem box27031_14_gram470_left_eq : splitChild? row27031Orientation.signs box27031_14_gram470_run0 0 0 4 7 (-51347244694185) false = box27031_14_gram470_left := by decide +kernel

private def box27031_14_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram470_run0 0 0 4 7 (-51347244694185) true).map Grid.toRows)
private def box27031_14_gram470_right : Option (Grid 12) := box27031_14_gram470_rightRows.map Grid.ofRows
private theorem box27031_14_gram470_right_eq : splitChild? row27031Orientation.signs box27031_14_gram470_run0 0 0 4 7 (-51347244694185) true = box27031_14_gram470_right := by decide +kernel

private def box27031_14_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram470_left.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_14_gram471_run0 : Option (Grid 12) := box27031_14_gram471_run0Rows.map Grid.ofRows
private theorem box27031_14_gram471_run0_eq : (box27031_14_gram470_left.bind (run row27031Orientation.signs 1 0x4297)) = box27031_14_gram471_run0 := by decide +kernel

private theorem box27031_14_gram471_run : box27031_14_gram470_left.bind (run row27031Orientation.signs 1 0x4297) = box27031_14_gram471_run0 :=
  box27031_14_gram471_run0_eq

def box27031_14_gram471 : Tree 12 := .close 1 0x4297
private theorem box27031_14_gram471_checked : box27031_14_gram471.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram470_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram471_run (by decide +kernel)

private def box27031_14_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram470_right.bind (run row27031Orientation.signs 11 0x319491809840987490748143804387a084a0a480a470))).map Grid.toRows)
private def box27031_14_gram472_run0 : Option (Grid 12) := box27031_14_gram472_run0Rows.map Grid.ofRows
private theorem box27031_14_gram472_run0_eq : (box27031_14_gram470_right.bind (run row27031Orientation.signs 11 0x319491809840987490748143804387a084a0a480a470)) = box27031_14_gram472_run0 := by decide +kernel

private theorem box27031_14_gram472_run : box27031_14_gram470_right.bind (run row27031Orientation.signs 11 0x319491809840987490748143804387a084a0a480a470) = box27031_14_gram472_run0 :=
  box27031_14_gram472_run0_eq

def box27031_14_gram472 : Tree 12 := .close 11 0x319491809840987490748143804387a084a0a480a470
private theorem box27031_14_gram472_checked : box27031_14_gram472.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram470_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram472_run (by decide +kernel)

def box27031_14_gram470 : Tree 12 := .split 24 0x804384a0804384a0804384a08043907284a09274804384a04270804384a042a080a3a470a34070a28471a470a27070a2 4 7 (-51347244694185) box27031_14_gram471 box27031_14_gram472
private theorem box27031_14_gram470_checked : box27031_14_gram470.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram468_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram470_run box27031_14_gram470_left_eq box27031_14_gram470_right_eq box27031_14_gram471_checked box27031_14_gram472_checked

def box27031_14_gram468 : Tree 12 := .split 8 0x7340907470a27341a270714071307320 0 10 (-256595715016) box27031_14_gram469 box27031_14_gram470
private theorem box27031_14_gram468_checked : box27031_14_gram468.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram464_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram468_run box27031_14_gram468_left_eq box27031_14_gram468_right_eq box27031_14_gram469_checked box27031_14_gram470_checked

def box27031_14_gram464 : Tree 12 := .split 0 0x0 0 7 (125740906375447) box27031_14_gram465 box27031_14_gram468
private theorem box27031_14_gram464_checked : box27031_14_gram464.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram450_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram464_run box27031_14_gram464_left_eq box27031_14_gram464_right_eq box27031_14_gram465_checked box27031_14_gram468_checked

def box27031_14_gram450 : Tree 12 := .split 6 0x734070a2a27070a273a0a430 4 7 (-73916127129659) box27031_14_gram451 box27031_14_gram464
private theorem box27031_14_gram450_checked : box27031_14_gram450.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram449_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram450_run box27031_14_gram450_left_eq box27031_14_gram450_right_eq box27031_14_gram451_checked box27031_14_gram464_checked

private def box27031_14_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram449_right.bind (run row27031Orientation.signs 9 0x42317130421032107340213070a273a032a0))).map Grid.toRows)
private def box27031_14_gram473_run0 : Option (Grid 12) := box27031_14_gram473_run0Rows.map Grid.ofRows
private theorem box27031_14_gram473_run0_eq : (box27031_14_gram449_right.bind (run row27031Orientation.signs 9 0x42317130421032107340213070a273a032a0)) = box27031_14_gram473_run0 := by decide +kernel

private theorem box27031_14_gram473_run : box27031_14_gram449_right.bind (run row27031Orientation.signs 9 0x42317130421032107340213070a273a032a0) = box27031_14_gram473_run0 :=
  box27031_14_gram473_run0_eq

private def box27031_14_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram473_run0 0 0 4 7 (-73916127129659) false).map Grid.toRows)
private def box27031_14_gram473_left : Option (Grid 12) := box27031_14_gram473_leftRows.map Grid.ofRows
private theorem box27031_14_gram473_left_eq : splitChild? row27031Orientation.signs box27031_14_gram473_run0 0 0 4 7 (-73916127129659) false = box27031_14_gram473_left := by decide +kernel

private def box27031_14_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram473_run0 0 0 4 7 (-73916127129659) true).map Grid.toRows)
private def box27031_14_gram473_right : Option (Grid 12) := box27031_14_gram473_rightRows.map Grid.ofRows
private theorem box27031_14_gram473_right_eq : splitChild? row27031Orientation.signs box27031_14_gram473_run0 0 0 4 7 (-73916127129659) true = box27031_14_gram473_right := by decide +kernel

private def box27031_14_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram473_left.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_14_gram474_run0 : Option (Grid 12) := box27031_14_gram474_run0Rows.map Grid.ofRows
private theorem box27031_14_gram474_run0_eq : (box27031_14_gram473_left.bind (run row27031Orientation.signs 1 0x4297)) = box27031_14_gram474_run0 := by decide +kernel

private theorem box27031_14_gram474_run : box27031_14_gram473_left.bind (run row27031Orientation.signs 1 0x4297) = box27031_14_gram474_run0 :=
  box27031_14_gram474_run0_eq

private def box27031_14_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram474_run0 0 0 0 10 (46204032291093) false).map Grid.toRows)
private def box27031_14_gram474_left : Option (Grid 12) := box27031_14_gram474_leftRows.map Grid.ofRows
private theorem box27031_14_gram474_left_eq : splitChild? row27031Orientation.signs box27031_14_gram474_run0 0 0 0 10 (46204032291093) false = box27031_14_gram474_left := by decide +kernel

private def box27031_14_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram474_run0 0 0 0 10 (46204032291093) true).map Grid.toRows)
private def box27031_14_gram474_right : Option (Grid 12) := box27031_14_gram474_rightRows.map Grid.ofRows
private theorem box27031_14_gram474_right_eq : splitChild? row27031Orientation.signs box27031_14_gram474_run0 0 0 0 10 (46204032291093) true = box27031_14_gram474_right := by decide +kernel

private def box27031_14_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram474_left.bind (run row27031Orientation.signs 5 0x70a2a27070a2a270a430))).map Grid.toRows)
private def box27031_14_gram475_run0 : Option (Grid 12) := box27031_14_gram475_run0Rows.map Grid.ofRows
private theorem box27031_14_gram475_run0_eq : (box27031_14_gram474_left.bind (run row27031Orientation.signs 5 0x70a2a27070a2a270a430)) = box27031_14_gram475_run0 := by decide +kernel

private theorem box27031_14_gram475_run : box27031_14_gram474_left.bind (run row27031Orientation.signs 5 0x70a2a27070a2a270a430) = box27031_14_gram475_run0 :=
  box27031_14_gram475_run0_eq

private def box27031_14_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram475_run0 0 0 4 7 (-96485009565134) false).map Grid.toRows)
private def box27031_14_gram475_left : Option (Grid 12) := box27031_14_gram475_leftRows.map Grid.ofRows
private theorem box27031_14_gram475_left_eq : splitChild? row27031Orientation.signs box27031_14_gram475_run0 0 0 4 7 (-96485009565134) false = box27031_14_gram475_left := by decide +kernel

private def box27031_14_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram475_run0 0 0 4 7 (-96485009565134) true).map Grid.toRows)
private def box27031_14_gram475_right : Option (Grid 12) := box27031_14_gram475_rightRows.map Grid.ofRows
private theorem box27031_14_gram475_right_eq : splitChild? row27031Orientation.signs box27031_14_gram475_run0 0 0 4 7 (-96485009565134) true = box27031_14_gram475_right := by decide +kernel

private def box27031_14_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram475_left.bind (run row27031Orientation.signs 6 0x7420429792a7a974a4704270))).map Grid.toRows)
private def box27031_14_gram476_run0 : Option (Grid 12) := box27031_14_gram476_run0Rows.map Grid.ofRows
private theorem box27031_14_gram476_run0_eq : (box27031_14_gram475_left.bind (run row27031Orientation.signs 6 0x7420429792a7a974a4704270)) = box27031_14_gram476_run0 := by decide +kernel

private theorem box27031_14_gram476_run : box27031_14_gram475_left.bind (run row27031Orientation.signs 6 0x7420429792a7a974a4704270) = box27031_14_gram476_run0 :=
  box27031_14_gram476_run0_eq

def box27031_14_gram476 : Tree 12 := .close 6 0x7420429792a7a974a4704270
private theorem box27031_14_gram476_checked : box27031_14_gram476.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram475_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram476_run (by decide +kernel)

private def box27031_14_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram475_right.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_14_gram477_run0 : Option (Grid 12) := box27031_14_gram477_run0Rows.map Grid.ofRows
private theorem box27031_14_gram477_run0_eq : (box27031_14_gram475_right.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_14_gram477_run0 := by decide +kernel

private theorem box27031_14_gram477_run : box27031_14_gram475_right.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_14_gram477_run0 :=
  box27031_14_gram477_run0_eq

def box27031_14_gram477 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_14_gram477_checked : box27031_14_gram477.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram475_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram477_run (by decide +kernel)

def box27031_14_gram475 : Tree 12 := .split 5 0x70a2a27070a2a270a430 4 7 (-96485009565134) box27031_14_gram476 box27031_14_gram477
private theorem box27031_14_gram475_checked : box27031_14_gram475.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram474_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram475_run box27031_14_gram475_left_eq box27031_14_gram475_right_eq box27031_14_gram476_checked box27031_14_gram477_checked

private def box27031_14_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram474_right.bind (run row27031Orientation.signs 12 0x429792a7a974a27070a2a470a27070a2a27070a2a430a230))).map Grid.toRows)
private def box27031_14_gram478_run0 : Option (Grid 12) := box27031_14_gram478_run0Rows.map Grid.ofRows
private theorem box27031_14_gram478_run0_eq : (box27031_14_gram474_right.bind (run row27031Orientation.signs 12 0x429792a7a974a27070a2a470a27070a2a27070a2a430a230)) = box27031_14_gram478_run0 := by decide +kernel

private theorem box27031_14_gram478_run : box27031_14_gram474_right.bind (run row27031Orientation.signs 12 0x429792a7a974a27070a2a470a27070a2a27070a2a430a230) = box27031_14_gram478_run0 :=
  box27031_14_gram478_run0_eq

private def box27031_14_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram478_run0 0 0 4 7 (-96485009565134) false).map Grid.toRows)
private def box27031_14_gram478_left : Option (Grid 12) := box27031_14_gram478_leftRows.map Grid.ofRows
private theorem box27031_14_gram478_left_eq : splitChild? row27031Orientation.signs box27031_14_gram478_run0 0 0 4 7 (-96485009565134) false = box27031_14_gram478_left := by decide +kernel

private def box27031_14_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram478_run0 0 0 4 7 (-96485009565134) true).map Grid.toRows)
private def box27031_14_gram478_right : Option (Grid 12) := box27031_14_gram478_rightRows.map Grid.ofRows
private theorem box27031_14_gram478_right_eq : splitChild? row27031Orientation.signs box27031_14_gram478_run0 0 0 4 7 (-96485009565134) true = box27031_14_gram478_right := by decide +kernel

private def box27031_14_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram478_left.bind (run row27031Orientation.signs 5 0x429792a4a974a4704270))).map Grid.toRows)
private def box27031_14_gram479_run0 : Option (Grid 12) := box27031_14_gram479_run0Rows.map Grid.ofRows
private theorem box27031_14_gram479_run0_eq : (box27031_14_gram478_left.bind (run row27031Orientation.signs 5 0x429792a4a974a4704270)) = box27031_14_gram479_run0 := by decide +kernel

private theorem box27031_14_gram479_run : box27031_14_gram478_left.bind (run row27031Orientation.signs 5 0x429792a4a974a4704270) = box27031_14_gram479_run0 :=
  box27031_14_gram479_run0_eq

def box27031_14_gram479 : Tree 12 := .close 5 0x429792a4a974a4704270
private theorem box27031_14_gram479_checked : box27031_14_gram479.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram478_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram479_run (by decide +kernel)

private def box27031_14_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram478_right.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_14_gram480_run0 : Option (Grid 12) := box27031_14_gram480_run0Rows.map Grid.ofRows
private theorem box27031_14_gram480_run0_eq : (box27031_14_gram478_right.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_14_gram480_run0 := by decide +kernel

private theorem box27031_14_gram480_run : box27031_14_gram478_right.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_14_gram480_run0 :=
  box27031_14_gram480_run0_eq

def box27031_14_gram480 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_14_gram480_checked : box27031_14_gram480.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram478_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram480_run (by decide +kernel)

def box27031_14_gram478 : Tree 12 := .split 12 0x429792a7a974a27070a2a470a27070a2a27070a2a430a230 4 7 (-96485009565134) box27031_14_gram479 box27031_14_gram480
private theorem box27031_14_gram478_checked : box27031_14_gram478.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram474_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram478_run box27031_14_gram478_left_eq box27031_14_gram478_right_eq box27031_14_gram479_checked box27031_14_gram480_checked

def box27031_14_gram474 : Tree 12 := .split 1 0x4297 0 10 (46204032291093) box27031_14_gram475 box27031_14_gram478
private theorem box27031_14_gram474_checked : box27031_14_gram474.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram473_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram474_run box27031_14_gram474_left_eq box27031_14_gram474_right_eq box27031_14_gram475_checked box27031_14_gram478_checked

private theorem box27031_14_gram481_run : box27031_14_gram473_right.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram473_right :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram473_right

private def box27031_14_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram473_right 0 0 0 10 (46204032291093) false).map Grid.toRows)
private def box27031_14_gram481_left : Option (Grid 12) := box27031_14_gram481_leftRows.map Grid.ofRows
private theorem box27031_14_gram481_left_eq : splitChild? row27031Orientation.signs box27031_14_gram473_right 0 0 0 10 (46204032291093) false = box27031_14_gram481_left := by decide +kernel

private def box27031_14_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram473_right 0 0 0 10 (46204032291093) true).map Grid.toRows)
private def box27031_14_gram481_right : Option (Grid 12) := box27031_14_gram481_rightRows.map Grid.ofRows
private theorem box27031_14_gram481_right_eq : splitChild? row27031Orientation.signs box27031_14_gram473_right 0 0 0 10 (46204032291093) true = box27031_14_gram481_right := by decide +kernel

private def box27031_14_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram481_left.bind (run row27031Orientation.signs 4 0x70a2a27070a2a270))).map Grid.toRows)
private def box27031_14_gram482_run0 : Option (Grid 12) := box27031_14_gram482_run0Rows.map Grid.ofRows
private theorem box27031_14_gram482_run0_eq : (box27031_14_gram481_left.bind (run row27031Orientation.signs 4 0x70a2a27070a2a270)) = box27031_14_gram482_run0 := by decide +kernel

private theorem box27031_14_gram482_run : box27031_14_gram481_left.bind (run row27031Orientation.signs 4 0x70a2a27070a2a270) = box27031_14_gram482_run0 :=
  box27031_14_gram482_run0_eq

private def box27031_14_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram482_run0 0 0 4 7 (-51347244694185) false).map Grid.toRows)
private def box27031_14_gram482_left : Option (Grid 12) := box27031_14_gram482_leftRows.map Grid.ofRows
private theorem box27031_14_gram482_left_eq : splitChild? row27031Orientation.signs box27031_14_gram482_run0 0 0 4 7 (-51347244694185) false = box27031_14_gram482_left := by decide +kernel

private def box27031_14_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram482_run0 0 0 4 7 (-51347244694185) true).map Grid.toRows)
private def box27031_14_gram482_right : Option (Grid 12) := box27031_14_gram482_rightRows.map Grid.ofRows
private theorem box27031_14_gram482_right_eq : splitChild? row27031Orientation.signs box27031_14_gram482_run0 0 0 4 7 (-51347244694185) true = box27031_14_gram482_right := by decide +kernel

private def box27031_14_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram482_left.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_14_gram483_run0 : Option (Grid 12) := box27031_14_gram483_run0Rows.map Grid.ofRows
private theorem box27031_14_gram483_run0_eq : (box27031_14_gram482_left.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_14_gram483_run0 := by decide +kernel

private theorem box27031_14_gram483_run : box27031_14_gram482_left.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_14_gram483_run0 :=
  box27031_14_gram483_run0_eq

def box27031_14_gram483 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_14_gram483_checked : box27031_14_gram483.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram482_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram483_run (by decide +kernel)

private def box27031_14_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram482_right.bind (run row27031Orientation.signs 13 0x9143934191409072904190319274914393419174907442707140))).map Grid.toRows)
private def box27031_14_gram484_run0 : Option (Grid 12) := box27031_14_gram484_run0Rows.map Grid.ofRows
private theorem box27031_14_gram484_run0_eq : (box27031_14_gram482_right.bind (run row27031Orientation.signs 13 0x9143934191409072904190319274914393419174907442707140)) = box27031_14_gram484_run0 := by decide +kernel

private theorem box27031_14_gram484_run : box27031_14_gram482_right.bind (run row27031Orientation.signs 13 0x9143934191409072904190319274914393419174907442707140) = box27031_14_gram484_run0 :=
  box27031_14_gram484_run0_eq

def box27031_14_gram484 : Tree 12 := .close 13 0x9143934191409072904190319274914393419174907442707140
private theorem box27031_14_gram484_checked : box27031_14_gram484.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram482_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram484_run (by decide +kernel)

def box27031_14_gram482 : Tree 12 := .split 4 0x70a2a27070a2a270 4 7 (-51347244694185) box27031_14_gram483 box27031_14_gram484
private theorem box27031_14_gram482_checked : box27031_14_gram482.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram481_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram482_run box27031_14_gram482_left_eq box27031_14_gram482_right_eq box27031_14_gram483_checked box27031_14_gram484_checked

private def box27031_14_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram481_right.bind (run row27031Orientation.signs 31 0x914370a29341a2709174914370a29341a27071409174914370a29341a27071409174914370a29341a2707140917470a2a270714070a2a27070a2a27070a2))).map Grid.toRows)
private def box27031_14_gram485_run0 : Option (Grid 12) := box27031_14_gram485_run0Rows.map Grid.ofRows
private theorem box27031_14_gram485_run0_eq : (box27031_14_gram481_right.bind (run row27031Orientation.signs 31 0x914370a29341a2709174914370a29341a27071409174914370a29341a27071409174914370a29341a2707140917470a2a270714070a2a27070a2a27070a2)) = box27031_14_gram485_run0 := by decide +kernel

private theorem box27031_14_gram485_run : box27031_14_gram481_right.bind (run row27031Orientation.signs 31 0x914370a29341a2709174914370a29341a27071409174914370a29341a27071409174914370a29341a2707140917470a2a270714070a2a27070a2a27070a2) = box27031_14_gram485_run0 :=
  box27031_14_gram485_run0_eq

private def box27031_14_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram485_run0 0 0 4 7 (-51347244694185) false).map Grid.toRows)
private def box27031_14_gram485_left : Option (Grid 12) := box27031_14_gram485_leftRows.map Grid.ofRows
private theorem box27031_14_gram485_left_eq : splitChild? row27031Orientation.signs box27031_14_gram485_run0 0 0 4 7 (-51347244694185) false = box27031_14_gram485_left := by decide +kernel

private def box27031_14_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram485_run0 0 0 4 7 (-51347244694185) true).map Grid.toRows)
private def box27031_14_gram485_right : Option (Grid 12) := box27031_14_gram485_rightRows.map Grid.ofRows
private theorem box27031_14_gram485_right_eq : splitChild? row27031Orientation.signs box27031_14_gram485_run0 0 0 4 7 (-51347244694185) true = box27031_14_gram485_right := by decide +kernel

private def box27031_14_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram485_left.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_14_gram486_run0 : Option (Grid 12) := box27031_14_gram486_run0Rows.map Grid.ofRows
private theorem box27031_14_gram486_run0_eq : (box27031_14_gram485_left.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_14_gram486_run0 := by decide +kernel

private theorem box27031_14_gram486_run : box27031_14_gram485_left.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_14_gram486_run0 :=
  box27031_14_gram486_run0_eq

def box27031_14_gram486 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_14_gram486_checked : box27031_14_gram486.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram485_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram486_run (by decide +kernel)

private def box27031_14_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram485_right.bind (run row27031Orientation.signs 17 0x931091439072934190419031914370a2907293419274917491439341a27042707140))).map Grid.toRows)
private def box27031_14_gram487_run0 : Option (Grid 12) := box27031_14_gram487_run0Rows.map Grid.ofRows
private theorem box27031_14_gram487_run0_eq : (box27031_14_gram485_right.bind (run row27031Orientation.signs 17 0x931091439072934190419031914370a2907293419274917491439341a27042707140)) = box27031_14_gram487_run0 := by decide +kernel

private theorem box27031_14_gram487_run : box27031_14_gram485_right.bind (run row27031Orientation.signs 17 0x931091439072934190419031914370a2907293419274917491439341a27042707140) = box27031_14_gram487_run0 :=
  box27031_14_gram487_run0_eq

def box27031_14_gram487 : Tree 12 := .close 17 0x931091439072934190419031914370a2907293419274917491439341a27042707140
private theorem box27031_14_gram487_checked : box27031_14_gram487.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram485_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram487_run (by decide +kernel)

def box27031_14_gram485 : Tree 12 := .split 31 0x914370a29341a2709174914370a29341a27071409174914370a29341a27071409174914370a29341a2707140917470a2a270714070a2a27070a2a27070a2 4 7 (-51347244694185) box27031_14_gram486 box27031_14_gram487
private theorem box27031_14_gram485_checked : box27031_14_gram485.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram481_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram485_run box27031_14_gram485_left_eq box27031_14_gram485_right_eq box27031_14_gram486_checked box27031_14_gram487_checked

def box27031_14_gram481 : Tree 12 := .split 0 0x0 0 10 (46204032291093) box27031_14_gram482 box27031_14_gram485
private theorem box27031_14_gram481_checked : box27031_14_gram481.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram473_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram481_run box27031_14_gram481_left_eq box27031_14_gram481_right_eq box27031_14_gram482_checked box27031_14_gram485_checked

def box27031_14_gram473 : Tree 12 := .split 9 0x42317130421032107340213070a273a032a0 4 7 (-73916127129659) box27031_14_gram474 box27031_14_gram481
private theorem box27031_14_gram473_checked : box27031_14_gram473.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram449_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram473_run box27031_14_gram473_left_eq box27031_14_gram473_right_eq box27031_14_gram474_checked box27031_14_gram481_checked

def box27031_14_gram449 : Tree 12 := .split 0 0x0 0 10 (22973718288039) box27031_14_gram450 box27031_14_gram473
private theorem box27031_14_gram449_checked : box27031_14_gram449.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram425_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram449_run box27031_14_gram449_left_eq box27031_14_gram449_right_eq box27031_14_gram450_checked box27031_14_gram473_checked

def box27031_14_gram425 : Tree 12 := .split 0 0x0 0 7 (93784632980847) box27031_14_gram426 box27031_14_gram449
theorem box27031_14_gram425_checked : box27031_14_gram425.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram345_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram425_run box27031_14_gram425_left_eq box27031_14_gram425_right_eq box27031_14_gram426_checked box27031_14_gram449_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
