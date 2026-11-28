module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box01.Bounds

/-! # Gram checks for row 30654 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30654_1_gram17_run : box30654_1_gram1_right.bind (run row30654Orientation.signs 0 0x0) = box30654_1_gram1_right :=
  run_from_zero row30654Orientation.signs 0 box30654_1_gram1_right

private def box30654_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram1_right 0 0 6 8 (-62142239410325) false).map Grid.toRows)
private def box30654_1_gram17_left : Option (Grid 12) := box30654_1_gram17_leftRows.map Grid.ofRows
private theorem box30654_1_gram17_left_eq : splitChild? row30654Orientation.signs box30654_1_gram1_right 0 0 6 8 (-62142239410325) false = box30654_1_gram17_left := by decide +kernel

private def box30654_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram1_right 0 0 6 8 (-62142239410325) true).map Grid.toRows)
private def box30654_1_gram17_right : Option (Grid 12) := box30654_1_gram17_rightRows.map Grid.ofRows
private theorem box30654_1_gram17_right_eq : splitChild? row30654Orientation.signs box30654_1_gram1_right 0 0 6 8 (-62142239410325) true = box30654_1_gram17_right := by decide +kernel

private def box30654_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram17_left.bind (run row30654Orientation.signs 1 0xa586))).map Grid.toRows)
private def box30654_1_gram18_run0 : Option (Grid 12) := box30654_1_gram18_run0Rows.map Grid.ofRows
private theorem box30654_1_gram18_run0_eq : (box30654_1_gram17_left.bind (run row30654Orientation.signs 1 0xa586)) = box30654_1_gram18_run0 := by decide +kernel

private theorem box30654_1_gram18_run : box30654_1_gram17_left.bind (run row30654Orientation.signs 1 0xa586) = box30654_1_gram18_run0 :=
  box30654_1_gram18_run0_eq

private def box30654_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram18_run0 0 0 6 7 (62142239410324) false).map Grid.toRows)
private def box30654_1_gram18_left : Option (Grid 12) := box30654_1_gram18_leftRows.map Grid.ofRows
private theorem box30654_1_gram18_left_eq : splitChild? row30654Orientation.signs box30654_1_gram18_run0 0 0 6 7 (62142239410324) false = box30654_1_gram18_left := by decide +kernel

private def box30654_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram18_run0 0 0 6 7 (62142239410324) true).map Grid.toRows)
private def box30654_1_gram18_right : Option (Grid 12) := box30654_1_gram18_rightRows.map Grid.ofRows
private theorem box30654_1_gram18_right_eq : splitChild? row30654Orientation.signs box30654_1_gram18_run0 0 0 6 7 (62142239410324) true = box30654_1_gram18_right := by decide +kernel

private def box30654_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram18_left.bind (run row30654Orientation.signs 27 0xb27676b2b462b3a963b864a7a3b682b675a6ba76b876b27676b2b3a963b8a3b6ba76b876b27676b263b863a8b27676b2ba72b2766472))).map Grid.toRows)
private def box30654_1_gram19_run0 : Option (Grid 12) := box30654_1_gram19_run0Rows.map Grid.ofRows
private theorem box30654_1_gram19_run0_eq : (box30654_1_gram18_left.bind (run row30654Orientation.signs 27 0xb27676b2b462b3a963b864a7a3b682b675a6ba76b876b27676b2b3a963b8a3b6ba76b876b27676b263b863a8b27676b2ba72b2766472)) = box30654_1_gram19_run0 := by decide +kernel

private theorem box30654_1_gram19_run : box30654_1_gram18_left.bind (run row30654Orientation.signs 27 0xb27676b2b462b3a963b864a7a3b682b675a6ba76b876b27676b2b3a963b8a3b6ba76b876b27676b263b863a8b27676b2ba72b2766472) = box30654_1_gram19_run0 :=
  box30654_1_gram19_run0_eq

private def box30654_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram19_run0 0 0 6 8 (-85872992000668) false).map Grid.toRows)
private def box30654_1_gram19_left : Option (Grid 12) := box30654_1_gram19_leftRows.map Grid.ofRows
private theorem box30654_1_gram19_left_eq : splitChild? row30654Orientation.signs box30654_1_gram19_run0 0 0 6 8 (-85872992000668) false = box30654_1_gram19_left := by decide +kernel

private def box30654_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram19_run0 0 0 6 8 (-85872992000668) true).map Grid.toRows)
private def box30654_1_gram19_right : Option (Grid 12) := box30654_1_gram19_rightRows.map Grid.ofRows
private theorem box30654_1_gram19_right_eq : splitChild? row30654Orientation.signs box30654_1_gram19_run0 0 0 6 8 (-85872992000668) true = box30654_1_gram19_right := by decide +kernel

private def box30654_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram19_left.bind (run row30654Orientation.signs 32 0x80424051504142a780b350b354a2b082b07280327032a4b97386ba76b876847632b5b3a963b863a853a864a75287a3b6a2b652b6b5a6a786a5867586827676b2))).map Grid.toRows)
private def box30654_1_gram20_run0 : Option (Grid 12) := box30654_1_gram20_run0Rows.map Grid.ofRows
private theorem box30654_1_gram20_run0_eq : (box30654_1_gram19_left.bind (run row30654Orientation.signs 32 0x80424051504142a780b350b354a2b082b07280327032a4b97386ba76b876847632b5b3a963b863a853a864a75287a3b6a2b652b6b5a6a786a5867586827676b2)) = box30654_1_gram20_run0 := by decide +kernel

private theorem box30654_1_gram20_run : box30654_1_gram19_left.bind (run row30654Orientation.signs 32 0x80424051504142a780b350b354a2b082b07280327032a4b97386ba76b876847632b5b3a963b863a853a864a75287a3b6a2b652b6b5a6a786a5867586827676b2) = box30654_1_gram20_run0 :=
  box30654_1_gram20_run0_eq

def box30654_1_gram20 : Tree 12 := .close 32 0x80424051504142a780b350b354a2b082b07280327032a4b97386ba76b876847632b5b3a963b863a853a864a75287a3b6a2b652b6b5a6a786a5867586827676b2
private theorem box30654_1_gram20_checked : box30654_1_gram20.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram19_left = true :=
  Tree.checkToFrom_close_eq box30654_1_gram20_run (by decide +kernel)

private def box30654_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram19_right.bind (run row30654Orientation.signs 32 0x20a4a08480b3a083b072a0728072a062706260427032405173868476a27632b550b354a2b082b0626052a4b9b3a963b853b864a742a75287a3b6a2b6b5a6a786a5867586ba76b876827676b2))).map Grid.toRows)
private def box30654_1_gram21_run0 : Option (Grid 12) := box30654_1_gram21_run0Rows.map Grid.ofRows
private theorem box30654_1_gram21_run0_eq : (box30654_1_gram19_right.bind (run row30654Orientation.signs 32 0x20a4a08480b3a083b072a0728072a062706260427032405173868476a27632b550b354a2b082b0626052a4b9b3a963b853b864a742a75287a3b6a2b6b5a6a786a5867586ba76b876827676b2)) = box30654_1_gram21_run0 := by decide +kernel

private def box30654_1_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram21_run0.bind (run row30654Orientation.signs 6 0x20a4a08480b3a083b072a072))).map Grid.toRows)
private def box30654_1_gram21_run32 : Option (Grid 12) := box30654_1_gram21_run32Rows.map Grid.ofRows
private theorem box30654_1_gram21_run32_eq : (box30654_1_gram21_run0.bind (run row30654Orientation.signs 6 0x20a4a08480b3a083b072a072)) = box30654_1_gram21_run32 := by decide +kernel

private theorem box30654_1_gram21_run : box30654_1_gram19_right.bind (run row30654Orientation.signs 38 0x20a4a08480b3a083b072a0728072a062706260427032405173868476a27632b550b354a2b082b0626052a4b9b3a963b853b864a742a75287a3b6a2b6b5a6a786a5867586ba76b876827676b2) = box30654_1_gram21_run32 :=
  run_from_eq row30654Orientation.signs 32 6 0x20a4a08480b3a083b072a0728072a062706260427032405173868476a27632b550b354a2b082b0626052a4b9b3a963b853b864a742a75287a3b6a2b6b5a6a786a5867586ba76b876827676b2 box30654_1_gram21_run0_eq (box30654_1_gram21_run32_eq)

def box30654_1_gram21 : Tree 12 := .close 38 0x20a4a08480b3a083b072a0728072a062706260427032405173868476a27632b550b354a2b082b0626052a4b9b3a963b853b864a742a75287a3b6a2b6b5a6a786a5867586ba76b876827676b2
private theorem box30654_1_gram21_checked : box30654_1_gram21.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram19_right = true :=
  Tree.checkToFrom_close_eq box30654_1_gram21_run (by decide +kernel)

def box30654_1_gram19 : Tree 12 := .split 27 0xb27676b2b462b3a963b864a7a3b682b675a6ba76b876b27676b2b3a963b8a3b6ba76b876b27676b263b863a8b27676b2ba72b2766472 6 8 (-85872992000668) box30654_1_gram20 box30654_1_gram21
private theorem box30654_1_gram19_checked : box30654_1_gram19.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram18_left = true :=
  Tree.checkToFrom_split_eq box30654_1_gram19_run box30654_1_gram19_left_eq box30654_1_gram19_right_eq box30654_1_gram20_checked box30654_1_gram21_checked

private theorem box30654_1_gram22_run : box30654_1_gram18_right.bind (run row30654Orientation.signs 0 0x0) = box30654_1_gram18_right :=
  run_from_zero row30654Orientation.signs 0 box30654_1_gram18_right

private def box30654_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram18_right 0 0 6 7 (85872992000666) false).map Grid.toRows)
private def box30654_1_gram22_left : Option (Grid 12) := box30654_1_gram22_leftRows.map Grid.ofRows
private theorem box30654_1_gram22_left_eq : splitChild? row30654Orientation.signs box30654_1_gram18_right 0 0 6 7 (85872992000666) false = box30654_1_gram22_left := by decide +kernel

private def box30654_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram18_right 0 0 6 7 (85872992000666) true).map Grid.toRows)
private def box30654_1_gram22_right : Option (Grid 12) := box30654_1_gram22_rightRows.map Grid.ofRows
private theorem box30654_1_gram22_right_eq : splitChild? row30654Orientation.signs box30654_1_gram18_right 0 0 6 7 (85872992000666) true = box30654_1_gram22_right := by decide +kernel

private def box30654_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram22_left.bind (run row30654Orientation.signs 2 0xba72b276))).map Grid.toRows)
private def box30654_1_gram23_run0 : Option (Grid 12) := box30654_1_gram23_run0Rows.map Grid.ofRows
private theorem box30654_1_gram23_run0_eq : (box30654_1_gram22_left.bind (run row30654Orientation.signs 2 0xba72b276)) = box30654_1_gram23_run0 := by decide +kernel

private theorem box30654_1_gram23_run : box30654_1_gram22_left.bind (run row30654Orientation.signs 2 0xba72b276) = box30654_1_gram23_run0 :=
  box30654_1_gram23_run0_eq

private def box30654_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram23_run0 0 0 6 8 (-85872992000668) false).map Grid.toRows)
private def box30654_1_gram23_left : Option (Grid 12) := box30654_1_gram23_leftRows.map Grid.ofRows
private theorem box30654_1_gram23_left_eq : splitChild? row30654Orientation.signs box30654_1_gram23_run0 0 0 6 8 (-85872992000668) false = box30654_1_gram23_left := by decide +kernel

private def box30654_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram23_run0 0 0 6 8 (-85872992000668) true).map Grid.toRows)
private def box30654_1_gram23_right : Option (Grid 12) := box30654_1_gram23_rightRows.map Grid.ofRows
private theorem box30654_1_gram23_right_eq : splitChild? row30654Orientation.signs box30654_1_gram23_run0 0 0 6 8 (-85872992000668) true = box30654_1_gram23_right := by decide +kernel

private def box30654_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram23_left.bind (run row30654Orientation.signs 5 0x63a8a36563b863a8a586))).map Grid.toRows)
private def box30654_1_gram24_run0 : Option (Grid 12) := box30654_1_gram24_run0Rows.map Grid.ofRows
private theorem box30654_1_gram24_run0_eq : (box30654_1_gram23_left.bind (run row30654Orientation.signs 5 0x63a8a36563b863a8a586)) = box30654_1_gram24_run0 := by decide +kernel

private theorem box30654_1_gram24_run : box30654_1_gram23_left.bind (run row30654Orientation.signs 5 0x63a8a36563b863a8a586) = box30654_1_gram24_run0 :=
  box30654_1_gram24_run0_eq

private def box30654_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram24_run0 0 0 6 7 (74007615705495) false).map Grid.toRows)
private def box30654_1_gram24_left : Option (Grid 12) := box30654_1_gram24_leftRows.map Grid.ofRows
private theorem box30654_1_gram24_left_eq : splitChild? row30654Orientation.signs box30654_1_gram24_run0 0 0 6 7 (74007615705495) false = box30654_1_gram24_left := by decide +kernel

private def box30654_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram24_run0 0 0 6 7 (74007615705495) true).map Grid.toRows)
private def box30654_1_gram24_right : Option (Grid 12) := box30654_1_gram24_rightRows.map Grid.ofRows
private theorem box30654_1_gram24_right_eq : splitChild? row30654Orientation.signs box30654_1_gram24_run0 0 0 6 7 (74007615705495) true = box30654_1_gram24_right := by decide +kernel

private def box30654_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram24_left.bind (run row30654Orientation.signs 11 0xa4b9b4a6ba76b3a964a782b675a6a786ba76b8766472))).map Grid.toRows)
private def box30654_1_gram25_run0 : Option (Grid 12) := box30654_1_gram25_run0Rows.map Grid.ofRows
private theorem box30654_1_gram25_run0_eq : (box30654_1_gram24_left.bind (run row30654Orientation.signs 11 0xa4b9b4a6ba76b3a964a782b675a6a786ba76b8766472)) = box30654_1_gram25_run0 := by decide +kernel

private theorem box30654_1_gram25_run : box30654_1_gram24_left.bind (run row30654Orientation.signs 11 0xa4b9b4a6ba76b3a964a782b675a6a786ba76b8766472) = box30654_1_gram25_run0 :=
  box30654_1_gram25_run0_eq

private def box30654_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram25_run0 0 0 6 8 (-97738368295839) false).map Grid.toRows)
private def box30654_1_gram25_left : Option (Grid 12) := box30654_1_gram25_leftRows.map Grid.ofRows
private theorem box30654_1_gram25_left_eq : splitChild? row30654Orientation.signs box30654_1_gram25_run0 0 0 6 8 (-97738368295839) false = box30654_1_gram25_left := by decide +kernel

private def box30654_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram25_run0 0 0 6 8 (-97738368295839) true).map Grid.toRows)
private def box30654_1_gram25_right : Option (Grid 12) := box30654_1_gram25_rightRows.map Grid.ofRows
private theorem box30654_1_gram25_right_eq : splitChild? row30654Orientation.signs box30654_1_gram25_run0 0 0 6 8 (-97738368295839) true = box30654_1_gram25_right := by decide +kernel

private def box30654_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram25_left.bind (run row30654Orientation.signs 18 0x10a5a142213032b631b5a175b165a165b174715463a853a854a7b5a675a6a786a5867586))).map Grid.toRows)
private def box30654_1_gram26_run0 : Option (Grid 12) := box30654_1_gram26_run0Rows.map Grid.ofRows
private theorem box30654_1_gram26_run0_eq : (box30654_1_gram25_left.bind (run row30654Orientation.signs 18 0x10a5a142213032b631b5a175b165a165b174715463a853a854a7b5a675a6a786a5867586)) = box30654_1_gram26_run0 := by decide +kernel

private theorem box30654_1_gram26_run : box30654_1_gram25_left.bind (run row30654Orientation.signs 18 0x10a5a142213032b631b5a175b165a165b174715463a853a854a7b5a675a6a786a5867586) = box30654_1_gram26_run0 :=
  box30654_1_gram26_run0_eq

def box30654_1_gram26 : Tree 12 := .close 18 0x10a5a142213032b631b5a175b165a165b174715463a853a854a7b5a675a6a786a5867586
private theorem box30654_1_gram26_checked : box30654_1_gram26.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram25_left = true :=
  Tree.checkToFrom_close_eq box30654_1_gram26_run (by decide +kernel)

private def box30654_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram25_right.bind (run row30654Orientation.signs 26 0x3210317571a421a4a152213032b652a67386a1753175a165715463b863a853a854a75287a2b675a6a786a58675867386b8768276))).map Grid.toRows)
private def box30654_1_gram27_run0 : Option (Grid 12) := box30654_1_gram27_run0Rows.map Grid.ofRows
private theorem box30654_1_gram27_run0_eq : (box30654_1_gram25_right.bind (run row30654Orientation.signs 26 0x3210317571a421a4a152213032b652a67386a1753175a165715463b863a853a854a75287a2b675a6a786a58675867386b8768276)) = box30654_1_gram27_run0 := by decide +kernel

private theorem box30654_1_gram27_run : box30654_1_gram25_right.bind (run row30654Orientation.signs 26 0x3210317571a421a4a152213032b652a67386a1753175a165715463b863a853a854a75287a2b675a6a786a58675867386b8768276) = box30654_1_gram27_run0 :=
  box30654_1_gram27_run0_eq

def box30654_1_gram27 : Tree 12 := .close 26 0x3210317571a421a4a152213032b652a67386a1753175a165715463b863a853a854a75287a2b675a6a786a58675867386b8768276
private theorem box30654_1_gram27_checked : box30654_1_gram27.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram25_right = true :=
  Tree.checkToFrom_close_eq box30654_1_gram27_run (by decide +kernel)

def box30654_1_gram25 : Tree 12 := .split 11 0xa4b9b4a6ba76b3a964a782b675a6a786ba76b8766472 6 8 (-97738368295839) box30654_1_gram26 box30654_1_gram27
private theorem box30654_1_gram25_checked : box30654_1_gram25.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram24_left = true :=
  Tree.checkToFrom_split_eq box30654_1_gram25_run box30654_1_gram25_left_eq box30654_1_gram25_right_eq box30654_1_gram26_checked box30654_1_gram27_checked

private def box30654_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram24_right.bind (run row30654Orientation.signs 9 0xa4b964b742b7b46264b764a775a6ba76b276))).map Grid.toRows)
private def box30654_1_gram28_run0 : Option (Grid 12) := box30654_1_gram28_run0Rows.map Grid.ofRows
private theorem box30654_1_gram28_run0_eq : (box30654_1_gram24_right.bind (run row30654Orientation.signs 9 0xa4b964b742b7b46264b764a775a6ba76b276)) = box30654_1_gram28_run0 := by decide +kernel

private theorem box30654_1_gram28_run : box30654_1_gram24_right.bind (run row30654Orientation.signs 9 0xa4b964b742b7b46264b764a775a6ba76b276) = box30654_1_gram28_run0 :=
  box30654_1_gram28_run0_eq

private def box30654_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram28_run0 0 0 6 8 (-97738368295839) false).map Grid.toRows)
private def box30654_1_gram28_left : Option (Grid 12) := box30654_1_gram28_leftRows.map Grid.ofRows
private theorem box30654_1_gram28_left_eq : splitChild? row30654Orientation.signs box30654_1_gram28_run0 0 0 6 8 (-97738368295839) false = box30654_1_gram28_left := by decide +kernel

private def box30654_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram28_run0 0 0 6 8 (-97738368295839) true).map Grid.toRows)
private def box30654_1_gram28_right : Option (Grid 12) := box30654_1_gram28_rightRows.map Grid.ofRows
private theorem box30654_1_gram28_right_eq : splitChild? row30654Orientation.signs box30654_1_gram28_run0 0 0 6 8 (-97738368295839) true = box30654_1_gram28_right := by decide +kernel

private def box30654_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram28_left.bind (run row30654Orientation.signs 23 0xa4212130312032b631b5b1a5a175b174a1747154b3a963b863a853a8a2b6b5a675a654a6ba86a786a5867586b876))).map Grid.toRows)
private def box30654_1_gram29_run0 : Option (Grid 12) := box30654_1_gram29_run0Rows.map Grid.ofRows
private theorem box30654_1_gram29_run0_eq : (box30654_1_gram28_left.bind (run row30654Orientation.signs 23 0xa4212130312032b631b5b1a5a175b174a1747154b3a963b863a853a8a2b6b5a675a654a6ba86a786a5867586b876)) = box30654_1_gram29_run0 := by decide +kernel

private theorem box30654_1_gram29_run : box30654_1_gram28_left.bind (run row30654Orientation.signs 23 0xa4212130312032b631b5b1a5a175b174a1747154b3a963b863a853a8a2b6b5a675a654a6ba86a786a5867586b876) = box30654_1_gram29_run0 :=
  box30654_1_gram29_run0_eq

def box30654_1_gram29 : Tree 12 := .close 23 0xa4212130312032b631b5b1a5a175b174a1747154b3a963b863a853a8a2b6b5a675a654a6ba86a786a5867586b876
private theorem box30654_1_gram29_checked : box30654_1_gram29.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram28_left = true :=
  Tree.checkToFrom_close_eq box30654_1_gram29_run (by decide +kernel)

private def box30654_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram28_right.bind (run row30654Orientation.signs 16 0x3210317571a421a4a2b632b67386a175a165715463a853a875a654a6a786a586))).map Grid.toRows)
private def box30654_1_gram30_run0 : Option (Grid 12) := box30654_1_gram30_run0Rows.map Grid.ofRows
private theorem box30654_1_gram30_run0_eq : (box30654_1_gram28_right.bind (run row30654Orientation.signs 16 0x3210317571a421a4a2b632b67386a175a165715463a853a875a654a6a786a586)) = box30654_1_gram30_run0 := by decide +kernel

private theorem box30654_1_gram30_run : box30654_1_gram28_right.bind (run row30654Orientation.signs 16 0x3210317571a421a4a2b632b67386a175a165715463a853a875a654a6a786a586) = box30654_1_gram30_run0 :=
  box30654_1_gram30_run0_eq

def box30654_1_gram30 : Tree 12 := .close 16 0x3210317571a421a4a2b632b67386a175a165715463a853a875a654a6a786a586
private theorem box30654_1_gram30_checked : box30654_1_gram30.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram28_right = true :=
  Tree.checkToFrom_close_eq box30654_1_gram30_run (by decide +kernel)

def box30654_1_gram28 : Tree 12 := .split 9 0xa4b964b742b7b46264b764a775a6ba76b276 6 8 (-97738368295839) box30654_1_gram29 box30654_1_gram30
private theorem box30654_1_gram28_checked : box30654_1_gram28.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram24_right = true :=
  Tree.checkToFrom_split_eq box30654_1_gram28_run box30654_1_gram28_left_eq box30654_1_gram28_right_eq box30654_1_gram29_checked box30654_1_gram30_checked

def box30654_1_gram24 : Tree 12 := .split 5 0x63a8a36563b863a8a586 6 7 (74007615705495) box30654_1_gram25 box30654_1_gram28
private theorem box30654_1_gram24_checked : box30654_1_gram24.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram23_left = true :=
  Tree.checkToFrom_split_eq box30654_1_gram24_run box30654_1_gram24_left_eq box30654_1_gram24_right_eq box30654_1_gram25_checked box30654_1_gram28_checked

private def box30654_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram23_right.bind (run row30654Orientation.signs 4 0x64b782b675a6a786))).map Grid.toRows)
private def box30654_1_gram31_run0 : Option (Grid 12) := box30654_1_gram31_run0Rows.map Grid.ofRows
private theorem box30654_1_gram31_run0_eq : (box30654_1_gram23_right.bind (run row30654Orientation.signs 4 0x64b782b675a6a786)) = box30654_1_gram31_run0 := by decide +kernel

private theorem box30654_1_gram31_run : box30654_1_gram23_right.bind (run row30654Orientation.signs 4 0x64b782b675a6a786) = box30654_1_gram31_run0 :=
  box30654_1_gram31_run0_eq

private def box30654_1_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram31_run0 0 0 6 8 (-74007615705497) false).map Grid.toRows)
private def box30654_1_gram31_left : Option (Grid 12) := box30654_1_gram31_leftRows.map Grid.ofRows
private theorem box30654_1_gram31_left_eq : splitChild? row30654Orientation.signs box30654_1_gram31_run0 0 0 6 8 (-74007615705497) false = box30654_1_gram31_left := by decide +kernel

private def box30654_1_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram31_run0 0 0 6 8 (-74007615705497) true).map Grid.toRows)
private def box30654_1_gram31_right : Option (Grid 12) := box30654_1_gram31_rightRows.map Grid.ofRows
private theorem box30654_1_gram31_right_eq : splitChild? row30654Orientation.signs box30654_1_gram31_run0 0 0 6 8 (-74007615705497) true = box30654_1_gram31_right := by decide +kernel

private def box30654_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram31_left.bind (run row30654Orientation.signs 11 0xa4b9b3a953a864b7b4a6a36563b863a864a7ba86a586))).map Grid.toRows)
private def box30654_1_gram32_run0 : Option (Grid 12) := box30654_1_gram32_run0Rows.map Grid.ofRows
private theorem box30654_1_gram32_run0_eq : (box30654_1_gram31_left.bind (run row30654Orientation.signs 11 0xa4b9b3a953a864b7b4a6a36563b863a864a7ba86a586)) = box30654_1_gram32_run0 := by decide +kernel

private theorem box30654_1_gram32_run : box30654_1_gram31_left.bind (run row30654Orientation.signs 11 0xa4b9b3a953a864b7b4a6a36563b863a864a7ba86a586) = box30654_1_gram32_run0 :=
  box30654_1_gram32_run0_eq

private def box30654_1_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram32_run0 0 0 6 7 (74007615705495) false).map Grid.toRows)
private def box30654_1_gram32_left : Option (Grid 12) := box30654_1_gram32_leftRows.map Grid.ofRows
private theorem box30654_1_gram32_left_eq : splitChild? row30654Orientation.signs box30654_1_gram32_run0 0 0 6 7 (74007615705495) false = box30654_1_gram32_left := by decide +kernel

private def box30654_1_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram32_run0 0 0 6 7 (74007615705495) true).map Grid.toRows)
private def box30654_1_gram32_right : Option (Grid 12) := box30654_1_gram32_rightRows.map Grid.ofRows
private theorem box30654_1_gram32_right_eq : splitChild? row30654Orientation.signs box30654_1_gram32_run0 0 0 6 7 (74007615705495) true = box30654_1_gram32_right := by decide +kernel

private def box30654_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram32_left.bind (run row30654Orientation.signs 25 0xa241213032b5a1653165618464a784768175715454a2a4b963b864a75287a2b6b5a6b4a6ba86a7867586ba76b876b2768276))).map Grid.toRows)
private def box30654_1_gram33_run0 : Option (Grid 12) := box30654_1_gram33_run0Rows.map Grid.ofRows
private theorem box30654_1_gram33_run0_eq : (box30654_1_gram32_left.bind (run row30654Orientation.signs 25 0xa241213032b5a1653165618464a784768175715454a2a4b963b864a75287a2b6b5a6b4a6ba86a7867586ba76b876b2768276)) = box30654_1_gram33_run0 := by decide +kernel

private theorem box30654_1_gram33_run : box30654_1_gram32_left.bind (run row30654Orientation.signs 25 0xa241213032b5a1653165618464a784768175715454a2a4b963b864a75287a2b6b5a6b4a6ba86a7867586ba76b876b2768276) = box30654_1_gram33_run0 :=
  box30654_1_gram33_run0_eq

def box30654_1_gram33 : Tree 12 := .close 25 0xa241213032b5a1653165618464a784768175715454a2a4b963b864a75287a2b6b5a6b4a6ba86a7867586ba76b876b2768276
private theorem box30654_1_gram33_checked : box30654_1_gram33.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram32_left = true :=
  Tree.checkToFrom_close_eq box30654_1_gram33_run (by decide +kernel)

private def box30654_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram32_right.bind (run row30654Orientation.signs 32 0x5321213031203210317571a421a4a175a16561847386847632b58175715454a263b853b864b742b764a742a75287a2b6b5a6b4a6ba86a7867586b876b2768276))).map Grid.toRows)
private def box30654_1_gram34_run0 : Option (Grid 12) := box30654_1_gram34_run0Rows.map Grid.ofRows
private theorem box30654_1_gram34_run0_eq : (box30654_1_gram32_right.bind (run row30654Orientation.signs 32 0x5321213031203210317571a421a4a175a16561847386847632b58175715454a263b853b864b742b764a742a75287a2b6b5a6b4a6ba86a7867586b876b2768276)) = box30654_1_gram34_run0 := by decide +kernel

private theorem box30654_1_gram34_run : box30654_1_gram32_right.bind (run row30654Orientation.signs 32 0x5321213031203210317571a421a4a175a16561847386847632b58175715454a263b853b864b742b764a742a75287a2b6b5a6b4a6ba86a7867586b876b2768276) = box30654_1_gram34_run0 :=
  box30654_1_gram34_run0_eq

def box30654_1_gram34 : Tree 12 := .close 32 0x5321213031203210317571a421a4a175a16561847386847632b58175715454a263b853b864b742b764a742a75287a2b6b5a6b4a6ba86a7867586b876b2768276
private theorem box30654_1_gram34_checked : box30654_1_gram34.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram32_right = true :=
  Tree.checkToFrom_close_eq box30654_1_gram34_run (by decide +kernel)

def box30654_1_gram32 : Tree 12 := .split 11 0xa4b9b3a953a864b7b4a6a36563b863a864a7ba86a586 6 7 (74007615705495) box30654_1_gram33 box30654_1_gram34
private theorem box30654_1_gram32_checked : box30654_1_gram32.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram31_left = true :=
  Tree.checkToFrom_split_eq box30654_1_gram32_run box30654_1_gram32_left_eq box30654_1_gram32_right_eq box30654_1_gram33_checked box30654_1_gram34_checked

private def box30654_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram31_right.bind (run row30654Orientation.signs 10 0xa4b9b3a963a8a3b6b4a663b863a864a7ba86b876))).map Grid.toRows)
private def box30654_1_gram35_run0 : Option (Grid 12) := box30654_1_gram35_run0Rows.map Grid.ofRows
private theorem box30654_1_gram35_run0_eq : (box30654_1_gram31_right.bind (run row30654Orientation.signs 10 0xa4b9b3a963a8a3b6b4a663b863a864a7ba86b876)) = box30654_1_gram35_run0 := by decide +kernel

private theorem box30654_1_gram35_run : box30654_1_gram31_right.bind (run row30654Orientation.signs 10 0xa4b9b3a963a8a3b6b4a663b863a864a7ba86b876) = box30654_1_gram35_run0 :=
  box30654_1_gram35_run0_eq

private def box30654_1_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram35_run0 0 0 6 7 (74007615705495) false).map Grid.toRows)
private def box30654_1_gram35_left : Option (Grid 12) := box30654_1_gram35_leftRows.map Grid.ofRows
private theorem box30654_1_gram35_left_eq : splitChild? row30654Orientation.signs box30654_1_gram35_run0 0 0 6 7 (74007615705495) false = box30654_1_gram35_left := by decide +kernel

private def box30654_1_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram35_run0 0 0 6 7 (74007615705495) true).map Grid.toRows)
private def box30654_1_gram35_right : Option (Grid 12) := box30654_1_gram35_rightRows.map Grid.ofRows
private theorem box30654_1_gram35_right_eq : splitChild? row30654Orientation.signs box30654_1_gram35_run0 0 0 6 7 (74007615705495) true = box30654_1_gram35_right := by decide +kernel

private def box30654_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram35_left.bind (run row30654Orientation.signs 23 0x8042405180b350b3b06250418476607354a2708263b864a742a75287a2b6b5a6ba86a78675867386b876b2768276))).map Grid.toRows)
private def box30654_1_gram36_run0 : Option (Grid 12) := box30654_1_gram36_run0Rows.map Grid.ofRows
private theorem box30654_1_gram36_run0_eq : (box30654_1_gram35_left.bind (run row30654Orientation.signs 23 0x8042405180b350b3b06250418476607354a2708263b864a742a75287a2b6b5a6ba86a78675867386b876b2768276)) = box30654_1_gram36_run0 := by decide +kernel

private theorem box30654_1_gram36_run : box30654_1_gram35_left.bind (run row30654Orientation.signs 23 0x8042405180b350b3b06250418476607354a2708263b864a742a75287a2b6b5a6ba86a78675867386b876b2768276) = box30654_1_gram36_run0 :=
  box30654_1_gram36_run0_eq

def box30654_1_gram36 : Tree 12 := .close 23 0x8042405180b350b3b06250418476607354a2708263b864a742a75287a2b6b5a6ba86a78675867386b876b2768276
private theorem box30654_1_gram36_checked : box30654_1_gram36.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram35_left = true :=
  Tree.checkToFrom_close_eq box30654_1_gram36_run (by decide +kernel)

private def box30654_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram35_right.bind (run row30654Orientation.signs 23 0x806280426042405180b350b3b0628476607354a2708263b842b764a75287a2b6b5a6a78675867386b876b2768276))).map Grid.toRows)
private def box30654_1_gram37_run0 : Option (Grid 12) := box30654_1_gram37_run0Rows.map Grid.ofRows
private theorem box30654_1_gram37_run0_eq : (box30654_1_gram35_right.bind (run row30654Orientation.signs 23 0x806280426042405180b350b3b0628476607354a2708263b842b764a75287a2b6b5a6a78675867386b876b2768276)) = box30654_1_gram37_run0 := by decide +kernel

private theorem box30654_1_gram37_run : box30654_1_gram35_right.bind (run row30654Orientation.signs 23 0x806280426042405180b350b3b0628476607354a2708263b842b764a75287a2b6b5a6a78675867386b876b2768276) = box30654_1_gram37_run0 :=
  box30654_1_gram37_run0_eq

def box30654_1_gram37 : Tree 12 := .close 23 0x806280426042405180b350b3b0628476607354a2708263b842b764a75287a2b6b5a6a78675867386b876b2768276
private theorem box30654_1_gram37_checked : box30654_1_gram37.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram35_right = true :=
  Tree.checkToFrom_close_eq box30654_1_gram37_run (by decide +kernel)

def box30654_1_gram35 : Tree 12 := .split 10 0xa4b9b3a963a8a3b6b4a663b863a864a7ba86b876 6 7 (74007615705495) box30654_1_gram36 box30654_1_gram37
private theorem box30654_1_gram35_checked : box30654_1_gram35.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram31_right = true :=
  Tree.checkToFrom_split_eq box30654_1_gram35_run box30654_1_gram35_left_eq box30654_1_gram35_right_eq box30654_1_gram36_checked box30654_1_gram37_checked

def box30654_1_gram31 : Tree 12 := .split 4 0x64b782b675a6a786 6 8 (-74007615705497) box30654_1_gram32 box30654_1_gram35
private theorem box30654_1_gram31_checked : box30654_1_gram31.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram23_right = true :=
  Tree.checkToFrom_split_eq box30654_1_gram31_run box30654_1_gram31_left_eq box30654_1_gram31_right_eq box30654_1_gram32_checked box30654_1_gram35_checked

def box30654_1_gram23 : Tree 12 := .split 2 0xba72b276 6 8 (-85872992000668) box30654_1_gram24 box30654_1_gram31
private theorem box30654_1_gram23_checked : box30654_1_gram23.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram22_left = true :=
  Tree.checkToFrom_split_eq box30654_1_gram23_run box30654_1_gram23_left_eq box30654_1_gram23_right_eq box30654_1_gram24_checked box30654_1_gram31_checked

private def box30654_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram22_right.bind (run row30654Orientation.signs 6 0x64b7ba72b46264b764a7b276))).map Grid.toRows)
private def box30654_1_gram38_run0 : Option (Grid 12) := box30654_1_gram38_run0Rows.map Grid.ofRows
private theorem box30654_1_gram38_run0_eq : (box30654_1_gram22_right.bind (run row30654Orientation.signs 6 0x64b7ba72b46264b764a7b276)) = box30654_1_gram38_run0 := by decide +kernel

private theorem box30654_1_gram38_run : box30654_1_gram22_right.bind (run row30654Orientation.signs 6 0x64b7ba72b46264b764a7b276) = box30654_1_gram38_run0 :=
  box30654_1_gram38_run0_eq

private def box30654_1_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram38_run0 0 0 6 8 (-85872992000668) false).map Grid.toRows)
private def box30654_1_gram38_left : Option (Grid 12) := box30654_1_gram38_leftRows.map Grid.ofRows
private theorem box30654_1_gram38_left_eq : splitChild? row30654Orientation.signs box30654_1_gram38_run0 0 0 6 8 (-85872992000668) false = box30654_1_gram38_left := by decide +kernel

private def box30654_1_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram38_run0 0 0 6 8 (-85872992000668) true).map Grid.toRows)
private def box30654_1_gram38_right : Option (Grid 12) := box30654_1_gram38_rightRows.map Grid.ofRows
private theorem box30654_1_gram38_right_eq : splitChild? row30654Orientation.signs box30654_1_gram38_run0 0 0 6 8 (-85872992000668) true = box30654_1_gram38_right := by decide +kernel

private def box30654_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram38_left.bind (run row30654Orientation.signs 8 0x213032b663a853a8a36563b863a8a586))).map Grid.toRows)
private def box30654_1_gram39_run0 : Option (Grid 12) := box30654_1_gram39_run0Rows.map Grid.ofRows
private theorem box30654_1_gram39_run0_eq : (box30654_1_gram38_left.bind (run row30654Orientation.signs 8 0x213032b663a853a8a36563b863a8a586)) = box30654_1_gram39_run0 := by decide +kernel

private theorem box30654_1_gram39_run : box30654_1_gram38_left.bind (run row30654Orientation.signs 8 0x213032b663a853a8a36563b863a8a586) = box30654_1_gram39_run0 :=
  box30654_1_gram39_run0_eq

private def box30654_1_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram39_run0 0 0 6 7 (97738368295837) false).map Grid.toRows)
private def box30654_1_gram39_left : Option (Grid 12) := box30654_1_gram39_leftRows.map Grid.ofRows
private theorem box30654_1_gram39_left_eq : splitChild? row30654Orientation.signs box30654_1_gram39_run0 0 0 6 7 (97738368295837) false = box30654_1_gram39_left := by decide +kernel

private def box30654_1_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram39_run0 0 0 6 7 (97738368295837) true).map Grid.toRows)
private def box30654_1_gram39_right : Option (Grid 12) := box30654_1_gram39_rightRows.map Grid.ofRows
private theorem box30654_1_gram39_right_eq : splitChild? row30654Orientation.signs box30654_1_gram39_run0 0 0 6 7 (97738368295837) true = box30654_1_gram39_right := by decide +kernel

private def box30654_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram39_left.bind (run row30654Orientation.signs 9 0xb476a4b9b3a964b742b7a2b6ba76b476b276))).map Grid.toRows)
private def box30654_1_gram40_run0 : Option (Grid 12) := box30654_1_gram40_run0Rows.map Grid.ofRows
private theorem box30654_1_gram40_run0_eq : (box30654_1_gram39_left.bind (run row30654Orientation.signs 9 0xb476a4b9b3a964b742b7a2b6ba76b476b276)) = box30654_1_gram40_run0 := by decide +kernel

private theorem box30654_1_gram40_run : box30654_1_gram39_left.bind (run row30654Orientation.signs 9 0xb476a4b9b3a964b742b7a2b6ba76b476b276) = box30654_1_gram40_run0 :=
  box30654_1_gram40_run0_eq

private def box30654_1_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram40_run0 0 0 6 8 (-97738368295839) false).map Grid.toRows)
private def box30654_1_gram40_left : Option (Grid 12) := box30654_1_gram40_leftRows.map Grid.ofRows
private theorem box30654_1_gram40_left_eq : splitChild? row30654Orientation.signs box30654_1_gram40_run0 0 0 6 8 (-97738368295839) false = box30654_1_gram40_left := by decide +kernel

private def box30654_1_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram40_run0 0 0 6 8 (-97738368295839) true).map Grid.toRows)
private def box30654_1_gram40_right : Option (Grid 12) := box30654_1_gram40_rightRows.map Grid.ofRows
private theorem box30654_1_gram40_right_eq : splitChild? row30654Orientation.signs box30654_1_gram40_run0 0 0 6 8 (-97738368295839) true = box30654_1_gram40_right := by decide +kernel

private def box30654_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram40_left.bind (run row30654Orientation.signs 13 0xa421213032b631b5a175a165b174715453a8b5a675a654a6a586))).map Grid.toRows)
private def box30654_1_gram41_run0 : Option (Grid 12) := box30654_1_gram41_run0Rows.map Grid.ofRows
private theorem box30654_1_gram41_run0_eq : (box30654_1_gram40_left.bind (run row30654Orientation.signs 13 0xa421213032b631b5a175a165b174715453a8b5a675a654a6a586)) = box30654_1_gram41_run0 := by decide +kernel

private theorem box30654_1_gram41_run : box30654_1_gram40_left.bind (run row30654Orientation.signs 13 0xa421213032b631b5a175a165b174715453a8b5a675a654a6a586) = box30654_1_gram41_run0 :=
  box30654_1_gram41_run0_eq

def box30654_1_gram41 : Tree 12 := .close 13 0xa421213032b631b5a175a165b174715453a8b5a675a654a6a586
private theorem box30654_1_gram41_checked : box30654_1_gram41.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram40_left = true :=
  Tree.checkToFrom_close_eq box30654_1_gram41_run (by decide +kernel)

private def box30654_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram40_right.bind (run row30654Orientation.signs 32 0x61747164614376a264a271a261a2a762a152a142a24152412130312032b6438652868476827631b5a175a165b174715463b853b863a853a864a782b6b5a675a654a6a786a5867586b876))).map Grid.toRows)
private def box30654_1_gram42_run0 : Option (Grid 12) := box30654_1_gram42_run0Rows.map Grid.ofRows
private theorem box30654_1_gram42_run0_eq : (box30654_1_gram40_right.bind (run row30654Orientation.signs 32 0x61747164614376a264a271a261a2a762a152a142a24152412130312032b6438652868476827631b5a175a165b174715463b853b863a853a864a782b6b5a675a654a6a786a5867586b876)) = box30654_1_gram42_run0 := by decide +kernel

private def box30654_1_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram42_run0.bind (run row30654Orientation.signs 5 0x61747164614376a264a2))).map Grid.toRows)
private def box30654_1_gram42_run32 : Option (Grid 12) := box30654_1_gram42_run32Rows.map Grid.ofRows
private theorem box30654_1_gram42_run32_eq : (box30654_1_gram42_run0.bind (run row30654Orientation.signs 5 0x61747164614376a264a2)) = box30654_1_gram42_run32 := by decide +kernel

private theorem box30654_1_gram42_run : box30654_1_gram40_right.bind (run row30654Orientation.signs 37 0x61747164614376a264a271a261a2a762a152a142a24152412130312032b6438652868476827631b5a175a165b174715463b853b863a853a864a782b6b5a675a654a6a786a5867586b876) = box30654_1_gram42_run32 :=
  run_from_eq row30654Orientation.signs 32 5 0x61747164614376a264a271a261a2a762a152a142a24152412130312032b6438652868476827631b5a175a165b174715463b853b863a853a864a782b6b5a675a654a6a786a5867586b876 box30654_1_gram42_run0_eq (box30654_1_gram42_run32_eq)

def box30654_1_gram42 : Tree 12 := .close 37 0x61747164614376a264a271a261a2a762a152a142a24152412130312032b6438652868476827631b5a175a165b174715463b853b863a853a864a782b6b5a675a654a6a786a5867586b876
private theorem box30654_1_gram42_checked : box30654_1_gram42.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram40_right = true :=
  Tree.checkToFrom_close_eq box30654_1_gram42_run (by decide +kernel)

def box30654_1_gram40 : Tree 12 := .split 9 0xb476a4b9b3a964b742b7a2b6ba76b476b276 6 8 (-97738368295839) box30654_1_gram41 box30654_1_gram42
private theorem box30654_1_gram40_checked : box30654_1_gram40.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram39_left = true :=
  Tree.checkToFrom_split_eq box30654_1_gram40_run box30654_1_gram40_left_eq box30654_1_gram40_right_eq box30654_1_gram41_checked box30654_1_gram42_checked

private def box30654_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram39_right.bind (run row30654Orientation.signs 20 0x5341312054a621a4a165614321303120a4b964b742b764a74387a2b632b67386ba76b4768476b276))).map Grid.toRows)
private def box30654_1_gram43_run0 : Option (Grid 12) := box30654_1_gram43_run0Rows.map Grid.ofRows
private theorem box30654_1_gram43_run0_eq : (box30654_1_gram39_right.bind (run row30654Orientation.signs 20 0x5341312054a621a4a165614321303120a4b964b742b764a74387a2b632b67386ba76b4768476b276)) = box30654_1_gram43_run0 := by decide +kernel

private theorem box30654_1_gram43_run : box30654_1_gram39_right.bind (run row30654Orientation.signs 20 0x5341312054a621a4a165614321303120a4b964b742b764a74387a2b632b67386ba76b4768476b276) = box30654_1_gram43_run0 :=
  box30654_1_gram43_run0_eq

def box30654_1_gram43 : Tree 12 := .close 20 0x5341312054a621a4a165614321303120a4b964b742b764a74387a2b632b67386ba76b4768476b276
private theorem box30654_1_gram43_checked : box30654_1_gram43.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram39_right = true :=
  Tree.checkToFrom_close_eq box30654_1_gram43_run (by decide +kernel)

def box30654_1_gram39 : Tree 12 := .split 8 0x213032b663a853a8a36563b863a8a586 6 7 (97738368295837) box30654_1_gram40 box30654_1_gram43
private theorem box30654_1_gram39_checked : box30654_1_gram39.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram38_left = true :=
  Tree.checkToFrom_split_eq box30654_1_gram39_run box30654_1_gram39_left_eq box30654_1_gram39_right_eq box30654_1_gram40_checked box30654_1_gram43_checked

private def box30654_1_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram38_right.bind (run row30654Orientation.signs 2 0x82b6a586))).map Grid.toRows)
private def box30654_1_gram44_run0 : Option (Grid 12) := box30654_1_gram44_run0Rows.map Grid.ofRows
private theorem box30654_1_gram44_run0_eq : (box30654_1_gram38_right.bind (run row30654Orientation.signs 2 0x82b6a586)) = box30654_1_gram44_run0 := by decide +kernel

private theorem box30654_1_gram44_run : box30654_1_gram38_right.bind (run row30654Orientation.signs 2 0x82b6a586) = box30654_1_gram44_run0 :=
  box30654_1_gram44_run0_eq

private def box30654_1_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram44_run0 0 0 6 7 (97738368295837) false).map Grid.toRows)
private def box30654_1_gram44_left : Option (Grid 12) := box30654_1_gram44_leftRows.map Grid.ofRows
private theorem box30654_1_gram44_left_eq : splitChild? row30654Orientation.signs box30654_1_gram44_run0 0 0 6 7 (97738368295837) false = box30654_1_gram44_left := by decide +kernel

private def box30654_1_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram44_run0 0 0 6 7 (97738368295837) true).map Grid.toRows)
private def box30654_1_gram44_right : Option (Grid 12) := box30654_1_gram44_rightRows.map Grid.ofRows
private theorem box30654_1_gram44_right_eq : splitChild? row30654Orientation.signs box30654_1_gram44_run0 0 0 6 7 (97738368295837) true = box30654_1_gram44_right := by decide +kernel

private def box30654_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram44_left.bind (run row30654Orientation.signs 13 0xb3a963a8a3b663b863a864b742b764a775a6a786ba76b876b276))).map Grid.toRows)
private def box30654_1_gram45_run0 : Option (Grid 12) := box30654_1_gram45_run0Rows.map Grid.ofRows
private theorem box30654_1_gram45_run0_eq : (box30654_1_gram44_left.bind (run row30654Orientation.signs 13 0xb3a963a8a3b663b863a864b742b764a775a6a786ba76b876b276)) = box30654_1_gram45_run0 := by decide +kernel

private theorem box30654_1_gram45_run : box30654_1_gram44_left.bind (run row30654Orientation.signs 13 0xb3a963a8a3b663b863a864b742b764a775a6a786ba76b876b276) = box30654_1_gram45_run0 :=
  box30654_1_gram45_run0_eq

private def box30654_1_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram45_run0 0 0 6 8 (-74007615705497) false).map Grid.toRows)
private def box30654_1_gram45_left : Option (Grid 12) := box30654_1_gram45_leftRows.map Grid.ofRows
private theorem box30654_1_gram45_left_eq : splitChild? row30654Orientation.signs box30654_1_gram45_run0 0 0 6 8 (-74007615705497) false = box30654_1_gram45_left := by decide +kernel

private def box30654_1_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram45_run0 0 0 6 8 (-74007615705497) true).map Grid.toRows)
private def box30654_1_gram45_right : Option (Grid 12) := box30654_1_gram45_rightRows.map Grid.ofRows
private theorem box30654_1_gram45_right_eq : splitChild? row30654Orientation.signs box30654_1_gram45_run0 0 0 6 8 (-74007615705497) true = box30654_1_gram45_right := by decide +kernel

private def box30654_1_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram45_left.bind (run row30654Orientation.signs 17 0x3210317571a421a432b67386a175a1657154a4b963b863a8a2b654a6a786a5867586))).map Grid.toRows)
private def box30654_1_gram46_run0 : Option (Grid 12) := box30654_1_gram46_run0Rows.map Grid.ofRows
private theorem box30654_1_gram46_run0_eq : (box30654_1_gram45_left.bind (run row30654Orientation.signs 17 0x3210317571a421a432b67386a175a1657154a4b963b863a8a2b654a6a786a5867586)) = box30654_1_gram46_run0 := by decide +kernel

private theorem box30654_1_gram46_run : box30654_1_gram45_left.bind (run row30654Orientation.signs 17 0x3210317571a421a432b67386a175a1657154a4b963b863a8a2b654a6a786a5867586) = box30654_1_gram46_run0 :=
  box30654_1_gram46_run0_eq

def box30654_1_gram46 : Tree 12 := .close 17 0x3210317571a421a432b67386a175a1657154a4b963b863a8a2b654a6a786a5867586
private theorem box30654_1_gram46_checked : box30654_1_gram46.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram45_left = true :=
  Tree.checkToFrom_close_eq box30654_1_gram46_run (by decide +kernel)

private def box30654_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram45_right.bind (run row30654Orientation.signs 22 0x80424051847680b350b354a2b082b07280327032a4b9b3a932b8a3b6a2b682b6b5a6ba8673865286b8768276))).map Grid.toRows)
private def box30654_1_gram47_run0 : Option (Grid 12) := box30654_1_gram47_run0Rows.map Grid.ofRows
private theorem box30654_1_gram47_run0_eq : (box30654_1_gram45_right.bind (run row30654Orientation.signs 22 0x80424051847680b350b354a2b082b07280327032a4b9b3a932b8a3b6a2b682b6b5a6ba8673865286b8768276)) = box30654_1_gram47_run0 := by decide +kernel

private theorem box30654_1_gram47_run : box30654_1_gram45_right.bind (run row30654Orientation.signs 22 0x80424051847680b350b354a2b082b07280327032a4b9b3a932b8a3b6a2b682b6b5a6ba8673865286b8768276) = box30654_1_gram47_run0 :=
  box30654_1_gram47_run0_eq

def box30654_1_gram47 : Tree 12 := .close 22 0x80424051847680b350b354a2b082b07280327032a4b9b3a932b8a3b6a2b682b6b5a6ba8673865286b8768276
private theorem box30654_1_gram47_checked : box30654_1_gram47.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram45_right = true :=
  Tree.checkToFrom_close_eq box30654_1_gram47_run (by decide +kernel)

def box30654_1_gram45 : Tree 12 := .split 13 0xb3a963a8a3b663b863a864b742b764a775a6a786ba76b876b276 6 8 (-74007615705497) box30654_1_gram46 box30654_1_gram47
private theorem box30654_1_gram45_checked : box30654_1_gram45.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram44_left = true :=
  Tree.checkToFrom_split_eq box30654_1_gram45_run box30654_1_gram45_left_eq box30654_1_gram45_right_eq box30654_1_gram46_checked box30654_1_gram47_checked

private def box30654_1_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram44_right.bind (run row30654Orientation.signs 7 0xa4b963b863a864b742b7ba76b276))).map Grid.toRows)
private def box30654_1_gram48_run0 : Option (Grid 12) := box30654_1_gram48_run0Rows.map Grid.ofRows
private theorem box30654_1_gram48_run0_eq : (box30654_1_gram44_right.bind (run row30654Orientation.signs 7 0xa4b963b863a864b742b7ba76b276)) = box30654_1_gram48_run0 := by decide +kernel

private theorem box30654_1_gram48_run : box30654_1_gram44_right.bind (run row30654Orientation.signs 7 0xa4b963b863a864b742b7ba76b276) = box30654_1_gram48_run0 :=
  box30654_1_gram48_run0_eq

private def box30654_1_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram48_run0 0 0 6 8 (-74007615705497) false).map Grid.toRows)
private def box30654_1_gram48_left : Option (Grid 12) := box30654_1_gram48_leftRows.map Grid.ofRows
private theorem box30654_1_gram48_left_eq : splitChild? row30654Orientation.signs box30654_1_gram48_run0 0 0 6 8 (-74007615705497) false = box30654_1_gram48_left := by decide +kernel

private def box30654_1_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram48_run0 0 0 6 8 (-74007615705497) true).map Grid.toRows)
private def box30654_1_gram48_right : Option (Grid 12) := box30654_1_gram48_rightRows.map Grid.ofRows
private theorem box30654_1_gram48_right_eq : splitChild? row30654Orientation.signs box30654_1_gram48_run0 0 0 6 8 (-74007615705497) true = box30654_1_gram48_right := by decide +kernel

private def box30654_1_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram48_left.bind (run row30654Orientation.signs 23 0x3210317571a421a432b675867386a175a1657364715463b863a853a864a7a3b675a654a6ba86a786a5867586b876))).map Grid.toRows)
private def box30654_1_gram49_run0 : Option (Grid 12) := box30654_1_gram49_run0Rows.map Grid.ofRows
private theorem box30654_1_gram49_run0_eq : (box30654_1_gram48_left.bind (run row30654Orientation.signs 23 0x3210317571a421a432b675867386a175a1657364715463b863a853a864a7a3b675a654a6ba86a786a5867586b876)) = box30654_1_gram49_run0 := by decide +kernel

private theorem box30654_1_gram49_run : box30654_1_gram48_left.bind (run row30654Orientation.signs 23 0x3210317571a421a432b675867386a175a1657364715463b863a853a864a7a3b675a654a6ba86a786a5867586b876) = box30654_1_gram49_run0 :=
  box30654_1_gram49_run0_eq

def box30654_1_gram49 : Tree 12 := .close 23 0x3210317571a421a432b675867386a175a1657364715463b863a853a864a7a3b675a654a6ba86a786a5867586b876
private theorem box30654_1_gram49_checked : box30654_1_gram49.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram48_left = true :=
  Tree.checkToFrom_close_eq box30654_1_gram49_run (by decide +kernel)

private def box30654_1_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram48_right.bind (run row30654Orientation.signs 14 0x8042405154a6847680b350b3b082b072803232b864a782b6b8768276))).map Grid.toRows)
private def box30654_1_gram50_run0 : Option (Grid 12) := box30654_1_gram50_run0Rows.map Grid.ofRows
private theorem box30654_1_gram50_run0_eq : (box30654_1_gram48_right.bind (run row30654Orientation.signs 14 0x8042405154a6847680b350b3b082b072803232b864a782b6b8768276)) = box30654_1_gram50_run0 := by decide +kernel

private theorem box30654_1_gram50_run : box30654_1_gram48_right.bind (run row30654Orientation.signs 14 0x8042405154a6847680b350b3b082b072803232b864a782b6b8768276) = box30654_1_gram50_run0 :=
  box30654_1_gram50_run0_eq

def box30654_1_gram50 : Tree 12 := .close 14 0x8042405154a6847680b350b3b082b072803232b864a782b6b8768276
private theorem box30654_1_gram50_checked : box30654_1_gram50.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram48_right = true :=
  Tree.checkToFrom_close_eq box30654_1_gram50_run (by decide +kernel)

def box30654_1_gram48 : Tree 12 := .split 7 0xa4b963b863a864b742b7ba76b276 6 8 (-74007615705497) box30654_1_gram49 box30654_1_gram50
private theorem box30654_1_gram48_checked : box30654_1_gram48.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram44_right = true :=
  Tree.checkToFrom_split_eq box30654_1_gram48_run box30654_1_gram48_left_eq box30654_1_gram48_right_eq box30654_1_gram49_checked box30654_1_gram50_checked

def box30654_1_gram44 : Tree 12 := .split 2 0x82b6a586 6 7 (97738368295837) box30654_1_gram45 box30654_1_gram48
private theorem box30654_1_gram44_checked : box30654_1_gram44.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram38_right = true :=
  Tree.checkToFrom_split_eq box30654_1_gram44_run box30654_1_gram44_left_eq box30654_1_gram44_right_eq box30654_1_gram45_checked box30654_1_gram48_checked

def box30654_1_gram38 : Tree 12 := .split 6 0x64b7ba72b46264b764a7b276 6 8 (-85872992000668) box30654_1_gram39 box30654_1_gram44
private theorem box30654_1_gram38_checked : box30654_1_gram38.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram22_right = true :=
  Tree.checkToFrom_split_eq box30654_1_gram38_run box30654_1_gram38_left_eq box30654_1_gram38_right_eq box30654_1_gram39_checked box30654_1_gram44_checked

def box30654_1_gram22 : Tree 12 := .split 0 0x0 6 7 (85872992000666) box30654_1_gram23 box30654_1_gram38
private theorem box30654_1_gram22_checked : box30654_1_gram22.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram18_right = true :=
  Tree.checkToFrom_split_eq box30654_1_gram22_run box30654_1_gram22_left_eq box30654_1_gram22_right_eq box30654_1_gram23_checked box30654_1_gram38_checked

def box30654_1_gram18 : Tree 12 := .split 1 0xa586 6 7 (62142239410324) box30654_1_gram19 box30654_1_gram22
private theorem box30654_1_gram18_checked : box30654_1_gram18.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram17_left = true :=
  Tree.checkToFrom_split_eq box30654_1_gram18_run box30654_1_gram18_left_eq box30654_1_gram18_right_eq box30654_1_gram19_checked box30654_1_gram22_checked

private def box30654_1_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram17_right.bind (run row30654Orientation.signs 10 0xa36563b886a5a58686a5a58686a5ba85a5866385))).map Grid.toRows)
private def box30654_1_gram51_run0 : Option (Grid 12) := box30654_1_gram51_run0Rows.map Grid.ofRows
private theorem box30654_1_gram51_run0_eq : (box30654_1_gram17_right.bind (run row30654Orientation.signs 10 0xa36563b886a5a58686a5a58686a5ba85a5866385)) = box30654_1_gram51_run0 := by decide +kernel

private theorem box30654_1_gram51_run : box30654_1_gram17_right.bind (run row30654Orientation.signs 10 0xa36563b886a5a58686a5a58686a5ba85a5866385) = box30654_1_gram51_run0 :=
  box30654_1_gram51_run0_eq

private def box30654_1_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram51_run0 0 0 6 7 (62142239410324) false).map Grid.toRows)
private def box30654_1_gram51_left : Option (Grid 12) := box30654_1_gram51_leftRows.map Grid.ofRows
private theorem box30654_1_gram51_left_eq : splitChild? row30654Orientation.signs box30654_1_gram51_run0 0 0 6 7 (62142239410324) false = box30654_1_gram51_left := by decide +kernel

private def box30654_1_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram51_run0 0 0 6 7 (62142239410324) true).map Grid.toRows)
private def box30654_1_gram51_right : Option (Grid 12) := box30654_1_gram51_rightRows.map Grid.ofRows
private theorem box30654_1_gram51_right_eq : splitChild? row30654Orientation.signs box30654_1_gram51_run0 0 0 6 7 (62142239410324) true = box30654_1_gram51_right := by decide +kernel

private def box30654_1_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram51_left.bind (run row30654Orientation.signs 25 0x54212130312032b53175715454a2a4b9b3a953b8b4a742a75287a2b6b5a6ba86a786a58675867386b87676b282b675a6b276))).map Grid.toRows)
private def box30654_1_gram52_run0 : Option (Grid 12) := box30654_1_gram52_run0Rows.map Grid.ofRows
private theorem box30654_1_gram52_run0_eq : (box30654_1_gram51_left.bind (run row30654Orientation.signs 25 0x54212130312032b53175715454a2a4b9b3a953b8b4a742a75287a2b6b5a6ba86a786a58675867386b87676b282b675a6b276)) = box30654_1_gram52_run0 := by decide +kernel

private theorem box30654_1_gram52_run : box30654_1_gram51_left.bind (run row30654Orientation.signs 25 0x54212130312032b53175715454a2a4b9b3a953b8b4a742a75287a2b6b5a6ba86a786a58675867386b87676b282b675a6b276) = box30654_1_gram52_run0 :=
  box30654_1_gram52_run0_eq

def box30654_1_gram52 : Tree 12 := .close 25 0x54212130312032b53175715454a2a4b9b3a953b8b4a742a75287a2b6b5a6ba86a786a58675867386b87676b282b675a6b276
private theorem box30654_1_gram52_checked : box30654_1_gram52.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram51_left = true :=
  Tree.checkToFrom_close_eq box30654_1_gram52_run (by decide +kernel)

private def box30654_1_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram51_right.bind (run row30654Orientation.signs 27 0x63b886a5a4b9b3a9a58686a5ba86a58686a575a6b4a6a786a58686a5a58686a5a4b9b4a6ba86a58686a564b7b4a764a782b6a586b276))).map Grid.toRows)
private def box30654_1_gram53_run0 : Option (Grid 12) := box30654_1_gram53_run0Rows.map Grid.ofRows
private theorem box30654_1_gram53_run0_eq : (box30654_1_gram51_right.bind (run row30654Orientation.signs 27 0x63b886a5a4b9b3a9a58686a5ba86a58686a575a6b4a6a786a58686a5a58686a5a4b9b4a6ba86a58686a564b7b4a764a782b6a586b276)) = box30654_1_gram53_run0 := by decide +kernel

private theorem box30654_1_gram53_run : box30654_1_gram51_right.bind (run row30654Orientation.signs 27 0x63b886a5a4b9b3a9a58686a5ba86a58686a575a6b4a6a786a58686a5a58686a5a4b9b4a6ba86a58686a564b7b4a764a782b6a586b276) = box30654_1_gram53_run0 :=
  box30654_1_gram53_run0_eq

private def box30654_1_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram53_run0 0 0 6 7 (85872992000666) false).map Grid.toRows)
private def box30654_1_gram53_left : Option (Grid 12) := box30654_1_gram53_leftRows.map Grid.ofRows
private theorem box30654_1_gram53_left_eq : splitChild? row30654Orientation.signs box30654_1_gram53_run0 0 0 6 7 (85872992000666) false = box30654_1_gram53_left := by decide +kernel

private def box30654_1_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram53_run0 0 0 6 7 (85872992000666) true).map Grid.toRows)
private def box30654_1_gram53_right : Option (Grid 12) := box30654_1_gram53_rightRows.map Grid.ofRows
private theorem box30654_1_gram53_right_eq : splitChild? row30654Orientation.signs box30654_1_gram53_run0 0 0 6 7 (85872992000666) true = box30654_1_gram53_right := by decide +kernel

private def box30654_1_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram53_left.bind (run row30654Orientation.signs 24 0x21a5a17471a2a152a1424251213032b5a1853175715454a253b842a75287a2b6b5a6ba86a78675867386b876b2768276))).map Grid.toRows)
private def box30654_1_gram54_run0 : Option (Grid 12) := box30654_1_gram54_run0Rows.map Grid.ofRows
private theorem box30654_1_gram54_run0_eq : (box30654_1_gram53_left.bind (run row30654Orientation.signs 24 0x21a5a17471a2a152a1424251213032b5a1853175715454a253b842a75287a2b6b5a6ba86a78675867386b876b2768276)) = box30654_1_gram54_run0 := by decide +kernel

private theorem box30654_1_gram54_run : box30654_1_gram53_left.bind (run row30654Orientation.signs 24 0x21a5a17471a2a152a1424251213032b5a1853175715454a253b842a75287a2b6b5a6ba86a78675867386b876b2768276) = box30654_1_gram54_run0 :=
  box30654_1_gram54_run0_eq

def box30654_1_gram54 : Tree 12 := .close 24 0x21a5a17471a2a152a1424251213032b5a1853175715454a253b842a75287a2b6b5a6ba86a78675867386b876b2768276
private theorem box30654_1_gram54_checked : box30654_1_gram54.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram53_left = true :=
  Tree.checkToFrom_close_eq box30654_1_gram54_run (by decide +kernel)

private def box30654_1_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram53_right.bind (run row30654Orientation.signs 20 0xa2412130312032b5a1753175715454a253b842b7a2b652b6b5a6ba86758673865286b876b2768276))).map Grid.toRows)
private def box30654_1_gram55_run0 : Option (Grid 12) := box30654_1_gram55_run0Rows.map Grid.ofRows
private theorem box30654_1_gram55_run0_eq : (box30654_1_gram53_right.bind (run row30654Orientation.signs 20 0xa2412130312032b5a1753175715454a253b842b7a2b652b6b5a6ba86758673865286b876b2768276)) = box30654_1_gram55_run0 := by decide +kernel

private theorem box30654_1_gram55_run : box30654_1_gram53_right.bind (run row30654Orientation.signs 20 0xa2412130312032b5a1753175715454a253b842b7a2b652b6b5a6ba86758673865286b876b2768276) = box30654_1_gram55_run0 :=
  box30654_1_gram55_run0_eq

def box30654_1_gram55 : Tree 12 := .close 20 0xa2412130312032b5a1753175715454a253b842b7a2b652b6b5a6ba86758673865286b876b2768276
private theorem box30654_1_gram55_checked : box30654_1_gram55.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram53_right = true :=
  Tree.checkToFrom_close_eq box30654_1_gram55_run (by decide +kernel)

def box30654_1_gram53 : Tree 12 := .split 27 0x63b886a5a4b9b3a9a58686a5ba86a58686a575a6b4a6a786a58686a5a58686a5a4b9b4a6ba86a58686a564b7b4a764a782b6a586b276 6 7 (85872992000666) box30654_1_gram54 box30654_1_gram55
private theorem box30654_1_gram53_checked : box30654_1_gram53.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram51_right = true :=
  Tree.checkToFrom_split_eq box30654_1_gram53_run box30654_1_gram53_left_eq box30654_1_gram53_right_eq box30654_1_gram54_checked box30654_1_gram55_checked

def box30654_1_gram51 : Tree 12 := .split 10 0xa36563b886a5a58686a5a58686a5ba85a5866385 6 7 (62142239410324) box30654_1_gram52 box30654_1_gram53
private theorem box30654_1_gram51_checked : box30654_1_gram51.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram17_right = true :=
  Tree.checkToFrom_split_eq box30654_1_gram51_run box30654_1_gram51_left_eq box30654_1_gram51_right_eq box30654_1_gram52_checked box30654_1_gram53_checked

def box30654_1_gram17 : Tree 12 := .split 0 0x0 6 8 (-62142239410325) box30654_1_gram18 box30654_1_gram51
theorem box30654_1_gram17_checked : box30654_1_gram17.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box30654_1_gram17_run box30654_1_gram17_left_eq box30654_1_gram17_right_eq box30654_1_gram18_checked box30654_1_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
