module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box04.Bounds

/-! # Gram checks for row 30654 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30654_4_gram11_run : box30654_4_gram1_right.bind (run row30654Orientation.signs 0 0x0) = box30654_4_gram1_right :=
  run_from_zero row30654Orientation.signs 0 box30654_4_gram1_right

private def box30654_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram1_right 0 0 6 8 (-64837470614227) false).map Grid.toRows)
private def box30654_4_gram11_left : Option (Grid 12) := box30654_4_gram11_leftRows.map Grid.ofRows
private theorem box30654_4_gram11_left_eq : splitChild? row30654Orientation.signs box30654_4_gram1_right 0 0 6 8 (-64837470614227) false = box30654_4_gram11_left := by decide +kernel

private def box30654_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram1_right 0 0 6 8 (-64837470614227) true).map Grid.toRows)
private def box30654_4_gram11_right : Option (Grid 12) := box30654_4_gram11_rightRows.map Grid.ofRows
private theorem box30654_4_gram11_right_eq : splitChild? row30654Orientation.signs box30654_4_gram1_right 0 0 6 8 (-64837470614227) true = box30654_4_gram11_right := by decide +kernel

private def box30654_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram11_left.bind (run row30654Orientation.signs 3 0xba8563b8a586))).map Grid.toRows)
private def box30654_4_gram12_run0 : Option (Grid 12) := box30654_4_gram12_run0Rows.map Grid.ofRows
private theorem box30654_4_gram12_run0_eq : (box30654_4_gram11_left.bind (run row30654Orientation.signs 3 0xba8563b8a586)) = box30654_4_gram12_run0 := by decide +kernel

private theorem box30654_4_gram12_run : box30654_4_gram11_left.bind (run row30654Orientation.signs 3 0xba8563b8a586) = box30654_4_gram12_run0 :=
  box30654_4_gram12_run0_eq

private def box30654_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram12_run0 0 0 6 7 (64837470614226) false).map Grid.toRows)
private def box30654_4_gram12_left : Option (Grid 12) := box30654_4_gram12_leftRows.map Grid.ofRows
private theorem box30654_4_gram12_left_eq : splitChild? row30654Orientation.signs box30654_4_gram12_run0 0 0 6 7 (64837470614226) false = box30654_4_gram12_left := by decide +kernel

private def box30654_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram12_run0 0 0 6 7 (64837470614226) true).map Grid.toRows)
private def box30654_4_gram12_right : Option (Grid 12) := box30654_4_gram12_rightRows.map Grid.ofRows
private theorem box30654_4_gram12_right_eq : splitChild? row30654Orientation.signs box30654_4_gram12_run0 0 0 6 7 (64837470614226) true = box30654_4_gram12_right := by decide +kernel

private def box30654_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram12_left.bind (run row30654Orientation.signs 32 0x82b6b5a6b276527676b2b27676b2b3a953b8ba76b876b27676b2b27676b2b27676b275a6b27676b2b46263a864a7a3b6ba76b27676b263a8b27676b2ba72b2766472))).map Grid.toRows)
private def box30654_4_gram13_run0 : Option (Grid 12) := box30654_4_gram13_run0Rows.map Grid.ofRows
private theorem box30654_4_gram13_run0_eq : (box30654_4_gram12_left.bind (run row30654Orientation.signs 32 0x82b6b5a6b276527676b2b27676b2b3a953b8ba76b876b27676b2b27676b2b27676b275a6b27676b2b46263a864a7a3b6ba76b27676b263a8b27676b2ba72b2766472)) = box30654_4_gram13_run0 := by decide +kernel

private def box30654_4_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram13_run0.bind (run row30654Orientation.signs 1 0x82b6))).map Grid.toRows)
private def box30654_4_gram13_run32 : Option (Grid 12) := box30654_4_gram13_run32Rows.map Grid.ofRows
private theorem box30654_4_gram13_run32_eq : (box30654_4_gram13_run0.bind (run row30654Orientation.signs 1 0x82b6)) = box30654_4_gram13_run32 := by decide +kernel

private theorem box30654_4_gram13_run : box30654_4_gram12_left.bind (run row30654Orientation.signs 33 0x82b6b5a6b276527676b2b27676b2b3a953b8ba76b876b27676b2b27676b2b27676b275a6b27676b2b46263a864a7a3b6ba76b27676b263a8b27676b2ba72b2766472) = box30654_4_gram13_run32 :=
  run_from_eq row30654Orientation.signs 32 1 0x82b6b5a6b276527676b2b27676b2b3a953b8ba76b876b27676b2b27676b2b27676b275a6b27676b2b46263a864a7a3b6ba76b27676b263a8b27676b2ba72b2766472 box30654_4_gram13_run0_eq (box30654_4_gram13_run32_eq)

private def box30654_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram13_run32 0 0 6 8 (-88303735957386) false).map Grid.toRows)
private def box30654_4_gram13_left : Option (Grid 12) := box30654_4_gram13_leftRows.map Grid.ofRows
private theorem box30654_4_gram13_left_eq : splitChild? row30654Orientation.signs box30654_4_gram13_run32 0 0 6 8 (-88303735957386) false = box30654_4_gram13_left := by decide +kernel

private def box30654_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram13_run32 0 0 6 8 (-88303735957386) true).map Grid.toRows)
private def box30654_4_gram13_right : Option (Grid 12) := box30654_4_gram13_rightRows.map Grid.ofRows
private theorem box30654_4_gram13_right_eq : splitChild? row30654Orientation.signs box30654_4_gram13_run32 0 0 6 8 (-88303735957386) true = box30654_4_gram13_right := by decide +kernel

private def box30654_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram13_left.bind (run row30654Orientation.signs 22 0x80424051504154a6847680b350b3b082b0728032a4b932b6b5a6b876827632b563b863a853a864a7a786a586))).map Grid.toRows)
private def box30654_4_gram14_run0 : Option (Grid 12) := box30654_4_gram14_run0Rows.map Grid.ofRows
private theorem box30654_4_gram14_run0_eq : (box30654_4_gram13_left.bind (run row30654Orientation.signs 22 0x80424051504154a6847680b350b3b082b0728032a4b932b6b5a6b876827632b563b863a853a864a7a786a586)) = box30654_4_gram14_run0 := by decide +kernel

private theorem box30654_4_gram14_run : box30654_4_gram13_left.bind (run row30654Orientation.signs 22 0x80424051504154a6847680b350b3b082b0728032a4b932b6b5a6b876827632b563b863a853a864a7a786a586) = box30654_4_gram14_run0 :=
  box30654_4_gram14_run0_eq

def box30654_4_gram14 : Tree 12 := .close 22 0x80424051504154a6847680b350b3b082b0728032a4b932b6b5a6b876827632b563b863a853a864a7a786a586
private theorem box30654_4_gram14_checked : box30654_4_gram14.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box30654_4_gram14_run (by decide +kernel)

private def box30654_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram13_right.bind (run row30654Orientation.signs 32 0x607470637082408280726072706260427032405163b864a77386827632b580b350b376b254a2b082b07280327032a4b9b3a963b853b832b842a75287a2b6ba86a786a58675867386ba76b8768476b276827632b576b2))).map Grid.toRows)
private def box30654_4_gram15_run0 : Option (Grid 12) := box30654_4_gram15_run0Rows.map Grid.ofRows
private theorem box30654_4_gram15_run0_eq : (box30654_4_gram13_right.bind (run row30654Orientation.signs 32 0x607470637082408280726072706260427032405163b864a77386827632b580b350b376b254a2b082b07280327032a4b9b3a963b853b832b842a75287a2b6ba86a786a58675867386ba76b8768476b276827632b576b2)) = box30654_4_gram15_run0 := by decide +kernel

private def box30654_4_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram15_run0.bind (run row30654Orientation.signs 11 0x607470637082408280726072706260427032405163b8))).map Grid.toRows)
private def box30654_4_gram15_run32 : Option (Grid 12) := box30654_4_gram15_run32Rows.map Grid.ofRows
private theorem box30654_4_gram15_run32_eq : (box30654_4_gram15_run0.bind (run row30654Orientation.signs 11 0x607470637082408280726072706260427032405163b8)) = box30654_4_gram15_run32 := by decide +kernel

private theorem box30654_4_gram15_run : box30654_4_gram13_right.bind (run row30654Orientation.signs 43 0x607470637082408280726072706260427032405163b864a77386827632b580b350b376b254a2b082b07280327032a4b9b3a963b853b832b842a75287a2b6ba86a786a58675867386ba76b8768476b276827632b576b2) = box30654_4_gram15_run32 :=
  run_from_eq row30654Orientation.signs 32 11 0x607470637082408280726072706260427032405163b864a77386827632b580b350b376b254a2b082b07280327032a4b9b3a963b853b832b842a75287a2b6ba86a786a58675867386ba76b8768476b276827632b576b2 box30654_4_gram15_run0_eq (box30654_4_gram15_run32_eq)

def box30654_4_gram15 : Tree 12 := .close 43 0x607470637082408280726072706260427032405163b864a77386827632b580b350b376b254a2b082b07280327032a4b9b3a963b853b832b842a75287a2b6ba86a786a58675867386ba76b8768476b276827632b576b2
private theorem box30654_4_gram15_checked : box30654_4_gram15.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box30654_4_gram15_run (by decide +kernel)

def box30654_4_gram13 : Tree 12 := .split 33 0x82b6b5a6b276527676b2b27676b2b3a953b8ba76b876b27676b2b27676b2b27676b275a6b27676b2b46263a864a7a3b6ba76b27676b263a8b27676b2ba72b2766472 6 8 (-88303735957386) box30654_4_gram14 box30654_4_gram15
private theorem box30654_4_gram13_checked : box30654_4_gram13.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box30654_4_gram13_run box30654_4_gram13_left_eq box30654_4_gram13_right_eq box30654_4_gram14_checked box30654_4_gram15_checked

private theorem box30654_4_gram16_run : box30654_4_gram12_right.bind (run row30654Orientation.signs 0 0x0) = box30654_4_gram12_right :=
  run_from_zero row30654Orientation.signs 0 box30654_4_gram12_right

private def box30654_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram12_right 0 0 6 7 (88303735957384) false).map Grid.toRows)
private def box30654_4_gram16_left : Option (Grid 12) := box30654_4_gram16_leftRows.map Grid.ofRows
private theorem box30654_4_gram16_left_eq : splitChild? row30654Orientation.signs box30654_4_gram12_right 0 0 6 7 (88303735957384) false = box30654_4_gram16_left := by decide +kernel

private def box30654_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram12_right 0 0 6 7 (88303735957384) true).map Grid.toRows)
private def box30654_4_gram16_right : Option (Grid 12) := box30654_4_gram16_rightRows.map Grid.ofRows
private theorem box30654_4_gram16_right_eq : splitChild? row30654Orientation.signs box30654_4_gram12_right 0 0 6 7 (88303735957384) true = box30654_4_gram16_right := by decide +kernel

private def box30654_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram16_left.bind (run row30654Orientation.signs 3 0xba72b2766472))).map Grid.toRows)
private def box30654_4_gram17_run0 : Option (Grid 12) := box30654_4_gram17_run0Rows.map Grid.ofRows
private theorem box30654_4_gram17_run0_eq : (box30654_4_gram16_left.bind (run row30654Orientation.signs 3 0xba72b2766472)) = box30654_4_gram17_run0 := by decide +kernel

private theorem box30654_4_gram17_run : box30654_4_gram16_left.bind (run row30654Orientation.signs 3 0xba72b2766472) = box30654_4_gram17_run0 :=
  box30654_4_gram17_run0_eq

private def box30654_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram17_run0 0 0 6 8 (-88303735957386) false).map Grid.toRows)
private def box30654_4_gram17_left : Option (Grid 12) := box30654_4_gram17_leftRows.map Grid.ofRows
private theorem box30654_4_gram17_left_eq : splitChild? row30654Orientation.signs box30654_4_gram17_run0 0 0 6 8 (-88303735957386) false = box30654_4_gram17_left := by decide +kernel

private def box30654_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram17_run0 0 0 6 8 (-88303735957386) true).map Grid.toRows)
private def box30654_4_gram17_right : Option (Grid 12) := box30654_4_gram17_rightRows.map Grid.ofRows
private theorem box30654_4_gram17_right_eq : splitChild? row30654Orientation.signs box30654_4_gram17_run0 0 0 6 8 (-88303735957386) true = box30654_4_gram17_right := by decide +kernel

private def box30654_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram17_left.bind (run row30654Orientation.signs 2 0x63a8a586))).map Grid.toRows)
private def box30654_4_gram18_run0 : Option (Grid 12) := box30654_4_gram18_run0Rows.map Grid.ofRows
private theorem box30654_4_gram18_run0_eq : (box30654_4_gram17_left.bind (run row30654Orientation.signs 2 0x63a8a586)) = box30654_4_gram18_run0 := by decide +kernel

private theorem box30654_4_gram18_run : box30654_4_gram17_left.bind (run row30654Orientation.signs 2 0x63a8a586) = box30654_4_gram18_run0 :=
  box30654_4_gram18_run0_eq

private def box30654_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram18_run0 0 0 6 7 (76570603285805) false).map Grid.toRows)
private def box30654_4_gram18_left : Option (Grid 12) := box30654_4_gram18_leftRows.map Grid.ofRows
private theorem box30654_4_gram18_left_eq : splitChild? row30654Orientation.signs box30654_4_gram18_run0 0 0 6 7 (76570603285805) false = box30654_4_gram18_left := by decide +kernel

private def box30654_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram18_run0 0 0 6 7 (76570603285805) true).map Grid.toRows)
private def box30654_4_gram18_right : Option (Grid 12) := box30654_4_gram18_rightRows.map Grid.ofRows
private theorem box30654_4_gram18_right_eq : splitChild? row30654Orientation.signs box30654_4_gram18_run0 0 0 6 7 (76570603285805) true = box30654_4_gram18_right := by decide +kernel

private def box30654_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram18_left.bind (run row30654Orientation.signs 6 0xa4b9a3b6b46264a775a6ba76))).map Grid.toRows)
private def box30654_4_gram19_run0 : Option (Grid 12) := box30654_4_gram19_run0Rows.map Grid.ofRows
private theorem box30654_4_gram19_run0_eq : (box30654_4_gram18_left.bind (run row30654Orientation.signs 6 0xa4b9a3b6b46264a775a6ba76)) = box30654_4_gram19_run0 := by decide +kernel

private theorem box30654_4_gram19_run : box30654_4_gram18_left.bind (run row30654Orientation.signs 6 0xa4b9a3b6b46264a775a6ba76) = box30654_4_gram19_run0 :=
  box30654_4_gram19_run0_eq

private def box30654_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram19_run0 0 0 6 8 (-100036868628965) false).map Grid.toRows)
private def box30654_4_gram19_left : Option (Grid 12) := box30654_4_gram19_leftRows.map Grid.ofRows
private theorem box30654_4_gram19_left_eq : splitChild? row30654Orientation.signs box30654_4_gram19_run0 0 0 6 8 (-100036868628965) false = box30654_4_gram19_left := by decide +kernel

private def box30654_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram19_run0 0 0 6 8 (-100036868628965) true).map Grid.toRows)
private def box30654_4_gram19_right : Option (Grid 12) := box30654_4_gram19_rightRows.map Grid.ofRows
private theorem box30654_4_gram19_right_eq : splitChild? row30654Orientation.signs box30654_4_gram19_run0 0 0 6 8 (-100036868628965) true = box30654_4_gram19_right := by decide +kernel

private def box30654_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram19_left.bind (run row30654Orientation.signs 20 0x3210317571a421a432b67386a175a1747154b3a963b863a853a854a7a2b675a6a786a5867586b876))).map Grid.toRows)
private def box30654_4_gram20_run0 : Option (Grid 12) := box30654_4_gram20_run0Rows.map Grid.ofRows
private theorem box30654_4_gram20_run0_eq : (box30654_4_gram19_left.bind (run row30654Orientation.signs 20 0x3210317571a421a432b67386a175a1747154b3a963b863a853a854a7a2b675a6a786a5867586b876)) = box30654_4_gram20_run0 := by decide +kernel

private theorem box30654_4_gram20_run : box30654_4_gram19_left.bind (run row30654Orientation.signs 20 0x3210317571a421a432b67386a175a1747154b3a963b863a853a854a7a2b675a6a786a5867586b876) = box30654_4_gram20_run0 :=
  box30654_4_gram20_run0_eq

def box30654_4_gram20 : Tree 12 := .close 20 0x3210317571a421a432b67386a175a1747154b3a963b863a853a854a7a2b675a6a786a5867586b876
private theorem box30654_4_gram20_checked : box30654_4_gram20.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram19_left = true :=
  Tree.checkToFrom_close_eq box30654_4_gram20_run (by decide +kernel)

private def box30654_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram19_right.bind (run row30654Orientation.signs 24 0x5321213031203210317571a421a442a7a2b632b673865276a175a165715463b863a853a854a775a6a786a5867586b876))).map Grid.toRows)
private def box30654_4_gram21_run0 : Option (Grid 12) := box30654_4_gram21_run0Rows.map Grid.ofRows
private theorem box30654_4_gram21_run0_eq : (box30654_4_gram19_right.bind (run row30654Orientation.signs 24 0x5321213031203210317571a421a442a7a2b632b673865276a175a165715463b863a853a854a775a6a786a5867586b876)) = box30654_4_gram21_run0 := by decide +kernel

private theorem box30654_4_gram21_run : box30654_4_gram19_right.bind (run row30654Orientation.signs 24 0x5321213031203210317571a421a442a7a2b632b673865276a175a165715463b863a853a854a775a6a786a5867586b876) = box30654_4_gram21_run0 :=
  box30654_4_gram21_run0_eq

def box30654_4_gram21 : Tree 12 := .close 24 0x5321213031203210317571a421a442a7a2b632b673865276a175a165715463b863a853a854a775a6a786a5867586b876
private theorem box30654_4_gram21_checked : box30654_4_gram21.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram19_right = true :=
  Tree.checkToFrom_close_eq box30654_4_gram21_run (by decide +kernel)

def box30654_4_gram19 : Tree 12 := .split 6 0xa4b9a3b6b46264a775a6ba76 6 8 (-100036868628965) box30654_4_gram20 box30654_4_gram21
private theorem box30654_4_gram19_checked : box30654_4_gram19.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram18_left = true :=
  Tree.checkToFrom_split_eq box30654_4_gram19_run box30654_4_gram19_left_eq box30654_4_gram19_right_eq box30654_4_gram20_checked box30654_4_gram21_checked

private def box30654_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram18_right.bind (run row30654Orientation.signs 9 0xb476a4b964b7a3b6b46264a775a6ba76b276))).map Grid.toRows)
private def box30654_4_gram22_run0 : Option (Grid 12) := box30654_4_gram22_run0Rows.map Grid.ofRows
private theorem box30654_4_gram22_run0_eq : (box30654_4_gram18_right.bind (run row30654Orientation.signs 9 0xb476a4b964b7a3b6b46264a775a6ba76b276)) = box30654_4_gram22_run0 := by decide +kernel

private theorem box30654_4_gram22_run : box30654_4_gram18_right.bind (run row30654Orientation.signs 9 0xb476a4b964b7a3b6b46264a775a6ba76b276) = box30654_4_gram22_run0 :=
  box30654_4_gram22_run0_eq

private def box30654_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram22_run0 0 0 6 8 (-100036868628965) false).map Grid.toRows)
private def box30654_4_gram22_left : Option (Grid 12) := box30654_4_gram22_leftRows.map Grid.ofRows
private theorem box30654_4_gram22_left_eq : splitChild? row30654Orientation.signs box30654_4_gram22_run0 0 0 6 8 (-100036868628965) false = box30654_4_gram22_left := by decide +kernel

private def box30654_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram22_run0 0 0 6 8 (-100036868628965) true).map Grid.toRows)
private def box30654_4_gram22_right : Option (Grid 12) := box30654_4_gram22_rightRows.map Grid.ofRows
private theorem box30654_4_gram22_right_eq : splitChild? row30654Orientation.signs box30654_4_gram22_run0 0 0 6 8 (-100036868628965) true = box30654_4_gram22_right := by decide +kernel

private def box30654_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram22_left.bind (run row30654Orientation.signs 20 0x10a5a142213032b631b5a175b174a1747154b3a963b863a853a8a2b6b5a675a654a6ba86a786a586))).map Grid.toRows)
private def box30654_4_gram23_run0 : Option (Grid 12) := box30654_4_gram23_run0Rows.map Grid.ofRows
private theorem box30654_4_gram23_run0_eq : (box30654_4_gram22_left.bind (run row30654Orientation.signs 20 0x10a5a142213032b631b5a175b174a1747154b3a963b863a853a8a2b6b5a675a654a6ba86a786a586)) = box30654_4_gram23_run0 := by decide +kernel

private theorem box30654_4_gram23_run : box30654_4_gram22_left.bind (run row30654Orientation.signs 20 0x10a5a142213032b631b5a175b174a1747154b3a963b863a853a8a2b6b5a675a654a6ba86a786a586) = box30654_4_gram23_run0 :=
  box30654_4_gram23_run0_eq

def box30654_4_gram23 : Tree 12 := .close 20 0x10a5a142213032b631b5a175b174a1747154b3a963b863a853a8a2b6b5a675a654a6ba86a786a586
private theorem box30654_4_gram23_checked : box30654_4_gram23.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box30654_4_gram23_run (by decide +kernel)

private def box30654_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram22_right.bind (run row30654Orientation.signs 19 0x3210317571a421a432b67386a175a1747154b3a963b863a853a8a2b654a6a786a5867586b876))).map Grid.toRows)
private def box30654_4_gram24_run0 : Option (Grid 12) := box30654_4_gram24_run0Rows.map Grid.ofRows
private theorem box30654_4_gram24_run0_eq : (box30654_4_gram22_right.bind (run row30654Orientation.signs 19 0x3210317571a421a432b67386a175a1747154b3a963b863a853a8a2b654a6a786a5867586b876)) = box30654_4_gram24_run0 := by decide +kernel

private theorem box30654_4_gram24_run : box30654_4_gram22_right.bind (run row30654Orientation.signs 19 0x3210317571a421a432b67386a175a1747154b3a963b863a853a8a2b654a6a786a5867586b876) = box30654_4_gram24_run0 :=
  box30654_4_gram24_run0_eq

def box30654_4_gram24 : Tree 12 := .close 19 0x3210317571a421a432b67386a175a1747154b3a963b863a853a8a2b654a6a786a5867586b876
private theorem box30654_4_gram24_checked : box30654_4_gram24.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box30654_4_gram24_run (by decide +kernel)

def box30654_4_gram22 : Tree 12 := .split 9 0xb476a4b964b7a3b6b46264a775a6ba76b276 6 8 (-100036868628965) box30654_4_gram23 box30654_4_gram24
private theorem box30654_4_gram22_checked : box30654_4_gram22.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram18_right = true :=
  Tree.checkToFrom_split_eq box30654_4_gram22_run box30654_4_gram22_left_eq box30654_4_gram22_right_eq box30654_4_gram23_checked box30654_4_gram24_checked

def box30654_4_gram18 : Tree 12 := .split 2 0x63a8a586 6 7 (76570603285805) box30654_4_gram19 box30654_4_gram22
private theorem box30654_4_gram18_checked : box30654_4_gram18.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram17_left = true :=
  Tree.checkToFrom_split_eq box30654_4_gram18_run box30654_4_gram18_left_eq box30654_4_gram18_right_eq box30654_4_gram19_checked box30654_4_gram22_checked

private def box30654_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram17_right.bind (run row30654Orientation.signs 5 0x64a782b675a6a5866385))).map Grid.toRows)
private def box30654_4_gram25_run0 : Option (Grid 12) := box30654_4_gram25_run0Rows.map Grid.ofRows
private theorem box30654_4_gram25_run0_eq : (box30654_4_gram17_right.bind (run row30654Orientation.signs 5 0x64a782b675a6a5866385)) = box30654_4_gram25_run0 := by decide +kernel

private theorem box30654_4_gram25_run : box30654_4_gram17_right.bind (run row30654Orientation.signs 5 0x64a782b675a6a5866385) = box30654_4_gram25_run0 :=
  box30654_4_gram25_run0_eq

private def box30654_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram25_run0 0 0 6 8 (-76570603285807) false).map Grid.toRows)
private def box30654_4_gram25_left : Option (Grid 12) := box30654_4_gram25_leftRows.map Grid.ofRows
private theorem box30654_4_gram25_left_eq : splitChild? row30654Orientation.signs box30654_4_gram25_run0 0 0 6 8 (-76570603285807) false = box30654_4_gram25_left := by decide +kernel

private def box30654_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram25_run0 0 0 6 8 (-76570603285807) true).map Grid.toRows)
private def box30654_4_gram25_right : Option (Grid 12) := box30654_4_gram25_rightRows.map Grid.ofRows
private theorem box30654_4_gram25_right_eq : splitChild? row30654Orientation.signs box30654_4_gram25_run0 0 0 6 8 (-76570603285807) true = box30654_4_gram25_right := by decide +kernel

private def box30654_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram25_left.bind (run row30654Orientation.signs 9 0xa4b9b3a963a853a8a3b6b4a6ba86a586b876))).map Grid.toRows)
private def box30654_4_gram26_run0 : Option (Grid 12) := box30654_4_gram26_run0Rows.map Grid.ofRows
private theorem box30654_4_gram26_run0_eq : (box30654_4_gram25_left.bind (run row30654Orientation.signs 9 0xa4b9b3a963a853a8a3b6b4a6ba86a586b876)) = box30654_4_gram26_run0 := by decide +kernel

private theorem box30654_4_gram26_run : box30654_4_gram25_left.bind (run row30654Orientation.signs 9 0xa4b9b3a963a853a8a3b6b4a6ba86a586b876) = box30654_4_gram26_run0 :=
  box30654_4_gram26_run0_eq

private def box30654_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram26_run0 0 0 6 7 (76570603285805) false).map Grid.toRows)
private def box30654_4_gram26_left : Option (Grid 12) := box30654_4_gram26_leftRows.map Grid.ofRows
private theorem box30654_4_gram26_left_eq : splitChild? row30654Orientation.signs box30654_4_gram26_run0 0 0 6 7 (76570603285805) false = box30654_4_gram26_left := by decide +kernel

private def box30654_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram26_run0 0 0 6 7 (76570603285805) true).map Grid.toRows)
private def box30654_4_gram26_right : Option (Grid 12) := box30654_4_gram26_rightRows.map Grid.ofRows
private theorem box30654_4_gram26_right_eq : splitChild? row30654Orientation.signs box30654_4_gram26_run0 0 0 6 7 (76570603285805) true = box30654_4_gram26_right := by decide +kernel

private def box30654_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram26_left.bind (run row30654Orientation.signs 31 0x31646153435131203210317571a421a4437632b5a1656184b5a6738684768175715454a2a4b963b853b864a75287a2b6ba86a7867586ba76b876b2768276))).map Grid.toRows)
private def box30654_4_gram27_run0 : Option (Grid 12) := box30654_4_gram27_run0Rows.map Grid.ofRows
private theorem box30654_4_gram27_run0_eq : (box30654_4_gram26_left.bind (run row30654Orientation.signs 31 0x31646153435131203210317571a421a4437632b5a1656184b5a6738684768175715454a2a4b963b853b864a75287a2b6ba86a7867586ba76b876b2768276)) = box30654_4_gram27_run0 := by decide +kernel

private theorem box30654_4_gram27_run : box30654_4_gram26_left.bind (run row30654Orientation.signs 31 0x31646153435131203210317571a421a4437632b5a1656184b5a6738684768175715454a2a4b963b853b864a75287a2b6ba86a7867586ba76b876b2768276) = box30654_4_gram27_run0 :=
  box30654_4_gram27_run0_eq

def box30654_4_gram27 : Tree 12 := .close 31 0x31646153435131203210317571a421a4437632b5a1656184b5a6738684768175715454a2a4b963b853b864a75287a2b6ba86a7867586ba76b876b2768276
private theorem box30654_4_gram27_checked : box30654_4_gram27.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram26_left = true :=
  Tree.checkToFrom_close_eq box30654_4_gram27_run (by decide +kernel)

private def box30654_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram26_right.bind (run row30654Orientation.signs 31 0x503232515041523140314321213031203210317571a421a4a175715432b654a67386a1858175715463b864b742b764a754a75287a2b6a7867586b2768276))).map Grid.toRows)
private def box30654_4_gram28_run0 : Option (Grid 12) := box30654_4_gram28_run0Rows.map Grid.ofRows
private theorem box30654_4_gram28_run0_eq : (box30654_4_gram26_right.bind (run row30654Orientation.signs 31 0x503232515041523140314321213031203210317571a421a4a175715432b654a67386a1858175715463b864b742b764a754a75287a2b6a7867586b2768276)) = box30654_4_gram28_run0 := by decide +kernel

private theorem box30654_4_gram28_run : box30654_4_gram26_right.bind (run row30654Orientation.signs 31 0x503232515041523140314321213031203210317571a421a4a175715432b654a67386a1858175715463b864b742b764a754a75287a2b6a7867586b2768276) = box30654_4_gram28_run0 :=
  box30654_4_gram28_run0_eq

def box30654_4_gram28 : Tree 12 := .close 31 0x503232515041523140314321213031203210317571a421a4a175715432b654a67386a1858175715463b864b742b764a754a75287a2b6a7867586b2768276
private theorem box30654_4_gram28_checked : box30654_4_gram28.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram26_right = true :=
  Tree.checkToFrom_close_eq box30654_4_gram28_run (by decide +kernel)

def box30654_4_gram26 : Tree 12 := .split 9 0xa4b9b3a963a853a8a3b6b4a6ba86a586b876 6 7 (76570603285805) box30654_4_gram27 box30654_4_gram28
private theorem box30654_4_gram26_checked : box30654_4_gram26.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram25_left = true :=
  Tree.checkToFrom_split_eq box30654_4_gram26_run box30654_4_gram26_left_eq box30654_4_gram26_right_eq box30654_4_gram27_checked box30654_4_gram28_checked

private def box30654_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram25_right.bind (run row30654Orientation.signs 7 0xa4b9b3a9a3b6b4a6ba86a586b876))).map Grid.toRows)
private def box30654_4_gram29_run0 : Option (Grid 12) := box30654_4_gram29_run0Rows.map Grid.ofRows
private theorem box30654_4_gram29_run0_eq : (box30654_4_gram25_right.bind (run row30654Orientation.signs 7 0xa4b9b3a9a3b6b4a6ba86a586b876)) = box30654_4_gram29_run0 := by decide +kernel

private theorem box30654_4_gram29_run : box30654_4_gram25_right.bind (run row30654Orientation.signs 7 0xa4b9b3a9a3b6b4a6ba86a586b876) = box30654_4_gram29_run0 :=
  box30654_4_gram29_run0_eq

private def box30654_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram29_run0 0 0 6 7 (76570603285805) false).map Grid.toRows)
private def box30654_4_gram29_left : Option (Grid 12) := box30654_4_gram29_leftRows.map Grid.ofRows
private theorem box30654_4_gram29_left_eq : splitChild? row30654Orientation.signs box30654_4_gram29_run0 0 0 6 7 (76570603285805) false = box30654_4_gram29_left := by decide +kernel

private def box30654_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram29_run0 0 0 6 7 (76570603285805) true).map Grid.toRows)
private def box30654_4_gram29_right : Option (Grid 12) := box30654_4_gram29_rightRows.map Grid.ofRows
private theorem box30654_4_gram29_right_eq : splitChild? row30654Orientation.signs box30654_4_gram29_run0 0 0 6 7 (76570603285805) true = box30654_4_gram29_right := by decide +kernel

private def box30654_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram29_left.bind (run row30654Orientation.signs 32 0x4063408284726472637243726042735143514251325140515231213031203210317571a421a480b350b3b062a165618460737386847632b58175715454a2708263b853b864a742a75287a2b6b5a6ba86a7867586b876b2768276))).map Grid.toRows)
private def box30654_4_gram30_run0 : Option (Grid 12) := box30654_4_gram30_run0Rows.map Grid.ofRows
private theorem box30654_4_gram30_run0_eq : (box30654_4_gram29_left.bind (run row30654Orientation.signs 32 0x4063408284726472637243726042735143514251325140515231213031203210317571a421a480b350b3b062a165618460737386847632b58175715454a2708263b853b864a742a75287a2b6b5a6ba86a7867586b876b2768276)) = box30654_4_gram30_run0 := by decide +kernel

private def box30654_4_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram30_run0.bind (run row30654Orientation.signs 13 0x4063408284726472637243726042735143514251325140515231))).map Grid.toRows)
private def box30654_4_gram30_run32 : Option (Grid 12) := box30654_4_gram30_run32Rows.map Grid.ofRows
private theorem box30654_4_gram30_run32_eq : (box30654_4_gram30_run0.bind (run row30654Orientation.signs 13 0x4063408284726472637243726042735143514251325140515231)) = box30654_4_gram30_run32 := by decide +kernel

private theorem box30654_4_gram30_run : box30654_4_gram29_left.bind (run row30654Orientation.signs 45 0x4063408284726472637243726042735143514251325140515231213031203210317571a421a480b350b3b062a165618460737386847632b58175715454a2708263b853b864a742a75287a2b6b5a6ba86a7867586b876b2768276) = box30654_4_gram30_run32 :=
  run_from_eq row30654Orientation.signs 32 13 0x4063408284726472637243726042735143514251325140515231213031203210317571a421a480b350b3b062a165618460737386847632b58175715454a2708263b853b864a742a75287a2b6b5a6ba86a7867586b876b2768276 box30654_4_gram30_run0_eq (box30654_4_gram30_run32_eq)

def box30654_4_gram30 : Tree 12 := .close 45 0x4063408284726472637243726042735143514251325140515231213031203210317571a421a480b350b3b062a165618460737386847632b58175715454a2708263b853b864a742a75287a2b6b5a6ba86a7867586b876b2768276
private theorem box30654_4_gram30_checked : box30654_4_gram30.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram29_left = true :=
  Tree.checkToFrom_close_eq box30654_4_gram30_run (by decide +kernel)

private def box30654_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram29_right.bind (run row30654Orientation.signs 32 0x80424051842080b350b34082b062405180b350b360738053b062706250b3607370626073b082b062706260737386847654a2708263b853b842b764a742a75287a2b6b5a6a7867586b876b2768276))).map Grid.toRows)
private def box30654_4_gram31_run0 : Option (Grid 12) := box30654_4_gram31_run0Rows.map Grid.ofRows
private theorem box30654_4_gram31_run0_eq : (box30654_4_gram29_right.bind (run row30654Orientation.signs 32 0x80424051842080b350b34082b062405180b350b360738053b062706250b3607370626073b082b062706260737386847654a2708263b853b842b764a742a75287a2b6b5a6a7867586b876b2768276)) = box30654_4_gram31_run0 := by decide +kernel

private def box30654_4_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram31_run0.bind (run row30654Orientation.signs 7 0x80424051842080b350b34082b062))).map Grid.toRows)
private def box30654_4_gram31_run32 : Option (Grid 12) := box30654_4_gram31_run32Rows.map Grid.ofRows
private theorem box30654_4_gram31_run32_eq : (box30654_4_gram31_run0.bind (run row30654Orientation.signs 7 0x80424051842080b350b34082b062)) = box30654_4_gram31_run32 := by decide +kernel

private theorem box30654_4_gram31_run : box30654_4_gram29_right.bind (run row30654Orientation.signs 39 0x80424051842080b350b34082b062405180b350b360738053b062706250b3607370626073b082b062706260737386847654a2708263b853b842b764a742a75287a2b6b5a6a7867586b876b2768276) = box30654_4_gram31_run32 :=
  run_from_eq row30654Orientation.signs 32 7 0x80424051842080b350b34082b062405180b350b360738053b062706250b3607370626073b082b062706260737386847654a2708263b853b842b764a742a75287a2b6b5a6a7867586b876b2768276 box30654_4_gram31_run0_eq (box30654_4_gram31_run32_eq)

def box30654_4_gram31 : Tree 12 := .close 39 0x80424051842080b350b34082b062405180b350b360738053b062706250b3607370626073b082b062706260737386847654a2708263b853b842b764a742a75287a2b6b5a6a7867586b876b2768276
private theorem box30654_4_gram31_checked : box30654_4_gram31.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram29_right = true :=
  Tree.checkToFrom_close_eq box30654_4_gram31_run (by decide +kernel)

def box30654_4_gram29 : Tree 12 := .split 7 0xa4b9b3a9a3b6b4a6ba86a586b876 6 7 (76570603285805) box30654_4_gram30 box30654_4_gram31
private theorem box30654_4_gram29_checked : box30654_4_gram29.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram25_right = true :=
  Tree.checkToFrom_split_eq box30654_4_gram29_run box30654_4_gram29_left_eq box30654_4_gram29_right_eq box30654_4_gram30_checked box30654_4_gram31_checked

def box30654_4_gram25 : Tree 12 := .split 5 0x64a782b675a6a5866385 6 8 (-76570603285807) box30654_4_gram26 box30654_4_gram29
private theorem box30654_4_gram25_checked : box30654_4_gram25.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram17_right = true :=
  Tree.checkToFrom_split_eq box30654_4_gram25_run box30654_4_gram25_left_eq box30654_4_gram25_right_eq box30654_4_gram26_checked box30654_4_gram29_checked

def box30654_4_gram17 : Tree 12 := .split 3 0xba72b2766472 6 8 (-88303735957386) box30654_4_gram18 box30654_4_gram25
private theorem box30654_4_gram17_checked : box30654_4_gram17.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram16_left = true :=
  Tree.checkToFrom_split_eq box30654_4_gram17_run box30654_4_gram17_left_eq box30654_4_gram17_right_eq box30654_4_gram18_checked box30654_4_gram25_checked

private def box30654_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram16_right.bind (run row30654Orientation.signs 6 0xba4264b7b46264b764a7b276))).map Grid.toRows)
private def box30654_4_gram32_run0 : Option (Grid 12) := box30654_4_gram32_run0Rows.map Grid.ofRows
private theorem box30654_4_gram32_run0_eq : (box30654_4_gram16_right.bind (run row30654Orientation.signs 6 0xba4264b7b46264b764a7b276)) = box30654_4_gram32_run0 := by decide +kernel

private theorem box30654_4_gram32_run : box30654_4_gram16_right.bind (run row30654Orientation.signs 6 0xba4264b7b46264b764a7b276) = box30654_4_gram32_run0 :=
  box30654_4_gram32_run0_eq

private def box30654_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram32_run0 0 0 6 8 (-88303735957386) false).map Grid.toRows)
private def box30654_4_gram32_left : Option (Grid 12) := box30654_4_gram32_leftRows.map Grid.ofRows
private theorem box30654_4_gram32_left_eq : splitChild? row30654Orientation.signs box30654_4_gram32_run0 0 0 6 8 (-88303735957386) false = box30654_4_gram32_left := by decide +kernel

private def box30654_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram32_run0 0 0 6 8 (-88303735957386) true).map Grid.toRows)
private def box30654_4_gram32_right : Option (Grid 12) := box30654_4_gram32_rightRows.map Grid.ofRows
private theorem box30654_4_gram32_right_eq : splitChild? row30654Orientation.signs box30654_4_gram32_run0 0 0 6 8 (-88303735957386) true = box30654_4_gram32_right := by decide +kernel

private def box30654_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram32_left.bind (run row30654Orientation.signs 6 0x63a853a8a36563b863a8a586))).map Grid.toRows)
private def box30654_4_gram33_run0 : Option (Grid 12) := box30654_4_gram33_run0Rows.map Grid.ofRows
private theorem box30654_4_gram33_run0_eq : (box30654_4_gram32_left.bind (run row30654Orientation.signs 6 0x63a853a8a36563b863a8a586)) = box30654_4_gram33_run0 := by decide +kernel

private theorem box30654_4_gram33_run : box30654_4_gram32_left.bind (run row30654Orientation.signs 6 0x63a853a8a36563b863a8a586) = box30654_4_gram33_run0 :=
  box30654_4_gram33_run0_eq

private def box30654_4_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram33_run0 0 0 6 7 (100036868628963) false).map Grid.toRows)
private def box30654_4_gram33_left : Option (Grid 12) := box30654_4_gram33_leftRows.map Grid.ofRows
private theorem box30654_4_gram33_left_eq : splitChild? row30654Orientation.signs box30654_4_gram33_run0 0 0 6 7 (100036868628963) false = box30654_4_gram33_left := by decide +kernel

private def box30654_4_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram33_run0 0 0 6 7 (100036868628963) true).map Grid.toRows)
private def box30654_4_gram33_right : Option (Grid 12) := box30654_4_gram33_rightRows.map Grid.ofRows
private theorem box30654_4_gram33_right_eq : splitChild? row30654Orientation.signs box30654_4_gram33_run0 0 0 6 7 (100036868628963) true = box30654_4_gram33_right := by decide +kernel

private def box30654_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram33_left.bind (run row30654Orientation.signs 7 0x7364a4b9b3a964b742b7ba76b476))).map Grid.toRows)
private def box30654_4_gram34_run0 : Option (Grid 12) := box30654_4_gram34_run0Rows.map Grid.ofRows
private theorem box30654_4_gram34_run0_eq : (box30654_4_gram33_left.bind (run row30654Orientation.signs 7 0x7364a4b9b3a964b742b7ba76b476)) = box30654_4_gram34_run0 := by decide +kernel

private theorem box30654_4_gram34_run : box30654_4_gram33_left.bind (run row30654Orientation.signs 7 0x7364a4b9b3a964b742b7ba76b476) = box30654_4_gram34_run0 :=
  box30654_4_gram34_run0_eq

private def box30654_4_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram34_run0 0 0 6 8 (-100036868628965) false).map Grid.toRows)
private def box30654_4_gram34_left : Option (Grid 12) := box30654_4_gram34_leftRows.map Grid.ofRows
private theorem box30654_4_gram34_left_eq : splitChild? row30654Orientation.signs box30654_4_gram34_run0 0 0 6 8 (-100036868628965) false = box30654_4_gram34_left := by decide +kernel

private def box30654_4_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram34_run0 0 0 6 8 (-100036868628965) true).map Grid.toRows)
private def box30654_4_gram34_right : Option (Grid 12) := box30654_4_gram34_rightRows.map Grid.ofRows
private theorem box30654_4_gram34_right_eq : splitChild? row30654Orientation.signs box30654_4_gram34_run0 0 0 6 8 (-100036868628965) true = box30654_4_gram34_right := by decide +kernel

private def box30654_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram34_left.bind (run row30654Orientation.signs 24 0xa4212130312032b631b5a175a165b17471547563b14363b853b863a853a84387a2b6b5a654a6ba86a586758673868476))).map Grid.toRows)
private def box30654_4_gram35_run0 : Option (Grid 12) := box30654_4_gram35_run0Rows.map Grid.ofRows
private theorem box30654_4_gram35_run0_eq : (box30654_4_gram34_left.bind (run row30654Orientation.signs 24 0xa4212130312032b631b5a175a165b17471547563b14363b853b863a853a84387a2b6b5a654a6ba86a586758673868476)) = box30654_4_gram35_run0 := by decide +kernel

private theorem box30654_4_gram35_run : box30654_4_gram34_left.bind (run row30654Orientation.signs 24 0xa4212130312032b631b5a175a165b17471547563b14363b853b863a853a84387a2b6b5a654a6ba86a586758673868476) = box30654_4_gram35_run0 :=
  box30654_4_gram35_run0_eq

def box30654_4_gram35 : Tree 12 := .close 24 0xa4212130312032b631b5a175a165b17471547563b14363b853b863a853a84387a2b6b5a654a6ba86a586758673868476
private theorem box30654_4_gram35_checked : box30654_4_gram35.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram34_left = true :=
  Tree.checkToFrom_close_eq box30654_4_gram35_run (by decide +kernel)

private def box30654_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram34_right.bind (run row30654Orientation.signs 18 0x3210317571a421a4736432b675864386a175a165715463a853a875a654a6a786a5867586))).map Grid.toRows)
private def box30654_4_gram36_run0 : Option (Grid 12) := box30654_4_gram36_run0Rows.map Grid.ofRows
private theorem box30654_4_gram36_run0_eq : (box30654_4_gram34_right.bind (run row30654Orientation.signs 18 0x3210317571a421a4736432b675864386a175a165715463a853a875a654a6a786a5867586)) = box30654_4_gram36_run0 := by decide +kernel

private theorem box30654_4_gram36_run : box30654_4_gram34_right.bind (run row30654Orientation.signs 18 0x3210317571a421a4736432b675864386a175a165715463a853a875a654a6a786a5867586) = box30654_4_gram36_run0 :=
  box30654_4_gram36_run0_eq

def box30654_4_gram36 : Tree 12 := .close 18 0x3210317571a421a4736432b675864386a175a165715463a853a875a654a6a786a5867586
private theorem box30654_4_gram36_checked : box30654_4_gram36.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram34_right = true :=
  Tree.checkToFrom_close_eq box30654_4_gram36_run (by decide +kernel)

def box30654_4_gram34 : Tree 12 := .split 7 0x7364a4b9b3a964b742b7ba76b476 6 8 (-100036868628965) box30654_4_gram35 box30654_4_gram36
private theorem box30654_4_gram34_checked : box30654_4_gram34.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram33_left = true :=
  Tree.checkToFrom_split_eq box30654_4_gram34_run box30654_4_gram34_left_eq box30654_4_gram34_right_eq box30654_4_gram35_checked box30654_4_gram36_checked

private def box30654_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram33_right.bind (run row30654Orientation.signs 25 0x54313120316521a461433120438732b654a68476a165614321303120a4b9b3a964b742b74387a2b632b67386ba768476b276))).map Grid.toRows)
private def box30654_4_gram37_run0 : Option (Grid 12) := box30654_4_gram37_run0Rows.map Grid.ofRows
private theorem box30654_4_gram37_run0_eq : (box30654_4_gram33_right.bind (run row30654Orientation.signs 25 0x54313120316521a461433120438732b654a68476a165614321303120a4b9b3a964b742b74387a2b632b67386ba768476b276)) = box30654_4_gram37_run0 := by decide +kernel

private theorem box30654_4_gram37_run : box30654_4_gram33_right.bind (run row30654Orientation.signs 25 0x54313120316521a461433120438732b654a68476a165614321303120a4b9b3a964b742b74387a2b632b67386ba768476b276) = box30654_4_gram37_run0 :=
  box30654_4_gram37_run0_eq

def box30654_4_gram37 : Tree 12 := .close 25 0x54313120316521a461433120438732b654a68476a165614321303120a4b9b3a964b742b74387a2b632b67386ba768476b276
private theorem box30654_4_gram37_checked : box30654_4_gram37.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram33_right = true :=
  Tree.checkToFrom_close_eq box30654_4_gram37_run (by decide +kernel)

def box30654_4_gram33 : Tree 12 := .split 6 0x63a853a8a36563b863a8a586 6 7 (100036868628963) box30654_4_gram34 box30654_4_gram37
private theorem box30654_4_gram33_checked : box30654_4_gram33.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram32_left = true :=
  Tree.checkToFrom_split_eq box30654_4_gram33_run box30654_4_gram33_left_eq box30654_4_gram33_right_eq box30654_4_gram34_checked box30654_4_gram37_checked

private def box30654_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram32_right.bind (run row30654Orientation.signs 1 0xa586))).map Grid.toRows)
private def box30654_4_gram38_run0 : Option (Grid 12) := box30654_4_gram38_run0Rows.map Grid.ofRows
private theorem box30654_4_gram38_run0_eq : (box30654_4_gram32_right.bind (run row30654Orientation.signs 1 0xa586)) = box30654_4_gram38_run0 := by decide +kernel

private theorem box30654_4_gram38_run : box30654_4_gram32_right.bind (run row30654Orientation.signs 1 0xa586) = box30654_4_gram38_run0 :=
  box30654_4_gram38_run0_eq

private def box30654_4_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram38_run0 0 0 6 7 (100036868628963) false).map Grid.toRows)
private def box30654_4_gram38_left : Option (Grid 12) := box30654_4_gram38_leftRows.map Grid.ofRows
private theorem box30654_4_gram38_left_eq : splitChild? row30654Orientation.signs box30654_4_gram38_run0 0 0 6 7 (100036868628963) false = box30654_4_gram38_left := by decide +kernel

private def box30654_4_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram38_run0 0 0 6 7 (100036868628963) true).map Grid.toRows)
private def box30654_4_gram38_right : Option (Grid 12) := box30654_4_gram38_rightRows.map Grid.ofRows
private theorem box30654_4_gram38_right_eq : splitChild? row30654Orientation.signs box30654_4_gram38_run0 0 0 6 7 (100036868628963) true = box30654_4_gram38_right := by decide +kernel

private def box30654_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram38_left.bind (run row30654Orientation.signs 15 0xa365a4b963b853b863a864b742b764a7a2b682b675a6a786ba76b876b276))).map Grid.toRows)
private def box30654_4_gram39_run0 : Option (Grid 12) := box30654_4_gram39_run0Rows.map Grid.ofRows
private theorem box30654_4_gram39_run0_eq : (box30654_4_gram38_left.bind (run row30654Orientation.signs 15 0xa365a4b963b853b863a864b742b764a7a2b682b675a6a786ba76b876b276)) = box30654_4_gram39_run0 := by decide +kernel

private theorem box30654_4_gram39_run : box30654_4_gram38_left.bind (run row30654Orientation.signs 15 0xa365a4b963b853b863a864b742b764a7a2b682b675a6a786ba76b876b276) = box30654_4_gram39_run0 :=
  box30654_4_gram39_run0_eq

private def box30654_4_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram39_run0 0 0 6 8 (-76570603285807) false).map Grid.toRows)
private def box30654_4_gram39_left : Option (Grid 12) := box30654_4_gram39_leftRows.map Grid.ofRows
private theorem box30654_4_gram39_left_eq : splitChild? row30654Orientation.signs box30654_4_gram39_run0 0 0 6 8 (-76570603285807) false = box30654_4_gram39_left := by decide +kernel

private def box30654_4_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram39_run0 0 0 6 8 (-76570603285807) true).map Grid.toRows)
private def box30654_4_gram39_right : Option (Grid 12) := box30654_4_gram39_rightRows.map Grid.ofRows
private theorem box30654_4_gram39_right_eq : splitChild? row30654Orientation.signs box30654_4_gram39_run0 0 0 6 8 (-76570603285807) true = box30654_4_gram39_right := by decide +kernel

private def box30654_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram39_left.bind (run row30654Orientation.signs 18 0x3210317571a421a432b67386a175a165715463b853b863a853a854a6a786a5867586b876))).map Grid.toRows)
private def box30654_4_gram40_run0 : Option (Grid 12) := box30654_4_gram40_run0Rows.map Grid.ofRows
private theorem box30654_4_gram40_run0_eq : (box30654_4_gram39_left.bind (run row30654Orientation.signs 18 0x3210317571a421a432b67386a175a165715463b853b863a853a854a6a786a5867586b876)) = box30654_4_gram40_run0 := by decide +kernel

private theorem box30654_4_gram40_run : box30654_4_gram39_left.bind (run row30654Orientation.signs 18 0x3210317571a421a432b67386a175a165715463b853b863a853a854a6a786a5867586b876) = box30654_4_gram40_run0 :=
  box30654_4_gram40_run0_eq

def box30654_4_gram40 : Tree 12 := .close 18 0x3210317571a421a432b67386a175a165715463b853b863a853a854a6a786a5867586b876
private theorem box30654_4_gram40_checked : box30654_4_gram40.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram39_left = true :=
  Tree.checkToFrom_close_eq box30654_4_gram40_run (by decide +kernel)

private def box30654_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram39_right.bind (run row30654Orientation.signs 28 0x5321213031203210317571a421a47386a175715463b832b854a6a185817564a742a7a2b682b652b6b5a6ba86a786a58675865286b8768276))).map Grid.toRows)
private def box30654_4_gram41_run0 : Option (Grid 12) := box30654_4_gram41_run0Rows.map Grid.ofRows
private theorem box30654_4_gram41_run0_eq : (box30654_4_gram39_right.bind (run row30654Orientation.signs 28 0x5321213031203210317571a421a47386a175715463b832b854a6a185817564a742a7a2b682b652b6b5a6ba86a786a58675865286b8768276)) = box30654_4_gram41_run0 := by decide +kernel

private theorem box30654_4_gram41_run : box30654_4_gram39_right.bind (run row30654Orientation.signs 28 0x5321213031203210317571a421a47386a175715463b832b854a6a185817564a742a7a2b682b652b6b5a6ba86a786a58675865286b8768276) = box30654_4_gram41_run0 :=
  box30654_4_gram41_run0_eq

def box30654_4_gram41 : Tree 12 := .close 28 0x5321213031203210317571a421a47386a175715463b832b854a6a185817564a742a7a2b682b652b6b5a6ba86a786a58675865286b8768276
private theorem box30654_4_gram41_checked : box30654_4_gram41.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram39_right = true :=
  Tree.checkToFrom_close_eq box30654_4_gram41_run (by decide +kernel)

def box30654_4_gram39 : Tree 12 := .split 15 0xa365a4b963b853b863a864b742b764a7a2b682b675a6a786ba76b876b276 6 8 (-76570603285807) box30654_4_gram40 box30654_4_gram41
private theorem box30654_4_gram39_checked : box30654_4_gram39.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram38_left = true :=
  Tree.checkToFrom_split_eq box30654_4_gram39_run box30654_4_gram39_left_eq box30654_4_gram39_right_eq box30654_4_gram40_checked box30654_4_gram41_checked

private def box30654_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram38_right.bind (run row30654Orientation.signs 15 0x7042b3a996a764a7a3b6976463a864b742b796a7a2b682b6ba76b276a764))).map Grid.toRows)
private def box30654_4_gram42_run0 : Option (Grid 12) := box30654_4_gram42_run0Rows.map Grid.ofRows
private theorem box30654_4_gram42_run0_eq : (box30654_4_gram38_right.bind (run row30654Orientation.signs 15 0x7042b3a996a764a7a3b6976463a864b742b796a7a2b682b6ba76b276a764)) = box30654_4_gram42_run0 := by decide +kernel

private theorem box30654_4_gram42_run : box30654_4_gram38_right.bind (run row30654Orientation.signs 15 0x7042b3a996a764a7a3b6976463a864b742b796a7a2b682b6ba76b276a764) = box30654_4_gram42_run0 :=
  box30654_4_gram42_run0_eq

private def box30654_4_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram42_run0 0 0 6 8 (-76570603285807) false).map Grid.toRows)
private def box30654_4_gram42_left : Option (Grid 12) := box30654_4_gram42_leftRows.map Grid.ofRows
private theorem box30654_4_gram42_left_eq : splitChild? row30654Orientation.signs box30654_4_gram42_run0 0 0 6 8 (-76570603285807) false = box30654_4_gram42_left := by decide +kernel

private def box30654_4_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram42_run0 0 0 6 8 (-76570603285807) true).map Grid.toRows)
private def box30654_4_gram42_right : Option (Grid 12) := box30654_4_gram42_rightRows.map Grid.ofRows
private theorem box30654_4_gram42_right_eq : splitChild? row30654Orientation.signs box30654_4_gram42_run0 0 0 6 8 (-76570603285807) true = box30654_4_gram42_right := by decide +kernel

private def box30654_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram42_left.bind (run row30654Orientation.signs 28 0x321031b521a4b19491a22130312092b632b6a175a1657154b46263b863a853a896b796a764a792a797b6b5a675a654a6a786a58675869764))).map Grid.toRows)
private def box30654_4_gram43_run0 : Option (Grid 12) := box30654_4_gram43_run0Rows.map Grid.ofRows
private theorem box30654_4_gram43_run0_eq : (box30654_4_gram42_left.bind (run row30654Orientation.signs 28 0x321031b521a4b19491a22130312092b632b6a175a1657154b46263b863a853a896b796a764a792a797b6b5a675a654a6a786a58675869764)) = box30654_4_gram43_run0 := by decide +kernel

private theorem box30654_4_gram43_run : box30654_4_gram42_left.bind (run row30654Orientation.signs 28 0x321031b521a4b19491a22130312092b632b6a175a1657154b46263b863a853a896b796a764a792a797b6b5a675a654a6a786a58675869764) = box30654_4_gram43_run0 :=
  box30654_4_gram43_run0_eq

def box30654_4_gram43 : Tree 12 := .close 28 0x321031b521a4b19491a22130312092b632b6a175a1657154b46263b863a853a896b796a764a792a797b6b5a675a654a6a786a58675869764
private theorem box30654_4_gram43_checked : box30654_4_gram43.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram42_left = true :=
  Tree.checkToFrom_close_eq box30654_4_gram43_run (by decide +kernel)

private def box30654_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram42_right.bind (run row30654Orientation.signs 14 0x8042405154a6847680b350b3b082b072803232b882b6b5a6b8768276))).map Grid.toRows)
private def box30654_4_gram44_run0 : Option (Grid 12) := box30654_4_gram44_run0Rows.map Grid.ofRows
private theorem box30654_4_gram44_run0_eq : (box30654_4_gram42_right.bind (run row30654Orientation.signs 14 0x8042405154a6847680b350b3b082b072803232b882b6b5a6b8768276)) = box30654_4_gram44_run0 := by decide +kernel

private theorem box30654_4_gram44_run : box30654_4_gram42_right.bind (run row30654Orientation.signs 14 0x8042405154a6847680b350b3b082b072803232b882b6b5a6b8768276) = box30654_4_gram44_run0 :=
  box30654_4_gram44_run0_eq

def box30654_4_gram44 : Tree 12 := .close 14 0x8042405154a6847680b350b3b082b072803232b882b6b5a6b8768276
private theorem box30654_4_gram44_checked : box30654_4_gram44.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram42_right = true :=
  Tree.checkToFrom_close_eq box30654_4_gram44_run (by decide +kernel)

def box30654_4_gram42 : Tree 12 := .split 15 0x7042b3a996a764a7a3b6976463a864b742b796a7a2b682b6ba76b276a764 6 8 (-76570603285807) box30654_4_gram43 box30654_4_gram44
private theorem box30654_4_gram42_checked : box30654_4_gram42.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram38_right = true :=
  Tree.checkToFrom_split_eq box30654_4_gram42_run box30654_4_gram42_left_eq box30654_4_gram42_right_eq box30654_4_gram43_checked box30654_4_gram44_checked

def box30654_4_gram38 : Tree 12 := .split 1 0xa586 6 7 (100036868628963) box30654_4_gram39 box30654_4_gram42
private theorem box30654_4_gram38_checked : box30654_4_gram38.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram32_right = true :=
  Tree.checkToFrom_split_eq box30654_4_gram38_run box30654_4_gram38_left_eq box30654_4_gram38_right_eq box30654_4_gram39_checked box30654_4_gram42_checked

def box30654_4_gram32 : Tree 12 := .split 6 0xba4264b7b46264b764a7b276 6 8 (-88303735957386) box30654_4_gram33 box30654_4_gram38
private theorem box30654_4_gram32_checked : box30654_4_gram32.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram16_right = true :=
  Tree.checkToFrom_split_eq box30654_4_gram32_run box30654_4_gram32_left_eq box30654_4_gram32_right_eq box30654_4_gram33_checked box30654_4_gram38_checked

def box30654_4_gram16 : Tree 12 := .split 0 0x0 6 7 (88303735957384) box30654_4_gram17 box30654_4_gram32
private theorem box30654_4_gram16_checked : box30654_4_gram16.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box30654_4_gram16_run box30654_4_gram16_left_eq box30654_4_gram16_right_eq box30654_4_gram17_checked box30654_4_gram32_checked

def box30654_4_gram12 : Tree 12 := .split 3 0xba8563b8a586 6 7 (64837470614226) box30654_4_gram13 box30654_4_gram16
private theorem box30654_4_gram12_checked : box30654_4_gram12.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram11_left = true :=
  Tree.checkToFrom_split_eq box30654_4_gram12_run box30654_4_gram12_left_eq box30654_4_gram12_right_eq box30654_4_gram13_checked box30654_4_gram16_checked

private def box30654_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram11_right.bind (run row30654Orientation.signs 7 0xa36563b8a58686a5ba85a5866385))).map Grid.toRows)
private def box30654_4_gram45_run0 : Option (Grid 12) := box30654_4_gram45_run0Rows.map Grid.ofRows
private theorem box30654_4_gram45_run0_eq : (box30654_4_gram11_right.bind (run row30654Orientation.signs 7 0xa36563b8a58686a5ba85a5866385)) = box30654_4_gram45_run0 := by decide +kernel

private theorem box30654_4_gram45_run : box30654_4_gram11_right.bind (run row30654Orientation.signs 7 0xa36563b8a58686a5ba85a5866385) = box30654_4_gram45_run0 :=
  box30654_4_gram45_run0_eq

private def box30654_4_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram45_run0 0 0 6 7 (64837470614226) false).map Grid.toRows)
private def box30654_4_gram45_left : Option (Grid 12) := box30654_4_gram45_leftRows.map Grid.ofRows
private theorem box30654_4_gram45_left_eq : splitChild? row30654Orientation.signs box30654_4_gram45_run0 0 0 6 7 (64837470614226) false = box30654_4_gram45_left := by decide +kernel

private def box30654_4_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram45_run0 0 0 6 7 (64837470614226) true).map Grid.toRows)
private def box30654_4_gram45_right : Option (Grid 12) := box30654_4_gram45_rightRows.map Grid.ofRows
private theorem box30654_4_gram45_right_eq : splitChild? row30654Orientation.signs box30654_4_gram45_run0 0 0 6 7 (64837470614226) true = box30654_4_gram45_right := by decide +kernel

private def box30654_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram45_left.bind (run row30654Orientation.signs 28 0x5421213032b53175715454a2a4b9b3a953b85287a2b6b5a6ba86a58675867386b876b276827686a576b2b4a282b675a6ba86a586b27686a5))).map Grid.toRows)
private def box30654_4_gram46_run0 : Option (Grid 12) := box30654_4_gram46_run0Rows.map Grid.ofRows
private theorem box30654_4_gram46_run0_eq : (box30654_4_gram45_left.bind (run row30654Orientation.signs 28 0x5421213032b53175715454a2a4b9b3a953b85287a2b6b5a6ba86a58675867386b876b276827686a576b2b4a282b675a6ba86a586b27686a5)) = box30654_4_gram46_run0 := by decide +kernel

private theorem box30654_4_gram46_run : box30654_4_gram45_left.bind (run row30654Orientation.signs 28 0x5421213032b53175715454a2a4b9b3a953b85287a2b6b5a6ba86a58675867386b876b276827686a576b2b4a282b675a6ba86a586b27686a5) = box30654_4_gram46_run0 :=
  box30654_4_gram46_run0_eq

def box30654_4_gram46 : Tree 12 := .close 28 0x5421213032b53175715454a2a4b9b3a953b85287a2b6b5a6ba86a58675867386b876b276827686a576b2b4a282b675a6ba86a586b27686a5
private theorem box30654_4_gram46_checked : box30654_4_gram46.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram45_left = true :=
  Tree.checkToFrom_close_eq box30654_4_gram46_run (by decide +kernel)

private def box30654_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram45_right.bind (run row30654Orientation.signs 28 0x86a5a4b9b3a963b882b675a6b4a6ba86a58686a564a7a2b6ba86a786a58686a5a58686a5a58686a5a58686a564b7a58686a5a586b27686a5))).map Grid.toRows)
private def box30654_4_gram47_run0 : Option (Grid 12) := box30654_4_gram47_run0Rows.map Grid.ofRows
private theorem box30654_4_gram47_run0_eq : (box30654_4_gram45_right.bind (run row30654Orientation.signs 28 0x86a5a4b9b3a963b882b675a6b4a6ba86a58686a564a7a2b6ba86a786a58686a5a58686a5a58686a5a58686a564b7a58686a5a586b27686a5)) = box30654_4_gram47_run0 := by decide +kernel

private theorem box30654_4_gram47_run : box30654_4_gram45_right.bind (run row30654Orientation.signs 28 0x86a5a4b9b3a963b882b675a6b4a6ba86a58686a564a7a2b6ba86a786a58686a5a58686a5a58686a5a58686a564b7a58686a5a586b27686a5) = box30654_4_gram47_run0 :=
  box30654_4_gram47_run0_eq

private def box30654_4_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram47_run0 0 0 6 7 (88303735957384) false).map Grid.toRows)
private def box30654_4_gram47_left : Option (Grid 12) := box30654_4_gram47_leftRows.map Grid.ofRows
private theorem box30654_4_gram47_left_eq : splitChild? row30654Orientation.signs box30654_4_gram47_run0 0 0 6 7 (88303735957384) false = box30654_4_gram47_left := by decide +kernel

private def box30654_4_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram47_run0 0 0 6 7 (88303735957384) true).map Grid.toRows)
private def box30654_4_gram47_right : Option (Grid 12) := box30654_4_gram47_rightRows.map Grid.ofRows
private theorem box30654_4_gram47_right_eq : splitChild? row30654Orientation.signs box30654_4_gram47_run0 0 0 6 7 (88303735957384) true = box30654_4_gram47_right := by decide +kernel

private def box30654_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram47_left.bind (run row30654Orientation.signs 19 0x3210317571a421a4a152a142213032b5a1853175715454a242a75287b5a675867386b2768276))).map Grid.toRows)
private def box30654_4_gram48_run0 : Option (Grid 12) := box30654_4_gram48_run0Rows.map Grid.ofRows
private theorem box30654_4_gram48_run0_eq : (box30654_4_gram47_left.bind (run row30654Orientation.signs 19 0x3210317571a421a4a152a142213032b5a1853175715454a242a75287b5a675867386b2768276)) = box30654_4_gram48_run0 := by decide +kernel

private theorem box30654_4_gram48_run : box30654_4_gram47_left.bind (run row30654Orientation.signs 19 0x3210317571a421a4a152a142213032b5a1853175715454a242a75287b5a675867386b2768276) = box30654_4_gram48_run0 :=
  box30654_4_gram48_run0_eq

def box30654_4_gram48 : Tree 12 := .close 19 0x3210317571a421a4a152a142213032b5a1853175715454a242a75287b5a675867386b2768276
private theorem box30654_4_gram48_checked : box30654_4_gram48.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram47_left = true :=
  Tree.checkToFrom_close_eq box30654_4_gram48_run (by decide +kernel)

private def box30654_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram47_right.bind (run row30654Orientation.signs 26 0x71a571a2a14242a1213021a732b6a1753175715454a263b853b842b742a7a2b652b6b5a6ba86a786758673865286b876b2768276))).map Grid.toRows)
private def box30654_4_gram49_run0 : Option (Grid 12) := box30654_4_gram49_run0Rows.map Grid.ofRows
private theorem box30654_4_gram49_run0_eq : (box30654_4_gram47_right.bind (run row30654Orientation.signs 26 0x71a571a2a14242a1213021a732b6a1753175715454a263b853b842b742a7a2b652b6b5a6ba86a786758673865286b876b2768276)) = box30654_4_gram49_run0 := by decide +kernel

private theorem box30654_4_gram49_run : box30654_4_gram47_right.bind (run row30654Orientation.signs 26 0x71a571a2a14242a1213021a732b6a1753175715454a263b853b842b742a7a2b652b6b5a6ba86a786758673865286b876b2768276) = box30654_4_gram49_run0 :=
  box30654_4_gram49_run0_eq

def box30654_4_gram49 : Tree 12 := .close 26 0x71a571a2a14242a1213021a732b6a1753175715454a263b853b842b742a7a2b652b6b5a6ba86a786758673865286b876b2768276
private theorem box30654_4_gram49_checked : box30654_4_gram49.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram47_right = true :=
  Tree.checkToFrom_close_eq box30654_4_gram49_run (by decide +kernel)

def box30654_4_gram47 : Tree 12 := .split 28 0x86a5a4b9b3a963b882b675a6b4a6ba86a58686a564a7a2b6ba86a786a58686a5a58686a5a58686a5a58686a564b7a58686a5a586b27686a5 6 7 (88303735957384) box30654_4_gram48 box30654_4_gram49
private theorem box30654_4_gram47_checked : box30654_4_gram47.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram45_right = true :=
  Tree.checkToFrom_split_eq box30654_4_gram47_run box30654_4_gram47_left_eq box30654_4_gram47_right_eq box30654_4_gram48_checked box30654_4_gram49_checked

def box30654_4_gram45 : Tree 12 := .split 7 0xa36563b8a58686a5ba85a5866385 6 7 (64837470614226) box30654_4_gram46 box30654_4_gram47
private theorem box30654_4_gram45_checked : box30654_4_gram45.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram11_right = true :=
  Tree.checkToFrom_split_eq box30654_4_gram45_run box30654_4_gram45_left_eq box30654_4_gram45_right_eq box30654_4_gram46_checked box30654_4_gram47_checked

def box30654_4_gram11 : Tree 12 := .split 0 0x0 6 8 (-64837470614227) box30654_4_gram12 box30654_4_gram45
theorem box30654_4_gram11_checked : box30654_4_gram11.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box30654_4_gram11_run box30654_4_gram11_left_eq box30654_4_gram11_right_eq box30654_4_gram12_checked box30654_4_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
