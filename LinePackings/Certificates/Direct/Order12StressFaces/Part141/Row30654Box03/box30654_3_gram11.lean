module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box03.Bounds

/-! # Gram checks for row 30654 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30654_3_gram11_run : box30654_3_gram1_right.bind (run row30654Orientation.signs 0 0x0) = box30654_3_gram1_right :=
  run_from_zero row30654Orientation.signs 0 box30654_3_gram1_right

private def box30654_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram1_right 0 0 6 8 (-63937605559043) false).map Grid.toRows)
private def box30654_3_gram11_left : Option (Grid 12) := box30654_3_gram11_leftRows.map Grid.ofRows
private theorem box30654_3_gram11_left_eq : splitChild? row30654Orientation.signs box30654_3_gram1_right 0 0 6 8 (-63937605559043) false = box30654_3_gram11_left := by decide +kernel

private def box30654_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram1_right 0 0 6 8 (-63937605559043) true).map Grid.toRows)
private def box30654_3_gram11_right : Option (Grid 12) := box30654_3_gram11_rightRows.map Grid.ofRows
private theorem box30654_3_gram11_right_eq : splitChild? row30654Orientation.signs box30654_3_gram1_right 0 0 6 8 (-63937605559043) true = box30654_3_gram11_right := by decide +kernel

private def box30654_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram11_left.bind (run row30654Orientation.signs 2 0x63b8a586))).map Grid.toRows)
private def box30654_3_gram12_run0 : Option (Grid 12) := box30654_3_gram12_run0Rows.map Grid.ofRows
private theorem box30654_3_gram12_run0_eq : (box30654_3_gram11_left.bind (run row30654Orientation.signs 2 0x63b8a586)) = box30654_3_gram12_run0 := by decide +kernel

private theorem box30654_3_gram12_run : box30654_3_gram11_left.bind (run row30654Orientation.signs 2 0x63b8a586) = box30654_3_gram12_run0 :=
  box30654_3_gram12_run0_eq

private def box30654_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram12_run0 0 0 6 7 (63937605559042) false).map Grid.toRows)
private def box30654_3_gram12_left : Option (Grid 12) := box30654_3_gram12_leftRows.map Grid.ofRows
private theorem box30654_3_gram12_left_eq : splitChild? row30654Orientation.signs box30654_3_gram12_run0 0 0 6 7 (63937605559042) false = box30654_3_gram12_left := by decide +kernel

private def box30654_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram12_run0 0 0 6 7 (63937605559042) true).map Grid.toRows)
private def box30654_3_gram12_right : Option (Grid 12) := box30654_3_gram12_rightRows.map Grid.ofRows
private theorem box30654_3_gram12_right_eq : splitChild? row30654Orientation.signs box30654_3_gram12_run0 0 0 6 7 (63937605559042) true = box30654_3_gram12_right := by decide +kernel

private def box30654_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram12_left.bind (run row30654Orientation.signs 23 0xb3a9a3b682b6b5a675a6ba76b876b27676b2b27676b2b46263a864a7a3b6b27676b263a8ba76b27676b2ba72b276))).map Grid.toRows)
private def box30654_3_gram13_run0 : Option (Grid 12) := box30654_3_gram13_run0Rows.map Grid.ofRows
private theorem box30654_3_gram13_run0_eq : (box30654_3_gram12_left.bind (run row30654Orientation.signs 23 0xb3a9a3b682b6b5a675a6ba76b876b27676b2b27676b2b46263a864a7a3b6b27676b263a8ba76b27676b2ba72b276)) = box30654_3_gram13_run0 := by decide +kernel

private theorem box30654_3_gram13_run : box30654_3_gram12_left.bind (run row30654Orientation.signs 23 0xb3a9a3b682b6b5a675a6ba76b876b27676b2b27676b2b46263a864a7a3b6b27676b263a8ba76b27676b2ba72b276) = box30654_3_gram13_run0 :=
  box30654_3_gram13_run0_eq

private def box30654_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram13_run0 0 0 6 8 (-87492275760244) false).map Grid.toRows)
private def box30654_3_gram13_left : Option (Grid 12) := box30654_3_gram13_leftRows.map Grid.ofRows
private theorem box30654_3_gram13_left_eq : splitChild? row30654Orientation.signs box30654_3_gram13_run0 0 0 6 8 (-87492275760244) false = box30654_3_gram13_left := by decide +kernel

private def box30654_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram13_run0 0 0 6 8 (-87492275760244) true).map Grid.toRows)
private def box30654_3_gram13_right : Option (Grid 12) := box30654_3_gram13_rightRows.map Grid.ofRows
private theorem box30654_3_gram13_right_eq : splitChild? row30654Orientation.signs box30654_3_gram13_run0 0 0 6 8 (-87492275760244) true = box30654_3_gram13_right := by decide +kernel

private def box30654_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram13_left.bind (run row30654Orientation.signs 29 0x80424051504142a7a2b654a6ba768476827680b350b376b2b082b0728032a4b932b6b876827632b563b853b852b863a853a864a7b5a6a786a586))).map Grid.toRows)
private def box30654_3_gram14_run0 : Option (Grid 12) := box30654_3_gram14_run0Rows.map Grid.ofRows
private theorem box30654_3_gram14_run0_eq : (box30654_3_gram13_left.bind (run row30654Orientation.signs 29 0x80424051504142a7a2b654a6ba768476827680b350b376b2b082b0728032a4b932b6b876827632b563b853b852b863a853a864a7b5a6a786a586)) = box30654_3_gram14_run0 := by decide +kernel

private theorem box30654_3_gram14_run : box30654_3_gram13_left.bind (run row30654Orientation.signs 29 0x80424051504142a7a2b654a6ba768476827680b350b376b2b082b0728032a4b932b6b876827632b563b853b852b863a853a864a7b5a6a786a586) = box30654_3_gram14_run0 :=
  box30654_3_gram14_run0_eq

def box30654_3_gram14 : Tree 12 := .close 29 0x80424051504142a7a2b654a6ba768476827680b350b376b2b082b0728032a4b932b6b876827632b563b853b852b863a853a864a7b5a6a786a586
private theorem box30654_3_gram14_checked : box30654_3_gram14.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box30654_3_gram14_run (by decide +kernel)

private def box30654_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram13_right.bind (run row30654Orientation.signs 32 0x20a4a0834082a0728072a062706260427032405164a7a2b67386ba7632b580b350b376b254a2b082b072b06260527032a4b9b3a973b863b853b832b842a75287a2b6a786a58675867386ba76b8768476b276827632b576b2))).map Grid.toRows)
private def box30654_3_gram15_run0 : Option (Grid 12) := box30654_3_gram15_run0Rows.map Grid.ofRows
private theorem box30654_3_gram15_run0_eq : (box30654_3_gram13_right.bind (run row30654Orientation.signs 32 0x20a4a0834082a0728072a062706260427032405164a7a2b67386ba7632b580b350b376b254a2b082b072b06260527032a4b9b3a973b863b853b832b842a75287a2b6a786a58675867386ba76b8768476b276827632b576b2)) = box30654_3_gram15_run0 := by decide +kernel

private def box30654_3_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram15_run0.bind (run row30654Orientation.signs 12 0x20a4a0834082a0728072a062706260427032405164a7a2b6))).map Grid.toRows)
private def box30654_3_gram15_run32 : Option (Grid 12) := box30654_3_gram15_run32Rows.map Grid.ofRows
private theorem box30654_3_gram15_run32_eq : (box30654_3_gram15_run0.bind (run row30654Orientation.signs 12 0x20a4a0834082a0728072a062706260427032405164a7a2b6)) = box30654_3_gram15_run32 := by decide +kernel

private theorem box30654_3_gram15_run : box30654_3_gram13_right.bind (run row30654Orientation.signs 44 0x20a4a0834082a0728072a062706260427032405164a7a2b67386ba7632b580b350b376b254a2b082b072b06260527032a4b9b3a973b863b853b832b842a75287a2b6a786a58675867386ba76b8768476b276827632b576b2) = box30654_3_gram15_run32 :=
  run_from_eq row30654Orientation.signs 32 12 0x20a4a0834082a0728072a062706260427032405164a7a2b67386ba7632b580b350b376b254a2b082b072b06260527032a4b9b3a973b863b853b832b842a75287a2b6a786a58675867386ba76b8768476b276827632b576b2 box30654_3_gram15_run0_eq (box30654_3_gram15_run32_eq)

def box30654_3_gram15 : Tree 12 := .close 44 0x20a4a0834082a0728072a062706260427032405164a7a2b67386ba7632b580b350b376b254a2b082b072b06260527032a4b9b3a973b863b853b832b842a75287a2b6a786a58675867386ba76b8768476b276827632b576b2
private theorem box30654_3_gram15_checked : box30654_3_gram15.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box30654_3_gram15_run (by decide +kernel)

def box30654_3_gram13 : Tree 12 := .split 23 0xb3a9a3b682b6b5a675a6ba76b876b27676b2b27676b2b46263a864a7a3b6b27676b263a8ba76b27676b2ba72b276 6 8 (-87492275760244) box30654_3_gram14 box30654_3_gram15
private theorem box30654_3_gram13_checked : box30654_3_gram13.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box30654_3_gram13_run box30654_3_gram13_left_eq box30654_3_gram13_right_eq box30654_3_gram14_checked box30654_3_gram15_checked

private theorem box30654_3_gram16_run : box30654_3_gram12_right.bind (run row30654Orientation.signs 0 0x0) = box30654_3_gram12_right :=
  run_from_zero row30654Orientation.signs 0 box30654_3_gram12_right

private def box30654_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram12_right 0 0 6 7 (87492275760242) false).map Grid.toRows)
private def box30654_3_gram16_left : Option (Grid 12) := box30654_3_gram16_leftRows.map Grid.ofRows
private theorem box30654_3_gram16_left_eq : splitChild? row30654Orientation.signs box30654_3_gram12_right 0 0 6 7 (87492275760242) false = box30654_3_gram16_left := by decide +kernel

private def box30654_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram12_right 0 0 6 7 (87492275760242) true).map Grid.toRows)
private def box30654_3_gram16_right : Option (Grid 12) := box30654_3_gram16_rightRows.map Grid.ofRows
private theorem box30654_3_gram16_right_eq : splitChild? row30654Orientation.signs box30654_3_gram12_right 0 0 6 7 (87492275760242) true = box30654_3_gram16_right := by decide +kernel

private def box30654_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram16_left.bind (run row30654Orientation.signs 2 0xba72b276))).map Grid.toRows)
private def box30654_3_gram17_run0 : Option (Grid 12) := box30654_3_gram17_run0Rows.map Grid.ofRows
private theorem box30654_3_gram17_run0_eq : (box30654_3_gram16_left.bind (run row30654Orientation.signs 2 0xba72b276)) = box30654_3_gram17_run0 := by decide +kernel

private theorem box30654_3_gram17_run : box30654_3_gram16_left.bind (run row30654Orientation.signs 2 0xba72b276) = box30654_3_gram17_run0 :=
  box30654_3_gram17_run0_eq

private def box30654_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram17_run0 0 0 6 8 (-87492275760244) false).map Grid.toRows)
private def box30654_3_gram17_left : Option (Grid 12) := box30654_3_gram17_leftRows.map Grid.ofRows
private theorem box30654_3_gram17_left_eq : splitChild? row30654Orientation.signs box30654_3_gram17_run0 0 0 6 8 (-87492275760244) false = box30654_3_gram17_left := by decide +kernel

private def box30654_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram17_run0 0 0 6 8 (-87492275760244) true).map Grid.toRows)
private def box30654_3_gram17_right : Option (Grid 12) := box30654_3_gram17_rightRows.map Grid.ofRows
private theorem box30654_3_gram17_right_eq : splitChild? row30654Orientation.signs box30654_3_gram17_run0 0 0 6 8 (-87492275760244) true = box30654_3_gram17_right := by decide +kernel

private def box30654_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram17_left.bind (run row30654Orientation.signs 3 0x63b863a8a586))).map Grid.toRows)
private def box30654_3_gram18_run0 : Option (Grid 12) := box30654_3_gram18_run0Rows.map Grid.ofRows
private theorem box30654_3_gram18_run0_eq : (box30654_3_gram17_left.bind (run row30654Orientation.signs 3 0x63b863a8a586)) = box30654_3_gram18_run0 := by decide +kernel

private theorem box30654_3_gram18_run : box30654_3_gram17_left.bind (run row30654Orientation.signs 3 0x63b863a8a586) = box30654_3_gram18_run0 :=
  box30654_3_gram18_run0_eq

private def box30654_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram18_run0 0 0 6 7 (75714940659642) false).map Grid.toRows)
private def box30654_3_gram18_left : Option (Grid 12) := box30654_3_gram18_leftRows.map Grid.ofRows
private theorem box30654_3_gram18_left_eq : splitChild? row30654Orientation.signs box30654_3_gram18_run0 0 0 6 7 (75714940659642) false = box30654_3_gram18_left := by decide +kernel

private def box30654_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram18_run0 0 0 6 7 (75714940659642) true).map Grid.toRows)
private def box30654_3_gram18_right : Option (Grid 12) := box30654_3_gram18_rightRows.map Grid.ofRows
private theorem box30654_3_gram18_right_eq : splitChild? row30654Orientation.signs box30654_3_gram18_run0 0 0 6 7 (75714940659642) true = box30654_3_gram18_right := by decide +kernel

private def box30654_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram18_left.bind (run row30654Orientation.signs 6 0xa4b9a3b6b4a6ba7664a775a6))).map Grid.toRows)
private def box30654_3_gram19_run0 : Option (Grid 12) := box30654_3_gram19_run0Rows.map Grid.ofRows
private theorem box30654_3_gram19_run0_eq : (box30654_3_gram18_left.bind (run row30654Orientation.signs 6 0xa4b9a3b6b4a6ba7664a775a6)) = box30654_3_gram19_run0 := by decide +kernel

private theorem box30654_3_gram19_run : box30654_3_gram18_left.bind (run row30654Orientation.signs 6 0xa4b9a3b6b4a6ba7664a775a6) = box30654_3_gram19_run0 :=
  box30654_3_gram19_run0_eq

private def box30654_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram19_run0 0 0 6 8 (-99269610860844) false).map Grid.toRows)
private def box30654_3_gram19_left : Option (Grid 12) := box30654_3_gram19_leftRows.map Grid.ofRows
private theorem box30654_3_gram19_left_eq : splitChild? row30654Orientation.signs box30654_3_gram19_run0 0 0 6 8 (-99269610860844) false = box30654_3_gram19_left := by decide +kernel

private def box30654_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram19_run0 0 0 6 8 (-99269610860844) true).map Grid.toRows)
private def box30654_3_gram19_right : Option (Grid 12) := box30654_3_gram19_rightRows.map Grid.ofRows
private theorem box30654_3_gram19_right_eq : splitChild? row30654Orientation.signs box30654_3_gram19_run0 0 0 6 8 (-99269610860844) true = box30654_3_gram19_right := by decide +kernel

private def box30654_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram19_left.bind (run row30654Orientation.signs 19 0x3210317571a421a4a2b632b67386a175a174715463b863a853a854a775a6a786a5867586b876))).map Grid.toRows)
private def box30654_3_gram20_run0 : Option (Grid 12) := box30654_3_gram20_run0Rows.map Grid.ofRows
private theorem box30654_3_gram20_run0_eq : (box30654_3_gram19_left.bind (run row30654Orientation.signs 19 0x3210317571a421a4a2b632b67386a175a174715463b863a853a854a775a6a786a5867586b876)) = box30654_3_gram20_run0 := by decide +kernel

private theorem box30654_3_gram20_run : box30654_3_gram19_left.bind (run row30654Orientation.signs 19 0x3210317571a421a4a2b632b67386a175a174715463b863a853a854a775a6a786a5867586b876) = box30654_3_gram20_run0 :=
  box30654_3_gram20_run0_eq

def box30654_3_gram20 : Tree 12 := .close 19 0x3210317571a421a4a2b632b67386a175a174715463b863a853a854a775a6a786a5867586b876
private theorem box30654_3_gram20_checked : box30654_3_gram20.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box30654_3_gram20_run (by decide +kernel)

private def box30654_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram19_right.bind (run row30654Orientation.signs 21 0x5321213031203210317571a421a4a2b632b673865276a175a165715463a853a854a775a6a786a5867586))).map Grid.toRows)
private def box30654_3_gram21_run0 : Option (Grid 12) := box30654_3_gram21_run0Rows.map Grid.ofRows
private theorem box30654_3_gram21_run0_eq : (box30654_3_gram19_right.bind (run row30654Orientation.signs 21 0x5321213031203210317571a421a4a2b632b673865276a175a165715463a853a854a775a6a786a5867586)) = box30654_3_gram21_run0 := by decide +kernel

private theorem box30654_3_gram21_run : box30654_3_gram19_right.bind (run row30654Orientation.signs 21 0x5321213031203210317571a421a4a2b632b673865276a175a165715463a853a854a775a6a786a5867586) = box30654_3_gram21_run0 :=
  box30654_3_gram21_run0_eq

def box30654_3_gram21 : Tree 12 := .close 21 0x5321213031203210317571a421a4a2b632b673865276a175a165715463a853a854a775a6a786a5867586
private theorem box30654_3_gram21_checked : box30654_3_gram21.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box30654_3_gram21_run (by decide +kernel)

def box30654_3_gram19 : Tree 12 := .split 6 0xa4b9a3b6b4a6ba7664a775a6 6 8 (-99269610860844) box30654_3_gram20 box30654_3_gram21
private theorem box30654_3_gram19_checked : box30654_3_gram19.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram18_left = true :=
  Tree.checkToFrom_split_eq box30654_3_gram19_run box30654_3_gram19_left_eq box30654_3_gram19_right_eq box30654_3_gram20_checked box30654_3_gram21_checked

private def box30654_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram18_right.bind (run row30654Orientation.signs 10 0xb476a4b964b742b7a3b6b46264a775a6ba76b276))).map Grid.toRows)
private def box30654_3_gram22_run0 : Option (Grid 12) := box30654_3_gram22_run0Rows.map Grid.ofRows
private theorem box30654_3_gram22_run0_eq : (box30654_3_gram18_right.bind (run row30654Orientation.signs 10 0xb476a4b964b742b7a3b6b46264a775a6ba76b276)) = box30654_3_gram22_run0 := by decide +kernel

private theorem box30654_3_gram22_run : box30654_3_gram18_right.bind (run row30654Orientation.signs 10 0xb476a4b964b742b7a3b6b46264a775a6ba76b276) = box30654_3_gram22_run0 :=
  box30654_3_gram22_run0_eq

private def box30654_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram22_run0 0 0 6 8 (-99269610860844) false).map Grid.toRows)
private def box30654_3_gram22_left : Option (Grid 12) := box30654_3_gram22_leftRows.map Grid.ofRows
private theorem box30654_3_gram22_left_eq : splitChild? row30654Orientation.signs box30654_3_gram22_run0 0 0 6 8 (-99269610860844) false = box30654_3_gram22_left := by decide +kernel

private def box30654_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram22_run0 0 0 6 8 (-99269610860844) true).map Grid.toRows)
private def box30654_3_gram22_right : Option (Grid 12) := box30654_3_gram22_rightRows.map Grid.ofRows
private theorem box30654_3_gram22_right_eq : splitChild? row30654Orientation.signs box30654_3_gram22_run0 0 0 6 8 (-99269610860844) true = box30654_3_gram22_right := by decide +kernel

private def box30654_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram22_left.bind (run row30654Orientation.signs 24 0xa17571a4a1422130312032b6758631b5a175a165b1747154a4b9b3a963b863a853a8a2b6b5a675a654a6ba86a786a586))).map Grid.toRows)
private def box30654_3_gram23_run0 : Option (Grid 12) := box30654_3_gram23_run0Rows.map Grid.ofRows
private theorem box30654_3_gram23_run0_eq : (box30654_3_gram22_left.bind (run row30654Orientation.signs 24 0xa17571a4a1422130312032b6758631b5a175a165b1747154a4b9b3a963b863a853a8a2b6b5a675a654a6ba86a786a586)) = box30654_3_gram23_run0 := by decide +kernel

private theorem box30654_3_gram23_run : box30654_3_gram22_left.bind (run row30654Orientation.signs 24 0xa17571a4a1422130312032b6758631b5a175a165b1747154a4b9b3a963b863a853a8a2b6b5a675a654a6ba86a786a586) = box30654_3_gram23_run0 :=
  box30654_3_gram23_run0_eq

def box30654_3_gram23 : Tree 12 := .close 24 0xa17571a4a1422130312032b6758631b5a175a165b1747154a4b9b3a963b863a853a8a2b6b5a675a654a6ba86a786a586
private theorem box30654_3_gram23_checked : box30654_3_gram23.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram22_left = true :=
  Tree.checkToFrom_close_eq box30654_3_gram23_run (by decide +kernel)

private def box30654_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram22_right.bind (run row30654Orientation.signs 16 0x3210317571a421a4a2b632b67386a175a174715463a853a854a6a786a5867586))).map Grid.toRows)
private def box30654_3_gram24_run0 : Option (Grid 12) := box30654_3_gram24_run0Rows.map Grid.ofRows
private theorem box30654_3_gram24_run0_eq : (box30654_3_gram22_right.bind (run row30654Orientation.signs 16 0x3210317571a421a4a2b632b67386a175a174715463a853a854a6a786a5867586)) = box30654_3_gram24_run0 := by decide +kernel

private theorem box30654_3_gram24_run : box30654_3_gram22_right.bind (run row30654Orientation.signs 16 0x3210317571a421a4a2b632b67386a175a174715463a853a854a6a786a5867586) = box30654_3_gram24_run0 :=
  box30654_3_gram24_run0_eq

def box30654_3_gram24 : Tree 12 := .close 16 0x3210317571a421a4a2b632b67386a175a174715463a853a854a6a786a5867586
private theorem box30654_3_gram24_checked : box30654_3_gram24.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram22_right = true :=
  Tree.checkToFrom_close_eq box30654_3_gram24_run (by decide +kernel)

def box30654_3_gram22 : Tree 12 := .split 10 0xb476a4b964b742b7a3b6b46264a775a6ba76b276 6 8 (-99269610860844) box30654_3_gram23 box30654_3_gram24
private theorem box30654_3_gram22_checked : box30654_3_gram22.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram18_right = true :=
  Tree.checkToFrom_split_eq box30654_3_gram22_run box30654_3_gram22_left_eq box30654_3_gram22_right_eq box30654_3_gram23_checked box30654_3_gram24_checked

def box30654_3_gram18 : Tree 12 := .split 3 0x63b863a8a586 6 7 (75714940659642) box30654_3_gram19 box30654_3_gram22
private theorem box30654_3_gram18_checked : box30654_3_gram18.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram17_left = true :=
  Tree.checkToFrom_split_eq box30654_3_gram18_run box30654_3_gram18_left_eq box30654_3_gram18_right_eq box30654_3_gram19_checked box30654_3_gram22_checked

private def box30654_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram17_right.bind (run row30654Orientation.signs 9 0x63a864b7a365b46263a864a782b675a6a586))).map Grid.toRows)
private def box30654_3_gram25_run0 : Option (Grid 12) := box30654_3_gram25_run0Rows.map Grid.ofRows
private theorem box30654_3_gram25_run0_eq : (box30654_3_gram17_right.bind (run row30654Orientation.signs 9 0x63a864b7a365b46263a864a782b675a6a586)) = box30654_3_gram25_run0 := by decide +kernel

private theorem box30654_3_gram25_run : box30654_3_gram17_right.bind (run row30654Orientation.signs 9 0x63a864b7a365b46263a864a782b675a6a586) = box30654_3_gram25_run0 :=
  box30654_3_gram25_run0_eq

private def box30654_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram25_run0 0 0 6 8 (-75714940659644) false).map Grid.toRows)
private def box30654_3_gram25_left : Option (Grid 12) := box30654_3_gram25_leftRows.map Grid.ofRows
private theorem box30654_3_gram25_left_eq : splitChild? row30654Orientation.signs box30654_3_gram25_run0 0 0 6 8 (-75714940659644) false = box30654_3_gram25_left := by decide +kernel

private def box30654_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram25_run0 0 0 6 8 (-75714940659644) true).map Grid.toRows)
private def box30654_3_gram25_right : Option (Grid 12) := box30654_3_gram25_rightRows.map Grid.ofRows
private theorem box30654_3_gram25_right_eq : splitChild? row30654Orientation.signs box30654_3_gram25_run0 0 0 6 8 (-75714940659644) true = box30654_3_gram25_right := by decide +kernel

private def box30654_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram25_left.bind (run row30654Orientation.signs 9 0xa4b9b3a963a853a8a3b6b4a6ba86a586b876))).map Grid.toRows)
private def box30654_3_gram26_run0 : Option (Grid 12) := box30654_3_gram26_run0Rows.map Grid.ofRows
private theorem box30654_3_gram26_run0_eq : (box30654_3_gram25_left.bind (run row30654Orientation.signs 9 0xa4b9b3a963a853a8a3b6b4a6ba86a586b876)) = box30654_3_gram26_run0 := by decide +kernel

private theorem box30654_3_gram26_run : box30654_3_gram25_left.bind (run row30654Orientation.signs 9 0xa4b9b3a963a853a8a3b6b4a6ba86a586b876) = box30654_3_gram26_run0 :=
  box30654_3_gram26_run0_eq

private def box30654_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram26_run0 0 0 6 7 (75714940659642) false).map Grid.toRows)
private def box30654_3_gram26_left : Option (Grid 12) := box30654_3_gram26_leftRows.map Grid.ofRows
private theorem box30654_3_gram26_left_eq : splitChild? row30654Orientation.signs box30654_3_gram26_run0 0 0 6 7 (75714940659642) false = box30654_3_gram26_left := by decide +kernel

private def box30654_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram26_run0 0 0 6 7 (75714940659642) true).map Grid.toRows)
private def box30654_3_gram26_right : Option (Grid 12) := box30654_3_gram26_rightRows.map Grid.ofRows
private theorem box30654_3_gram26_right_eq : splitChild? row30654Orientation.signs box30654_3_gram26_run0 0 0 6 7 (75714940659642) true = box30654_3_gram26_right := by decide +kernel

private def box30654_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram26_left.bind (run row30654Orientation.signs 27 0x5321213031203210317571a421a4a1656184847632b58175715454a2a4b964a75287a2b6b5a6ba86a78675867386ba76b876b2768276))).map Grid.toRows)
private def box30654_3_gram27_run0 : Option (Grid 12) := box30654_3_gram27_run0Rows.map Grid.ofRows
private theorem box30654_3_gram27_run0_eq : (box30654_3_gram26_left.bind (run row30654Orientation.signs 27 0x5321213031203210317571a421a4a1656184847632b58175715454a2a4b964a75287a2b6b5a6ba86a78675867386ba76b876b2768276)) = box30654_3_gram27_run0 := by decide +kernel

private theorem box30654_3_gram27_run : box30654_3_gram26_left.bind (run row30654Orientation.signs 27 0x5321213031203210317571a421a4a1656184847632b58175715454a2a4b964a75287a2b6b5a6ba86a78675867386ba76b876b2768276) = box30654_3_gram27_run0 :=
  box30654_3_gram27_run0_eq

def box30654_3_gram27 : Tree 12 := .close 27 0x5321213031203210317571a421a4a1656184847632b58175715454a2a4b964a75287a2b6b5a6ba86a78675867386ba76b876b2768276
private theorem box30654_3_gram27_checked : box30654_3_gram27.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram26_left = true :=
  Tree.checkToFrom_close_eq box30654_3_gram27_run (by decide +kernel)

private def box30654_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram26_right.bind (run row30654Orientation.signs 32 0x205150415231403154214321213031203210317571a421a4a175a16561847154405132b654a6738684768175715463b853b864b742b764a754a75287a2b6a7867586b876b2768276))).map Grid.toRows)
private def box30654_3_gram28_run0 : Option (Grid 12) := box30654_3_gram28_run0Rows.map Grid.ofRows
private theorem box30654_3_gram28_run0_eq : (box30654_3_gram26_right.bind (run row30654Orientation.signs 32 0x205150415231403154214321213031203210317571a421a4a175a16561847154405132b654a6738684768175715463b853b864b742b764a754a75287a2b6a7867586b876b2768276)) = box30654_3_gram28_run0 := by decide +kernel

private def box30654_3_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram28_run0.bind (run row30654Orientation.signs 4 0x2051504152314031))).map Grid.toRows)
private def box30654_3_gram28_run32 : Option (Grid 12) := box30654_3_gram28_run32Rows.map Grid.ofRows
private theorem box30654_3_gram28_run32_eq : (box30654_3_gram28_run0.bind (run row30654Orientation.signs 4 0x2051504152314031)) = box30654_3_gram28_run32 := by decide +kernel

private theorem box30654_3_gram28_run : box30654_3_gram26_right.bind (run row30654Orientation.signs 36 0x205150415231403154214321213031203210317571a421a4a175a16561847154405132b654a6738684768175715463b853b864b742b764a754a75287a2b6a7867586b876b2768276) = box30654_3_gram28_run32 :=
  run_from_eq row30654Orientation.signs 32 4 0x205150415231403154214321213031203210317571a421a4a175a16561847154405132b654a6738684768175715463b853b864b742b764a754a75287a2b6a7867586b876b2768276 box30654_3_gram28_run0_eq (box30654_3_gram28_run32_eq)

def box30654_3_gram28 : Tree 12 := .close 36 0x205150415231403154214321213031203210317571a421a4a175a16561847154405132b654a6738684768175715463b853b864b742b764a754a75287a2b6a7867586b876b2768276
private theorem box30654_3_gram28_checked : box30654_3_gram28.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram26_right = true :=
  Tree.checkToFrom_close_eq box30654_3_gram28_run (by decide +kernel)

def box30654_3_gram26 : Tree 12 := .split 9 0xa4b9b3a963a853a8a3b6b4a6ba86a586b876 6 7 (75714940659642) box30654_3_gram27 box30654_3_gram28
private theorem box30654_3_gram26_checked : box30654_3_gram26.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram25_left = true :=
  Tree.checkToFrom_split_eq box30654_3_gram26_run box30654_3_gram26_left_eq box30654_3_gram26_right_eq box30654_3_gram27_checked box30654_3_gram28_checked

private def box30654_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram25_right.bind (run row30654Orientation.signs 8 0xa4b9b3a963a8a3b6b4a6ba86a586b876))).map Grid.toRows)
private def box30654_3_gram29_run0 : Option (Grid 12) := box30654_3_gram29_run0Rows.map Grid.ofRows
private theorem box30654_3_gram29_run0_eq : (box30654_3_gram25_right.bind (run row30654Orientation.signs 8 0xa4b9b3a963a8a3b6b4a6ba86a586b876)) = box30654_3_gram29_run0 := by decide +kernel

private theorem box30654_3_gram29_run : box30654_3_gram25_right.bind (run row30654Orientation.signs 8 0xa4b9b3a963a8a3b6b4a6ba86a586b876) = box30654_3_gram29_run0 :=
  box30654_3_gram29_run0_eq

private def box30654_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram29_run0 0 0 6 7 (75714940659642) false).map Grid.toRows)
private def box30654_3_gram29_left : Option (Grid 12) := box30654_3_gram29_leftRows.map Grid.ofRows
private theorem box30654_3_gram29_left_eq : splitChild? row30654Orientation.signs box30654_3_gram29_run0 0 0 6 7 (75714940659642) false = box30654_3_gram29_left := by decide +kernel

private def box30654_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram29_run0 0 0 6 7 (75714940659642) true).map Grid.toRows)
private def box30654_3_gram29_right : Option (Grid 12) := box30654_3_gram29_rightRows.map Grid.ofRows
private theorem box30654_3_gram29_right_eq : splitChild? row30654Orientation.signs box30654_3_gram29_run0 0 0 6 7 (75714940659642) true = box30654_3_gram29_right := by decide +kernel

private def box30654_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram29_left.bind (run row30654Orientation.signs 28 0x70646083806370637082807270626042405180b350b3b0627386607354a2708263b864a75287a2b6b5a6ba86a78675867386b876b2768276))).map Grid.toRows)
private def box30654_3_gram30_run0 : Option (Grid 12) := box30654_3_gram30_run0Rows.map Grid.ofRows
private theorem box30654_3_gram30_run0_eq : (box30654_3_gram29_left.bind (run row30654Orientation.signs 28 0x70646083806370637082807270626042405180b350b3b0627386607354a2708263b864a75287a2b6b5a6ba86a78675867386b876b2768276)) = box30654_3_gram30_run0 := by decide +kernel

private theorem box30654_3_gram30_run : box30654_3_gram29_left.bind (run row30654Orientation.signs 28 0x70646083806370637082807270626042405180b350b3b0627386607354a2708263b864a75287a2b6b5a6ba86a78675867386b876b2768276) = box30654_3_gram30_run0 :=
  box30654_3_gram30_run0_eq

def box30654_3_gram30 : Tree 12 := .close 28 0x70646083806370637082807270626042405180b350b3b0627386607354a2708263b864a75287a2b6b5a6ba86a78675867386b876b2768276
private theorem box30654_3_gram30_checked : box30654_3_gram30.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram29_left = true :=
  Tree.checkToFrom_close_eq box30654_3_gram30_run (by decide +kernel)

private def box30654_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram29_right.bind (run row30654Orientation.signs 32 0xa152a14252415231213031203210317571a421a4a1656184738684768175715454a263b853b832b864b742b764a742a75287a2b6ba86a7867586b876b2768276))).map Grid.toRows)
private def box30654_3_gram31_run0 : Option (Grid 12) := box30654_3_gram31_run0Rows.map Grid.ofRows
private theorem box30654_3_gram31_run0_eq : (box30654_3_gram29_right.bind (run row30654Orientation.signs 32 0xa152a14252415231213031203210317571a421a4a1656184738684768175715454a263b853b832b864b742b764a742a75287a2b6ba86a7867586b876b2768276)) = box30654_3_gram31_run0 := by decide +kernel

private theorem box30654_3_gram31_run : box30654_3_gram29_right.bind (run row30654Orientation.signs 32 0xa152a14252415231213031203210317571a421a4a1656184738684768175715454a263b853b832b864b742b764a742a75287a2b6ba86a7867586b876b2768276) = box30654_3_gram31_run0 :=
  box30654_3_gram31_run0_eq

def box30654_3_gram31 : Tree 12 := .close 32 0xa152a14252415231213031203210317571a421a4a1656184738684768175715454a263b853b832b864b742b764a742a75287a2b6ba86a7867586b876b2768276
private theorem box30654_3_gram31_checked : box30654_3_gram31.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram29_right = true :=
  Tree.checkToFrom_close_eq box30654_3_gram31_run (by decide +kernel)

def box30654_3_gram29 : Tree 12 := .split 8 0xa4b9b3a963a8a3b6b4a6ba86a586b876 6 7 (75714940659642) box30654_3_gram30 box30654_3_gram31
private theorem box30654_3_gram29_checked : box30654_3_gram29.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram25_right = true :=
  Tree.checkToFrom_split_eq box30654_3_gram29_run box30654_3_gram29_left_eq box30654_3_gram29_right_eq box30654_3_gram30_checked box30654_3_gram31_checked

def box30654_3_gram25 : Tree 12 := .split 9 0x63a864b7a365b46263a864a782b675a6a586 6 8 (-75714940659644) box30654_3_gram26 box30654_3_gram29
private theorem box30654_3_gram25_checked : box30654_3_gram25.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram17_right = true :=
  Tree.checkToFrom_split_eq box30654_3_gram25_run box30654_3_gram25_left_eq box30654_3_gram25_right_eq box30654_3_gram26_checked box30654_3_gram29_checked

def box30654_3_gram17 : Tree 12 := .split 2 0xba72b276 6 8 (-87492275760244) box30654_3_gram18 box30654_3_gram25
private theorem box30654_3_gram17_checked : box30654_3_gram17.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram16_left = true :=
  Tree.checkToFrom_split_eq box30654_3_gram17_run box30654_3_gram17_left_eq box30654_3_gram17_right_eq box30654_3_gram18_checked box30654_3_gram25_checked

private def box30654_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram16_right.bind (run row30654Orientation.signs 5 0x64b7ba72b46264a7b276))).map Grid.toRows)
private def box30654_3_gram32_run0 : Option (Grid 12) := box30654_3_gram32_run0Rows.map Grid.ofRows
private theorem box30654_3_gram32_run0_eq : (box30654_3_gram16_right.bind (run row30654Orientation.signs 5 0x64b7ba72b46264a7b276)) = box30654_3_gram32_run0 := by decide +kernel

private theorem box30654_3_gram32_run : box30654_3_gram16_right.bind (run row30654Orientation.signs 5 0x64b7ba72b46264a7b276) = box30654_3_gram32_run0 :=
  box30654_3_gram32_run0_eq

private def box30654_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram32_run0 0 0 6 8 (-87492275760244) false).map Grid.toRows)
private def box30654_3_gram32_left : Option (Grid 12) := box30654_3_gram32_leftRows.map Grid.ofRows
private theorem box30654_3_gram32_left_eq : splitChild? row30654Orientation.signs box30654_3_gram32_run0 0 0 6 8 (-87492275760244) false = box30654_3_gram32_left := by decide +kernel

private def box30654_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram32_run0 0 0 6 8 (-87492275760244) true).map Grid.toRows)
private def box30654_3_gram32_right : Option (Grid 12) := box30654_3_gram32_rightRows.map Grid.ofRows
private theorem box30654_3_gram32_right_eq : splitChild? row30654Orientation.signs box30654_3_gram32_run0 0 0 6 8 (-87492275760244) true = box30654_3_gram32_right := by decide +kernel

private def box30654_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram32_left.bind (run row30654Orientation.signs 8 0x213032b663a853a8a36563b863a8a586))).map Grid.toRows)
private def box30654_3_gram33_run0 : Option (Grid 12) := box30654_3_gram33_run0Rows.map Grid.ofRows
private theorem box30654_3_gram33_run0_eq : (box30654_3_gram32_left.bind (run row30654Orientation.signs 8 0x213032b663a853a8a36563b863a8a586)) = box30654_3_gram33_run0 := by decide +kernel

private theorem box30654_3_gram33_run : box30654_3_gram32_left.bind (run row30654Orientation.signs 8 0x213032b663a853a8a36563b863a8a586) = box30654_3_gram33_run0 :=
  box30654_3_gram33_run0_eq

private def box30654_3_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram33_run0 0 0 6 7 (99269610860842) false).map Grid.toRows)
private def box30654_3_gram33_left : Option (Grid 12) := box30654_3_gram33_leftRows.map Grid.ofRows
private theorem box30654_3_gram33_left_eq : splitChild? row30654Orientation.signs box30654_3_gram33_run0 0 0 6 7 (99269610860842) false = box30654_3_gram33_left := by decide +kernel

private def box30654_3_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram33_run0 0 0 6 7 (99269610860842) true).map Grid.toRows)
private def box30654_3_gram33_right : Option (Grid 12) := box30654_3_gram33_rightRows.map Grid.ofRows
private theorem box30654_3_gram33_right_eq : splitChild? row30654Orientation.signs box30654_3_gram33_run0 0 0 6 7 (99269610860842) true = box30654_3_gram33_right := by decide +kernel

private def box30654_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram33_left.bind (run row30654Orientation.signs 5 0xa4b964b742b7ba76b476))).map Grid.toRows)
private def box30654_3_gram34_run0 : Option (Grid 12) := box30654_3_gram34_run0Rows.map Grid.ofRows
private theorem box30654_3_gram34_run0_eq : (box30654_3_gram33_left.bind (run row30654Orientation.signs 5 0xa4b964b742b7ba76b476)) = box30654_3_gram34_run0 := by decide +kernel

private theorem box30654_3_gram34_run : box30654_3_gram33_left.bind (run row30654Orientation.signs 5 0xa4b964b742b7ba76b476) = box30654_3_gram34_run0 :=
  box30654_3_gram34_run0_eq

private def box30654_3_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram34_run0 0 0 6 8 (-99269610860844) false).map Grid.toRows)
private def box30654_3_gram34_left : Option (Grid 12) := box30654_3_gram34_leftRows.map Grid.ofRows
private theorem box30654_3_gram34_left_eq : splitChild? row30654Orientation.signs box30654_3_gram34_run0 0 0 6 8 (-99269610860844) false = box30654_3_gram34_left := by decide +kernel

private def box30654_3_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram34_run0 0 0 6 8 (-99269610860844) true).map Grid.toRows)
private def box30654_3_gram34_right : Option (Grid 12) := box30654_3_gram34_rightRows.map Grid.ofRows
private theorem box30654_3_gram34_right_eq : splitChild? row30654Orientation.signs box30654_3_gram34_run0 0 0 6 8 (-99269610860844) true = box30654_3_gram34_right := by decide +kernel

private def box30654_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram34_left.bind (run row30654Orientation.signs 23 0xa4212130312032b631b5a175b174a1747154b143b3a963b863a853a84387a2b6b5a675a654a6ba86a58673868476))).map Grid.toRows)
private def box30654_3_gram35_run0 : Option (Grid 12) := box30654_3_gram35_run0Rows.map Grid.ofRows
private theorem box30654_3_gram35_run0_eq : (box30654_3_gram34_left.bind (run row30654Orientation.signs 23 0xa4212130312032b631b5a175b174a1747154b143b3a963b863a853a84387a2b6b5a675a654a6ba86a58673868476)) = box30654_3_gram35_run0 := by decide +kernel

private theorem box30654_3_gram35_run : box30654_3_gram34_left.bind (run row30654Orientation.signs 23 0xa4212130312032b631b5a175b174a1747154b143b3a963b863a853a84387a2b6b5a675a654a6ba86a58673868476) = box30654_3_gram35_run0 :=
  box30654_3_gram35_run0_eq

def box30654_3_gram35 : Tree 12 := .close 23 0xa4212130312032b631b5a175b174a1747154b143b3a963b863a853a84387a2b6b5a675a654a6ba86a58673868476
private theorem box30654_3_gram35_checked : box30654_3_gram35.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram34_left = true :=
  Tree.checkToFrom_close_eq box30654_3_gram35_run (by decide +kernel)

private def box30654_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram34_right.bind (run row30654Orientation.signs 21 0x3210317571a421a432b675867386a175a1657364715463b853b863a853a875a654a6a786a5867586b876))).map Grid.toRows)
private def box30654_3_gram36_run0 : Option (Grid 12) := box30654_3_gram36_run0Rows.map Grid.ofRows
private theorem box30654_3_gram36_run0_eq : (box30654_3_gram34_right.bind (run row30654Orientation.signs 21 0x3210317571a421a432b675867386a175a1657364715463b853b863a853a875a654a6a786a5867586b876)) = box30654_3_gram36_run0 := by decide +kernel

private theorem box30654_3_gram36_run : box30654_3_gram34_right.bind (run row30654Orientation.signs 21 0x3210317571a421a432b675867386a175a1657364715463b853b863a853a875a654a6a786a5867586b876) = box30654_3_gram36_run0 :=
  box30654_3_gram36_run0_eq

def box30654_3_gram36 : Tree 12 := .close 21 0x3210317571a421a432b675867386a175a1657364715463b853b863a853a875a654a6a786a5867586b876
private theorem box30654_3_gram36_checked : box30654_3_gram36.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram34_right = true :=
  Tree.checkToFrom_close_eq box30654_3_gram36_run (by decide +kernel)

def box30654_3_gram34 : Tree 12 := .split 5 0xa4b964b742b7ba76b476 6 8 (-99269610860844) box30654_3_gram35 box30654_3_gram36
private theorem box30654_3_gram34_checked : box30654_3_gram34.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram33_left = true :=
  Tree.checkToFrom_split_eq box30654_3_gram34_run box30654_3_gram34_left_eq box30654_3_gram34_right_eq box30654_3_gram35_checked box30654_3_gram36_checked

private def box30654_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram33_right.bind (run row30654Orientation.signs 20 0x5431312021a432b654a6a165614321303120a4b9b3a964b742b74387a2b632b67386ba768476b276))).map Grid.toRows)
private def box30654_3_gram37_run0 : Option (Grid 12) := box30654_3_gram37_run0Rows.map Grid.ofRows
private theorem box30654_3_gram37_run0_eq : (box30654_3_gram33_right.bind (run row30654Orientation.signs 20 0x5431312021a432b654a6a165614321303120a4b9b3a964b742b74387a2b632b67386ba768476b276)) = box30654_3_gram37_run0 := by decide +kernel

private theorem box30654_3_gram37_run : box30654_3_gram33_right.bind (run row30654Orientation.signs 20 0x5431312021a432b654a6a165614321303120a4b9b3a964b742b74387a2b632b67386ba768476b276) = box30654_3_gram37_run0 :=
  box30654_3_gram37_run0_eq

def box30654_3_gram37 : Tree 12 := .close 20 0x5431312021a432b654a6a165614321303120a4b9b3a964b742b74387a2b632b67386ba768476b276
private theorem box30654_3_gram37_checked : box30654_3_gram37.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram33_right = true :=
  Tree.checkToFrom_close_eq box30654_3_gram37_run (by decide +kernel)

def box30654_3_gram33 : Tree 12 := .split 8 0x213032b663a853a8a36563b863a8a586 6 7 (99269610860842) box30654_3_gram34 box30654_3_gram37
private theorem box30654_3_gram33_checked : box30654_3_gram33.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram32_left = true :=
  Tree.checkToFrom_split_eq box30654_3_gram33_run box30654_3_gram33_left_eq box30654_3_gram33_right_eq box30654_3_gram34_checked box30654_3_gram37_checked

private def box30654_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram32_right.bind (run row30654Orientation.signs 2 0xa5866385))).map Grid.toRows)
private def box30654_3_gram38_run0 : Option (Grid 12) := box30654_3_gram38_run0Rows.map Grid.ofRows
private theorem box30654_3_gram38_run0_eq : (box30654_3_gram32_right.bind (run row30654Orientation.signs 2 0xa5866385)) = box30654_3_gram38_run0 := by decide +kernel

private theorem box30654_3_gram38_run : box30654_3_gram32_right.bind (run row30654Orientation.signs 2 0xa5866385) = box30654_3_gram38_run0 :=
  box30654_3_gram38_run0_eq

private def box30654_3_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram38_run0 0 0 6 7 (99269610860842) false).map Grid.toRows)
private def box30654_3_gram38_left : Option (Grid 12) := box30654_3_gram38_leftRows.map Grid.ofRows
private theorem box30654_3_gram38_left_eq : splitChild? row30654Orientation.signs box30654_3_gram38_run0 0 0 6 7 (99269610860842) false = box30654_3_gram38_left := by decide +kernel

private def box30654_3_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram38_run0 0 0 6 7 (99269610860842) true).map Grid.toRows)
private def box30654_3_gram38_right : Option (Grid 12) := box30654_3_gram38_rightRows.map Grid.ofRows
private theorem box30654_3_gram38_right_eq : splitChild? row30654Orientation.signs box30654_3_gram38_run0 0 0 6 7 (99269610860842) true = box30654_3_gram38_right := by decide +kernel

private def box30654_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram38_left.bind (run row30654Orientation.signs 8 0xa4b964b742b7a2b682b675a6ba76b276))).map Grid.toRows)
private def box30654_3_gram39_run0 : Option (Grid 12) := box30654_3_gram39_run0Rows.map Grid.ofRows
private theorem box30654_3_gram39_run0_eq : (box30654_3_gram38_left.bind (run row30654Orientation.signs 8 0xa4b964b742b7a2b682b675a6ba76b276)) = box30654_3_gram39_run0 := by decide +kernel

private theorem box30654_3_gram39_run : box30654_3_gram38_left.bind (run row30654Orientation.signs 8 0xa4b964b742b7a2b682b675a6ba76b276) = box30654_3_gram39_run0 :=
  box30654_3_gram39_run0_eq

private def box30654_3_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram39_run0 0 0 6 8 (-75714940659644) false).map Grid.toRows)
private def box30654_3_gram39_left : Option (Grid 12) := box30654_3_gram39_leftRows.map Grid.ofRows
private theorem box30654_3_gram39_left_eq : splitChild? row30654Orientation.signs box30654_3_gram39_run0 0 0 6 8 (-75714940659644) false = box30654_3_gram39_left := by decide +kernel

private def box30654_3_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram39_run0 0 0 6 8 (-75714940659644) true).map Grid.toRows)
private def box30654_3_gram39_right : Option (Grid 12) := box30654_3_gram39_rightRows.map Grid.ofRows
private theorem box30654_3_gram39_right_eq : splitChild? row30654Orientation.signs box30654_3_gram39_run0 0 0 6 8 (-75714940659644) true = box30654_3_gram39_right := by decide +kernel

private def box30654_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram39_left.bind (run row30654Orientation.signs 19 0x3210317571a421a432b67386a175a165715463b853b863a8a3b654a6ba86a786a5867586b876))).map Grid.toRows)
private def box30654_3_gram40_run0 : Option (Grid 12) := box30654_3_gram40_run0Rows.map Grid.ofRows
private theorem box30654_3_gram40_run0_eq : (box30654_3_gram39_left.bind (run row30654Orientation.signs 19 0x3210317571a421a432b67386a175a165715463b853b863a8a3b654a6ba86a786a5867586b876)) = box30654_3_gram40_run0 := by decide +kernel

private theorem box30654_3_gram40_run : box30654_3_gram39_left.bind (run row30654Orientation.signs 19 0x3210317571a421a432b67386a175a165715463b853b863a8a3b654a6ba86a786a5867586b876) = box30654_3_gram40_run0 :=
  box30654_3_gram40_run0_eq

def box30654_3_gram40 : Tree 12 := .close 19 0x3210317571a421a432b67386a175a165715463b853b863a8a3b654a6ba86a786a5867586b876
private theorem box30654_3_gram40_checked : box30654_3_gram40.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram39_left = true :=
  Tree.checkToFrom_close_eq box30654_3_gram40_run (by decide +kernel)

private def box30654_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram39_right.bind (run row30654Orientation.signs 22 0x8042405180b350b3b082b0728032703232b854a673868476b3a963b842a7a3b682b6b5a6ba86a786b8768276))).map Grid.toRows)
private def box30654_3_gram41_run0 : Option (Grid 12) := box30654_3_gram41_run0Rows.map Grid.ofRows
private theorem box30654_3_gram41_run0_eq : (box30654_3_gram39_right.bind (run row30654Orientation.signs 22 0x8042405180b350b3b082b0728032703232b854a673868476b3a963b842a7a3b682b6b5a6ba86a786b8768276)) = box30654_3_gram41_run0 := by decide +kernel

private theorem box30654_3_gram41_run : box30654_3_gram39_right.bind (run row30654Orientation.signs 22 0x8042405180b350b3b082b0728032703232b854a673868476b3a963b842a7a3b682b6b5a6ba86a786b8768276) = box30654_3_gram41_run0 :=
  box30654_3_gram41_run0_eq

def box30654_3_gram41 : Tree 12 := .close 22 0x8042405180b350b3b082b0728032703232b854a673868476b3a963b842a7a3b682b6b5a6ba86a786b8768276
private theorem box30654_3_gram41_checked : box30654_3_gram41.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram39_right = true :=
  Tree.checkToFrom_close_eq box30654_3_gram41_run (by decide +kernel)

def box30654_3_gram39 : Tree 12 := .split 8 0xa4b964b742b7a2b682b675a6ba76b276 6 8 (-75714940659644) box30654_3_gram40 box30654_3_gram41
private theorem box30654_3_gram39_checked : box30654_3_gram39.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram38_left = true :=
  Tree.checkToFrom_split_eq box30654_3_gram39_run box30654_3_gram39_left_eq box30654_3_gram39_right_eq box30654_3_gram40_checked box30654_3_gram41_checked

private def box30654_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram38_right.bind (run row30654Orientation.signs 19 0x7042b3a996b796a764a797b4a7649764a36464b742b796a7a2b682b64386ba76b4768476b276))).map Grid.toRows)
private def box30654_3_gram42_run0 : Option (Grid 12) := box30654_3_gram42_run0Rows.map Grid.ofRows
private theorem box30654_3_gram42_run0_eq : (box30654_3_gram38_right.bind (run row30654Orientation.signs 19 0x7042b3a996b796a764a797b4a7649764a36464b742b796a7a2b682b64386ba76b4768476b276)) = box30654_3_gram42_run0 := by decide +kernel

private theorem box30654_3_gram42_run : box30654_3_gram38_right.bind (run row30654Orientation.signs 19 0x7042b3a996b796a764a797b4a7649764a36464b742b796a7a2b682b64386ba76b4768476b276) = box30654_3_gram42_run0 :=
  box30654_3_gram42_run0_eq

private def box30654_3_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram42_run0 0 0 6 8 (-75714940659644) false).map Grid.toRows)
private def box30654_3_gram42_left : Option (Grid 12) := box30654_3_gram42_leftRows.map Grid.ofRows
private theorem box30654_3_gram42_left_eq : splitChild? row30654Orientation.signs box30654_3_gram42_run0 0 0 6 8 (-75714940659644) false = box30654_3_gram42_left := by decide +kernel

private def box30654_3_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram42_run0 0 0 6 8 (-75714940659644) true).map Grid.toRows)
private def box30654_3_gram42_right : Option (Grid 12) := box30654_3_gram42_rightRows.map Grid.ofRows
private theorem box30654_3_gram42_right_eq : splitChild? row30654Orientation.signs box30654_3_gram42_run0 0 0 6 8 (-75714940659644) true = box30654_3_gram42_right := by decide +kernel

private def box30654_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram42_left.bind (run row30654Orientation.signs 30 0x321031b521a4b19491a22130312092b632b6a175a1657154b46263b863a853a896b792a742a797b6a3b6b5a675a654a6ba86a786a5867586b8769764))).map Grid.toRows)
private def box30654_3_gram43_run0 : Option (Grid 12) := box30654_3_gram43_run0Rows.map Grid.ofRows
private theorem box30654_3_gram43_run0_eq : (box30654_3_gram42_left.bind (run row30654Orientation.signs 30 0x321031b521a4b19491a22130312092b632b6a175a1657154b46263b863a853a896b792a742a797b6a3b6b5a675a654a6ba86a786a5867586b8769764)) = box30654_3_gram43_run0 := by decide +kernel

private theorem box30654_3_gram43_run : box30654_3_gram42_left.bind (run row30654Orientation.signs 30 0x321031b521a4b19491a22130312092b632b6a175a1657154b46263b863a853a896b792a742a797b6a3b6b5a675a654a6ba86a786a5867586b8769764) = box30654_3_gram43_run0 :=
  box30654_3_gram43_run0_eq

def box30654_3_gram43 : Tree 12 := .close 30 0x321031b521a4b19491a22130312092b632b6a175a1657154b46263b863a853a896b792a742a797b6a3b6b5a675a654a6ba86a786a5867586b8769764
private theorem box30654_3_gram43_checked : box30654_3_gram43.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram42_left = true :=
  Tree.checkToFrom_close_eq box30654_3_gram43_run (by decide +kernel)

private def box30654_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram42_right.bind (run row30654Orientation.signs 14 0x8042405154a6847680b350b3b082b072803232b842a782b6b8768276))).map Grid.toRows)
private def box30654_3_gram44_run0 : Option (Grid 12) := box30654_3_gram44_run0Rows.map Grid.ofRows
private theorem box30654_3_gram44_run0_eq : (box30654_3_gram42_right.bind (run row30654Orientation.signs 14 0x8042405154a6847680b350b3b082b072803232b842a782b6b8768276)) = box30654_3_gram44_run0 := by decide +kernel

private theorem box30654_3_gram44_run : box30654_3_gram42_right.bind (run row30654Orientation.signs 14 0x8042405154a6847680b350b3b082b072803232b842a782b6b8768276) = box30654_3_gram44_run0 :=
  box30654_3_gram44_run0_eq

def box30654_3_gram44 : Tree 12 := .close 14 0x8042405154a6847680b350b3b082b072803232b842a782b6b8768276
private theorem box30654_3_gram44_checked : box30654_3_gram44.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram42_right = true :=
  Tree.checkToFrom_close_eq box30654_3_gram44_run (by decide +kernel)

def box30654_3_gram42 : Tree 12 := .split 19 0x7042b3a996b796a764a797b4a7649764a36464b742b796a7a2b682b64386ba76b4768476b276 6 8 (-75714940659644) box30654_3_gram43 box30654_3_gram44
private theorem box30654_3_gram42_checked : box30654_3_gram42.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram38_right = true :=
  Tree.checkToFrom_split_eq box30654_3_gram42_run box30654_3_gram42_left_eq box30654_3_gram42_right_eq box30654_3_gram43_checked box30654_3_gram44_checked

def box30654_3_gram38 : Tree 12 := .split 2 0xa5866385 6 7 (99269610860842) box30654_3_gram39 box30654_3_gram42
private theorem box30654_3_gram38_checked : box30654_3_gram38.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram32_right = true :=
  Tree.checkToFrom_split_eq box30654_3_gram38_run box30654_3_gram38_left_eq box30654_3_gram38_right_eq box30654_3_gram39_checked box30654_3_gram42_checked

def box30654_3_gram32 : Tree 12 := .split 5 0x64b7ba72b46264a7b276 6 8 (-87492275760244) box30654_3_gram33 box30654_3_gram38
private theorem box30654_3_gram32_checked : box30654_3_gram32.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram16_right = true :=
  Tree.checkToFrom_split_eq box30654_3_gram32_run box30654_3_gram32_left_eq box30654_3_gram32_right_eq box30654_3_gram33_checked box30654_3_gram38_checked

def box30654_3_gram16 : Tree 12 := .split 0 0x0 6 7 (87492275760242) box30654_3_gram17 box30654_3_gram32
private theorem box30654_3_gram16_checked : box30654_3_gram16.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram12_right = true :=
  Tree.checkToFrom_split_eq box30654_3_gram16_run box30654_3_gram16_left_eq box30654_3_gram16_right_eq box30654_3_gram17_checked box30654_3_gram32_checked

def box30654_3_gram12 : Tree 12 := .split 2 0x63b8a586 6 7 (63937605559042) box30654_3_gram13 box30654_3_gram16
private theorem box30654_3_gram12_checked : box30654_3_gram12.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram11_left = true :=
  Tree.checkToFrom_split_eq box30654_3_gram12_run box30654_3_gram12_left_eq box30654_3_gram12_right_eq box30654_3_gram13_checked box30654_3_gram16_checked

private def box30654_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram11_right.bind (run row30654Orientation.signs 7 0xa36563b8a58686a5ba85a5866385))).map Grid.toRows)
private def box30654_3_gram45_run0 : Option (Grid 12) := box30654_3_gram45_run0Rows.map Grid.ofRows
private theorem box30654_3_gram45_run0_eq : (box30654_3_gram11_right.bind (run row30654Orientation.signs 7 0xa36563b8a58686a5ba85a5866385)) = box30654_3_gram45_run0 := by decide +kernel

private theorem box30654_3_gram45_run : box30654_3_gram11_right.bind (run row30654Orientation.signs 7 0xa36563b8a58686a5ba85a5866385) = box30654_3_gram45_run0 :=
  box30654_3_gram45_run0_eq

private def box30654_3_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram45_run0 0 0 6 7 (63937605559042) false).map Grid.toRows)
private def box30654_3_gram45_left : Option (Grid 12) := box30654_3_gram45_leftRows.map Grid.ofRows
private theorem box30654_3_gram45_left_eq : splitChild? row30654Orientation.signs box30654_3_gram45_run0 0 0 6 7 (63937605559042) false = box30654_3_gram45_left := by decide +kernel

private def box30654_3_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram45_run0 0 0 6 7 (63937605559042) true).map Grid.toRows)
private def box30654_3_gram45_right : Option (Grid 12) := box30654_3_gram45_rightRows.map Grid.ofRows
private theorem box30654_3_gram45_right_eq : splitChild? row30654Orientation.signs box30654_3_gram45_run0 0 0 6 7 (63937605559042) true = box30654_3_gram45_right := by decide +kernel

private def box30654_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram45_left.bind (run row30654Orientation.signs 27 0x5421213032b53175715454a2a4b9b3a95287a2b6b5a6ba8675867386b876b276827686a576b2b4a2a2b682b675a6ba86a586b27686a5))).map Grid.toRows)
private def box30654_3_gram46_run0 : Option (Grid 12) := box30654_3_gram46_run0Rows.map Grid.ofRows
private theorem box30654_3_gram46_run0_eq : (box30654_3_gram45_left.bind (run row30654Orientation.signs 27 0x5421213032b53175715454a2a4b9b3a95287a2b6b5a6ba8675867386b876b276827686a576b2b4a2a2b682b675a6ba86a586b27686a5)) = box30654_3_gram46_run0 := by decide +kernel

private theorem box30654_3_gram46_run : box30654_3_gram45_left.bind (run row30654Orientation.signs 27 0x5421213032b53175715454a2a4b9b3a95287a2b6b5a6ba8675867386b876b276827686a576b2b4a2a2b682b675a6ba86a586b27686a5) = box30654_3_gram46_run0 :=
  box30654_3_gram46_run0_eq

def box30654_3_gram46 : Tree 12 := .close 27 0x5421213032b53175715454a2a4b9b3a95287a2b6b5a6ba8675867386b876b276827686a576b2b4a2a2b682b675a6ba86a586b27686a5
private theorem box30654_3_gram46_checked : box30654_3_gram46.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram45_left = true :=
  Tree.checkToFrom_close_eq box30654_3_gram46_run (by decide +kernel)

private def box30654_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram45_right.bind (run row30654Orientation.signs 21 0x86a5a4b9b3a963b882b675a6b4a6ba86a786a58686a564a7a58686a5a58686a5a58686a5a586b27686a5))).map Grid.toRows)
private def box30654_3_gram47_run0 : Option (Grid 12) := box30654_3_gram47_run0Rows.map Grid.ofRows
private theorem box30654_3_gram47_run0_eq : (box30654_3_gram45_right.bind (run row30654Orientation.signs 21 0x86a5a4b9b3a963b882b675a6b4a6ba86a786a58686a564a7a58686a5a58686a5a58686a5a586b27686a5)) = box30654_3_gram47_run0 := by decide +kernel

private theorem box30654_3_gram47_run : box30654_3_gram45_right.bind (run row30654Orientation.signs 21 0x86a5a4b9b3a963b882b675a6b4a6ba86a786a58686a564a7a58686a5a58686a5a58686a5a586b27686a5) = box30654_3_gram47_run0 :=
  box30654_3_gram47_run0_eq

private def box30654_3_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram47_run0 0 0 6 7 (87492275760242) false).map Grid.toRows)
private def box30654_3_gram47_left : Option (Grid 12) := box30654_3_gram47_leftRows.map Grid.ofRows
private theorem box30654_3_gram47_left_eq : splitChild? row30654Orientation.signs box30654_3_gram47_run0 0 0 6 7 (87492275760242) false = box30654_3_gram47_left := by decide +kernel

private def box30654_3_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram47_run0 0 0 6 7 (87492275760242) true).map Grid.toRows)
private def box30654_3_gram47_right : Option (Grid 12) := box30654_3_gram47_rightRows.map Grid.ofRows
private theorem box30654_3_gram47_right_eq : splitChild? row30654Orientation.signs box30654_3_gram47_run0 0 0 6 7 (87492275760242) true = box30654_3_gram47_right := by decide +kernel

private def box30654_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram47_left.bind (run row30654Orientation.signs 30 0x3210316561a421a46472a152a1424251213032b5a185618581753175715454a263b853b864a742a75287a2b6b5a6ba86a78675867386b876b2768276))).map Grid.toRows)
private def box30654_3_gram48_run0 : Option (Grid 12) := box30654_3_gram48_run0Rows.map Grid.ofRows
private theorem box30654_3_gram48_run0_eq : (box30654_3_gram47_left.bind (run row30654Orientation.signs 30 0x3210316561a421a46472a152a1424251213032b5a185618581753175715454a263b853b864a742a75287a2b6b5a6ba86a78675867386b876b2768276)) = box30654_3_gram48_run0 := by decide +kernel

private theorem box30654_3_gram48_run : box30654_3_gram47_left.bind (run row30654Orientation.signs 30 0x3210316561a421a46472a152a1424251213032b5a185618581753175715454a263b853b864a742a75287a2b6b5a6ba86a78675867386b876b2768276) = box30654_3_gram48_run0 :=
  box30654_3_gram48_run0_eq

def box30654_3_gram48 : Tree 12 := .close 30 0x3210316561a421a46472a152a1424251213032b5a185618581753175715454a263b853b864a742a75287a2b6b5a6ba86a78675867386b876b2768276
private theorem box30654_3_gram48_checked : box30654_3_gram48.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram47_left = true :=
  Tree.checkToFrom_close_eq box30654_3_gram48_run (by decide +kernel)

private def box30654_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram47_right.bind (run row30654Orientation.signs 25 0xa17571a471a2a142213021a732b5a1753175715454a253b842b742a7a2b652b6b5a6ba86a786758673865286b876b2768276))).map Grid.toRows)
private def box30654_3_gram49_run0 : Option (Grid 12) := box30654_3_gram49_run0Rows.map Grid.ofRows
private theorem box30654_3_gram49_run0_eq : (box30654_3_gram47_right.bind (run row30654Orientation.signs 25 0xa17571a471a2a142213021a732b5a1753175715454a253b842b742a7a2b652b6b5a6ba86a786758673865286b876b2768276)) = box30654_3_gram49_run0 := by decide +kernel

private theorem box30654_3_gram49_run : box30654_3_gram47_right.bind (run row30654Orientation.signs 25 0xa17571a471a2a142213021a732b5a1753175715454a253b842b742a7a2b652b6b5a6ba86a786758673865286b876b2768276) = box30654_3_gram49_run0 :=
  box30654_3_gram49_run0_eq

def box30654_3_gram49 : Tree 12 := .close 25 0xa17571a471a2a142213021a732b5a1753175715454a253b842b742a7a2b652b6b5a6ba86a786758673865286b876b2768276
private theorem box30654_3_gram49_checked : box30654_3_gram49.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram47_right = true :=
  Tree.checkToFrom_close_eq box30654_3_gram49_run (by decide +kernel)

def box30654_3_gram47 : Tree 12 := .split 21 0x86a5a4b9b3a963b882b675a6b4a6ba86a786a58686a564a7a58686a5a58686a5a58686a5a586b27686a5 6 7 (87492275760242) box30654_3_gram48 box30654_3_gram49
private theorem box30654_3_gram47_checked : box30654_3_gram47.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram45_right = true :=
  Tree.checkToFrom_split_eq box30654_3_gram47_run box30654_3_gram47_left_eq box30654_3_gram47_right_eq box30654_3_gram48_checked box30654_3_gram49_checked

def box30654_3_gram45 : Tree 12 := .split 7 0xa36563b8a58686a5ba85a5866385 6 7 (63937605559042) box30654_3_gram46 box30654_3_gram47
private theorem box30654_3_gram45_checked : box30654_3_gram45.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram11_right = true :=
  Tree.checkToFrom_split_eq box30654_3_gram45_run box30654_3_gram45_left_eq box30654_3_gram45_right_eq box30654_3_gram46_checked box30654_3_gram47_checked

def box30654_3_gram11 : Tree 12 := .split 0 0x0 6 8 (-63937605559043) box30654_3_gram12 box30654_3_gram45
theorem box30654_3_gram11_checked : box30654_3_gram11.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box30654_3_gram11_run box30654_3_gram11_left_eq box30654_3_gram11_right_eq box30654_3_gram12_checked box30654_3_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
