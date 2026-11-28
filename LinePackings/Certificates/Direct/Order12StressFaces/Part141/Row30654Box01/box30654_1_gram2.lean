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
private def box30654_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram1_left.bind (run row30654Orientation.signs 2 0x63b86185))).map Grid.toRows)
private def box30654_1_gram2_run0 : Option (Grid 12) := box30654_1_gram2_run0Rows.map Grid.ofRows
private theorem box30654_1_gram2_run0_eq : (box30654_1_gram1_left.bind (run row30654Orientation.signs 2 0x63b86185)) = box30654_1_gram2_run0 := by decide +kernel

private theorem box30654_1_gram2_run : box30654_1_gram1_left.bind (run row30654Orientation.signs 2 0x63b86185) = box30654_1_gram2_run0 :=
  box30654_1_gram2_run0_eq

private def box30654_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram2_run0 0 0 6 7 (62142239410324) false).map Grid.toRows)
private def box30654_1_gram2_left : Option (Grid 12) := box30654_1_gram2_leftRows.map Grid.ofRows
private theorem box30654_1_gram2_left_eq : splitChild? row30654Orientation.signs box30654_1_gram2_run0 0 0 6 7 (62142239410324) false = box30654_1_gram2_left := by decide +kernel

private def box30654_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram2_run0 0 0 6 7 (62142239410324) true).map Grid.toRows)
private def box30654_1_gram2_right : Option (Grid 12) := box30654_1_gram2_rightRows.map Grid.ofRows
private theorem box30654_1_gram2_right_eq : splitChild? row30654Orientation.signs box30654_1_gram2_run0 0 0 6 7 (62142239410324) true = box30654_1_gram2_right := by decide +kernel

private def box30654_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram2_left.bind (run row30654Orientation.signs 32 0xa4b9b3a996b863a864a7a2b692b6ba76b27686b3986376b296bab3a996b863a8ba76b276827686b3986376b263a8b27686b376b296b863a886b3986396b863a8b27686b363a886b398a376b2b462b3a963a864a7a3b6ba76b27686b376b2b3a963a886a7a3b6ba76b27676b263a886a7b276a38476b2ba728476b2766472))).map Grid.toRows)
private def box30654_1_gram3_run0 : Option (Grid 12) := box30654_1_gram3_run0Rows.map Grid.ofRows
private theorem box30654_1_gram3_run0_eq : (box30654_1_gram2_left.bind (run row30654Orientation.signs 32 0xa4b9b3a996b863a864a7a2b692b6ba76b27686b3986376b296bab3a996b863a8ba76b276827686b3986376b263a8b27686b376b296b863a886b3986396b863a8b27686b363a886b398a376b2b462b3a963a864a7a3b6ba76b27686b376b2b3a963a886a7a3b6ba76b27676b263a886a7b276a38476b2ba728476b2766472)) = box30654_1_gram3_run0 := by decide +kernel

private def box30654_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram3_run0.bind (run row30654Orientation.signs 31 0xa4b9b3a996b863a864a7a2b692b6ba76b27686b3986376b296bab3a996b863a8ba76b276827686b3986376b263a8b27686b376b296b863a886b3986396b8))).map Grid.toRows)
private def box30654_1_gram3_run32 : Option (Grid 12) := box30654_1_gram3_run32Rows.map Grid.ofRows
private theorem box30654_1_gram3_run32_eq : (box30654_1_gram3_run0.bind (run row30654Orientation.signs 31 0xa4b9b3a996b863a864a7a2b692b6ba76b27686b3986376b296bab3a996b863a8ba76b276827686b3986376b263a8b27686b376b296b863a886b3986396b8)) = box30654_1_gram3_run32 := by decide +kernel

private theorem box30654_1_gram3_run : box30654_1_gram2_left.bind (run row30654Orientation.signs 63 0xa4b9b3a996b863a864a7a2b692b6ba76b27686b3986376b296bab3a996b863a8ba76b276827686b3986376b263a8b27686b376b296b863a886b3986396b863a8b27686b363a886b398a376b2b462b3a963a864a7a3b6ba76b27686b376b2b3a963a886a7a3b6ba76b27676b263a886a7b276a38476b2ba728476b2766472) = box30654_1_gram3_run32 :=
  run_from_eq row30654Orientation.signs 32 31 0xa4b9b3a996b863a864a7a2b692b6ba76b27686b3986376b296bab3a996b863a8ba76b276827686b3986376b263a8b27686b376b296b863a886b3986396b863a8b27686b363a886b398a376b2b462b3a963a864a7a3b6ba76b27686b376b2b3a963a886a7a3b6ba76b27676b263a886a7b276a38476b2ba728476b2766472 box30654_1_gram3_run0_eq (box30654_1_gram3_run32_eq)

private def box30654_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram3_run32 0 0 6 8 (-132371214242598) false).map Grid.toRows)
private def box30654_1_gram3_left : Option (Grid 12) := box30654_1_gram3_leftRows.map Grid.ofRows
private theorem box30654_1_gram3_left_eq : splitChild? row30654Orientation.signs box30654_1_gram3_run32 0 0 6 8 (-132371214242598) false = box30654_1_gram3_left := by decide +kernel

private def box30654_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram3_run32 0 0 6 8 (-132371214242598) true).map Grid.toRows)
private def box30654_1_gram3_right : Option (Grid 12) := box30654_1_gram3_rightRows.map Grid.ofRows
private theorem box30654_1_gram3_right_eq : splitChild? row30654Orientation.signs box30654_1_gram3_run32 0 0 6 8 (-132371214242598) true = box30654_1_gram3_right := by decide +kernel

private def box30654_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram3_left.bind (run row30654Orientation.signs 17 0x93a6a396968398a296b863b892b863a8a2b6ba76b276827686b3b863986376b298a2))).map Grid.toRows)
private def box30654_1_gram4_run0 : Option (Grid 12) := box30654_1_gram4_run0Rows.map Grid.ofRows
private theorem box30654_1_gram4_run0_eq : (box30654_1_gram3_left.bind (run row30654Orientation.signs 17 0x93a6a396968398a296b863b892b863a8a2b6ba76b276827686b3b863986376b298a2)) = box30654_1_gram4_run0 := by decide +kernel

private theorem box30654_1_gram4_run : box30654_1_gram3_left.bind (run row30654Orientation.signs 17 0x93a6a396968398a296b863b892b863a8a2b6ba76b276827686b3b863986376b298a2) = box30654_1_gram4_run0 :=
  box30654_1_gram4_run0_eq

def box30654_1_gram4 : Tree 12 := .close 17 0x93a6a396968398a296b863b892b863a8a2b6ba76b276827686b3b863986376b298a2
private theorem box30654_1_gram4_checked : box30654_1_gram4.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box30654_1_gram4_run (by decide +kernel)

private def box30654_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram3_right.bind (run row30654Orientation.signs 23 0x10a5a142213032b632b531b5a175b165a165b1747154b3a963a853a842a7b5a675a654a652a6a786a586ba7676b2))).map Grid.toRows)
private def box30654_1_gram5_run0 : Option (Grid 12) := box30654_1_gram5_run0Rows.map Grid.ofRows
private theorem box30654_1_gram5_run0_eq : (box30654_1_gram3_right.bind (run row30654Orientation.signs 23 0x10a5a142213032b632b531b5a175b165a165b1747154b3a963a853a842a7b5a675a654a652a6a786a586ba7676b2)) = box30654_1_gram5_run0 := by decide +kernel

private theorem box30654_1_gram5_run : box30654_1_gram3_right.bind (run row30654Orientation.signs 23 0x10a5a142213032b632b531b5a175b165a165b1747154b3a963a853a842a7b5a675a654a652a6a786a586ba7676b2) = box30654_1_gram5_run0 :=
  box30654_1_gram5_run0_eq

def box30654_1_gram5 : Tree 12 := .close 23 0x10a5a142213032b632b531b5a175b165a165b1747154b3a963a853a842a7b5a675a654a652a6a786a586ba7676b2
private theorem box30654_1_gram5_checked : box30654_1_gram5.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box30654_1_gram5_run (by decide +kernel)

def box30654_1_gram3 : Tree 12 := .split 63 0xa4b9b3a996b863a864a7a2b692b6ba76b27686b3986376b296bab3a996b863a8ba76b276827686b3986376b263a8b27686b376b296b863a886b3986396b863a8b27686b363a886b398a376b2b462b3a963a864a7a3b6ba76b27686b376b2b3a963a886a7a3b6ba76b27676b263a886a7b276a38476b2ba728476b2766472 6 8 (-132371214242598) box30654_1_gram4 box30654_1_gram5
private theorem box30654_1_gram3_checked : box30654_1_gram3.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box30654_1_gram3_run box30654_1_gram3_left_eq box30654_1_gram3_right_eq box30654_1_gram4_checked box30654_1_gram5_checked

private def box30654_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram2_right.bind (run row30654Orientation.signs 1 0x64a7))).map Grid.toRows)
private def box30654_1_gram6_run0 : Option (Grid 12) := box30654_1_gram6_run0Rows.map Grid.ofRows
private theorem box30654_1_gram6_run0_eq : (box30654_1_gram2_right.bind (run row30654Orientation.signs 1 0x64a7)) = box30654_1_gram6_run0 := by decide +kernel

private theorem box30654_1_gram6_run : box30654_1_gram2_right.bind (run row30654Orientation.signs 1 0x64a7) = box30654_1_gram6_run0 :=
  box30654_1_gram6_run0_eq

private def box30654_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram6_run0 0 0 6 8 (-152463133684940) false).map Grid.toRows)
private def box30654_1_gram6_left : Option (Grid 12) := box30654_1_gram6_leftRows.map Grid.ofRows
private theorem box30654_1_gram6_left_eq : splitChild? row30654Orientation.signs box30654_1_gram6_run0 0 0 6 8 (-152463133684940) false = box30654_1_gram6_left := by decide +kernel

private def box30654_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram6_run0 0 0 6 8 (-152463133684940) true).map Grid.toRows)
private def box30654_1_gram6_right : Option (Grid 12) := box30654_1_gram6_rightRows.map Grid.ofRows
private theorem box30654_1_gram6_right_eq : splitChild? row30654Orientation.signs box30654_1_gram6_run0 0 0 6 8 (-152463133684940) true = box30654_1_gram6_right := by decide +kernel

private def box30654_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram6_left.bind (run row30654Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30654_1_gram7_run0 : Option (Grid 12) := box30654_1_gram7_run0Rows.map Grid.ofRows
private theorem box30654_1_gram7_run0_eq : (box30654_1_gram6_left.bind (run row30654Orientation.signs 1 0x8076)) = box30654_1_gram7_run0 := by decide +kernel

private theorem box30654_1_gram7_run : box30654_1_gram6_left.bind (run row30654Orientation.signs 1 0x8076) = box30654_1_gram7_run0 :=
  box30654_1_gram7_run0_eq

def box30654_1_gram7 : Tree 12 := .close 1 0x8076
private theorem box30654_1_gram7_checked : box30654_1_gram7.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box30654_1_gram7_run (by decide +kernel)

private def box30654_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram6_right.bind (run row30654Orientation.signs 7 0x96b863a8a3b6ba5363a8a3b5a586))).map Grid.toRows)
private def box30654_1_gram8_run0 : Option (Grid 12) := box30654_1_gram8_run0Rows.map Grid.ofRows
private theorem box30654_1_gram8_run0_eq : (box30654_1_gram6_right.bind (run row30654Orientation.signs 7 0x96b863a8a3b6ba5363a8a3b5a586)) = box30654_1_gram8_run0 := by decide +kernel

private theorem box30654_1_gram8_run : box30654_1_gram6_right.bind (run row30654Orientation.signs 7 0x96b863a8a3b6ba5363a8a3b5a586) = box30654_1_gram8_run0 :=
  box30654_1_gram8_run0_eq

private def box30654_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram8_run0 0 0 6 7 (85872992000666) false).map Grid.toRows)
private def box30654_1_gram8_left : Option (Grid 12) := box30654_1_gram8_leftRows.map Grid.ofRows
private theorem box30654_1_gram8_left_eq : splitChild? row30654Orientation.signs box30654_1_gram8_run0 0 0 6 7 (85872992000666) false = box30654_1_gram8_left := by decide +kernel

private def box30654_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram8_run0 0 0 6 7 (85872992000666) true).map Grid.toRows)
private def box30654_1_gram8_right : Option (Grid 12) := box30654_1_gram8_rightRows.map Grid.ofRows
private theorem box30654_1_gram8_right_eq : splitChild? row30654Orientation.signs box30654_1_gram8_run0 0 0 6 7 (85872992000666) true = box30654_1_gram8_right := by decide +kernel

private def box30654_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram8_left.bind (run row30654Orientation.signs 1 0x6472))).map Grid.toRows)
private def box30654_1_gram9_run0 : Option (Grid 12) := box30654_1_gram9_run0Rows.map Grid.ofRows
private theorem box30654_1_gram9_run0_eq : (box30654_1_gram8_left.bind (run row30654Orientation.signs 1 0x6472)) = box30654_1_gram9_run0 := by decide +kernel

private theorem box30654_1_gram9_run : box30654_1_gram8_left.bind (run row30654Orientation.signs 1 0x6472) = box30654_1_gram9_run0 :=
  box30654_1_gram9_run0_eq

private def box30654_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram9_run0 0 0 6 8 (-131033439137975) false).map Grid.toRows)
private def box30654_1_gram9_left : Option (Grid 12) := box30654_1_gram9_leftRows.map Grid.ofRows
private theorem box30654_1_gram9_left_eq : splitChild? row30654Orientation.signs box30654_1_gram9_run0 0 0 6 8 (-131033439137975) false = box30654_1_gram9_left := by decide +kernel

private def box30654_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram9_run0 0 0 6 8 (-131033439137975) true).map Grid.toRows)
private def box30654_1_gram9_right : Option (Grid 12) := box30654_1_gram9_rightRows.map Grid.ofRows
private theorem box30654_1_gram9_right_eq : splitChild? row30654Orientation.signs box30654_1_gram9_run0 0 0 6 8 (-131033439137975) true = box30654_1_gram9_right := by decide +kernel

private def box30654_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram9_left.bind (run row30654Orientation.signs 10 0x96a898a686b3986396b863b896a863a898a69863))).map Grid.toRows)
private def box30654_1_gram10_run0 : Option (Grid 12) := box30654_1_gram10_run0Rows.map Grid.ofRows
private theorem box30654_1_gram10_run0_eq : (box30654_1_gram9_left.bind (run row30654Orientation.signs 10 0x96a898a686b3986396b863b896a863a898a69863)) = box30654_1_gram10_run0 := by decide +kernel

private theorem box30654_1_gram10_run : box30654_1_gram9_left.bind (run row30654Orientation.signs 10 0x96a898a686b3986396b863b896a863a898a69863) = box30654_1_gram10_run0 :=
  box30654_1_gram10_run0_eq

def box30654_1_gram10 : Tree 12 := .close 10 0x96a898a686b3986396b863b896a863a898a69863
private theorem box30654_1_gram10_checked : box30654_1_gram10.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box30654_1_gram10_run (by decide +kernel)

private def box30654_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram9_right.bind (run row30654Orientation.signs 32 0xb3a963b853b896a898a6b5a695a64376b395ba8596b853b896a898a6b5a695a696a898a6986396b896a898a6b863986396b896a864b798a69863b463ba53b3a996b863b896a84376ba85b863986396b898a6b5a673869863ba5363a853a8a586a386))).map Grid.toRows)
private def box30654_1_gram11_run0 : Option (Grid 12) := box30654_1_gram11_run0Rows.map Grid.ofRows
private theorem box30654_1_gram11_run0_eq : (box30654_1_gram9_right.bind (run row30654Orientation.signs 32 0xb3a963b853b896a898a6b5a695a64376b395ba8596b853b896a898a6b5a695a696a898a6986396b896a898a6b863986396b896a864b798a69863b463ba53b3a996b863b896a84376ba85b863986396b898a6b5a673869863ba5363a853a8a586a386)) = box30654_1_gram11_run0 := by decide +kernel

private def box30654_1_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram11_run0.bind (run row30654Orientation.signs 17 0xb3a963b853b896a898a6b5a695a64376b395ba8596b853b896a898a6b5a695a696a8))).map Grid.toRows)
private def box30654_1_gram11_run32 : Option (Grid 12) := box30654_1_gram11_run32Rows.map Grid.ofRows
private theorem box30654_1_gram11_run32_eq : (box30654_1_gram11_run0.bind (run row30654Orientation.signs 17 0xb3a963b853b896a898a6b5a695a64376b395ba8596b853b896a898a6b5a695a696a8)) = box30654_1_gram11_run32 := by decide +kernel

private theorem box30654_1_gram11_run : box30654_1_gram9_right.bind (run row30654Orientation.signs 49 0xb3a963b853b896a898a6b5a695a64376b395ba8596b853b896a898a6b5a695a696a898a6986396b896a898a6b863986396b896a864b798a69863b463ba53b3a996b863b896a84376ba85b863986396b898a6b5a673869863ba5363a853a8a586a386) = box30654_1_gram11_run32 :=
  run_from_eq row30654Orientation.signs 32 17 0xb3a963b853b896a898a6b5a695a64376b395ba8596b853b896a898a6b5a695a696a898a6986396b896a898a6b863986396b896a864b798a69863b463ba53b3a996b863b896a84376ba85b863986396b898a6b5a673869863ba5363a853a8a586a386 box30654_1_gram11_run0_eq (box30654_1_gram11_run32_eq)

private def box30654_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram11_run32 0 0 6 7 (74007615705495) false).map Grid.toRows)
private def box30654_1_gram11_left : Option (Grid 12) := box30654_1_gram11_leftRows.map Grid.ofRows
private theorem box30654_1_gram11_left_eq : splitChild? row30654Orientation.signs box30654_1_gram11_run32 0 0 6 7 (74007615705495) false = box30654_1_gram11_left := by decide +kernel

private def box30654_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram11_run32 0 0 6 7 (74007615705495) true).map Grid.toRows)
private def box30654_1_gram11_right : Option (Grid 12) := box30654_1_gram11_rightRows.map Grid.ofRows
private theorem box30654_1_gram11_right_eq : splitChild? row30654Orientation.signs box30654_1_gram11_run32 0 0 6 7 (74007615705495) true = box30654_1_gram11_right := by decide +kernel

private def box30654_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram11_left.bind (run row30654Orientation.signs 32 0x9182914281428421213092b632b681b531b58175b194715454a69175b16571547563b4635463a4b9b3a995b863b853b864b797b673b6b5a695a675a67386ba7684764376b2768276b395b8639863b463))).map Grid.toRows)
private def box30654_1_gram12_run0 : Option (Grid 12) := box30654_1_gram12_run0Rows.map Grid.ofRows
private theorem box30654_1_gram12_run0_eq : (box30654_1_gram11_left.bind (run row30654Orientation.signs 32 0x9182914281428421213092b632b681b531b58175b194715454a69175b16571547563b4635463a4b9b3a995b863b853b864b797b673b6b5a695a675a67386ba7684764376b2768276b395b8639863b463)) = box30654_1_gram12_run0 := by decide +kernel

private def box30654_1_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram12_run0.bind (run row30654Orientation.signs 8 0x9182914281428421213092b632b681b5))).map Grid.toRows)
private def box30654_1_gram12_run32 : Option (Grid 12) := box30654_1_gram12_run32Rows.map Grid.ofRows
private theorem box30654_1_gram12_run32_eq : (box30654_1_gram12_run0.bind (run row30654Orientation.signs 8 0x9182914281428421213092b632b681b5)) = box30654_1_gram12_run32 := by decide +kernel

private theorem box30654_1_gram12_run : box30654_1_gram11_left.bind (run row30654Orientation.signs 40 0x9182914281428421213092b632b681b531b58175b194715454a69175b16571547563b4635463a4b9b3a995b863b853b864b797b673b6b5a695a675a67386ba7684764376b2768276b395b8639863b463) = box30654_1_gram12_run32 :=
  run_from_eq row30654Orientation.signs 32 8 0x9182914281428421213092b632b681b531b58175b194715454a69175b16571547563b4635463a4b9b3a995b863b853b864b797b673b6b5a695a675a67386ba7684764376b2768276b395b8639863b463 box30654_1_gram12_run0_eq (box30654_1_gram12_run32_eq)

def box30654_1_gram12 : Tree 12 := .close 40 0x9182914281428421213092b632b681b531b58175b194715454a69175b16571547563b4635463a4b9b3a995b863b853b864b797b673b6b5a695a675a67386ba7684764376b2768276b395b8639863b463
private theorem box30654_1_gram12_checked : box30654_1_gram12.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box30654_1_gram12_run (by decide +kernel)

private def box30654_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram11_right.bind (run row30654Orientation.signs 32 0x31a931b5b19491a2a1422130312031b5a1759175b165a165b1749764715475635463b3a995b864b742b764a7b497438797b673b6a2b692b632b6b5a675a67386ba768476b276))).map Grid.toRows)
private def box30654_1_gram13_run0 : Option (Grid 12) := box30654_1_gram13_run0Rows.map Grid.ofRows
private theorem box30654_1_gram13_run0_eq : (box30654_1_gram11_right.bind (run row30654Orientation.signs 32 0x31a931b5b19491a2a1422130312031b5a1759175b165a165b1749764715475635463b3a995b864b742b764a7b497438797b673b6a2b692b632b6b5a675a67386ba768476b276)) = box30654_1_gram13_run0 := by decide +kernel

private def box30654_1_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram13_run0.bind (run row30654Orientation.signs 3 0x31a931b5b194))).map Grid.toRows)
private def box30654_1_gram13_run32 : Option (Grid 12) := box30654_1_gram13_run32Rows.map Grid.ofRows
private theorem box30654_1_gram13_run32_eq : (box30654_1_gram13_run0.bind (run row30654Orientation.signs 3 0x31a931b5b194)) = box30654_1_gram13_run32 := by decide +kernel

private theorem box30654_1_gram13_run : box30654_1_gram11_right.bind (run row30654Orientation.signs 35 0x31a931b5b19491a2a1422130312031b5a1759175b165a165b1749764715475635463b3a995b864b742b764a7b497438797b673b6a2b692b632b6b5a675a67386ba768476b276) = box30654_1_gram13_run32 :=
  run_from_eq row30654Orientation.signs 32 3 0x31a931b5b19491a2a1422130312031b5a1759175b165a165b1749764715475635463b3a995b864b742b764a7b497438797b673b6a2b692b632b6b5a675a67386ba768476b276 box30654_1_gram13_run0_eq (box30654_1_gram13_run32_eq)

def box30654_1_gram13 : Tree 12 := .close 35 0x31a931b5b19491a2a1422130312031b5a1759175b165a165b1749764715475635463b3a995b864b742b764a7b497438797b673b6a2b692b632b6b5a675a67386ba768476b276
private theorem box30654_1_gram13_checked : box30654_1_gram13.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram11_right = true :=
  Tree.checkToFrom_close_eq box30654_1_gram13_run (by decide +kernel)

def box30654_1_gram11 : Tree 12 := .split 49 0xb3a963b853b896a898a6b5a695a64376b395ba8596b853b896a898a6b5a695a696a898a6986396b896a898a6b863986396b896a864b798a69863b463ba53b3a996b863b896a84376ba85b863986396b898a6b5a673869863ba5363a853a8a586a386 6 7 (74007615705495) box30654_1_gram12 box30654_1_gram13
private theorem box30654_1_gram11_checked : box30654_1_gram11.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram9_right = true :=
  Tree.checkToFrom_split_eq box30654_1_gram11_run box30654_1_gram11_left_eq box30654_1_gram11_right_eq box30654_1_gram12_checked box30654_1_gram13_checked

def box30654_1_gram9 : Tree 12 := .split 1 0x6472 6 8 (-131033439137975) box30654_1_gram10 box30654_1_gram11
private theorem box30654_1_gram9_checked : box30654_1_gram9.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram8_left = true :=
  Tree.checkToFrom_split_eq box30654_1_gram9_run box30654_1_gram9_left_eq box30654_1_gram9_right_eq box30654_1_gram10_checked box30654_1_gram11_checked

private def box30654_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram8_right.bind (run row30654Orientation.signs 8 0xb46264b742b7b46264b764a7ba76b276))).map Grid.toRows)
private def box30654_1_gram14_run0 : Option (Grid 12) := box30654_1_gram14_run0Rows.map Grid.ofRows
private theorem box30654_1_gram14_run0_eq : (box30654_1_gram8_right.bind (run row30654Orientation.signs 8 0xb46264b742b7b46264b764a7ba76b276)) = box30654_1_gram14_run0 := by decide +kernel

private theorem box30654_1_gram14_run : box30654_1_gram8_right.bind (run row30654Orientation.signs 8 0xb46264b742b7b46264b764a7ba76b276) = box30654_1_gram14_run0 :=
  box30654_1_gram14_run0_eq

private def box30654_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram14_run0 0 0 6 8 (-131033439137975) false).map Grid.toRows)
private def box30654_1_gram14_left : Option (Grid 12) := box30654_1_gram14_leftRows.map Grid.ofRows
private theorem box30654_1_gram14_left_eq : splitChild? row30654Orientation.signs box30654_1_gram14_run0 0 0 6 8 (-131033439137975) false = box30654_1_gram14_left := by decide +kernel

private def box30654_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram14_run0 0 0 6 8 (-131033439137975) true).map Grid.toRows)
private def box30654_1_gram14_right : Option (Grid 12) := box30654_1_gram14_rightRows.map Grid.ofRows
private theorem box30654_1_gram14_right_eq : splitChild? row30654Orientation.signs box30654_1_gram14_run0 0 0 6 8 (-131033439137975) true = box30654_1_gram14_right := by decide +kernel

private def box30654_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram14_left.bind (run row30654Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30654_1_gram15_run0 : Option (Grid 12) := box30654_1_gram15_run0Rows.map Grid.ofRows
private theorem box30654_1_gram15_run0_eq : (box30654_1_gram14_left.bind (run row30654Orientation.signs 1 0x8076)) = box30654_1_gram15_run0 := by decide +kernel

private theorem box30654_1_gram15_run : box30654_1_gram14_left.bind (run row30654Orientation.signs 1 0x8076) = box30654_1_gram15_run0 :=
  box30654_1_gram15_run0_eq

def box30654_1_gram15 : Tree 12 := .close 1 0x8076
private theorem box30654_1_gram15_checked : box30654_1_gram15.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box30654_1_gram15_run (by decide +kernel)

private def box30654_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram14_right.bind (run row30654Orientation.signs 25 0x10a5a14221303120a2b632b631b5a175a165b1747154b5635463b143b3a975a863a853a8438775a6ba86a586a38673868476))).map Grid.toRows)
private def box30654_1_gram16_run0 : Option (Grid 12) := box30654_1_gram16_run0Rows.map Grid.ofRows
private theorem box30654_1_gram16_run0_eq : (box30654_1_gram14_right.bind (run row30654Orientation.signs 25 0x10a5a14221303120a2b632b631b5a175a165b1747154b5635463b143b3a975a863a853a8438775a6ba86a586a38673868476)) = box30654_1_gram16_run0 := by decide +kernel

private theorem box30654_1_gram16_run : box30654_1_gram14_right.bind (run row30654Orientation.signs 25 0x10a5a14221303120a2b632b631b5a175a165b1747154b5635463b143b3a975a863a853a8438775a6ba86a586a38673868476) = box30654_1_gram16_run0 :=
  box30654_1_gram16_run0_eq

def box30654_1_gram16 : Tree 12 := .close 25 0x10a5a14221303120a2b632b631b5a175a165b1747154b5635463b143b3a975a863a853a8438775a6ba86a586a38673868476
private theorem box30654_1_gram16_checked : box30654_1_gram16.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram14_right = true :=
  Tree.checkToFrom_close_eq box30654_1_gram16_run (by decide +kernel)

def box30654_1_gram14 : Tree 12 := .split 8 0xb46264b742b7b46264b764a7ba76b276 6 8 (-131033439137975) box30654_1_gram15 box30654_1_gram16
private theorem box30654_1_gram14_checked : box30654_1_gram14.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box30654_1_gram14_run box30654_1_gram14_left_eq box30654_1_gram14_right_eq box30654_1_gram15_checked box30654_1_gram16_checked

def box30654_1_gram8 : Tree 12 := .split 7 0x96b863a8a3b6ba5363a8a3b5a586 6 7 (85872992000666) box30654_1_gram9 box30654_1_gram14
private theorem box30654_1_gram8_checked : box30654_1_gram8.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box30654_1_gram8_run box30654_1_gram8_left_eq box30654_1_gram8_right_eq box30654_1_gram9_checked box30654_1_gram14_checked

def box30654_1_gram6 : Tree 12 := .split 1 0x64a7 6 8 (-152463133684940) box30654_1_gram7 box30654_1_gram8
private theorem box30654_1_gram6_checked : box30654_1_gram6.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box30654_1_gram6_run box30654_1_gram6_left_eq box30654_1_gram6_right_eq box30654_1_gram7_checked box30654_1_gram8_checked

def box30654_1_gram2 : Tree 12 := .split 2 0x63b86185 6 7 (62142239410324) box30654_1_gram3 box30654_1_gram6
theorem box30654_1_gram2_checked : box30654_1_gram2.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box30654_1_gram2_run box30654_1_gram2_left_eq box30654_1_gram2_right_eq box30654_1_gram3_checked box30654_1_gram6_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
