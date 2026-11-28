module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box05.Bounds

/-! # Gram checks for row 30654 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30654_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram1_left.bind (run row30654Orientation.signs 3 0x63b863a86185))).map Grid.toRows)
private def box30654_5_gram2_run0 : Option (Grid 12) := box30654_5_gram2_run0Rows.map Grid.ofRows
private theorem box30654_5_gram2_run0_eq : (box30654_5_gram1_left.bind (run row30654Orientation.signs 3 0x63b863a86185)) = box30654_5_gram2_run0 := by decide +kernel

private theorem box30654_5_gram2_run : box30654_5_gram1_left.bind (run row30654Orientation.signs 3 0x63b863a86185) = box30654_5_gram2_run0 :=
  box30654_5_gram2_run0_eq

private def box30654_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram2_run0 0 0 6 7 (65738790323292) false).map Grid.toRows)
private def box30654_5_gram2_left : Option (Grid 12) := box30654_5_gram2_leftRows.map Grid.ofRows
private theorem box30654_5_gram2_left_eq : splitChild? row30654Orientation.signs box30654_5_gram2_run0 0 0 6 7 (65738790323292) false = box30654_5_gram2_left := by decide +kernel

private def box30654_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram2_run0 0 0 6 7 (65738790323292) true).map Grid.toRows)
private def box30654_5_gram2_right : Option (Grid 12) := box30654_5_gram2_rightRows.map Grid.ofRows
private theorem box30654_5_gram2_right_eq : splitChild? row30654Orientation.signs box30654_5_gram2_run0 0 0 6 7 (65738790323292) true = box30654_5_gram2_right := by decide +kernel

private def box30654_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram2_left.bind (run row30654Orientation.signs 32 0xa043a0424051437650b376b2b082b0628032a2b632b6b5a654a6a5867386b276827686b3a5b3a083b863b56376b2b0727032a4b9b3a963b853b863a853a864a742a7a3b673b632b6a586ba76b27686b3b86376b263a886b3b3a963a8ba76b27686b376b2b462b3a963a886a764a7a3b6ba76b27676b2ba72b2766472))).map Grid.toRows)
private def box30654_5_gram3_run0 : Option (Grid 12) := box30654_5_gram3_run0Rows.map Grid.ofRows
private theorem box30654_5_gram3_run0_eq : (box30654_5_gram2_left.bind (run row30654Orientation.signs 32 0xa043a0424051437650b376b2b082b0628032a2b632b6b5a654a6a5867386b276827686b3a5b3a083b863b56376b2b0727032a4b9b3a963b853b863a853a864a742a7a3b673b632b6a586ba76b27686b3b86376b263a886b3b3a963a8ba76b27686b376b2b462b3a963a886a764a7a3b6ba76b27676b2ba72b2766472)) = box30654_5_gram3_run0 := by decide +kernel

private def box30654_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram3_run0.bind (run row30654Orientation.signs 30 0xa043a0424051437650b376b2b082b0628032a2b632b6b5a654a6a5867386b276827686b3a5b3a083b863b56376b2b0727032a4b9b3a963b853b863a8))).map Grid.toRows)
private def box30654_5_gram3_run32 : Option (Grid 12) := box30654_5_gram3_run32Rows.map Grid.ofRows
private theorem box30654_5_gram3_run32_eq : (box30654_5_gram3_run0.bind (run row30654Orientation.signs 30 0xa043a0424051437650b376b2b082b0628032a2b632b6b5a654a6a5867386b276827686b3a5b3a083b863b56376b2b0727032a4b9b3a963b853b863a8)) = box30654_5_gram3_run32 := by decide +kernel

private theorem box30654_5_gram3_run : box30654_5_gram2_left.bind (run row30654Orientation.signs 62 0xa043a0424051437650b376b2b082b0628032a2b632b6b5a654a6a5867386b276827686b3a5b3a083b863b56376b2b0727032a4b9b3a963b853b863a853a864a742a7a3b673b632b6a586ba76b27686b3b86376b263a886b3b3a963a8ba76b27686b376b2b462b3a963a886a764a7a3b6ba76b27676b2ba72b2766472) = box30654_5_gram3_run32 :=
  run_from_eq row30654Orientation.signs 32 30 0xa043a0424051437650b376b2b082b0628032a2b632b6b5a654a6a5867386b276827686b3a5b3a083b863b56376b2b0727032a4b9b3a963b853b863a853a864a742a7a3b673b632b6a586ba76b27686b3b86376b263a886b3b3a963a8ba76b27686b376b2b462b3a963a886a764a7a3b6ba76b27676b2ba72b2766472 box30654_5_gram3_run0_eq (box30654_5_gram3_run32_eq)

def box30654_5_gram3 : Tree 12 := .close 62 0xa043a0424051437650b376b2b082b0628032a2b632b6b5a654a6a5867386b276827686b3a5b3a083b863b56376b2b0727032a4b9b3a963b853b863a853a864a742a7a3b673b632b6a586ba76b27686b3b86376b263a886b3b3a963a8ba76b27686b376b2b462b3a963a886a764a7a3b6ba76b27676b2ba72b2766472
private theorem box30654_5_gram3_checked : box30654_5_gram3.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box30654_5_gram3_run (by decide +kernel)

private def box30654_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram2_right.bind (run row30654Orientation.signs 1 0x64a7))).map Grid.toRows)
private def box30654_5_gram4_run0 : Option (Grid 12) := box30654_5_gram4_run0Rows.map Grid.ofRows
private theorem box30654_5_gram4_run0_eq : (box30654_5_gram2_right.bind (run row30654Orientation.signs 1 0x64a7)) = box30654_5_gram4_run0 := by decide +kernel

private theorem box30654_5_gram4_run : box30654_5_gram2_right.bind (run row30654Orientation.signs 1 0x64a7) = box30654_5_gram4_run0 :=
  box30654_5_gram4_run0_eq

private def box30654_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram4_run0 0 0 6 8 (-152639706166497) false).map Grid.toRows)
private def box30654_5_gram4_left : Option (Grid 12) := box30654_5_gram4_leftRows.map Grid.ofRows
private theorem box30654_5_gram4_left_eq : splitChild? row30654Orientation.signs box30654_5_gram4_run0 0 0 6 8 (-152639706166497) false = box30654_5_gram4_left := by decide +kernel

private def box30654_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram4_run0 0 0 6 8 (-152639706166497) true).map Grid.toRows)
private def box30654_5_gram4_right : Option (Grid 12) := box30654_5_gram4_rightRows.map Grid.ofRows
private theorem box30654_5_gram4_right_eq : splitChild? row30654Orientation.signs box30654_5_gram4_run0 0 0 6 8 (-152639706166497) true = box30654_5_gram4_right := by decide +kernel

private def box30654_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram4_left.bind (run row30654Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30654_5_gram5_run0 : Option (Grid 12) := box30654_5_gram5_run0Rows.map Grid.ofRows
private theorem box30654_5_gram5_run0_eq : (box30654_5_gram4_left.bind (run row30654Orientation.signs 1 0x8076)) = box30654_5_gram5_run0 := by decide +kernel

private theorem box30654_5_gram5_run : box30654_5_gram4_left.bind (run row30654Orientation.signs 1 0x8076) = box30654_5_gram5_run0 :=
  box30654_5_gram5_run0_eq

def box30654_5_gram5 : Tree 12 := .close 1 0x8076
private theorem box30654_5_gram5_checked : box30654_5_gram5.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box30654_5_gram5_run (by decide +kernel)

private def box30654_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram4_right.bind (run row30654Orientation.signs 32 0xb3a996b863b853b896a863a853a864b798a6a586ba8586b3b8639863b563b463b3a996b863b853b896a863a853a898a6a5864376ba8586b3b8639863b563b3a996b863b853b896a863a853a864b798a6a5867386ba8586b3b8639863b563b463b3a996b863b853b896a863a853a898a6a5864376ba8586b3b8639863b563b3a996b863b853b896a863a8ba8586b3b8639863b563b3a996b863b853b863a853a8a5867386ba8586b3b8639863b563ba53b3a996b863b853b863a853a898a6a586ba8586b3b8639863b563b3a996b863b853b896a863a853a898a6a586ba8586b3b8639863b563ba53b3a996b863b853b863a853a864b7a3b6a586ba8586b3b473b8639863b563ba5396b863b853b863a853a8a586a3867386a36586b3b863b56363a8a3b6ba5363a8a586))).map Grid.toRows)
private def box30654_5_gram6_run0 : Option (Grid 12) := box30654_5_gram6_run0Rows.map Grid.ofRows
private theorem box30654_5_gram6_run0_eq : (box30654_5_gram4_right.bind (run row30654Orientation.signs 32 0xb3a996b863b853b896a863a853a864b798a6a586ba8586b3b8639863b563b463b3a996b863b853b896a863a853a898a6a5864376ba8586b3b8639863b563b3a996b863b853b896a863a853a864b798a6a5867386ba8586b3b8639863b563b463b3a996b863b853b896a863a853a898a6a5864376ba8586b3b8639863b563b3a996b863b853b896a863a8ba8586b3b8639863b563b3a996b863b853b863a853a8a5867386ba8586b3b8639863b563ba53b3a996b863b853b863a853a898a6a586ba8586b3b8639863b563b3a996b863b853b896a863a853a898a6a586ba8586b3b8639863b563ba53b3a996b863b853b863a853a864b7a3b6a586ba8586b3b473b8639863b563ba5396b863b853b863a853a8a586a3867386a36586b3b863b56363a8a3b6ba5363a8a586)) = box30654_5_gram6_run0 := by decide +kernel

private def box30654_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram6_run0.bind (run row30654Orientation.signs 32 0xb3a996b863b853b896a863a853a864b798a6a586ba8586b3b8639863b563b463b3a996b863b853b896a863a853a898a6a5864376ba8586b3b8639863b563b3a996b863b853b896a863a853a864b798a6a5867386ba8586b3b8639863b563b463b3a996b863b853b896a863a853a898a6a5864376ba8586b3b8639863b563b3a996b863b853b896a863a8ba8586b3b8639863b563b3a996b863b853b863a853a8a5867386ba8586b3b8639863b563ba53b3a996b863b853b863a853a898a6a586ba8586b3b8639863b563b3a996b863b853b896a863a853a898a6a586ba8586b3b8639863b563ba53b3a9))).map Grid.toRows)
private def box30654_5_gram6_run32 : Option (Grid 12) := box30654_5_gram6_run32Rows.map Grid.ofRows
private theorem box30654_5_gram6_run32_eq : (box30654_5_gram6_run0.bind (run row30654Orientation.signs 32 0xb3a996b863b853b896a863a853a864b798a6a586ba8586b3b8639863b563b463b3a996b863b853b896a863a853a898a6a5864376ba8586b3b8639863b563b3a996b863b853b896a863a853a864b798a6a5867386ba8586b3b8639863b563b463b3a996b863b853b896a863a853a898a6a5864376ba8586b3b8639863b563b3a996b863b853b896a863a8ba8586b3b8639863b563b3a996b863b853b863a853a8a5867386ba8586b3b8639863b563ba53b3a996b863b853b863a853a898a6a586ba8586b3b8639863b563b3a996b863b853b896a863a853a898a6a586ba8586b3b8639863b563ba53b3a9)) = box30654_5_gram6_run32 := by decide +kernel

private def box30654_5_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram6_run32.bind (run row30654Orientation.signs 32 0xb3a996b863b853b896a863a853a864b798a6a586ba8586b3b8639863b563b463b3a996b863b853b896a863a853a898a6a5864376ba8586b3b8639863b563b3a996b863b853b896a863a853a864b798a6a5867386ba8586b3b8639863b563b463b3a996b863b853b896a863a853a898a6a5864376ba8586b3b8639863b563b3a996b863b853b896a863a8ba8586b3b8639863b563b3a996b863b853b863a853a8a5867386ba8586b3b863))).map Grid.toRows)
private def box30654_5_gram6_run64 : Option (Grid 12) := box30654_5_gram6_run64Rows.map Grid.ofRows
private theorem box30654_5_gram6_run64_eq : (box30654_5_gram6_run32.bind (run row30654Orientation.signs 32 0xb3a996b863b853b896a863a853a864b798a6a586ba8586b3b8639863b563b463b3a996b863b853b896a863a853a898a6a5864376ba8586b3b8639863b563b3a996b863b853b896a863a853a864b798a6a5867386ba8586b3b8639863b563b463b3a996b863b853b896a863a853a898a6a5864376ba8586b3b8639863b563b3a996b863b853b896a863a8ba8586b3b8639863b563b3a996b863b853b863a853a8a5867386ba8586b3b863)) = box30654_5_gram6_run64 := by decide +kernel

private def box30654_5_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram6_run64.bind (run row30654Orientation.signs 32 0xb3a996b863b853b896a863a853a864b798a6a586ba8586b3b8639863b563b463b3a996b863b853b896a863a853a898a6a5864376ba8586b3b8639863b563b3a996b863b853b896a863a853a864b798a6a5867386ba8586b3b8639863b563b463b3a996b863b853b896a8))).map Grid.toRows)
private def box30654_5_gram6_run96 : Option (Grid 12) := box30654_5_gram6_run96Rows.map Grid.ofRows
private theorem box30654_5_gram6_run96_eq : (box30654_5_gram6_run64.bind (run row30654Orientation.signs 32 0xb3a996b863b853b896a863a853a864b798a6a586ba8586b3b8639863b563b463b3a996b863b853b896a863a853a898a6a5864376ba8586b3b8639863b563b3a996b863b853b896a863a853a864b798a6a5867386ba8586b3b8639863b563b463b3a996b863b853b896a8)) = box30654_5_gram6_run96 := by decide +kernel

private def box30654_5_gram6_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram6_run96.bind (run row30654Orientation.signs 21 0xb3a996b863b853b896a863a853a864b798a6a586ba8586b3b8639863b563b463b3a996b863b853b896a8))).map Grid.toRows)
private def box30654_5_gram6_run128 : Option (Grid 12) := box30654_5_gram6_run128Rows.map Grid.ofRows
private theorem box30654_5_gram6_run128_eq : (box30654_5_gram6_run96.bind (run row30654Orientation.signs 21 0xb3a996b863b853b896a863a853a864b798a6a586ba8586b3b8639863b563b463b3a996b863b853b896a8)) = box30654_5_gram6_run128 := by decide +kernel

private theorem box30654_5_gram6_run : box30654_5_gram4_right.bind (run row30654Orientation.signs 149 0xb3a996b863b853b896a863a853a864b798a6a586ba8586b3b8639863b563b463b3a996b863b853b896a863a853a898a6a5864376ba8586b3b8639863b563b3a996b863b853b896a863a853a864b798a6a5867386ba8586b3b8639863b563b463b3a996b863b853b896a863a853a898a6a5864376ba8586b3b8639863b563b3a996b863b853b896a863a8ba8586b3b8639863b563b3a996b863b853b863a853a8a5867386ba8586b3b8639863b563ba53b3a996b863b853b863a853a898a6a586ba8586b3b8639863b563b3a996b863b853b896a863a853a898a6a586ba8586b3b8639863b563ba53b3a996b863b853b863a853a864b7a3b6a586ba8586b3b473b8639863b563ba5396b863b853b863a853a8a586a3867386a36586b3b863b56363a8a3b6ba5363a8a586) = box30654_5_gram6_run128 :=
  run_from_eq row30654Orientation.signs 32 117 0xb3a996b863b853b896a863a853a864b798a6a586ba8586b3b8639863b563b463b3a996b863b853b896a863a853a898a6a5864376ba8586b3b8639863b563b3a996b863b853b896a863a853a864b798a6a5867386ba8586b3b8639863b563b463b3a996b863b853b896a863a853a898a6a5864376ba8586b3b8639863b563b3a996b863b853b896a863a8ba8586b3b8639863b563b3a996b863b853b863a853a8a5867386ba8586b3b8639863b563ba53b3a996b863b853b863a853a898a6a586ba8586b3b8639863b563b3a996b863b853b896a863a853a898a6a586ba8586b3b8639863b563ba53b3a996b863b853b863a853a864b7a3b6a586ba8586b3b473b8639863b563ba5396b863b853b863a853a8a586a3867386a36586b3b863b56363a8a3b6ba5363a8a586 box30654_5_gram6_run0_eq (run_from_eq row30654Orientation.signs 32 85 0xb3a996b863b853b896a863a853a864b798a6a586ba8586b3b8639863b563b463b3a996b863b853b896a863a853a898a6a5864376ba8586b3b8639863b563b3a996b863b853b896a863a853a864b798a6a5867386ba8586b3b8639863b563b463b3a996b863b853b896a863a853a898a6a5864376ba8586b3b8639863b563b3a996b863b853b896a863a8ba8586b3b8639863b563b3a996b863b853b863a853a8a5867386ba8586b3b8639863b563ba53b3a996b863b853b863a853a898a6a586ba8586b3b8639863b563b3a996b863b853b896a863a853a898a6a586ba8586b3b8639863b563ba53b3a9 box30654_5_gram6_run32_eq (run_from_eq row30654Orientation.signs 32 53 0xb3a996b863b853b896a863a853a864b798a6a586ba8586b3b8639863b563b463b3a996b863b853b896a863a853a898a6a5864376ba8586b3b8639863b563b3a996b863b853b896a863a853a864b798a6a5867386ba8586b3b8639863b563b463b3a996b863b853b896a863a853a898a6a5864376ba8586b3b8639863b563b3a996b863b853b896a863a8ba8586b3b8639863b563b3a996b863b853b863a853a8a5867386ba8586b3b863 box30654_5_gram6_run64_eq (run_from_eq row30654Orientation.signs 32 21 0xb3a996b863b853b896a863a853a864b798a6a586ba8586b3b8639863b563b463b3a996b863b853b896a863a853a898a6a5864376ba8586b3b8639863b563b3a996b863b853b896a863a853a864b798a6a5867386ba8586b3b8639863b563b463b3a996b863b853b896a8 box30654_5_gram6_run96_eq (box30654_5_gram6_run128_eq))))

private def box30654_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram6_run128 0 0 6 7 (89116408366095) false).map Grid.toRows)
private def box30654_5_gram6_left : Option (Grid 12) := box30654_5_gram6_leftRows.map Grid.ofRows
private theorem box30654_5_gram6_left_eq : splitChild? row30654Orientation.signs box30654_5_gram6_run128 0 0 6 7 (89116408366095) false = box30654_5_gram6_left := by decide +kernel

private def box30654_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram6_run128 0 0 6 7 (89116408366095) true).map Grid.toRows)
private def box30654_5_gram6_right : Option (Grid 12) := box30654_5_gram6_rightRows.map Grid.ofRows
private theorem box30654_5_gram6_right_eq : splitChild? row30654Orientation.signs box30654_5_gram6_run128 0 0 6 7 (89116408366095) true = box30654_5_gram6_right := by decide +kernel

private def box30654_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram6_left.bind (run row30654Orientation.signs 23 0x96a863a8a4b996b863b898a64376ba8586b3b8639863b56396b896a863a853a864b798a6a5867386b27686b39863))).map Grid.toRows)
private def box30654_5_gram7_run0 : Option (Grid 12) := box30654_5_gram7_run0Rows.map Grid.ofRows
private theorem box30654_5_gram7_run0_eq : (box30654_5_gram6_left.bind (run row30654Orientation.signs 23 0x96a863a8a4b996b863b898a64376ba8586b3b8639863b56396b896a863a853a864b798a6a5867386b27686b39863)) = box30654_5_gram7_run0 := by decide +kernel

private theorem box30654_5_gram7_run : box30654_5_gram6_left.bind (run row30654Orientation.signs 23 0x96a863a8a4b996b863b898a64376ba8586b3b8639863b56396b896a863a853a864b798a6a5867386b27686b39863) = box30654_5_gram7_run0 :=
  box30654_5_gram7_run0_eq

private def box30654_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram7_run0 0 0 6 8 (-128083735398592) false).map Grid.toRows)
private def box30654_5_gram7_left : Option (Grid 12) := box30654_5_gram7_leftRows.map Grid.ofRows
private theorem box30654_5_gram7_left_eq : splitChild? row30654Orientation.signs box30654_5_gram7_run0 0 0 6 8 (-128083735398592) false = box30654_5_gram7_left := by decide +kernel

private def box30654_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram7_run0 0 0 6 8 (-128083735398592) true).map Grid.toRows)
private def box30654_5_gram7_right : Option (Grid 12) := box30654_5_gram7_rightRows.map Grid.ofRows
private theorem box30654_5_gram7_right_eq : splitChild? row30654Orientation.signs box30654_5_gram7_run0 0 0 6 8 (-128083735398592) true = box30654_5_gram7_right := by decide +kernel

private def box30654_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram7_left.bind (run row30654Orientation.signs 4 0x96b896a898a69863))).map Grid.toRows)
private def box30654_5_gram8_run0 : Option (Grid 12) := box30654_5_gram8_run0Rows.map Grid.ofRows
private theorem box30654_5_gram8_run0_eq : (box30654_5_gram7_left.bind (run row30654Orientation.signs 4 0x96b896a898a69863)) = box30654_5_gram8_run0 := by decide +kernel

private theorem box30654_5_gram8_run : box30654_5_gram7_left.bind (run row30654Orientation.signs 4 0x96b896a898a69863) = box30654_5_gram8_run0 :=
  box30654_5_gram8_run0_eq

def box30654_5_gram8 : Tree 12 := .close 4 0x96b896a898a69863
private theorem box30654_5_gram8_checked : box30654_5_gram8.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box30654_5_gram8_run (by decide +kernel)

private def box30654_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram7_right.bind (run row30654Orientation.signs 32 0x54313120321032b6437631b5b1a421a4b19464b996b863b896a8b5a6b3867386b395ba85a1759175a1657154b8639863b56395637563b463ba53a4b9b3a996b853b863a853a897b6a3b6a2b698a695a675a654a6ba86a58673867364b8639863))).map Grid.toRows)
private def box30654_5_gram9_run0 : Option (Grid 12) := box30654_5_gram9_run0Rows.map Grid.ofRows
private theorem box30654_5_gram9_run0_eq : (box30654_5_gram7_right.bind (run row30654Orientation.signs 32 0x54313120321032b6437631b5b1a421a4b19464b996b863b896a8b5a6b3867386b395ba85a1759175a1657154b8639863b56395637563b463ba53a4b9b3a996b853b863a853a897b6a3b6a2b698a695a675a654a6ba86a58673867364b8639863)) = box30654_5_gram9_run0 := by decide +kernel

private def box30654_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram9_run0.bind (run row30654Orientation.signs 16 0x54313120321032b6437631b5b1a421a4b19464b996b863b896a8b5a6b3867386))).map Grid.toRows)
private def box30654_5_gram9_run32 : Option (Grid 12) := box30654_5_gram9_run32Rows.map Grid.ofRows
private theorem box30654_5_gram9_run32_eq : (box30654_5_gram9_run0.bind (run row30654Orientation.signs 16 0x54313120321032b6437631b5b1a421a4b19464b996b863b896a8b5a6b3867386)) = box30654_5_gram9_run32 := by decide +kernel

private theorem box30654_5_gram9_run : box30654_5_gram7_right.bind (run row30654Orientation.signs 48 0x54313120321032b6437631b5b1a421a4b19464b996b863b896a8b5a6b3867386b395ba85a1759175a1657154b8639863b56395637563b463ba53a4b9b3a996b853b863a853a897b6a3b6a2b698a695a675a654a6ba86a58673867364b8639863) = box30654_5_gram9_run32 :=
  run_from_eq row30654Orientation.signs 32 16 0x54313120321032b6437631b5b1a421a4b19464b996b863b896a8b5a6b3867386b395ba85a1759175a1657154b8639863b56395637563b463ba53a4b9b3a996b853b863a853a897b6a3b6a2b698a695a675a654a6ba86a58673867364b8639863 box30654_5_gram9_run0_eq (box30654_5_gram9_run32_eq)

def box30654_5_gram9 : Tree 12 := .close 48 0x54313120321032b6437631b5b1a421a4b19464b996b863b896a8b5a6b3867386b395ba85a1759175a1657154b8639863b56395637563b463ba53a4b9b3a996b853b863a853a897b6a3b6a2b698a695a675a654a6ba86a58673867364b8639863
private theorem box30654_5_gram9_checked : box30654_5_gram9.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box30654_5_gram9_run (by decide +kernel)

def box30654_5_gram7 : Tree 12 := .split 23 0x96a863a8a4b996b863b898a64376ba8586b3b8639863b56396b896a863a853a864b798a6a5867386b27686b39863 6 8 (-128083735398592) box30654_5_gram8 box30654_5_gram9
private theorem box30654_5_gram7_checked : box30654_5_gram7.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box30654_5_gram7_run box30654_5_gram7_left_eq box30654_5_gram7_right_eq box30654_5_gram8_checked box30654_5_gram9_checked

private def box30654_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram6_right.bind (run row30654Orientation.signs 32 0xa1929182a14281422130a4b982b7a2b692b632b698a684768276a17631b5ba85a175a1658165b1949264715486b3b473b863b56384635463914361433120b3a996b863b853b896a863a853a864b742b764a7438732b698a6a586758673868476b276ba8586b3b8639863b563))).map Grid.toRows)
private def box30654_5_gram10_run0 : Option (Grid 12) := box30654_5_gram10_run0Rows.map Grid.ofRows
private theorem box30654_5_gram10_run0_eq : (box30654_5_gram6_right.bind (run row30654Orientation.signs 32 0xa1929182a14281422130a4b982b7a2b692b632b698a684768276a17631b5ba85a175a1658165b1949264715486b3b473b863b56384635463914361433120b3a996b863b853b896a863a853a864b742b764a7438732b698a6a586758673868476b276ba8586b3b8639863b563)) = box30654_5_gram10_run0 := by decide +kernel

private def box30654_5_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram10_run0.bind (run row30654Orientation.signs 22 0xa1929182a14281422130a4b982b7a2b692b632b698a684768276a17631b5ba85a175a1658165b19492647154))).map Grid.toRows)
private def box30654_5_gram10_run32 : Option (Grid 12) := box30654_5_gram10_run32Rows.map Grid.ofRows
private theorem box30654_5_gram10_run32_eq : (box30654_5_gram10_run0.bind (run row30654Orientation.signs 22 0xa1929182a14281422130a4b982b7a2b692b632b698a684768276a17631b5ba85a175a1658165b19492647154)) = box30654_5_gram10_run32 := by decide +kernel

private theorem box30654_5_gram10_run : box30654_5_gram6_right.bind (run row30654Orientation.signs 54 0xa1929182a14281422130a4b982b7a2b692b632b698a684768276a17631b5ba85a175a1658165b1949264715486b3b473b863b56384635463914361433120b3a996b863b853b896a863a853a864b742b764a7438732b698a6a586758673868476b276ba8586b3b8639863b563) = box30654_5_gram10_run32 :=
  run_from_eq row30654Orientation.signs 32 22 0xa1929182a14281422130a4b982b7a2b692b632b698a684768276a17631b5ba85a175a1658165b1949264715486b3b473b863b56384635463914361433120b3a996b863b853b896a863a853a864b742b764a7438732b698a6a586758673868476b276ba8586b3b8639863b563 box30654_5_gram10_run0_eq (box30654_5_gram10_run32_eq)

def box30654_5_gram10 : Tree 12 := .close 54 0xa1929182a14281422130a4b982b7a2b692b632b698a684768276a17631b5ba85a175a1658165b1949264715486b3b473b863b56384635463914361433120b3a996b863b853b896a863a853a864b742b764a7438732b698a6a586758673868476b276ba8586b3b8639863b563
private theorem box30654_5_gram10_checked : box30654_5_gram10.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box30654_5_gram10_run (by decide +kernel)

def box30654_5_gram6 : Tree 12 := .split 149 0xb3a996b863b853b896a863a853a864b798a6a586ba8586b3b8639863b563b463b3a996b863b853b896a863a853a898a6a5864376ba8586b3b8639863b563b3a996b863b853b896a863a853a864b798a6a5867386ba8586b3b8639863b563b463b3a996b863b853b896a863a853a898a6a5864376ba8586b3b8639863b563b3a996b863b853b896a863a8ba8586b3b8639863b563b3a996b863b853b863a853a8a5867386ba8586b3b8639863b563ba53b3a996b863b853b863a853a898a6a586ba8586b3b8639863b563b3a996b863b853b896a863a853a898a6a586ba8586b3b8639863b563ba53b3a996b863b853b863a853a864b7a3b6a586ba8586b3b473b8639863b563ba5396b863b853b863a853a8a586a3867386a36586b3b863b56363a8a3b6ba5363a8a586 6 7 (89116408366095) box30654_5_gram7 box30654_5_gram10
private theorem box30654_5_gram6_checked : box30654_5_gram6.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box30654_5_gram6_run box30654_5_gram6_left_eq box30654_5_gram6_right_eq box30654_5_gram7_checked box30654_5_gram10_checked

def box30654_5_gram4 : Tree 12 := .split 1 0x64a7 6 8 (-152639706166497) box30654_5_gram5 box30654_5_gram6
private theorem box30654_5_gram4_checked : box30654_5_gram4.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box30654_5_gram4_run box30654_5_gram4_left_eq box30654_5_gram4_right_eq box30654_5_gram5_checked box30654_5_gram6_checked

def box30654_5_gram2 : Tree 12 := .split 3 0x63b863a86185 6 7 (65738790323292) box30654_5_gram3 box30654_5_gram4
theorem box30654_5_gram2_checked : box30654_5_gram2.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box30654_5_gram2_run box30654_5_gram2_left_eq box30654_5_gram2_right_eq box30654_5_gram3_checked box30654_5_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
