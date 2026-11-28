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
private def box30654_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram1_left.bind (run row30654Orientation.signs 2 0x63b863a8))).map Grid.toRows)
private def box30654_4_gram2_run0 : Option (Grid 12) := box30654_4_gram2_run0Rows.map Grid.ofRows
private theorem box30654_4_gram2_run0_eq : (box30654_4_gram1_left.bind (run row30654Orientation.signs 2 0x63b863a8)) = box30654_4_gram2_run0 := by decide +kernel

private theorem box30654_4_gram2_run : box30654_4_gram1_left.bind (run row30654Orientation.signs 2 0x63b863a8) = box30654_4_gram2_run0 :=
  box30654_4_gram2_run0_eq

private def box30654_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram2_run0 0 0 6 7 (64837470614226) false).map Grid.toRows)
private def box30654_4_gram2_left : Option (Grid 12) := box30654_4_gram2_leftRows.map Grid.ofRows
private theorem box30654_4_gram2_left_eq : splitChild? row30654Orientation.signs box30654_4_gram2_run0 0 0 6 7 (64837470614226) false = box30654_4_gram2_left := by decide +kernel

private def box30654_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram2_run0 0 0 6 7 (64837470614226) true).map Grid.toRows)
private def box30654_4_gram2_right : Option (Grid 12) := box30654_4_gram2_rightRows.map Grid.ofRows
private theorem box30654_4_gram2_right_eq : splitChild? row30654Orientation.signs box30654_4_gram2_run0 0 0 6 7 (64837470614226) true = box30654_4_gram2_right := by decide +kernel

private def box30654_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram2_left.bind (run row30654Orientation.signs 32 0xa043a04240515041a2b654a6a586ba76437686b3a5b350b3a083b56376b2b062a4b9b3a963b853b863a853a842b764a7a3b6a5867386ba76b476b27686b3a5b3b863b56376b26072703263b853b863a853a8a3b673b632b6a586ba76b27686b3b86376b2b3a963a8ba76b27686b363a886b376b2b462b3a963a864a7a3b6ba76b27686b376b2b3a963a886a7a3b6ba76b27676b2ba72b2766472))).map Grid.toRows)
private def box30654_4_gram3_run0 : Option (Grid 12) := box30654_4_gram3_run0Rows.map Grid.ofRows
private theorem box30654_4_gram3_run0_eq : (box30654_4_gram2_left.bind (run row30654Orientation.signs 32 0xa043a04240515041a2b654a6a586ba76437686b3a5b350b3a083b56376b2b062a4b9b3a963b853b863a853a842b764a7a3b6a5867386ba76b476b27686b3a5b3b863b56376b26072703263b853b863a853a8a3b673b632b6a586ba76b27686b3b86376b2b3a963a8ba76b27686b363a886b376b2b462b3a963a864a7a3b6ba76b27686b376b2b3a963a886a7a3b6ba76b27676b2ba72b2766472)) = box30654_4_gram3_run0 := by decide +kernel

private def box30654_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram3_run0.bind (run row30654Orientation.signs 32 0xa043a04240515041a2b654a6a586ba76437686b3a5b350b3a083b56376b2b062a4b9b3a963b853b863a853a842b764a7a3b6a5867386ba76b476b27686b3a5b3b863b56376b26072703263b853b863a853a8a3b673b632b6a586))).map Grid.toRows)
private def box30654_4_gram3_run32 : Option (Grid 12) := box30654_4_gram3_run32Rows.map Grid.ofRows
private theorem box30654_4_gram3_run32_eq : (box30654_4_gram3_run0.bind (run row30654Orientation.signs 32 0xa043a04240515041a2b654a6a586ba76437686b3a5b350b3a083b56376b2b062a4b9b3a963b853b863a853a842b764a7a3b6a5867386ba76b476b27686b3a5b3b863b56376b26072703263b853b863a853a8a3b673b632b6a586)) = box30654_4_gram3_run32 := by decide +kernel

private def box30654_4_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram3_run32.bind (run row30654Orientation.signs 13 0xa043a04240515041a2b654a6a586ba76437686b3a5b350b3a083))).map Grid.toRows)
private def box30654_4_gram3_run64 : Option (Grid 12) := box30654_4_gram3_run64Rows.map Grid.ofRows
private theorem box30654_4_gram3_run64_eq : (box30654_4_gram3_run32.bind (run row30654Orientation.signs 13 0xa043a04240515041a2b654a6a586ba76437686b3a5b350b3a083)) = box30654_4_gram3_run64 := by decide +kernel

private theorem box30654_4_gram3_run : box30654_4_gram2_left.bind (run row30654Orientation.signs 77 0xa043a04240515041a2b654a6a586ba76437686b3a5b350b3a083b56376b2b062a4b9b3a963b853b863a853a842b764a7a3b6a5867386ba76b476b27686b3a5b3b863b56376b26072703263b853b863a853a8a3b673b632b6a586ba76b27686b3b86376b2b3a963a8ba76b27686b363a886b376b2b462b3a963a864a7a3b6ba76b27686b376b2b3a963a886a7a3b6ba76b27676b2ba72b2766472) = box30654_4_gram3_run64 :=
  run_from_eq row30654Orientation.signs 32 45 0xa043a04240515041a2b654a6a586ba76437686b3a5b350b3a083b56376b2b062a4b9b3a963b853b863a853a842b764a7a3b6a5867386ba76b476b27686b3a5b3b863b56376b26072703263b853b863a853a8a3b673b632b6a586ba76b27686b3b86376b2b3a963a8ba76b27686b363a886b376b2b462b3a963a864a7a3b6ba76b27686b376b2b3a963a886a7a3b6ba76b27676b2ba72b2766472 box30654_4_gram3_run0_eq (run_from_eq row30654Orientation.signs 32 13 0xa043a04240515041a2b654a6a586ba76437686b3a5b350b3a083b56376b2b062a4b9b3a963b853b863a853a842b764a7a3b6a5867386ba76b476b27686b3a5b3b863b56376b26072703263b853b863a853a8a3b673b632b6a586 box30654_4_gram3_run32_eq (box30654_4_gram3_run64_eq))

def box30654_4_gram3 : Tree 12 := .close 77 0xa043a04240515041a2b654a6a586ba76437686b3a5b350b3a083b56376b2b062a4b9b3a963b853b863a853a842b764a7a3b6a5867386ba76b476b27686b3a5b3b863b56376b26072703263b853b863a853a8a3b673b632b6a586ba76b27686b3b86376b2b3a963a8ba76b27686b363a886b376b2b462b3a963a864a7a3b6ba76b27686b376b2b3a963a886a7a3b6ba76b27676b2ba72b2766472
private theorem box30654_4_gram3_checked : box30654_4_gram3.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box30654_4_gram3_run (by decide +kernel)

private def box30654_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram2_right.bind (run row30654Orientation.signs 1 0x64a7))).map Grid.toRows)
private def box30654_4_gram4_run0 : Option (Grid 12) := box30654_4_gram4_run0Rows.map Grid.ofRows
private theorem box30654_4_gram4_run0_eq : (box30654_4_gram2_right.bind (run row30654Orientation.signs 1 0x64a7)) = box30654_4_gram4_run0 := by decide +kernel

private theorem box30654_4_gram4_run : box30654_4_gram2_right.bind (run row30654Orientation.signs 1 0x64a7) = box30654_4_gram4_run0 :=
  box30654_4_gram4_run0_eq

private def box30654_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram4_run0 0 0 6 8 (-152604441829465) false).map Grid.toRows)
private def box30654_4_gram4_left : Option (Grid 12) := box30654_4_gram4_leftRows.map Grid.ofRows
private theorem box30654_4_gram4_left_eq : splitChild? row30654Orientation.signs box30654_4_gram4_run0 0 0 6 8 (-152604441829465) false = box30654_4_gram4_left := by decide +kernel

private def box30654_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram4_run0 0 0 6 8 (-152604441829465) true).map Grid.toRows)
private def box30654_4_gram4_right : Option (Grid 12) := box30654_4_gram4_rightRows.map Grid.ofRows
private theorem box30654_4_gram4_right_eq : splitChild? row30654Orientation.signs box30654_4_gram4_run0 0 0 6 8 (-152604441829465) true = box30654_4_gram4_right := by decide +kernel

private def box30654_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram4_left.bind (run row30654Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30654_4_gram5_run0 : Option (Grid 12) := box30654_4_gram5_run0Rows.map Grid.ofRows
private theorem box30654_4_gram5_run0_eq : (box30654_4_gram4_left.bind (run row30654Orientation.signs 1 0x8076)) = box30654_4_gram5_run0 := by decide +kernel

private theorem box30654_4_gram5_run : box30654_4_gram4_left.bind (run row30654Orientation.signs 1 0x8076) = box30654_4_gram5_run0 :=
  box30654_4_gram5_run0_eq

def box30654_4_gram5 : Tree 12 := .close 1 0x8076
private theorem box30654_4_gram5_checked : box30654_4_gram5.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box30654_4_gram5_run (by decide +kernel)

private def box30654_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram4_right.bind (run row30654Orientation.signs 32 0xb3a996b896a863a864b798a6ba8586b39863b563b463b3a996b896a863a853a898a6a5864376ba8586b39863b563b3a996b863b896a863a864b7ba8586b3b8639863b563b463ba53b3a996b863a853a864b798a6a5867386ba8586b39863b563b463ba53b3a996b863b896a863a853a8a3b698a6a5864376ba8586b3b8639863b563ba5396b863b853b896a863a853a864b7a3b698a6a58686b3b8639863b563ba5396b863a853a8a3b6a586738686b39863b563ba5396b863b853b863a853a8a3b6b863ba5363a8a3b6ba5363a8a586))).map Grid.toRows)
private def box30654_4_gram6_run0 : Option (Grid 12) := box30654_4_gram6_run0Rows.map Grid.ofRows
private theorem box30654_4_gram6_run0_eq : (box30654_4_gram4_right.bind (run row30654Orientation.signs 32 0xb3a996b896a863a864b798a6ba8586b39863b563b463b3a996b896a863a853a898a6a5864376ba8586b39863b563b3a996b863b896a863a864b7ba8586b3b8639863b563b463ba53b3a996b863a853a864b798a6a5867386ba8586b39863b563b463ba53b3a996b863b896a863a853a8a3b698a6a5864376ba8586b3b8639863b563ba5396b863b853b896a863a853a864b7a3b698a6a58686b3b8639863b563ba5396b863a853a8a3b6a586738686b39863b563ba5396b863b853b863a853a8a3b6b863ba5363a8a3b6ba5363a8a586)) = box30654_4_gram6_run0 := by decide +kernel

private def box30654_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram6_run0.bind (run row30654Orientation.signs 32 0xb3a996b896a863a864b798a6ba8586b39863b563b463b3a996b896a863a853a898a6a5864376ba8586b39863b563b3a996b863b896a863a864b7ba8586b3b8639863b563b463ba53b3a996b863a853a864b798a6a5867386ba8586b39863b563b463ba53b3a996b863b896a863a853a8a3b698a6a5864376ba8586b3b8639863b563ba5396b863b853b896a863a853a8))).map Grid.toRows)
private def box30654_4_gram6_run32 : Option (Grid 12) := box30654_4_gram6_run32Rows.map Grid.ofRows
private theorem box30654_4_gram6_run32_eq : (box30654_4_gram6_run0.bind (run row30654Orientation.signs 32 0xb3a996b896a863a864b798a6ba8586b39863b563b463b3a996b896a863a853a898a6a5864376ba8586b39863b563b3a996b863b896a863a864b7ba8586b3b8639863b563b463ba53b3a996b863a853a864b798a6a5867386ba8586b39863b563b463ba53b3a996b863b896a863a853a8a3b698a6a5864376ba8586b3b8639863b563ba5396b863b853b896a863a853a8)) = box30654_4_gram6_run32 := by decide +kernel

private def box30654_4_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram6_run32.bind (run row30654Orientation.signs 32 0xb3a996b896a863a864b798a6ba8586b39863b563b463b3a996b896a863a853a898a6a5864376ba8586b39863b563b3a996b863b896a863a864b7ba8586b3b8639863b563b463ba53b3a996b863a853a8))).map Grid.toRows)
private def box30654_4_gram6_run64 : Option (Grid 12) := box30654_4_gram6_run64Rows.map Grid.ofRows
private theorem box30654_4_gram6_run64_eq : (box30654_4_gram6_run32.bind (run row30654Orientation.signs 32 0xb3a996b896a863a864b798a6ba8586b39863b563b463b3a996b896a863a853a898a6a5864376ba8586b39863b563b3a996b863b896a863a864b7ba8586b3b8639863b563b463ba53b3a996b863a853a8)) = box30654_4_gram6_run64 := by decide +kernel

private def box30654_4_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram6_run64.bind (run row30654Orientation.signs 8 0xb3a996b896a863a864b798a6ba8586b3))).map Grid.toRows)
private def box30654_4_gram6_run96 : Option (Grid 12) := box30654_4_gram6_run96Rows.map Grid.ofRows
private theorem box30654_4_gram6_run96_eq : (box30654_4_gram6_run64.bind (run row30654Orientation.signs 8 0xb3a996b896a863a864b798a6ba8586b3)) = box30654_4_gram6_run96 := by decide +kernel

private theorem box30654_4_gram6_run : box30654_4_gram4_right.bind (run row30654Orientation.signs 104 0xb3a996b896a863a864b798a6ba8586b39863b563b463b3a996b896a863a853a898a6a5864376ba8586b39863b563b3a996b863b896a863a864b7ba8586b3b8639863b563b463ba53b3a996b863a853a864b798a6a5867386ba8586b39863b563b463ba53b3a996b863b896a863a853a8a3b698a6a5864376ba8586b3b8639863b563ba5396b863b853b896a863a853a864b7a3b698a6a58686b3b8639863b563ba5396b863a853a8a3b6a586738686b39863b563ba5396b863b853b863a853a8a3b6b863ba5363a8a3b6ba5363a8a586) = box30654_4_gram6_run96 :=
  run_from_eq row30654Orientation.signs 32 72 0xb3a996b896a863a864b798a6ba8586b39863b563b463b3a996b896a863a853a898a6a5864376ba8586b39863b563b3a996b863b896a863a864b7ba8586b3b8639863b563b463ba53b3a996b863a853a864b798a6a5867386ba8586b39863b563b463ba53b3a996b863b896a863a853a8a3b698a6a5864376ba8586b3b8639863b563ba5396b863b853b896a863a853a864b7a3b698a6a58686b3b8639863b563ba5396b863a853a8a3b6a586738686b39863b563ba5396b863b853b863a853a8a3b6b863ba5363a8a3b6ba5363a8a586 box30654_4_gram6_run0_eq (run_from_eq row30654Orientation.signs 32 40 0xb3a996b896a863a864b798a6ba8586b39863b563b463b3a996b896a863a853a898a6a5864376ba8586b39863b563b3a996b863b896a863a864b7ba8586b3b8639863b563b463ba53b3a996b863a853a864b798a6a5867386ba8586b39863b563b463ba53b3a996b863b896a863a853a8a3b698a6a5864376ba8586b3b8639863b563ba5396b863b853b896a863a853a8 box30654_4_gram6_run32_eq (run_from_eq row30654Orientation.signs 32 8 0xb3a996b896a863a864b798a6ba8586b39863b563b463b3a996b896a863a853a898a6a5864376ba8586b39863b563b3a996b863b896a863a864b7ba8586b3b8639863b563b463ba53b3a996b863a853a8 box30654_4_gram6_run64_eq (box30654_4_gram6_run96_eq)))

private def box30654_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram6_run96 0 0 6 7 (88303735957384) false).map Grid.toRows)
private def box30654_4_gram6_left : Option (Grid 12) := box30654_4_gram6_leftRows.map Grid.ofRows
private theorem box30654_4_gram6_left_eq : splitChild? row30654Orientation.signs box30654_4_gram6_run96 0 0 6 7 (88303735957384) false = box30654_4_gram6_left := by decide +kernel

private def box30654_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram6_run96 0 0 6 7 (88303735957384) true).map Grid.toRows)
private def box30654_4_gram6_right : Option (Grid 12) := box30654_4_gram6_rightRows.map Grid.ofRows
private theorem box30654_4_gram6_right_eq : splitChild? row30654Orientation.signs box30654_4_gram6_run96 0 0 6 7 (88303735957384) true = box30654_4_gram6_right := by decide +kernel

private def box30654_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram6_left.bind (run row30654Orientation.signs 12 0x96a863a886b3986396b863a898a686b39863b3a9ba76b276))).map Grid.toRows)
private def box30654_4_gram7_run0 : Option (Grid 12) := box30654_4_gram7_run0Rows.map Grid.ofRows
private theorem box30654_4_gram7_run0_eq : (box30654_4_gram6_left.bind (run row30654Orientation.signs 12 0x96a863a886b3986396b863a898a686b39863b3a9ba76b276)) = box30654_4_gram7_run0 := by decide +kernel

private theorem box30654_4_gram7_run : box30654_4_gram6_left.bind (run row30654Orientation.signs 12 0x96a863a886b3986396b863a898a686b39863b3a9ba76b276) = box30654_4_gram7_run0 :=
  box30654_4_gram7_run0_eq

private def box30654_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram7_run0 0 0 6 8 (-130517900100894) false).map Grid.toRows)
private def box30654_4_gram7_left : Option (Grid 12) := box30654_4_gram7_leftRows.map Grid.ofRows
private theorem box30654_4_gram7_left_eq : splitChild? row30654Orientation.signs box30654_4_gram7_run0 0 0 6 8 (-130517900100894) false = box30654_4_gram7_left := by decide +kernel

private def box30654_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram7_run0 0 0 6 8 (-130517900100894) true).map Grid.toRows)
private def box30654_4_gram7_right : Option (Grid 12) := box30654_4_gram7_rightRows.map Grid.ofRows
private theorem box30654_4_gram7_right_eq : splitChild? row30654Orientation.signs box30654_4_gram7_run0 0 0 6 8 (-130517900100894) true = box30654_4_gram7_right := by decide +kernel

private def box30654_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram7_left.bind (run row30654Orientation.signs 13 0xa86386a963a996b863b896a8a3b698a6ba86b38686b3b8639863))).map Grid.toRows)
private def box30654_4_gram8_run0 : Option (Grid 12) := box30654_4_gram8_run0Rows.map Grid.ofRows
private theorem box30654_4_gram8_run0_eq : (box30654_4_gram7_left.bind (run row30654Orientation.signs 13 0xa86386a963a996b863b896a8a3b698a6ba86b38686b3b8639863)) = box30654_4_gram8_run0 := by decide +kernel

private theorem box30654_4_gram8_run : box30654_4_gram7_left.bind (run row30654Orientation.signs 13 0xa86386a963a996b863b896a8a3b698a6ba86b38686b3b8639863) = box30654_4_gram8_run0 :=
  box30654_4_gram8_run0_eq

def box30654_4_gram8 : Tree 12 := .close 13 0xa86386a963a996b863b896a8a3b698a6ba86b38686b3b8639863
private theorem box30654_4_gram8_checked : box30654_4_gram8.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box30654_4_gram8_run (by decide +kernel)

private def box30654_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram7_right.bind (run row30654Orientation.signs 32 0x9142928182515241213092b632b698a681b531b5b395b1959175b1947154b8637563b46354b996b895b863b853b896a895a897b673b698a6b5a64376b395ba859175715498637563ba5364b954b996b895b853b896a895a897b6a3b673b698a6b5a6ba85b8639863b463ba5396b863b853b896a8a3b698a6b5a6b38673864376b8639863ba5396b896a863a853a898a675a6ba86a586a386))).map Grid.toRows)
private def box30654_4_gram9_run0 : Option (Grid 12) := box30654_4_gram9_run0Rows.map Grid.ofRows
private theorem box30654_4_gram9_run0_eq : (box30654_4_gram7_right.bind (run row30654Orientation.signs 32 0x9142928182515241213092b632b698a681b531b5b395b1959175b1947154b8637563b46354b996b895b863b853b896a895a897b673b698a6b5a64376b395ba859175715498637563ba5364b954b996b895b853b896a895a897b6a3b673b698a6b5a6ba85b8639863b463ba5396b863b853b896a8a3b698a6b5a6b38673864376b8639863ba5396b896a863a853a898a675a6ba86a586a386)) = box30654_4_gram9_run0 := by decide +kernel

private def box30654_4_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram9_run0.bind (run row30654Orientation.signs 32 0x9142928182515241213092b632b698a681b531b5b395b1959175b1947154b8637563b46354b996b895b863b853b896a895a897b673b698a6b5a64376b395ba859175715498637563ba5364b954b996b895b853b896a895a8))).map Grid.toRows)
private def box30654_4_gram9_run32 : Option (Grid 12) := box30654_4_gram9_run32Rows.map Grid.ofRows
private theorem box30654_4_gram9_run32_eq : (box30654_4_gram9_run0.bind (run row30654Orientation.signs 32 0x9142928182515241213092b632b698a681b531b5b395b1959175b1947154b8637563b46354b996b895b863b853b896a895a897b673b698a6b5a64376b395ba859175715498637563ba5364b954b996b895b853b896a895a8)) = box30654_4_gram9_run32 := by decide +kernel

private def box30654_4_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram9_run32.bind (run row30654Orientation.signs 12 0x9142928182515241213092b632b698a681b531b5b395b195))).map Grid.toRows)
private def box30654_4_gram9_run64 : Option (Grid 12) := box30654_4_gram9_run64Rows.map Grid.ofRows
private theorem box30654_4_gram9_run64_eq : (box30654_4_gram9_run32.bind (run row30654Orientation.signs 12 0x9142928182515241213092b632b698a681b531b5b395b195)) = box30654_4_gram9_run64 := by decide +kernel

private theorem box30654_4_gram9_run : box30654_4_gram7_right.bind (run row30654Orientation.signs 76 0x9142928182515241213092b632b698a681b531b5b395b1959175b1947154b8637563b46354b996b895b863b853b896a895a897b673b698a6b5a64376b395ba859175715498637563ba5364b954b996b895b853b896a895a897b6a3b673b698a6b5a6ba85b8639863b463ba5396b863b853b896a8a3b698a6b5a6b38673864376b8639863ba5396b896a863a853a898a675a6ba86a586a386) = box30654_4_gram9_run64 :=
  run_from_eq row30654Orientation.signs 32 44 0x9142928182515241213092b632b698a681b531b5b395b1959175b1947154b8637563b46354b996b895b863b853b896a895a897b673b698a6b5a64376b395ba859175715498637563ba5364b954b996b895b853b896a895a897b6a3b673b698a6b5a6ba85b8639863b463ba5396b863b853b896a8a3b698a6b5a6b38673864376b8639863ba5396b896a863a853a898a675a6ba86a586a386 box30654_4_gram9_run0_eq (run_from_eq row30654Orientation.signs 32 12 0x9142928182515241213092b632b698a681b531b5b395b1959175b1947154b8637563b46354b996b895b863b853b896a895a897b673b698a6b5a64376b395ba859175715498637563ba5364b954b996b895b853b896a895a8 box30654_4_gram9_run32_eq (box30654_4_gram9_run64_eq))

def box30654_4_gram9 : Tree 12 := .close 76 0x9142928182515241213092b632b698a681b531b5b395b1959175b1947154b8637563b46354b996b895b863b853b896a895a897b673b698a6b5a64376b395ba859175715498637563ba5364b954b996b895b853b896a895a897b6a3b673b698a6b5a6ba85b8639863b463ba5396b863b853b896a8a3b698a6b5a6b38673864376b8639863ba5396b896a863a853a898a675a6ba86a586a386
private theorem box30654_4_gram9_checked : box30654_4_gram9.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box30654_4_gram9_run (by decide +kernel)

def box30654_4_gram7 : Tree 12 := .split 12 0x96a863a886b3986396b863a898a686b39863b3a9ba76b276 6 8 (-130517900100894) box30654_4_gram8 box30654_4_gram9
private theorem box30654_4_gram7_checked : box30654_4_gram7.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box30654_4_gram7_run box30654_4_gram7_left_eq box30654_4_gram7_right_eq box30654_4_gram8_checked box30654_4_gram9_checked

private def box30654_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram6_right.bind (run row30654Orientation.signs 32 0x5041541050b3b563546340a2b082b0624051504163b853b863a853a84387a58673868476827686b3a0938073b8635463a04390436043703240324051a4b963b863a853a864b742b7438732b6a58673868476a364736486b3b863b4635463b3a963b863a853a864b764a7b497438797b6a2b6a5867386ba768476b276976486b3b863))).map Grid.toRows)
private def box30654_4_gram10_run0 : Option (Grid 12) := box30654_4_gram10_run0Rows.map Grid.ofRows
private theorem box30654_4_gram10_run0_eq : (box30654_4_gram6_right.bind (run row30654Orientation.signs 32 0x5041541050b3b563546340a2b082b0624051504163b853b863a853a84387a58673868476827686b3a0938073b8635463a04390436043703240324051a4b963b863a853a864b742b7438732b6a58673868476a364736486b3b863b4635463b3a963b863a853a864b764a7b497438797b6a2b6a5867386ba768476b276976486b3b863)) = box30654_4_gram10_run0 := by decide +kernel

private def box30654_4_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram10_run0.bind (run row30654Orientation.signs 32 0x5041541050b3b563546340a2b082b0624051504163b853b863a853a84387a58673868476827686b3a0938073b8635463a04390436043703240324051a4b963b863a8))).map Grid.toRows)
private def box30654_4_gram10_run32 : Option (Grid 12) := box30654_4_gram10_run32Rows.map Grid.ofRows
private theorem box30654_4_gram10_run32_eq : (box30654_4_gram10_run0.bind (run row30654Orientation.signs 32 0x5041541050b3b563546340a2b082b0624051504163b853b863a853a84387a58673868476827686b3a0938073b8635463a04390436043703240324051a4b963b863a8)) = box30654_4_gram10_run32 := by decide +kernel

private def box30654_4_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram10_run32.bind (run row30654Orientation.signs 1 0x5041))).map Grid.toRows)
private def box30654_4_gram10_run64 : Option (Grid 12) := box30654_4_gram10_run64Rows.map Grid.ofRows
private theorem box30654_4_gram10_run64_eq : (box30654_4_gram10_run32.bind (run row30654Orientation.signs 1 0x5041)) = box30654_4_gram10_run64 := by decide +kernel

private theorem box30654_4_gram10_run : box30654_4_gram6_right.bind (run row30654Orientation.signs 65 0x5041541050b3b563546340a2b082b0624051504163b853b863a853a84387a58673868476827686b3a0938073b8635463a04390436043703240324051a4b963b863a853a864b742b7438732b6a58673868476a364736486b3b863b4635463b3a963b863a853a864b764a7b497438797b6a2b6a5867386ba768476b276976486b3b863) = box30654_4_gram10_run64 :=
  run_from_eq row30654Orientation.signs 32 33 0x5041541050b3b563546340a2b082b0624051504163b853b863a853a84387a58673868476827686b3a0938073b8635463a04390436043703240324051a4b963b863a853a864b742b7438732b6a58673868476a364736486b3b863b4635463b3a963b863a853a864b764a7b497438797b6a2b6a5867386ba768476b276976486b3b863 box30654_4_gram10_run0_eq (run_from_eq row30654Orientation.signs 32 1 0x5041541050b3b563546340a2b082b0624051504163b853b863a853a84387a58673868476827686b3a0938073b8635463a04390436043703240324051a4b963b863a8 box30654_4_gram10_run32_eq (box30654_4_gram10_run64_eq))

def box30654_4_gram10 : Tree 12 := .close 65 0x5041541050b3b563546340a2b082b0624051504163b853b863a853a84387a58673868476827686b3a0938073b8635463a04390436043703240324051a4b963b863a853a864b742b7438732b6a58673868476a364736486b3b863b4635463b3a963b863a853a864b764a7b497438797b6a2b6a5867386ba768476b276976486b3b863
private theorem box30654_4_gram10_checked : box30654_4_gram10.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box30654_4_gram10_run (by decide +kernel)

def box30654_4_gram6 : Tree 12 := .split 104 0xb3a996b896a863a864b798a6ba8586b39863b563b463b3a996b896a863a853a898a6a5864376ba8586b39863b563b3a996b863b896a863a864b7ba8586b3b8639863b563b463ba53b3a996b863a853a864b798a6a5867386ba8586b39863b563b463ba53b3a996b863b896a863a853a8a3b698a6a5864376ba8586b3b8639863b563ba5396b863b853b896a863a853a864b7a3b698a6a58686b3b8639863b563ba5396b863a853a8a3b6a586738686b39863b563ba5396b863b853b863a853a8a3b6b863ba5363a8a3b6ba5363a8a586 6 7 (88303735957384) box30654_4_gram7 box30654_4_gram10
private theorem box30654_4_gram6_checked : box30654_4_gram6.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box30654_4_gram6_run box30654_4_gram6_left_eq box30654_4_gram6_right_eq box30654_4_gram7_checked box30654_4_gram10_checked

def box30654_4_gram4 : Tree 12 := .split 1 0x64a7 6 8 (-152604441829465) box30654_4_gram5 box30654_4_gram6
private theorem box30654_4_gram4_checked : box30654_4_gram4.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box30654_4_gram4_run box30654_4_gram4_left_eq box30654_4_gram4_right_eq box30654_4_gram5_checked box30654_4_gram6_checked

def box30654_4_gram2 : Tree 12 := .split 2 0x63b863a8 6 7 (64837470614226) box30654_4_gram3 box30654_4_gram4
theorem box30654_4_gram2_checked : box30654_4_gram2.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box30654_4_gram2_run box30654_4_gram2_left_eq box30654_4_gram2_right_eq box30654_4_gram3_checked box30654_4_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
