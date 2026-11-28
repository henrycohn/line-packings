module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box07.Bounds

/-! # Gram checks for row 30654 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30654_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram1_left.bind (run row30654Orientation.signs 3 0x96b863b863a8))).map Grid.toRows)
private def box30654_7_gram2_run0 : Option (Grid 12) := box30654_7_gram2_run0Rows.map Grid.ofRows
private theorem box30654_7_gram2_run0_eq : (box30654_7_gram1_left.bind (run row30654Orientation.signs 3 0x96b863b863a8)) = box30654_7_gram2_run0 := by decide +kernel

private theorem box30654_7_gram2_run : box30654_7_gram1_left.bind (run row30654Orientation.signs 3 0x96b863b863a8) = box30654_7_gram2_run0 :=
  box30654_7_gram2_run0_eq

private def box30654_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram2_run0 0 0 6 7 (67545793703079) false).map Grid.toRows)
private def box30654_7_gram2_left : Option (Grid 12) := box30654_7_gram2_leftRows.map Grid.ofRows
private theorem box30654_7_gram2_left_eq : splitChild? row30654Orientation.signs box30654_7_gram2_run0 0 0 6 7 (67545793703079) false = box30654_7_gram2_left := by decide +kernel

private def box30654_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram2_run0 0 0 6 7 (67545793703079) true).map Grid.toRows)
private def box30654_7_gram2_right : Option (Grid 12) := box30654_7_gram2_rightRows.map Grid.ofRows
private theorem box30654_7_gram2_right_eq : splitChild? row30654Orientation.signs box30654_7_gram2_run0 0 0 6 7 (67545793703079) true = box30654_7_gram2_right := by decide +kernel

private def box30654_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram2_left.bind (run row30654Orientation.signs 32 0x6043604240324051504163a842b764a732b654a6a586b476437686b3a5b350b3b56376b2b082b0728032a4b9b3a963b853b863a853a864a7a3b632b6a5867386ba76b276827686b3b86376b2b3a963a8ba76b27686b376b2b462b3a963a864a7ba76b27686b376b2b3a963a886a7a3b6ba76b27676b2ba72b2766472))).map Grid.toRows)
private def box30654_7_gram3_run0 : Option (Grid 12) := box30654_7_gram3_run0Rows.map Grid.ofRows
private theorem box30654_7_gram3_run0_eq : (box30654_7_gram2_left.bind (run row30654Orientation.signs 32 0x6043604240324051504163a842b764a732b654a6a586b476437686b3a5b350b3b56376b2b082b0728032a4b9b3a963b853b863a853a864a7a3b632b6a5867386ba76b276827686b3b86376b2b3a963a8ba76b27686b376b2b462b3a963a864a7ba76b27686b376b2b3a963a886a7a3b6ba76b27676b2ba72b2766472)) = box30654_7_gram3_run0 := by decide +kernel

private def box30654_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram3_run0.bind (run row30654Orientation.signs 30 0x6043604240324051504163a842b764a732b654a6a586b476437686b3a5b350b3b56376b2b082b0728032a4b9b3a963b853b863a853a864a7a3b632b6))).map Grid.toRows)
private def box30654_7_gram3_run32 : Option (Grid 12) := box30654_7_gram3_run32Rows.map Grid.ofRows
private theorem box30654_7_gram3_run32_eq : (box30654_7_gram3_run0.bind (run row30654Orientation.signs 30 0x6043604240324051504163a842b764a732b654a6a586b476437686b3a5b350b3b56376b2b082b0728032a4b9b3a963b853b863a853a864a7a3b632b6)) = box30654_7_gram3_run32 := by decide +kernel

private theorem box30654_7_gram3_run : box30654_7_gram2_left.bind (run row30654Orientation.signs 62 0x6043604240324051504163a842b764a732b654a6a586b476437686b3a5b350b3b56376b2b082b0728032a4b9b3a963b853b863a853a864a7a3b632b6a5867386ba76b276827686b3b86376b2b3a963a8ba76b27686b376b2b462b3a963a864a7ba76b27686b376b2b3a963a886a7a3b6ba76b27676b2ba72b2766472) = box30654_7_gram3_run32 :=
  run_from_eq row30654Orientation.signs 32 30 0x6043604240324051504163a842b764a732b654a6a586b476437686b3a5b350b3b56376b2b082b0728032a4b9b3a963b853b863a853a864a7a3b632b6a5867386ba76b276827686b3b86376b2b3a963a8ba76b27686b376b2b462b3a963a864a7ba76b27686b376b2b3a963a886a7a3b6ba76b27676b2ba72b2766472 box30654_7_gram3_run0_eq (box30654_7_gram3_run32_eq)

def box30654_7_gram3 : Tree 12 := .close 62 0x6043604240324051504163a842b764a732b654a6a586b476437686b3a5b350b3b56376b2b082b0728032a4b9b3a963b853b863a853a864a7a3b632b6a5867386ba76b276827686b3b86376b2b3a963a8ba76b27686b376b2b462b3a963a864a7ba76b27686b376b2b3a963a886a7a3b6ba76b27676b2ba72b2766472
private theorem box30654_7_gram3_checked : box30654_7_gram3.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box30654_7_gram3_run (by decide +kernel)

private theorem box30654_7_gram4_run : box30654_7_gram2_right.bind (run row30654Orientation.signs 0 0x0) = box30654_7_gram2_right :=
  run_from_zero row30654Orientation.signs 0 box30654_7_gram2_right

private def box30654_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram2_right 0 0 6 8 (-152691409364285) false).map Grid.toRows)
private def box30654_7_gram4_left : Option (Grid 12) := box30654_7_gram4_leftRows.map Grid.ofRows
private theorem box30654_7_gram4_left_eq : splitChild? row30654Orientation.signs box30654_7_gram2_right 0 0 6 8 (-152691409364285) false = box30654_7_gram4_left := by decide +kernel

private def box30654_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram2_right 0 0 6 8 (-152691409364285) true).map Grid.toRows)
private def box30654_7_gram4_right : Option (Grid 12) := box30654_7_gram4_rightRows.map Grid.ofRows
private theorem box30654_7_gram4_right_eq : splitChild? row30654Orientation.signs box30654_7_gram2_right 0 0 6 8 (-152691409364285) true = box30654_7_gram4_right := by decide +kernel

private def box30654_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram4_left.bind (run row30654Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30654_7_gram5_run0 : Option (Grid 12) := box30654_7_gram5_run0Rows.map Grid.ofRows
private theorem box30654_7_gram5_run0_eq : (box30654_7_gram4_left.bind (run row30654Orientation.signs 1 0x8076)) = box30654_7_gram5_run0 := by decide +kernel

private theorem box30654_7_gram5_run : box30654_7_gram4_left.bind (run row30654Orientation.signs 1 0x8076) = box30654_7_gram5_run0 :=
  box30654_7_gram5_run0_eq

def box30654_7_gram5 : Tree 12 := .close 1 0x8076
private theorem box30654_7_gram5_checked : box30654_7_gram5.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box30654_7_gram5_run (by decide +kernel)

private def box30654_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram4_right.bind (run row30654Orientation.signs 32 0x86a996b896a898a6986386a963a996b896a898a686b3986396b896a863a898a6b38686b3986396b863b896a863a8b38686b3b863986396b863a898a6b38686b3986363a8a36563a8a586))).map Grid.toRows)
private def box30654_7_gram6_run0 : Option (Grid 12) := box30654_7_gram6_run0Rows.map Grid.ofRows
private theorem box30654_7_gram6_run0_eq : (box30654_7_gram4_right.bind (run row30654Orientation.signs 32 0x86a996b896a898a6986386a963a996b896a898a686b3986396b896a863a898a6b38686b3986396b863b896a863a8b38686b3b863986396b863a898a6b38686b3986363a8a36563a8a586)) = box30654_7_gram6_run0 := by decide +kernel

private def box30654_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram6_run0.bind (run row30654Orientation.signs 5 0x86a996b896a898a69863))).map Grid.toRows)
private def box30654_7_gram6_run32 : Option (Grid 12) := box30654_7_gram6_run32Rows.map Grid.ofRows
private theorem box30654_7_gram6_run32_eq : (box30654_7_gram6_run0.bind (run row30654Orientation.signs 5 0x86a996b896a898a69863)) = box30654_7_gram6_run32 := by decide +kernel

private theorem box30654_7_gram6_run : box30654_7_gram4_right.bind (run row30654Orientation.signs 37 0x86a996b896a898a6986386a963a996b896a898a686b3986396b896a863a898a6b38686b3986396b863b896a863a8b38686b3b863986396b863a898a6b38686b3986363a8a36563a8a586) = box30654_7_gram6_run32 :=
  run_from_eq row30654Orientation.signs 32 5 0x86a996b896a898a6986386a963a996b896a898a686b3986396b896a863a898a6b38686b3986396b863b896a863a8b38686b3b863986396b863a898a6b38686b3986363a8a36563a8a586 box30654_7_gram6_run0_eq (box30654_7_gram6_run32_eq)

def box30654_7_gram6 : Tree 12 := .close 37 0x86a996b896a898a6986386a963a996b896a898a686b3986396b896a863a898a6b38686b3986396b863b896a863a8b38686b3b863986396b863a898a6b38686b3986363a8a36563a8a586
private theorem box30654_7_gram6_checked : box30654_7_gram6.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box30654_7_gram6_run (by decide +kernel)

def box30654_7_gram4 : Tree 12 := .split 0 0x0 6 8 (-152691409364285) box30654_7_gram5 box30654_7_gram6
private theorem box30654_7_gram4_checked : box30654_7_gram4.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box30654_7_gram4_run box30654_7_gram4_left_eq box30654_7_gram4_right_eq box30654_7_gram5_checked box30654_7_gram6_checked

def box30654_7_gram2 : Tree 12 := .split 3 0x96b863b863a8 6 7 (67545793703079) box30654_7_gram3 box30654_7_gram4
theorem box30654_7_gram2_checked : box30654_7_gram2.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box30654_7_gram2_run box30654_7_gram2_left_eq box30654_7_gram2_right_eq box30654_7_gram3_checked box30654_7_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
