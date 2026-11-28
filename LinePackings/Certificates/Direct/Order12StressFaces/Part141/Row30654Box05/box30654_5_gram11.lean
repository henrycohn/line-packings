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
private theorem box30654_5_gram11_run : box30654_5_gram1_right.bind (run row30654Orientation.signs 0 0x0) = box30654_5_gram1_right :=
  run_from_zero row30654Orientation.signs 0 box30654_5_gram1_right

private def box30654_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram1_right 0 0 6 7 (65738790323292) false).map Grid.toRows)
private def box30654_5_gram11_left : Option (Grid 12) := box30654_5_gram11_leftRows.map Grid.ofRows
private theorem box30654_5_gram11_left_eq : splitChild? row30654Orientation.signs box30654_5_gram1_right 0 0 6 7 (65738790323292) false = box30654_5_gram11_left := by decide +kernel

private def box30654_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram1_right 0 0 6 7 (65738790323292) true).map Grid.toRows)
private def box30654_5_gram11_right : Option (Grid 12) := box30654_5_gram11_rightRows.map Grid.ofRows
private theorem box30654_5_gram11_right_eq : splitChild? row30654Orientation.signs box30654_5_gram1_right 0 0 6 7 (65738790323292) true = box30654_5_gram11_right := by decide +kernel

private def box30654_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram11_left.bind (run row30654Orientation.signs 11 0xb27676b2b46264a7b27676b2b27676b2ba72b2766472))).map Grid.toRows)
private def box30654_5_gram12_run0 : Option (Grid 12) := box30654_5_gram12_run0Rows.map Grid.ofRows
private theorem box30654_5_gram12_run0_eq : (box30654_5_gram11_left.bind (run row30654Orientation.signs 11 0xb27676b2b46264a7b27676b2b27676b2ba72b2766472)) = box30654_5_gram12_run0 := by decide +kernel

private theorem box30654_5_gram12_run : box30654_5_gram11_left.bind (run row30654Orientation.signs 11 0xb27676b2b46264a7b27676b2b27676b2ba72b2766472) = box30654_5_gram12_run0 :=
  box30654_5_gram12_run0_eq

private def box30654_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram12_run0 0 0 6 8 (-65738790323292) false).map Grid.toRows)
private def box30654_5_gram12_left : Option (Grid 12) := box30654_5_gram12_leftRows.map Grid.ofRows
private theorem box30654_5_gram12_left_eq : splitChild? row30654Orientation.signs box30654_5_gram12_run0 0 0 6 8 (-65738790323292) false = box30654_5_gram12_left := by decide +kernel

private def box30654_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram12_run0 0 0 6 8 (-65738790323292) true).map Grid.toRows)
private def box30654_5_gram12_right : Option (Grid 12) := box30654_5_gram12_rightRows.map Grid.ofRows
private theorem box30654_5_gram12_right_eq : splitChild? row30654Orientation.signs box30654_5_gram12_run0 0 0 6 8 (-65738790323292) true = box30654_5_gram12_right := by decide +kernel

private def box30654_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram12_left.bind (run row30654Orientation.signs 21 0x76b2a4b9b3a9a3b682b6ba76b876b27676b2b27676b2b27676b263b863a8b5a675a6a586ba76b27676b2))).map Grid.toRows)
private def box30654_5_gram13_run0 : Option (Grid 12) := box30654_5_gram13_run0Rows.map Grid.ofRows
private theorem box30654_5_gram13_run0_eq : (box30654_5_gram12_left.bind (run row30654Orientation.signs 21 0x76b2a4b9b3a9a3b682b6ba76b876b27676b2b27676b2b27676b263b863a8b5a675a6a586ba76b27676b2)) = box30654_5_gram13_run0 := by decide +kernel

private theorem box30654_5_gram13_run : box30654_5_gram12_left.bind (run row30654Orientation.signs 21 0x76b2a4b9b3a9a3b682b6ba76b876b27676b2b27676b2b27676b263b863a8b5a675a6a586ba76b27676b2) = box30654_5_gram13_run0 :=
  box30654_5_gram13_run0_eq

private def box30654_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram13_run0 0 0 6 8 (-89116408366095) false).map Grid.toRows)
private def box30654_5_gram13_left : Option (Grid 12) := box30654_5_gram13_leftRows.map Grid.ofRows
private theorem box30654_5_gram13_left_eq : splitChild? row30654Orientation.signs box30654_5_gram13_run0 0 0 6 8 (-89116408366095) false = box30654_5_gram13_left := by decide +kernel

private def box30654_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram13_run0 0 0 6 8 (-89116408366095) true).map Grid.toRows)
private def box30654_5_gram13_right : Option (Grid 12) := box30654_5_gram13_rightRows.map Grid.ofRows
private theorem box30654_5_gram13_right_eq : splitChild? row30654Orientation.signs box30654_5_gram13_run0 0 0 6 8 (-89116408366095) true = box30654_5_gram13_right := by decide +kernel

private def box30654_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram13_left.bind (run row30654Orientation.signs 18 0x8042405180b350b3b082b072803232b632b563b853b863a8b5a654a6a586b87684768276))).map Grid.toRows)
private def box30654_5_gram14_run0 : Option (Grid 12) := box30654_5_gram14_run0Rows.map Grid.ofRows
private theorem box30654_5_gram14_run0_eq : (box30654_5_gram13_left.bind (run row30654Orientation.signs 18 0x8042405180b350b3b082b072803232b632b563b853b863a8b5a654a6a586b87684768276)) = box30654_5_gram14_run0 := by decide +kernel

private theorem box30654_5_gram14_run : box30654_5_gram13_left.bind (run row30654Orientation.signs 18 0x8042405180b350b3b082b072803232b632b563b853b863a8b5a654a6a586b87684768276) = box30654_5_gram14_run0 :=
  box30654_5_gram14_run0_eq

def box30654_5_gram14 : Tree 12 := .close 18 0x8042405180b350b3b082b072803232b632b563b853b863a8b5a654a6a586b87684768276
private theorem box30654_5_gram14_checked : box30654_5_gram14.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box30654_5_gram14_run (by decide +kernel)

private def box30654_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram13_right.bind (run row30654Orientation.signs 28 0x8063605280426042405180b350b354a2b082b062803232b842a75287a2b6ba768476827632b563b853b864a7528782b6a786a5867586b876))).map Grid.toRows)
private def box30654_5_gram15_run0 : Option (Grid 12) := box30654_5_gram15_run0Rows.map Grid.ofRows
private theorem box30654_5_gram15_run0_eq : (box30654_5_gram13_right.bind (run row30654Orientation.signs 28 0x8063605280426042405180b350b354a2b082b062803232b842a75287a2b6ba768476827632b563b853b864a7528782b6a786a5867586b876)) = box30654_5_gram15_run0 := by decide +kernel

private theorem box30654_5_gram15_run : box30654_5_gram13_right.bind (run row30654Orientation.signs 28 0x8063605280426042405180b350b354a2b082b062803232b842a75287a2b6ba768476827632b563b853b864a7528782b6a786a5867586b876) = box30654_5_gram15_run0 :=
  box30654_5_gram15_run0_eq

def box30654_5_gram15 : Tree 12 := .close 28 0x8063605280426042405180b350b354a2b082b062803232b842a75287a2b6ba768476827632b563b853b864a7528782b6a786a5867586b876
private theorem box30654_5_gram15_checked : box30654_5_gram15.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box30654_5_gram15_run (by decide +kernel)

def box30654_5_gram13 : Tree 12 := .split 21 0x76b2a4b9b3a9a3b682b6ba76b876b27676b2b27676b2b27676b263b863a8b5a675a6a586ba76b27676b2 6 8 (-89116408366095) box30654_5_gram14 box30654_5_gram15
private theorem box30654_5_gram13_checked : box30654_5_gram13.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram12_left = true :=
  Tree.checkToFrom_split_eq box30654_5_gram13_run box30654_5_gram13_left_eq box30654_5_gram13_right_eq box30654_5_gram14_checked box30654_5_gram15_checked

private def box30654_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram12_right.bind (run row30654Orientation.signs 32 0x5421213031b5b184815454a2b152a4b9b3a932b842a75287a2b6b5a6ba86a786a5867586ba76b876b47684768276a3b532b586a576b264a7528782b675a6a586ba76b27676b2))).map Grid.toRows)
private def box30654_5_gram16_run0 : Option (Grid 12) := box30654_5_gram16_run0Rows.map Grid.ofRows
private theorem box30654_5_gram16_run0_eq : (box30654_5_gram12_right.bind (run row30654Orientation.signs 32 0x5421213031b5b184815454a2b152a4b9b3a932b842a75287a2b6b5a6ba86a786a5867586ba76b876b47684768276a3b532b586a576b264a7528782b675a6a586ba76b27676b2)) = box30654_5_gram16_run0 := by decide +kernel

private def box30654_5_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram16_run0.bind (run row30654Orientation.signs 3 0x5421213031b5))).map Grid.toRows)
private def box30654_5_gram16_run32 : Option (Grid 12) := box30654_5_gram16_run32Rows.map Grid.ofRows
private theorem box30654_5_gram16_run32_eq : (box30654_5_gram16_run0.bind (run row30654Orientation.signs 3 0x5421213031b5)) = box30654_5_gram16_run32 := by decide +kernel

private theorem box30654_5_gram16_run : box30654_5_gram12_right.bind (run row30654Orientation.signs 35 0x5421213031b5b184815454a2b152a4b9b3a932b842a75287a2b6b5a6ba86a786a5867586ba76b876b47684768276a3b532b586a576b264a7528782b675a6a586ba76b27676b2) = box30654_5_gram16_run32 :=
  run_from_eq row30654Orientation.signs 32 3 0x5421213031b5b184815454a2b152a4b9b3a932b842a75287a2b6b5a6ba86a786a5867586ba76b876b47684768276a3b532b586a576b264a7528782b675a6a586ba76b27676b2 box30654_5_gram16_run0_eq (box30654_5_gram16_run32_eq)

def box30654_5_gram16 : Tree 12 := .close 35 0x5421213031b5b184815454a2b152a4b9b3a932b842a75287a2b6b5a6ba86a786a5867586ba76b876b47684768276a3b532b586a576b264a7528782b675a6a586ba76b27676b2
private theorem box30654_5_gram16_checked : box30654_5_gram16.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box30654_5_gram16_run (by decide +kernel)

def box30654_5_gram12 : Tree 12 := .split 11 0xb27676b2b46264a7b27676b2b27676b2ba72b2766472 6 8 (-65738790323292) box30654_5_gram13 box30654_5_gram16
private theorem box30654_5_gram12_checked : box30654_5_gram12.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram11_left = true :=
  Tree.checkToFrom_split_eq box30654_5_gram12_run box30654_5_gram12_left_eq box30654_5_gram12_right_eq box30654_5_gram13_checked box30654_5_gram16_checked

private def box30654_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram11_right.bind (run row30654Orientation.signs 2 0xba72b276))).map Grid.toRows)
private def box30654_5_gram17_run0 : Option (Grid 12) := box30654_5_gram17_run0Rows.map Grid.ofRows
private theorem box30654_5_gram17_run0_eq : (box30654_5_gram11_right.bind (run row30654Orientation.signs 2 0xba72b276)) = box30654_5_gram17_run0 := by decide +kernel

private theorem box30654_5_gram17_run : box30654_5_gram11_right.bind (run row30654Orientation.signs 2 0xba72b276) = box30654_5_gram17_run0 :=
  box30654_5_gram17_run0_eq

private def box30654_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram17_run0 0 0 6 8 (-65738790323292) false).map Grid.toRows)
private def box30654_5_gram17_left : Option (Grid 12) := box30654_5_gram17_leftRows.map Grid.ofRows
private theorem box30654_5_gram17_left_eq : splitChild? row30654Orientation.signs box30654_5_gram17_run0 0 0 6 8 (-65738790323292) false = box30654_5_gram17_left := by decide +kernel

private def box30654_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram17_run0 0 0 6 8 (-65738790323292) true).map Grid.toRows)
private def box30654_5_gram17_right : Option (Grid 12) := box30654_5_gram17_rightRows.map Grid.ofRows
private theorem box30654_5_gram17_right_eq : splitChild? row30654Orientation.signs box30654_5_gram17_run0 0 0 6 8 (-65738790323292) true = box30654_5_gram17_right := by decide +kernel

private def box30654_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram17_left.bind (run row30654Orientation.signs 1 0x63b8))).map Grid.toRows)
private def box30654_5_gram18_run0 : Option (Grid 12) := box30654_5_gram18_run0Rows.map Grid.ofRows
private theorem box30654_5_gram18_run0_eq : (box30654_5_gram17_left.bind (run row30654Orientation.signs 1 0x63b8)) = box30654_5_gram18_run0 := by decide +kernel

private theorem box30654_5_gram18_run : box30654_5_gram17_left.bind (run row30654Orientation.signs 1 0x63b8) = box30654_5_gram18_run0 :=
  box30654_5_gram18_run0_eq

private def box30654_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram18_run0 0 0 6 7 (89116408366095) false).map Grid.toRows)
private def box30654_5_gram18_left : Option (Grid 12) := box30654_5_gram18_leftRows.map Grid.ofRows
private theorem box30654_5_gram18_left_eq : splitChild? row30654Orientation.signs box30654_5_gram18_run0 0 0 6 7 (89116408366095) false = box30654_5_gram18_left := by decide +kernel

private def box30654_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram18_run0 0 0 6 7 (89116408366095) true).map Grid.toRows)
private def box30654_5_gram18_right : Option (Grid 12) := box30654_5_gram18_rightRows.map Grid.ofRows
private theorem box30654_5_gram18_right_eq : splitChild? row30654Orientation.signs box30654_5_gram18_run0 0 0 6 7 (89116408366095) true = box30654_5_gram18_right := by decide +kernel

private def box30654_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram18_left.bind (run row30654Orientation.signs 2 0xba72b276))).map Grid.toRows)
private def box30654_5_gram19_run0 : Option (Grid 12) := box30654_5_gram19_run0Rows.map Grid.ofRows
private theorem box30654_5_gram19_run0_eq : (box30654_5_gram18_left.bind (run row30654Orientation.signs 2 0xba72b276)) = box30654_5_gram19_run0 := by decide +kernel

private theorem box30654_5_gram19_run : box30654_5_gram18_left.bind (run row30654Orientation.signs 2 0xba72b276) = box30654_5_gram19_run0 :=
  box30654_5_gram19_run0_eq

private def box30654_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram19_run0 0 0 6 8 (-89116408366095) false).map Grid.toRows)
private def box30654_5_gram19_left : Option (Grid 12) := box30654_5_gram19_leftRows.map Grid.ofRows
private theorem box30654_5_gram19_left_eq : splitChild? row30654Orientation.signs box30654_5_gram19_run0 0 0 6 8 (-89116408366095) false = box30654_5_gram19_left := by decide +kernel

private def box30654_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram19_run0 0 0 6 8 (-89116408366095) true).map Grid.toRows)
private def box30654_5_gram19_right : Option (Grid 12) := box30654_5_gram19_rightRows.map Grid.ofRows
private theorem box30654_5_gram19_right_eq : splitChild? row30654Orientation.signs box30654_5_gram19_run0 0 0 6 8 (-89116408366095) true = box30654_5_gram19_right := by decide +kernel

private def box30654_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram19_left.bind (run row30654Orientation.signs 2 0x63a8a586))).map Grid.toRows)
private def box30654_5_gram20_run0 : Option (Grid 12) := box30654_5_gram20_run0Rows.map Grid.ofRows
private theorem box30654_5_gram20_run0_eq : (box30654_5_gram19_left.bind (run row30654Orientation.signs 2 0x63a8a586)) = box30654_5_gram20_run0 := by decide +kernel

private theorem box30654_5_gram20_run : box30654_5_gram19_left.bind (run row30654Orientation.signs 2 0x63a8a586) = box30654_5_gram20_run0 :=
  box30654_5_gram20_run0_eq

private def box30654_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram20_run0 0 0 6 7 (77427599344693) false).map Grid.toRows)
private def box30654_5_gram20_left : Option (Grid 12) := box30654_5_gram20_leftRows.map Grid.ofRows
private theorem box30654_5_gram20_left_eq : splitChild? row30654Orientation.signs box30654_5_gram20_run0 0 0 6 7 (77427599344693) false = box30654_5_gram20_left := by decide +kernel

private def box30654_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram20_run0 0 0 6 7 (77427599344693) true).map Grid.toRows)
private def box30654_5_gram20_right : Option (Grid 12) := box30654_5_gram20_rightRows.map Grid.ofRows
private theorem box30654_5_gram20_right_eq : splitChild? row30654Orientation.signs box30654_5_gram20_run0 0 0 6 7 (77427599344693) true = box30654_5_gram20_right := by decide +kernel

private def box30654_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram20_left.bind (run row30654Orientation.signs 9 0xa4b964b7ba76b46264b764a742a775a6a786))).map Grid.toRows)
private def box30654_5_gram21_run0 : Option (Grid 12) := box30654_5_gram21_run0Rows.map Grid.ofRows
private theorem box30654_5_gram21_run0_eq : (box30654_5_gram20_left.bind (run row30654Orientation.signs 9 0xa4b964b7ba76b46264b764a742a775a6a786)) = box30654_5_gram21_run0 := by decide +kernel

private theorem box30654_5_gram21_run : box30654_5_gram20_left.bind (run row30654Orientation.signs 9 0xa4b964b7ba76b46264b764a742a775a6a786) = box30654_5_gram21_run0 :=
  box30654_5_gram21_run0_eq

private def box30654_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram21_run0 0 0 6 8 (-100805217387497) false).map Grid.toRows)
private def box30654_5_gram21_left : Option (Grid 12) := box30654_5_gram21_leftRows.map Grid.ofRows
private theorem box30654_5_gram21_left_eq : splitChild? row30654Orientation.signs box30654_5_gram21_run0 0 0 6 8 (-100805217387497) false = box30654_5_gram21_left := by decide +kernel

private def box30654_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram21_run0 0 0 6 8 (-100805217387497) true).map Grid.toRows)
private def box30654_5_gram21_right : Option (Grid 12) := box30654_5_gram21_rightRows.map Grid.ofRows
private theorem box30654_5_gram21_right_eq : splitChild? row30654Orientation.signs box30654_5_gram21_run0 0 0 6 8 (-100805217387497) true = box30654_5_gram21_right := by decide +kernel

private def box30654_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram21_left.bind (run row30654Orientation.signs 20 0x3210317571a421a4a2b632b67386a175a1747154b3a963b863a853a8a3b675a654a6a786a5867586))).map Grid.toRows)
private def box30654_5_gram22_run0 : Option (Grid 12) := box30654_5_gram22_run0Rows.map Grid.ofRows
private theorem box30654_5_gram22_run0_eq : (box30654_5_gram21_left.bind (run row30654Orientation.signs 20 0x3210317571a421a4a2b632b67386a175a1747154b3a963b863a853a8a3b675a654a6a786a5867586)) = box30654_5_gram22_run0 := by decide +kernel

private theorem box30654_5_gram22_run : box30654_5_gram21_left.bind (run row30654Orientation.signs 20 0x3210317571a421a4a2b632b67386a175a1747154b3a963b863a853a8a3b675a654a6a786a5867586) = box30654_5_gram22_run0 :=
  box30654_5_gram22_run0_eq

def box30654_5_gram22 : Tree 12 := .close 20 0x3210317571a421a4a2b632b67386a175a1747154b3a963b863a853a8a3b675a654a6a786a5867586
private theorem box30654_5_gram22_checked : box30654_5_gram22.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box30654_5_gram22_run (by decide +kernel)

private def box30654_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram21_right.bind (run row30654Orientation.signs 23 0x5321213031203210317571a421a4a2b632b673865276a175a165715463b863a853a854a7a3b6a786a5867586b876))).map Grid.toRows)
private def box30654_5_gram23_run0 : Option (Grid 12) := box30654_5_gram23_run0Rows.map Grid.ofRows
private theorem box30654_5_gram23_run0_eq : (box30654_5_gram21_right.bind (run row30654Orientation.signs 23 0x5321213031203210317571a421a4a2b632b673865276a175a165715463b863a853a854a7a3b6a786a5867586b876)) = box30654_5_gram23_run0 := by decide +kernel

private theorem box30654_5_gram23_run : box30654_5_gram21_right.bind (run row30654Orientation.signs 23 0x5321213031203210317571a421a4a2b632b673865276a175a165715463b863a853a854a7a3b6a786a5867586b876) = box30654_5_gram23_run0 :=
  box30654_5_gram23_run0_eq

def box30654_5_gram23 : Tree 12 := .close 23 0x5321213031203210317571a421a4a2b632b673865276a175a165715463b863a853a854a7a3b6a786a5867586b876
private theorem box30654_5_gram23_checked : box30654_5_gram23.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box30654_5_gram23_run (by decide +kernel)

def box30654_5_gram21 : Tree 12 := .split 9 0xa4b964b7ba76b46264b764a742a775a6a786 6 8 (-100805217387497) box30654_5_gram22 box30654_5_gram23
private theorem box30654_5_gram21_checked : box30654_5_gram21.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box30654_5_gram21_run box30654_5_gram21_left_eq box30654_5_gram21_right_eq box30654_5_gram22_checked box30654_5_gram23_checked

private def box30654_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram20_right.bind (run row30654Orientation.signs 10 0xb476a4b964b742b7a3b6b46264b764a7ba76b276))).map Grid.toRows)
private def box30654_5_gram24_run0 : Option (Grid 12) := box30654_5_gram24_run0Rows.map Grid.ofRows
private theorem box30654_5_gram24_run0_eq : (box30654_5_gram20_right.bind (run row30654Orientation.signs 10 0xb476a4b964b742b7a3b6b46264b764a7ba76b276)) = box30654_5_gram24_run0 := by decide +kernel

private theorem box30654_5_gram24_run : box30654_5_gram20_right.bind (run row30654Orientation.signs 10 0xb476a4b964b742b7a3b6b46264b764a7ba76b276) = box30654_5_gram24_run0 :=
  box30654_5_gram24_run0_eq

private def box30654_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram24_run0 0 0 6 8 (-100805217387497) false).map Grid.toRows)
private def box30654_5_gram24_left : Option (Grid 12) := box30654_5_gram24_leftRows.map Grid.ofRows
private theorem box30654_5_gram24_left_eq : splitChild? row30654Orientation.signs box30654_5_gram24_run0 0 0 6 8 (-100805217387497) false = box30654_5_gram24_left := by decide +kernel

private def box30654_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram24_run0 0 0 6 8 (-100805217387497) true).map Grid.toRows)
private def box30654_5_gram24_right : Option (Grid 12) := box30654_5_gram24_rightRows.map Grid.ofRows
private theorem box30654_5_gram24_right_eq : splitChild? row30654Orientation.signs box30654_5_gram24_run0 0 0 6 8 (-100805217387497) true = box30654_5_gram24_right := by decide +kernel

private def box30654_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram24_left.bind (run row30654Orientation.signs 21 0x10a5a142213032b631b5a175a165b1747154a4b9b3a963b863a853a8a2b6b5a675a654a6ba86a786a586))).map Grid.toRows)
private def box30654_5_gram25_run0 : Option (Grid 12) := box30654_5_gram25_run0Rows.map Grid.ofRows
private theorem box30654_5_gram25_run0_eq : (box30654_5_gram24_left.bind (run row30654Orientation.signs 21 0x10a5a142213032b631b5a175a165b1747154a4b9b3a963b863a853a8a2b6b5a675a654a6ba86a786a586)) = box30654_5_gram25_run0 := by decide +kernel

private theorem box30654_5_gram25_run : box30654_5_gram24_left.bind (run row30654Orientation.signs 21 0x10a5a142213032b631b5a175a165b1747154a4b9b3a963b863a853a8a2b6b5a675a654a6ba86a786a586) = box30654_5_gram25_run0 :=
  box30654_5_gram25_run0_eq

def box30654_5_gram25 : Tree 12 := .close 21 0x10a5a142213032b631b5a175a165b1747154a4b9b3a963b863a853a8a2b6b5a675a654a6ba86a786a586
private theorem box30654_5_gram25_checked : box30654_5_gram25.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram24_left = true :=
  Tree.checkToFrom_close_eq box30654_5_gram25_run (by decide +kernel)

private def box30654_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram24_right.bind (run row30654Orientation.signs 25 0x3210317571a421a432b675867386a175a1657154a4b9b3a963b853b863a853a842a7a2b675a654a6ba86a786a5867586b876))).map Grid.toRows)
private def box30654_5_gram26_run0 : Option (Grid 12) := box30654_5_gram26_run0Rows.map Grid.ofRows
private theorem box30654_5_gram26_run0_eq : (box30654_5_gram24_right.bind (run row30654Orientation.signs 25 0x3210317571a421a432b675867386a175a1657154a4b9b3a963b853b863a853a842a7a2b675a654a6ba86a786a5867586b876)) = box30654_5_gram26_run0 := by decide +kernel

private theorem box30654_5_gram26_run : box30654_5_gram24_right.bind (run row30654Orientation.signs 25 0x3210317571a421a432b675867386a175a1657154a4b9b3a963b853b863a853a842a7a2b675a654a6ba86a786a5867586b876) = box30654_5_gram26_run0 :=
  box30654_5_gram26_run0_eq

def box30654_5_gram26 : Tree 12 := .close 25 0x3210317571a421a432b675867386a175a1657154a4b9b3a963b853b863a853a842a7a2b675a654a6ba86a786a5867586b876
private theorem box30654_5_gram26_checked : box30654_5_gram26.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram24_right = true :=
  Tree.checkToFrom_close_eq box30654_5_gram26_run (by decide +kernel)

def box30654_5_gram24 : Tree 12 := .split 10 0xb476a4b964b742b7a3b6b46264b764a7ba76b276 6 8 (-100805217387497) box30654_5_gram25 box30654_5_gram26
private theorem box30654_5_gram24_checked : box30654_5_gram24.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram20_right = true :=
  Tree.checkToFrom_split_eq box30654_5_gram24_run box30654_5_gram24_left_eq box30654_5_gram24_right_eq box30654_5_gram25_checked box30654_5_gram26_checked

def box30654_5_gram20 : Tree 12 := .split 2 0x63a8a586 6 7 (77427599344693) box30654_5_gram21 box30654_5_gram24
private theorem box30654_5_gram20_checked : box30654_5_gram20.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram19_left = true :=
  Tree.checkToFrom_split_eq box30654_5_gram20_run box30654_5_gram20_left_eq box30654_5_gram20_right_eq box30654_5_gram21_checked box30654_5_gram24_checked

private def box30654_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram19_right.bind (run row30654Orientation.signs 7 0x64b763a864a782b675a6a786a586))).map Grid.toRows)
private def box30654_5_gram27_run0 : Option (Grid 12) := box30654_5_gram27_run0Rows.map Grid.ofRows
private theorem box30654_5_gram27_run0_eq : (box30654_5_gram19_right.bind (run row30654Orientation.signs 7 0x64b763a864a782b675a6a786a586)) = box30654_5_gram27_run0 := by decide +kernel

private theorem box30654_5_gram27_run : box30654_5_gram19_right.bind (run row30654Orientation.signs 7 0x64b763a864a782b675a6a786a586) = box30654_5_gram27_run0 :=
  box30654_5_gram27_run0_eq

private def box30654_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram27_run0 0 0 6 7 (77427599344693) false).map Grid.toRows)
private def box30654_5_gram27_left : Option (Grid 12) := box30654_5_gram27_leftRows.map Grid.ofRows
private theorem box30654_5_gram27_left_eq : splitChild? row30654Orientation.signs box30654_5_gram27_run0 0 0 6 7 (77427599344693) false = box30654_5_gram27_left := by decide +kernel

private def box30654_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram27_run0 0 0 6 7 (77427599344693) true).map Grid.toRows)
private def box30654_5_gram27_right : Option (Grid 12) := box30654_5_gram27_rightRows.map Grid.ofRows
private theorem box30654_5_gram27_right_eq : splitChild? row30654Orientation.signs box30654_5_gram27_run0 0 0 6 7 (77427599344693) true = box30654_5_gram27_right := by decide +kernel

private def box30654_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram27_left.bind (run row30654Orientation.signs 6 0xa4b9b3a9a3b6b4a6ba76b276))).map Grid.toRows)
private def box30654_5_gram28_run0 : Option (Grid 12) := box30654_5_gram28_run0Rows.map Grid.ofRows
private theorem box30654_5_gram28_run0_eq : (box30654_5_gram27_left.bind (run row30654Orientation.signs 6 0xa4b9b3a9a3b6b4a6ba76b276)) = box30654_5_gram28_run0 := by decide +kernel

private theorem box30654_5_gram28_run : box30654_5_gram27_left.bind (run row30654Orientation.signs 6 0xa4b9b3a9a3b6b4a6ba76b276) = box30654_5_gram28_run0 :=
  box30654_5_gram28_run0_eq

private def box30654_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram28_run0 0 0 6 8 (-77427599344694) false).map Grid.toRows)
private def box30654_5_gram28_left : Option (Grid 12) := box30654_5_gram28_leftRows.map Grid.ofRows
private theorem box30654_5_gram28_left_eq : splitChild? row30654Orientation.signs box30654_5_gram28_run0 0 0 6 8 (-77427599344694) false = box30654_5_gram28_left := by decide +kernel

private def box30654_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram28_run0 0 0 6 8 (-77427599344694) true).map Grid.toRows)
private def box30654_5_gram28_right : Option (Grid 12) := box30654_5_gram28_rightRows.map Grid.ofRows
private theorem box30654_5_gram28_right_eq : splitChild? row30654Orientation.signs box30654_5_gram28_run0 0 0 6 8 (-77427599344694) true = box30654_5_gram28_right := by decide +kernel

private def box30654_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram28_left.bind (run row30654Orientation.signs 31 0x4063408280426042405180b350b3b08280b380b550b3b082b06243766073708273868476805363b853b863a853a864a754a7a786b586a5867586b8768276))).map Grid.toRows)
private def box30654_5_gram29_run0 : Option (Grid 12) := box30654_5_gram29_run0Rows.map Grid.ofRows
private theorem box30654_5_gram29_run0_eq : (box30654_5_gram28_left.bind (run row30654Orientation.signs 31 0x4063408280426042405180b350b3b08280b380b550b3b082b06243766073708273868476805363b853b863a853a864a754a7a786b586a5867586b8768276)) = box30654_5_gram29_run0 := by decide +kernel

private theorem box30654_5_gram29_run : box30654_5_gram28_left.bind (run row30654Orientation.signs 31 0x4063408280426042405180b350b3b08280b380b550b3b082b06243766073708273868476805363b853b863a853a864a754a7a786b586a5867586b8768276) = box30654_5_gram29_run0 :=
  box30654_5_gram29_run0_eq

def box30654_5_gram29 : Tree 12 := .close 31 0x4063408280426042405180b350b3b08280b380b550b3b082b06243766073708273868476805363b853b863a853a864a754a7a786b586a5867586b8768276
private theorem box30654_5_gram29_checked : box30654_5_gram29.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram28_left = true :=
  Tree.checkToFrom_close_eq box30654_5_gram29_run (by decide +kernel)

private def box30654_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram28_right.bind (run row30654Orientation.signs 32 0x706460737063708270626042405180b350b3b0626073706260737082805350b3b0626073738654a2708263b853b864a75287a2b6b5a6ba86a786a5867586b8768276))).map Grid.toRows)
private def box30654_5_gram30_run0 : Option (Grid 12) := box30654_5_gram30_run0Rows.map Grid.ofRows
private theorem box30654_5_gram30_run0_eq : (box30654_5_gram28_right.bind (run row30654Orientation.signs 32 0x706460737063708270626042405180b350b3b0626073706260737082805350b3b0626073738654a2708263b853b864a75287a2b6b5a6ba86a786a5867586b8768276)) = box30654_5_gram30_run0 := by decide +kernel

private def box30654_5_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram30_run0.bind (run row30654Orientation.signs 1 0x7064))).map Grid.toRows)
private def box30654_5_gram30_run32 : Option (Grid 12) := box30654_5_gram30_run32Rows.map Grid.ofRows
private theorem box30654_5_gram30_run32_eq : (box30654_5_gram30_run0.bind (run row30654Orientation.signs 1 0x7064)) = box30654_5_gram30_run32 := by decide +kernel

private theorem box30654_5_gram30_run : box30654_5_gram28_right.bind (run row30654Orientation.signs 33 0x706460737063708270626042405180b350b3b0626073706260737082805350b3b0626073738654a2708263b853b864a75287a2b6b5a6ba86a786a5867586b8768276) = box30654_5_gram30_run32 :=
  run_from_eq row30654Orientation.signs 32 1 0x706460737063708270626042405180b350b3b0626073706260737082805350b3b0626073738654a2708263b853b864a75287a2b6b5a6ba86a786a5867586b8768276 box30654_5_gram30_run0_eq (box30654_5_gram30_run32_eq)

def box30654_5_gram30 : Tree 12 := .close 33 0x706460737063708270626042405180b350b3b0626073706260737082805350b3b0626073738654a2708263b853b864a75287a2b6b5a6ba86a786a5867586b8768276
private theorem box30654_5_gram30_checked : box30654_5_gram30.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram28_right = true :=
  Tree.checkToFrom_close_eq box30654_5_gram30_run (by decide +kernel)

def box30654_5_gram28 : Tree 12 := .split 6 0xa4b9b3a9a3b6b4a6ba76b276 6 8 (-77427599344694) box30654_5_gram29 box30654_5_gram30
private theorem box30654_5_gram28_checked : box30654_5_gram28.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram27_left = true :=
  Tree.checkToFrom_split_eq box30654_5_gram28_run box30654_5_gram28_left_eq box30654_5_gram28_right_eq box30654_5_gram29_checked box30654_5_gram30_checked

private def box30654_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram27_right.bind (run row30654Orientation.signs 10 0xa4b9b3a964b742b764a7a3b6a2b6b4a6ba76b276))).map Grid.toRows)
private def box30654_5_gram31_run0 : Option (Grid 12) := box30654_5_gram31_run0Rows.map Grid.ofRows
private theorem box30654_5_gram31_run0_eq : (box30654_5_gram27_right.bind (run row30654Orientation.signs 10 0xa4b9b3a964b742b764a7a3b6a2b6b4a6ba76b276)) = box30654_5_gram31_run0 := by decide +kernel

private theorem box30654_5_gram31_run : box30654_5_gram27_right.bind (run row30654Orientation.signs 10 0xa4b9b3a964b742b764a7a3b6a2b6b4a6ba76b276) = box30654_5_gram31_run0 :=
  box30654_5_gram31_run0_eq

private def box30654_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram31_run0 0 0 6 8 (-77427599344694) false).map Grid.toRows)
private def box30654_5_gram31_left : Option (Grid 12) := box30654_5_gram31_leftRows.map Grid.ofRows
private theorem box30654_5_gram31_left_eq : splitChild? row30654Orientation.signs box30654_5_gram31_run0 0 0 6 8 (-77427599344694) false = box30654_5_gram31_left := by decide +kernel

private def box30654_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram31_run0 0 0 6 8 (-77427599344694) true).map Grid.toRows)
private def box30654_5_gram31_right : Option (Grid 12) := box30654_5_gram31_rightRows.map Grid.ofRows
private theorem box30654_5_gram31_right_eq : splitChild? row30654Orientation.signs box30654_5_gram31_run0 0 0 6 8 (-77427599344694) true = box30654_5_gram31_right := by decide +kernel

private def box30654_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram31_left.bind (run row30654Orientation.signs 32 0x5032325150415431523140314321213031203210317571a421a4a175a1656184715432b654a67386438684768175715463b863a853a864a754a6a786a58675865286b8768276))).map Grid.toRows)
private def box30654_5_gram32_run0 : Option (Grid 12) := box30654_5_gram32_run0Rows.map Grid.ofRows
private theorem box30654_5_gram32_run0_eq : (box30654_5_gram31_left.bind (run row30654Orientation.signs 32 0x5032325150415431523140314321213031203210317571a421a4a175a1656184715432b654a67386438684768175715463b863a853a864a754a6a786a58675865286b8768276)) = box30654_5_gram32_run0 := by decide +kernel

private def box30654_5_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram32_run0.bind (run row30654Orientation.signs 3 0x503232515041))).map Grid.toRows)
private def box30654_5_gram32_run32 : Option (Grid 12) := box30654_5_gram32_run32Rows.map Grid.ofRows
private theorem box30654_5_gram32_run32_eq : (box30654_5_gram32_run0.bind (run row30654Orientation.signs 3 0x503232515041)) = box30654_5_gram32_run32 := by decide +kernel

private theorem box30654_5_gram32_run : box30654_5_gram31_left.bind (run row30654Orientation.signs 35 0x5032325150415431523140314321213031203210317571a421a4a175a1656184715432b654a67386438684768175715463b863a853a864a754a6a786a58675865286b8768276) = box30654_5_gram32_run32 :=
  run_from_eq row30654Orientation.signs 32 3 0x5032325150415431523140314321213031203210317571a421a4a175a1656184715432b654a67386438684768175715463b863a853a864a754a6a786a58675865286b8768276 box30654_5_gram32_run0_eq (box30654_5_gram32_run32_eq)

def box30654_5_gram32 : Tree 12 := .close 35 0x5032325150415431523140314321213031203210317571a421a4a175a1656184715432b654a67386438684768175715463b863a853a864a754a6a786a58675865286b8768276
private theorem box30654_5_gram32_checked : box30654_5_gram32.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram31_left = true :=
  Tree.checkToFrom_close_eq box30654_5_gram32_run (by decide +kernel)

private theorem box30654_5_gram33_run : box30654_5_gram31_right.bind (run row30654Orientation.signs 0 0x0) = box30654_5_gram31_right :=
  run_from_zero row30654Orientation.signs 0 box30654_5_gram31_right

private def box30654_5_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram31_right 0 0 6 7 (83272003855394) false).map Grid.toRows)
private def box30654_5_gram33_left : Option (Grid 12) := box30654_5_gram33_leftRows.map Grid.ofRows
private theorem box30654_5_gram33_left_eq : splitChild? row30654Orientation.signs box30654_5_gram31_right 0 0 6 7 (83272003855394) false = box30654_5_gram33_left := by decide +kernel

private def box30654_5_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram31_right 0 0 6 7 (83272003855394) true).map Grid.toRows)
private def box30654_5_gram33_right : Option (Grid 12) := box30654_5_gram33_rightRows.map Grid.ofRows
private theorem box30654_5_gram33_right_eq : splitChild? row30654Orientation.signs box30654_5_gram31_right 0 0 6 7 (83272003855394) true = box30654_5_gram33_right := by decide +kernel

private def box30654_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram33_left.bind (run row30654Orientation.signs 14 0x80424051847680b350b354a2b082b062803232b85286b876b2768276))).map Grid.toRows)
private def box30654_5_gram34_run0 : Option (Grid 12) := box30654_5_gram34_run0Rows.map Grid.ofRows
private theorem box30654_5_gram34_run0_eq : (box30654_5_gram33_left.bind (run row30654Orientation.signs 14 0x80424051847680b350b354a2b082b062803232b85286b876b2768276)) = box30654_5_gram34_run0 := by decide +kernel

private theorem box30654_5_gram34_run : box30654_5_gram33_left.bind (run row30654Orientation.signs 14 0x80424051847680b350b354a2b082b062803232b85286b876b2768276) = box30654_5_gram34_run0 :=
  box30654_5_gram34_run0_eq

def box30654_5_gram34 : Tree 12 := .close 14 0x80424051847680b350b354a2b082b062803232b85286b876b2768276
private theorem box30654_5_gram34_checked : box30654_5_gram34.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram33_left = true :=
  Tree.checkToFrom_close_eq box30654_5_gram34_run (by decide +kernel)

private def box30654_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram33_right.bind (run row30654Orientation.signs 28 0x50424051504140b842a7b476847680b350b354a2b082b072b0528032a4b9b3a932b842b764a7528752b6b5a6a7867586ba76b876b2768276))).map Grid.toRows)
private def box30654_5_gram35_run0 : Option (Grid 12) := box30654_5_gram35_run0Rows.map Grid.ofRows
private theorem box30654_5_gram35_run0_eq : (box30654_5_gram33_right.bind (run row30654Orientation.signs 28 0x50424051504140b842a7b476847680b350b354a2b082b072b0528032a4b9b3a932b842b764a7528752b6b5a6a7867586ba76b876b2768276)) = box30654_5_gram35_run0 := by decide +kernel

private theorem box30654_5_gram35_run : box30654_5_gram33_right.bind (run row30654Orientation.signs 28 0x50424051504140b842a7b476847680b350b354a2b082b072b0528032a4b9b3a932b842b764a7528752b6b5a6a7867586ba76b876b2768276) = box30654_5_gram35_run0 :=
  box30654_5_gram35_run0_eq

def box30654_5_gram35 : Tree 12 := .close 28 0x50424051504140b842a7b476847680b350b354a2b082b072b0528032a4b9b3a932b842b764a7528752b6b5a6a7867586ba76b876b2768276
private theorem box30654_5_gram35_checked : box30654_5_gram35.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram33_right = true :=
  Tree.checkToFrom_close_eq box30654_5_gram35_run (by decide +kernel)

def box30654_5_gram33 : Tree 12 := .split 0 0x0 6 7 (83272003855394) box30654_5_gram34 box30654_5_gram35
private theorem box30654_5_gram33_checked : box30654_5_gram33.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram31_right = true :=
  Tree.checkToFrom_split_eq box30654_5_gram33_run box30654_5_gram33_left_eq box30654_5_gram33_right_eq box30654_5_gram34_checked box30654_5_gram35_checked

def box30654_5_gram31 : Tree 12 := .split 10 0xa4b9b3a964b742b764a7a3b6a2b6b4a6ba76b276 6 8 (-77427599344694) box30654_5_gram32 box30654_5_gram33
private theorem box30654_5_gram31_checked : box30654_5_gram31.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram27_right = true :=
  Tree.checkToFrom_split_eq box30654_5_gram31_run box30654_5_gram31_left_eq box30654_5_gram31_right_eq box30654_5_gram32_checked box30654_5_gram33_checked

def box30654_5_gram27 : Tree 12 := .split 7 0x64b763a864a782b675a6a786a586 6 7 (77427599344693) box30654_5_gram28 box30654_5_gram31
private theorem box30654_5_gram27_checked : box30654_5_gram27.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram19_right = true :=
  Tree.checkToFrom_split_eq box30654_5_gram27_run box30654_5_gram27_left_eq box30654_5_gram27_right_eq box30654_5_gram28_checked box30654_5_gram31_checked

def box30654_5_gram19 : Tree 12 := .split 2 0xba72b276 6 8 (-89116408366095) box30654_5_gram20 box30654_5_gram27
private theorem box30654_5_gram19_checked : box30654_5_gram19.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram18_left = true :=
  Tree.checkToFrom_split_eq box30654_5_gram19_run box30654_5_gram19_left_eq box30654_5_gram19_right_eq box30654_5_gram20_checked box30654_5_gram27_checked

private def box30654_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram18_right.bind (run row30654Orientation.signs 7 0xba4264b742b7b46264b764a7b276))).map Grid.toRows)
private def box30654_5_gram36_run0 : Option (Grid 12) := box30654_5_gram36_run0Rows.map Grid.ofRows
private theorem box30654_5_gram36_run0_eq : (box30654_5_gram18_right.bind (run row30654Orientation.signs 7 0xba4264b742b7b46264b764a7b276)) = box30654_5_gram36_run0 := by decide +kernel

private theorem box30654_5_gram36_run : box30654_5_gram18_right.bind (run row30654Orientation.signs 7 0xba4264b742b7b46264b764a7b276) = box30654_5_gram36_run0 :=
  box30654_5_gram36_run0_eq

private def box30654_5_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram36_run0 0 0 6 8 (-89116408366095) false).map Grid.toRows)
private def box30654_5_gram36_left : Option (Grid 12) := box30654_5_gram36_leftRows.map Grid.ofRows
private theorem box30654_5_gram36_left_eq : splitChild? row30654Orientation.signs box30654_5_gram36_run0 0 0 6 8 (-89116408366095) false = box30654_5_gram36_left := by decide +kernel

private def box30654_5_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram36_run0 0 0 6 8 (-89116408366095) true).map Grid.toRows)
private def box30654_5_gram36_right : Option (Grid 12) := box30654_5_gram36_rightRows.map Grid.ofRows
private theorem box30654_5_gram36_right_eq : splitChild? row30654Orientation.signs box30654_5_gram36_run0 0 0 6 8 (-89116408366095) true = box30654_5_gram36_right := by decide +kernel

private def box30654_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram36_left.bind (run row30654Orientation.signs 6 0x63a853a8a36563b863a8a586))).map Grid.toRows)
private def box30654_5_gram37_run0 : Option (Grid 12) := box30654_5_gram37_run0Rows.map Grid.ofRows
private theorem box30654_5_gram37_run0_eq : (box30654_5_gram36_left.bind (run row30654Orientation.signs 6 0x63a853a8a36563b863a8a586)) = box30654_5_gram37_run0 := by decide +kernel

private theorem box30654_5_gram37_run : box30654_5_gram36_left.bind (run row30654Orientation.signs 6 0x63a853a8a36563b863a8a586) = box30654_5_gram37_run0 :=
  box30654_5_gram37_run0_eq

private def box30654_5_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram37_run0 0 0 6 7 (100805217387496) false).map Grid.toRows)
private def box30654_5_gram37_left : Option (Grid 12) := box30654_5_gram37_leftRows.map Grid.ofRows
private theorem box30654_5_gram37_left_eq : splitChild? row30654Orientation.signs box30654_5_gram37_run0 0 0 6 7 (100805217387496) false = box30654_5_gram37_left := by decide +kernel

private def box30654_5_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram37_run0 0 0 6 7 (100805217387496) true).map Grid.toRows)
private def box30654_5_gram37_right : Option (Grid 12) := box30654_5_gram37_rightRows.map Grid.ofRows
private theorem box30654_5_gram37_right_eq : splitChild? row30654Orientation.signs box30654_5_gram37_run0 0 0 6 7 (100805217387496) true = box30654_5_gram37_right := by decide +kernel

private def box30654_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram37_left.bind (run row30654Orientation.signs 10 0x312032b6a764a4b9b3a964b742b7a2b6ba76b276))).map Grid.toRows)
private def box30654_5_gram38_run0 : Option (Grid 12) := box30654_5_gram38_run0Rows.map Grid.ofRows
private theorem box30654_5_gram38_run0_eq : (box30654_5_gram37_left.bind (run row30654Orientation.signs 10 0x312032b6a764a4b9b3a964b742b7a2b6ba76b276)) = box30654_5_gram38_run0 := by decide +kernel

private theorem box30654_5_gram38_run : box30654_5_gram37_left.bind (run row30654Orientation.signs 10 0x312032b6a764a4b9b3a964b742b7a2b6ba76b276) = box30654_5_gram38_run0 :=
  box30654_5_gram38_run0_eq

private def box30654_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram38_run0 0 0 6 8 (-100805217387497) false).map Grid.toRows)
private def box30654_5_gram38_left : Option (Grid 12) := box30654_5_gram38_leftRows.map Grid.ofRows
private theorem box30654_5_gram38_left_eq : splitChild? row30654Orientation.signs box30654_5_gram38_run0 0 0 6 8 (-100805217387497) false = box30654_5_gram38_left := by decide +kernel

private def box30654_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram38_run0 0 0 6 8 (-100805217387497) true).map Grid.toRows)
private def box30654_5_gram38_right : Option (Grid 12) := box30654_5_gram38_rightRows.map Grid.ofRows
private theorem box30654_5_gram38_right_eq : splitChild? row30654Orientation.signs box30654_5_gram38_run0 0 0 6 8 (-100805217387497) true = box30654_5_gram38_right := by decide +kernel

private def box30654_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram38_left.bind (run row30654Orientation.signs 13 0xa421213032b6a1653165614363b863a853a84387a58673868476))).map Grid.toRows)
private def box30654_5_gram39_run0 : Option (Grid 12) := box30654_5_gram39_run0Rows.map Grid.ofRows
private theorem box30654_5_gram39_run0_eq : (box30654_5_gram38_left.bind (run row30654Orientation.signs 13 0xa421213032b6a1653165614363b863a853a84387a58673868476)) = box30654_5_gram39_run0 := by decide +kernel

private theorem box30654_5_gram39_run : box30654_5_gram38_left.bind (run row30654Orientation.signs 13 0xa421213032b6a1653165614363b863a853a84387a58673868476) = box30654_5_gram39_run0 :=
  box30654_5_gram39_run0_eq

def box30654_5_gram39 : Tree 12 := .close 13 0xa421213032b6a1653165614363b863a853a84387a58673868476
private theorem box30654_5_gram39_checked : box30654_5_gram39.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram38_left = true :=
  Tree.checkToFrom_close_eq box30654_5_gram39_run (by decide +kernel)

private def box30654_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram38_right.bind (run row30654Orientation.signs 22 0x321032b6317571a421a4736463b853b84386b876a175a1657154b86363a853a875a654a6a786a58675868476))).map Grid.toRows)
private def box30654_5_gram40_run0 : Option (Grid 12) := box30654_5_gram40_run0Rows.map Grid.ofRows
private theorem box30654_5_gram40_run0_eq : (box30654_5_gram38_right.bind (run row30654Orientation.signs 22 0x321032b6317571a421a4736463b853b84386b876a175a1657154b86363a853a875a654a6a786a58675868476)) = box30654_5_gram40_run0 := by decide +kernel

private theorem box30654_5_gram40_run : box30654_5_gram38_right.bind (run row30654Orientation.signs 22 0x321032b6317571a421a4736463b853b84386b876a175a1657154b86363a853a875a654a6a786a58675868476) = box30654_5_gram40_run0 :=
  box30654_5_gram40_run0_eq

def box30654_5_gram40 : Tree 12 := .close 22 0x321032b6317571a421a4736463b853b84386b876a175a1657154b86363a853a875a654a6a786a58675868476
private theorem box30654_5_gram40_checked : box30654_5_gram40.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram38_right = true :=
  Tree.checkToFrom_close_eq box30654_5_gram40_run (by decide +kernel)

def box30654_5_gram38 : Tree 12 := .split 10 0x312032b6a764a4b9b3a964b742b7a2b6ba76b276 6 8 (-100805217387497) box30654_5_gram39 box30654_5_gram40
private theorem box30654_5_gram38_checked : box30654_5_gram38.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram37_left = true :=
  Tree.checkToFrom_split_eq box30654_5_gram38_run box30654_5_gram38_left_eq box30654_5_gram38_right_eq box30654_5_gram39_checked box30654_5_gram40_checked

private def box30654_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram37_right.bind (run row30654Orientation.signs 32 0xa42121303210a175316571a421a461433120438732b68476a175a165715454636143a74221303120a4b9b3a964b742b74387a2b632b675867386ba768476b276))).map Grid.toRows)
private def box30654_5_gram41_run0 : Option (Grid 12) := box30654_5_gram41_run0Rows.map Grid.ofRows
private theorem box30654_5_gram41_run0_eq : (box30654_5_gram37_right.bind (run row30654Orientation.signs 32 0xa42121303210a175316571a421a461433120438732b68476a175a165715454636143a74221303120a4b9b3a964b742b74387a2b632b675867386ba768476b276)) = box30654_5_gram41_run0 := by decide +kernel

private theorem box30654_5_gram41_run : box30654_5_gram37_right.bind (run row30654Orientation.signs 32 0xa42121303210a175316571a421a461433120438732b68476a175a165715454636143a74221303120a4b9b3a964b742b74387a2b632b675867386ba768476b276) = box30654_5_gram41_run0 :=
  box30654_5_gram41_run0_eq

def box30654_5_gram41 : Tree 12 := .close 32 0xa42121303210a175316571a421a461433120438732b68476a175a165715454636143a74221303120a4b9b3a964b742b74387a2b632b675867386ba768476b276
private theorem box30654_5_gram41_checked : box30654_5_gram41.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram37_right = true :=
  Tree.checkToFrom_close_eq box30654_5_gram41_run (by decide +kernel)

def box30654_5_gram37 : Tree 12 := .split 6 0x63a853a8a36563b863a8a586 6 7 (100805217387496) box30654_5_gram38 box30654_5_gram41
private theorem box30654_5_gram37_checked : box30654_5_gram37.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram36_left = true :=
  Tree.checkToFrom_split_eq box30654_5_gram37_run box30654_5_gram37_left_eq box30654_5_gram37_right_eq box30654_5_gram38_checked box30654_5_gram41_checked

private def box30654_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram36_right.bind (run row30654Orientation.signs 1 0xa586))).map Grid.toRows)
private def box30654_5_gram42_run0 : Option (Grid 12) := box30654_5_gram42_run0Rows.map Grid.ofRows
private theorem box30654_5_gram42_run0_eq : (box30654_5_gram36_right.bind (run row30654Orientation.signs 1 0xa586)) = box30654_5_gram42_run0 := by decide +kernel

private theorem box30654_5_gram42_run : box30654_5_gram36_right.bind (run row30654Orientation.signs 1 0xa586) = box30654_5_gram42_run0 :=
  box30654_5_gram42_run0_eq

private def box30654_5_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram42_run0 0 0 6 7 (100805217387496) false).map Grid.toRows)
private def box30654_5_gram42_left : Option (Grid 12) := box30654_5_gram42_leftRows.map Grid.ofRows
private theorem box30654_5_gram42_left_eq : splitChild? row30654Orientation.signs box30654_5_gram42_run0 0 0 6 7 (100805217387496) false = box30654_5_gram42_left := by decide +kernel

private def box30654_5_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram42_run0 0 0 6 7 (100805217387496) true).map Grid.toRows)
private def box30654_5_gram42_right : Option (Grid 12) := box30654_5_gram42_rightRows.map Grid.ofRows
private theorem box30654_5_gram42_right_eq : splitChild? row30654Orientation.signs box30654_5_gram42_run0 0 0 6 7 (100805217387496) true = box30654_5_gram42_right := by decide +kernel

private def box30654_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram42_left.bind (run row30654Orientation.signs 16 0x7364b3a9a3b6a4b963b863a864b742b764a7a2b682b675a6a786ba76b876b276))).map Grid.toRows)
private def box30654_5_gram43_run0 : Option (Grid 12) := box30654_5_gram43_run0Rows.map Grid.ofRows
private theorem box30654_5_gram43_run0_eq : (box30654_5_gram42_left.bind (run row30654Orientation.signs 16 0x7364b3a9a3b6a4b963b863a864b742b764a7a2b682b675a6a786ba76b876b276)) = box30654_5_gram43_run0 := by decide +kernel

private theorem box30654_5_gram43_run : box30654_5_gram42_left.bind (run row30654Orientation.signs 16 0x7364b3a9a3b6a4b963b863a864b742b764a7a2b682b675a6a786ba76b876b276) = box30654_5_gram43_run0 :=
  box30654_5_gram43_run0_eq

private def box30654_5_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram43_run0 0 0 6 8 (-77427599344694) false).map Grid.toRows)
private def box30654_5_gram43_left : Option (Grid 12) := box30654_5_gram43_leftRows.map Grid.ofRows
private theorem box30654_5_gram43_left_eq : splitChild? row30654Orientation.signs box30654_5_gram43_run0 0 0 6 8 (-77427599344694) false = box30654_5_gram43_left := by decide +kernel

private def box30654_5_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram43_run0 0 0 6 8 (-77427599344694) true).map Grid.toRows)
private def box30654_5_gram43_right : Option (Grid 12) := box30654_5_gram43_rightRows.map Grid.ofRows
private theorem box30654_5_gram43_right_eq : splitChild? row30654Orientation.signs box30654_5_gram43_run0 0 0 6 8 (-77427599344694) true = box30654_5_gram43_right := by decide +kernel

private def box30654_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram43_left.bind (run row30654Orientation.signs 18 0x3210317571a421a432b67386a175a165715463b853b863a853a854a6a786a5867586b876))).map Grid.toRows)
private def box30654_5_gram44_run0 : Option (Grid 12) := box30654_5_gram44_run0Rows.map Grid.ofRows
private theorem box30654_5_gram44_run0_eq : (box30654_5_gram43_left.bind (run row30654Orientation.signs 18 0x3210317571a421a432b67386a175a165715463b853b863a853a854a6a786a5867586b876)) = box30654_5_gram44_run0 := by decide +kernel

private theorem box30654_5_gram44_run : box30654_5_gram43_left.bind (run row30654Orientation.signs 18 0x3210317571a421a432b67386a175a165715463b853b863a853a854a6a786a5867586b876) = box30654_5_gram44_run0 :=
  box30654_5_gram44_run0_eq

def box30654_5_gram44 : Tree 12 := .close 18 0x3210317571a421a432b67386a175a165715463b853b863a853a854a6a786a5867586b876
private theorem box30654_5_gram44_checked : box30654_5_gram44.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram43_left = true :=
  Tree.checkToFrom_close_eq box30654_5_gram44_run (by decide +kernel)

private def box30654_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram43_right.bind (run row30654Orientation.signs 20 0x532121303120321032b6317571a421a47386a175a165715463b854a6a786a58675865286b8768276))).map Grid.toRows)
private def box30654_5_gram45_run0 : Option (Grid 12) := box30654_5_gram45_run0Rows.map Grid.ofRows
private theorem box30654_5_gram45_run0_eq : (box30654_5_gram43_right.bind (run row30654Orientation.signs 20 0x532121303120321032b6317571a421a47386a175a165715463b854a6a786a58675865286b8768276)) = box30654_5_gram45_run0 := by decide +kernel

private theorem box30654_5_gram45_run : box30654_5_gram43_right.bind (run row30654Orientation.signs 20 0x532121303120321032b6317571a421a47386a175a165715463b854a6a786a58675865286b8768276) = box30654_5_gram45_run0 :=
  box30654_5_gram45_run0_eq

def box30654_5_gram45 : Tree 12 := .close 20 0x532121303120321032b6317571a421a47386a175a165715463b854a6a786a58675865286b8768276
private theorem box30654_5_gram45_checked : box30654_5_gram45.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram43_right = true :=
  Tree.checkToFrom_close_eq box30654_5_gram45_run (by decide +kernel)

def box30654_5_gram43 : Tree 12 := .split 16 0x7364b3a9a3b6a4b963b863a864b742b764a7a2b682b675a6a786ba76b876b276 6 8 (-77427599344694) box30654_5_gram44 box30654_5_gram45
private theorem box30654_5_gram43_checked : box30654_5_gram43.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram42_left = true :=
  Tree.checkToFrom_split_eq box30654_5_gram43_run box30654_5_gram43_left_eq box30654_5_gram43_right_eq box30654_5_gram44_checked box30654_5_gram45_checked

private def box30654_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram42_right.bind (run row30654Orientation.signs 18 0x96b796a797b49764b462b3a996a764a7a3b6a4b963a864b742b7a2b6ba76b276a7649764))).map Grid.toRows)
private def box30654_5_gram46_run0 : Option (Grid 12) := box30654_5_gram46_run0Rows.map Grid.ofRows
private theorem box30654_5_gram46_run0_eq : (box30654_5_gram42_right.bind (run row30654Orientation.signs 18 0x96b796a797b49764b462b3a996a764a7a3b6a4b963a864b742b7a2b6ba76b276a7649764)) = box30654_5_gram46_run0 := by decide +kernel

private theorem box30654_5_gram46_run : box30654_5_gram42_right.bind (run row30654Orientation.signs 18 0x96b796a797b49764b462b3a996a764a7a3b6a4b963a864b742b7a2b6ba76b276a7649764) = box30654_5_gram46_run0 :=
  box30654_5_gram46_run0_eq

private def box30654_5_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram46_run0 0 0 6 8 (-77427599344694) false).map Grid.toRows)
private def box30654_5_gram46_left : Option (Grid 12) := box30654_5_gram46_leftRows.map Grid.ofRows
private theorem box30654_5_gram46_left_eq : splitChild? row30654Orientation.signs box30654_5_gram46_run0 0 0 6 8 (-77427599344694) false = box30654_5_gram46_left := by decide +kernel

private def box30654_5_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram46_run0 0 0 6 8 (-77427599344694) true).map Grid.toRows)
private def box30654_5_gram46_right : Option (Grid 12) := box30654_5_gram46_rightRows.map Grid.ofRows
private theorem box30654_5_gram46_right_eq : splitChild? row30654Orientation.signs box30654_5_gram46_run0 0 0 6 8 (-77427599344694) true = box30654_5_gram46_right := by decide +kernel

private def box30654_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram46_left.bind (run row30654Orientation.signs 23 0x321031b521a4b19491a22130312092a792b632b6a175a165715463b863a853a896b797b6b5a675a654a6a5867586))).map Grid.toRows)
private def box30654_5_gram47_run0 : Option (Grid 12) := box30654_5_gram47_run0Rows.map Grid.ofRows
private theorem box30654_5_gram47_run0_eq : (box30654_5_gram46_left.bind (run row30654Orientation.signs 23 0x321031b521a4b19491a22130312092a792b632b6a175a165715463b863a853a896b797b6b5a675a654a6a5867586)) = box30654_5_gram47_run0 := by decide +kernel

private theorem box30654_5_gram47_run : box30654_5_gram46_left.bind (run row30654Orientation.signs 23 0x321031b521a4b19491a22130312092a792b632b6a175a165715463b863a853a896b797b6b5a675a654a6a5867586) = box30654_5_gram47_run0 :=
  box30654_5_gram47_run0_eq

def box30654_5_gram47 : Tree 12 := .close 23 0x321031b521a4b19491a22130312092a792b632b6a175a165715463b863a853a896b797b6b5a675a654a6a5867586
private theorem box30654_5_gram47_checked : box30654_5_gram47.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram46_left = true :=
  Tree.checkToFrom_close_eq box30654_5_gram47_run (by decide +kernel)

private def box30654_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram46_right.bind (run row30654Orientation.signs 30 0x321031b521a4b19491a2213092a721a792b632b6a175a16597647154b46263b863a896b796a764a742a797b6b5a675a654a6a786a5867586b8769764))).map Grid.toRows)
private def box30654_5_gram48_run0 : Option (Grid 12) := box30654_5_gram48_run0Rows.map Grid.ofRows
private theorem box30654_5_gram48_run0_eq : (box30654_5_gram46_right.bind (run row30654Orientation.signs 30 0x321031b521a4b19491a2213092a721a792b632b6a175a16597647154b46263b863a896b796a764a742a797b6b5a675a654a6a786a5867586b8769764)) = box30654_5_gram48_run0 := by decide +kernel

private theorem box30654_5_gram48_run : box30654_5_gram46_right.bind (run row30654Orientation.signs 30 0x321031b521a4b19491a2213092a721a792b632b6a175a16597647154b46263b863a896b796a764a742a797b6b5a675a654a6a786a5867586b8769764) = box30654_5_gram48_run0 :=
  box30654_5_gram48_run0_eq

def box30654_5_gram48 : Tree 12 := .close 30 0x321031b521a4b19491a2213092a721a792b632b6a175a16597647154b46263b863a896b796a764a742a797b6b5a675a654a6a786a5867586b8769764
private theorem box30654_5_gram48_checked : box30654_5_gram48.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram46_right = true :=
  Tree.checkToFrom_close_eq box30654_5_gram48_run (by decide +kernel)

def box30654_5_gram46 : Tree 12 := .split 18 0x96b796a797b49764b462b3a996a764a7a3b6a4b963a864b742b7a2b6ba76b276a7649764 6 8 (-77427599344694) box30654_5_gram47 box30654_5_gram48
private theorem box30654_5_gram46_checked : box30654_5_gram46.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram42_right = true :=
  Tree.checkToFrom_split_eq box30654_5_gram46_run box30654_5_gram46_left_eq box30654_5_gram46_right_eq box30654_5_gram47_checked box30654_5_gram48_checked

def box30654_5_gram42 : Tree 12 := .split 1 0xa586 6 7 (100805217387496) box30654_5_gram43 box30654_5_gram46
private theorem box30654_5_gram42_checked : box30654_5_gram42.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram36_right = true :=
  Tree.checkToFrom_split_eq box30654_5_gram42_run box30654_5_gram42_left_eq box30654_5_gram42_right_eq box30654_5_gram43_checked box30654_5_gram46_checked

def box30654_5_gram36 : Tree 12 := .split 7 0xba4264b742b7b46264b764a7b276 6 8 (-89116408366095) box30654_5_gram37 box30654_5_gram42
private theorem box30654_5_gram36_checked : box30654_5_gram36.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram18_right = true :=
  Tree.checkToFrom_split_eq box30654_5_gram36_run box30654_5_gram36_left_eq box30654_5_gram36_right_eq box30654_5_gram37_checked box30654_5_gram42_checked

def box30654_5_gram18 : Tree 12 := .split 1 0x63b8 6 7 (89116408366095) box30654_5_gram19 box30654_5_gram36
private theorem box30654_5_gram18_checked : box30654_5_gram18.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram17_left = true :=
  Tree.checkToFrom_split_eq box30654_5_gram18_run box30654_5_gram18_left_eq box30654_5_gram18_right_eq box30654_5_gram19_checked box30654_5_gram36_checked

private def box30654_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram17_right.bind (run row30654Orientation.signs 28 0xb3a964a775a6ba86a786a58686a5a58686a5a58686a5a58686a5a58686a5a58686a5a365a58686a563b864b782b6a58686a5ba85a5866385))).map Grid.toRows)
private def box30654_5_gram49_run0 : Option (Grid 12) := box30654_5_gram49_run0Rows.map Grid.ofRows
private theorem box30654_5_gram49_run0_eq : (box30654_5_gram17_right.bind (run row30654Orientation.signs 28 0xb3a964a775a6ba86a786a58686a5a58686a5a58686a5a58686a5a58686a5a58686a5a365a58686a563b864b782b6a58686a5ba85a5866385)) = box30654_5_gram49_run0 := by decide +kernel

private theorem box30654_5_gram49_run : box30654_5_gram17_right.bind (run row30654Orientation.signs 28 0xb3a964a775a6ba86a786a58686a5a58686a5a58686a5a58686a5a58686a5a58686a5a365a58686a563b864b782b6a58686a5ba85a5866385) = box30654_5_gram49_run0 :=
  box30654_5_gram49_run0_eq

private def box30654_5_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram49_run0 0 0 6 7 (89116408366095) false).map Grid.toRows)
private def box30654_5_gram49_left : Option (Grid 12) := box30654_5_gram49_leftRows.map Grid.ofRows
private theorem box30654_5_gram49_left_eq : splitChild? row30654Orientation.signs box30654_5_gram49_run0 0 0 6 7 (89116408366095) false = box30654_5_gram49_left := by decide +kernel

private def box30654_5_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_5_gram49_run0 0 0 6 7 (89116408366095) true).map Grid.toRows)
private def box30654_5_gram49_right : Option (Grid 12) := box30654_5_gram49_rightRows.map Grid.ofRows
private theorem box30654_5_gram49_right_eq : splitChild? row30654Orientation.signs box30654_5_gram49_run0 0 0 6 7 (89116408366095) true = box30654_5_gram49_right := by decide +kernel

private def box30654_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram49_left.bind (run row30654Orientation.signs 32 0x53212130312032105287827632b586a5317571a421a4a4b9b3a953b85287a2b6b5a6ba86a786a58675867386b87686a5a175a165715454a2a4b963b842a7a2b652b6b5a675a6b4a6ba86a786a58675865286b876b276827686a5))).map Grid.toRows)
private def box30654_5_gram50_run0 : Option (Grid 12) := box30654_5_gram50_run0Rows.map Grid.ofRows
private theorem box30654_5_gram50_run0_eq : (box30654_5_gram49_left.bind (run row30654Orientation.signs 32 0x53212130312032105287827632b586a5317571a421a4a4b9b3a953b85287a2b6b5a6ba86a786a58675867386b87686a5a175a165715454a2a4b963b842a7a2b652b6b5a675a6b4a6ba86a786a58675865286b876b276827686a5)) = box30654_5_gram50_run0 := by decide +kernel

private def box30654_5_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram50_run0.bind (run row30654Orientation.signs 13 0x53212130312032105287827632b586a5317571a421a4a4b9b3a9))).map Grid.toRows)
private def box30654_5_gram50_run32 : Option (Grid 12) := box30654_5_gram50_run32Rows.map Grid.ofRows
private theorem box30654_5_gram50_run32_eq : (box30654_5_gram50_run0.bind (run row30654Orientation.signs 13 0x53212130312032105287827632b586a5317571a421a4a4b9b3a9)) = box30654_5_gram50_run32 := by decide +kernel

private theorem box30654_5_gram50_run : box30654_5_gram49_left.bind (run row30654Orientation.signs 45 0x53212130312032105287827632b586a5317571a421a4a4b9b3a953b85287a2b6b5a6ba86a786a58675867386b87686a5a175a165715454a2a4b963b842a7a2b652b6b5a675a6b4a6ba86a786a58675865286b876b276827686a5) = box30654_5_gram50_run32 :=
  run_from_eq row30654Orientation.signs 32 13 0x53212130312032105287827632b586a5317571a421a4a4b9b3a953b85287a2b6b5a6ba86a786a58675867386b87686a5a175a165715454a2a4b963b842a7a2b652b6b5a675a6b4a6ba86a786a58675865286b876b276827686a5 box30654_5_gram50_run0_eq (box30654_5_gram50_run32_eq)

def box30654_5_gram50 : Tree 12 := .close 45 0x53212130312032105287827632b586a5317571a421a4a4b9b3a953b85287a2b6b5a6ba86a786a58675867386b87686a5a175a165715454a2a4b963b842a7a2b652b6b5a675a6b4a6ba86a786a58675865286b876b276827686a5
private theorem box30654_5_gram50_checked : box30654_5_gram50.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram49_left = true :=
  Tree.checkToFrom_close_eq box30654_5_gram50_run (by decide +kernel)

private def box30654_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_5_gram49_right.bind (run row30654Orientation.signs 21 0x321032b6317571a421a4a175715454a2a4b963b842b7a2b652b6b5a6b4a6ba86758673865286b876b276))).map Grid.toRows)
private def box30654_5_gram51_run0 : Option (Grid 12) := box30654_5_gram51_run0Rows.map Grid.ofRows
private theorem box30654_5_gram51_run0_eq : (box30654_5_gram49_right.bind (run row30654Orientation.signs 21 0x321032b6317571a421a4a175715454a2a4b963b842b7a2b652b6b5a6b4a6ba86758673865286b876b276)) = box30654_5_gram51_run0 := by decide +kernel

private theorem box30654_5_gram51_run : box30654_5_gram49_right.bind (run row30654Orientation.signs 21 0x321032b6317571a421a4a175715454a2a4b963b842b7a2b652b6b5a6b4a6ba86758673865286b876b276) = box30654_5_gram51_run0 :=
  box30654_5_gram51_run0_eq

def box30654_5_gram51 : Tree 12 := .close 21 0x321032b6317571a421a4a175715454a2a4b963b842b7a2b652b6b5a6b4a6ba86758673865286b876b276
private theorem box30654_5_gram51_checked : box30654_5_gram51.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram49_right = true :=
  Tree.checkToFrom_close_eq box30654_5_gram51_run (by decide +kernel)

def box30654_5_gram49 : Tree 12 := .split 28 0xb3a964a775a6ba86a786a58686a5a58686a5a58686a5a58686a5a58686a5a58686a5a365a58686a563b864b782b6a58686a5ba85a5866385 6 7 (89116408366095) box30654_5_gram50 box30654_5_gram51
private theorem box30654_5_gram49_checked : box30654_5_gram49.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram17_right = true :=
  Tree.checkToFrom_split_eq box30654_5_gram49_run box30654_5_gram49_left_eq box30654_5_gram49_right_eq box30654_5_gram50_checked box30654_5_gram51_checked

def box30654_5_gram17 : Tree 12 := .split 2 0xba72b276 6 8 (-65738790323292) box30654_5_gram18 box30654_5_gram49
private theorem box30654_5_gram17_checked : box30654_5_gram17.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram11_right = true :=
  Tree.checkToFrom_split_eq box30654_5_gram17_run box30654_5_gram17_left_eq box30654_5_gram17_right_eq box30654_5_gram18_checked box30654_5_gram49_checked

def box30654_5_gram11 : Tree 12 := .split 0 0x0 6 7 (65738790323292) box30654_5_gram12 box30654_5_gram17
theorem box30654_5_gram11_checked : box30654_5_gram11.checkToFrom row30654Orientation.signs (fun _ => false) box30654_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box30654_5_gram11_run box30654_5_gram11_left_eq box30654_5_gram11_right_eq box30654_5_gram12_checked box30654_5_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
