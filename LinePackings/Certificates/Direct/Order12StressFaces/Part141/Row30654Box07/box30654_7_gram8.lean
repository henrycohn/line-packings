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
private def box30654_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram7_left.bind (run row30654Orientation.signs 9 0xb27676b2b46264a7b27676b2ba72b2766472))).map Grid.toRows)
private def box30654_7_gram8_run0 : Option (Grid 12) := box30654_7_gram8_run0Rows.map Grid.ofRows
private theorem box30654_7_gram8_run0_eq : (box30654_7_gram7_left.bind (run row30654Orientation.signs 9 0xb27676b2b46264a7b27676b2ba72b2766472)) = box30654_7_gram8_run0 := by decide +kernel

private theorem box30654_7_gram8_run : box30654_7_gram7_left.bind (run row30654Orientation.signs 9 0xb27676b2b46264a7b27676b2ba72b2766472) = box30654_7_gram8_run0 :=
  box30654_7_gram8_run0_eq

private def box30654_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram8_run0 0 0 6 8 (-67545793703079) false).map Grid.toRows)
private def box30654_7_gram8_left : Option (Grid 12) := box30654_7_gram8_leftRows.map Grid.ofRows
private theorem box30654_7_gram8_left_eq : splitChild? row30654Orientation.signs box30654_7_gram8_run0 0 0 6 8 (-67545793703079) false = box30654_7_gram8_left := by decide +kernel

private def box30654_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram8_run0 0 0 6 8 (-67545793703079) true).map Grid.toRows)
private def box30654_7_gram8_right : Option (Grid 12) := box30654_7_gram8_rightRows.map Grid.ofRows
private theorem box30654_7_gram8_right_eq : splitChild? row30654Orientation.signs box30654_7_gram8_run0 0 0 6 8 (-67545793703079) true = box30654_7_gram8_right := by decide +kernel

private def box30654_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram8_left.bind (run row30654Orientation.signs 20 0xb5a6ba76b27676b2b27676b2a4b9b3a9a3b6ba76b27676b263b8b27676b263a875a6a586b27676b2))).map Grid.toRows)
private def box30654_7_gram9_run0 : Option (Grid 12) := box30654_7_gram9_run0Rows.map Grid.ofRows
private theorem box30654_7_gram9_run0_eq : (box30654_7_gram8_left.bind (run row30654Orientation.signs 20 0xb5a6ba76b27676b2b27676b2a4b9b3a9a3b6ba76b27676b263b8b27676b263a875a6a586b27676b2)) = box30654_7_gram9_run0 := by decide +kernel

private theorem box30654_7_gram9_run : box30654_7_gram8_left.bind (run row30654Orientation.signs 20 0xb5a6ba76b27676b2b27676b2a4b9b3a9a3b6ba76b27676b263b8b27676b263a875a6a586b27676b2) = box30654_7_gram9_run0 :=
  box30654_7_gram9_run0_eq

private def box30654_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram9_run0 0 0 6 8 (-90745389818229) false).map Grid.toRows)
private def box30654_7_gram9_left : Option (Grid 12) := box30654_7_gram9_leftRows.map Grid.ofRows
private theorem box30654_7_gram9_left_eq : splitChild? row30654Orientation.signs box30654_7_gram9_run0 0 0 6 8 (-90745389818229) false = box30654_7_gram9_left := by decide +kernel

private def box30654_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram9_run0 0 0 6 8 (-90745389818229) true).map Grid.toRows)
private def box30654_7_gram9_right : Option (Grid 12) := box30654_7_gram9_rightRows.map Grid.ofRows
private theorem box30654_7_gram9_right_eq : splitChild? row30654Orientation.signs box30654_7_gram9_run0 0 0 6 8 (-90745389818229) true = box30654_7_gram9_right := by decide +kernel

private def box30654_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram9_left.bind (run row30654Orientation.signs 19 0x8042405180b350b3b082803232b654a68476827632b563b853b863a864a782b6b5a6a586b876))).map Grid.toRows)
private def box30654_7_gram10_run0 : Option (Grid 12) := box30654_7_gram10_run0Rows.map Grid.ofRows
private theorem box30654_7_gram10_run0_eq : (box30654_7_gram9_left.bind (run row30654Orientation.signs 19 0x8042405180b350b3b082803232b654a68476827632b563b853b863a864a782b6b5a6a586b876)) = box30654_7_gram10_run0 := by decide +kernel

private theorem box30654_7_gram10_run : box30654_7_gram9_left.bind (run row30654Orientation.signs 19 0x8042405180b350b3b082803232b654a68476827632b563b853b863a864a782b6b5a6a586b876) = box30654_7_gram10_run0 :=
  box30654_7_gram10_run0_eq

def box30654_7_gram10 : Tree 12 := .close 19 0x8042405180b350b3b082803232b654a68476827632b563b853b863a864a782b6b5a6a586b876
private theorem box30654_7_gram10_checked : box30654_7_gram10.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box30654_7_gram10_run (by decide +kernel)

private def box30654_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram9_right.bind (run row30654Orientation.signs 31 0x806360434082804260424051437680b350b354a2b082b062803232b842a75287a2b67386ba768476827632b563b853b864a7528782b6a786a5867586b876))).map Grid.toRows)
private def box30654_7_gram11_run0 : Option (Grid 12) := box30654_7_gram11_run0Rows.map Grid.ofRows
private theorem box30654_7_gram11_run0_eq : (box30654_7_gram9_right.bind (run row30654Orientation.signs 31 0x806360434082804260424051437680b350b354a2b082b062803232b842a75287a2b67386ba768476827632b563b853b864a7528782b6a786a5867586b876)) = box30654_7_gram11_run0 := by decide +kernel

private theorem box30654_7_gram11_run : box30654_7_gram9_right.bind (run row30654Orientation.signs 31 0x806360434082804260424051437680b350b354a2b082b062803232b842a75287a2b67386ba768476827632b563b853b864a7528782b6a786a5867586b876) = box30654_7_gram11_run0 :=
  box30654_7_gram11_run0_eq

def box30654_7_gram11 : Tree 12 := .close 31 0x806360434082804260424051437680b350b354a2b082b062803232b842a75287a2b67386ba768476827632b563b853b864a7528782b6a786a5867586b876
private theorem box30654_7_gram11_checked : box30654_7_gram11.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box30654_7_gram11_run (by decide +kernel)

def box30654_7_gram9 : Tree 12 := .split 20 0xb5a6ba76b27676b2b27676b2a4b9b3a9a3b6ba76b27676b263b8b27676b263a875a6a586b27676b2 6 8 (-90745389818229) box30654_7_gram10 box30654_7_gram11
private theorem box30654_7_gram9_checked : box30654_7_gram9.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box30654_7_gram9_run box30654_7_gram9_left_eq box30654_7_gram9_right_eq box30654_7_gram10_checked box30654_7_gram11_checked

private def box30654_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram8_right.bind (run row30654Orientation.signs 32 0x5421213032b852877586b876827631b586a5b184815476b254a2b15242a75287a2b6b5a6ba86a786a5867586ba76b876b4768476b276827686a576b2a4b964a782b675a6a586ba76b27676b2))).map Grid.toRows)
private def box30654_7_gram12_run0 : Option (Grid 12) := box30654_7_gram12_run0Rows.map Grid.ofRows
private theorem box30654_7_gram12_run0_eq : (box30654_7_gram8_right.bind (run row30654Orientation.signs 32 0x5421213032b852877586b876827631b586a5b184815476b254a2b15242a75287a2b6b5a6ba86a786a5867586ba76b876b4768476b276827686a576b2a4b964a782b675a6a586ba76b27676b2)) = box30654_7_gram12_run0 := by decide +kernel

private def box30654_7_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram12_run0.bind (run row30654Orientation.signs 6 0x5421213032b852877586b876))).map Grid.toRows)
private def box30654_7_gram12_run32 : Option (Grid 12) := box30654_7_gram12_run32Rows.map Grid.ofRows
private theorem box30654_7_gram12_run32_eq : (box30654_7_gram12_run0.bind (run row30654Orientation.signs 6 0x5421213032b852877586b876)) = box30654_7_gram12_run32 := by decide +kernel

private theorem box30654_7_gram12_run : box30654_7_gram8_right.bind (run row30654Orientation.signs 38 0x5421213032b852877586b876827631b586a5b184815476b254a2b15242a75287a2b6b5a6ba86a786a5867586ba76b876b4768476b276827686a576b2a4b964a782b675a6a586ba76b27676b2) = box30654_7_gram12_run32 :=
  run_from_eq row30654Orientation.signs 32 6 0x5421213032b852877586b876827631b586a5b184815476b254a2b15242a75287a2b6b5a6ba86a786a5867586ba76b876b4768476b276827686a576b2a4b964a782b675a6a586ba76b27676b2 box30654_7_gram12_run0_eq (box30654_7_gram12_run32_eq)

def box30654_7_gram12 : Tree 12 := .close 38 0x5421213032b852877586b876827631b586a5b184815476b254a2b15242a75287a2b6b5a6ba86a786a5867586ba76b876b4768476b276827686a576b2a4b964a782b675a6a586ba76b27676b2
private theorem box30654_7_gram12_checked : box30654_7_gram12.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box30654_7_gram12_run (by decide +kernel)

def box30654_7_gram8 : Tree 12 := .split 9 0xb27676b2b46264a7b27676b2ba72b2766472 6 8 (-67545793703079) box30654_7_gram9 box30654_7_gram12
theorem box30654_7_gram8_checked : box30654_7_gram8.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram7_left = true :=
  Tree.checkToFrom_split_eq box30654_7_gram8_run box30654_7_gram8_left_eq box30654_7_gram8_right_eq box30654_7_gram9_checked box30654_7_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
