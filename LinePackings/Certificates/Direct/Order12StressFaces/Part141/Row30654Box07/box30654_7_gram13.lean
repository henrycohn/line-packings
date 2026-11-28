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
private def box30654_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram7_right.bind (run row30654Orientation.signs 2 0x64a7b276))).map Grid.toRows)
private def box30654_7_gram13_run0 : Option (Grid 12) := box30654_7_gram13_run0Rows.map Grid.ofRows
private theorem box30654_7_gram13_run0_eq : (box30654_7_gram7_right.bind (run row30654Orientation.signs 2 0x64a7b276)) = box30654_7_gram13_run0 := by decide +kernel

private theorem box30654_7_gram13_run : box30654_7_gram7_right.bind (run row30654Orientation.signs 2 0x64a7b276) = box30654_7_gram13_run0 :=
  box30654_7_gram13_run0_eq

private def box30654_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram13_run0 0 0 6 8 (-67545793703079) false).map Grid.toRows)
private def box30654_7_gram13_left : Option (Grid 12) := box30654_7_gram13_leftRows.map Grid.ofRows
private theorem box30654_7_gram13_left_eq : splitChild? row30654Orientation.signs box30654_7_gram13_run0 0 0 6 8 (-67545793703079) false = box30654_7_gram13_left := by decide +kernel

private def box30654_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram13_run0 0 0 6 8 (-67545793703079) true).map Grid.toRows)
private def box30654_7_gram13_right : Option (Grid 12) := box30654_7_gram13_rightRows.map Grid.ofRows
private theorem box30654_7_gram13_right_eq : splitChild? row30654Orientation.signs box30654_7_gram13_run0 0 0 6 8 (-67545793703079) true = box30654_7_gram13_right := by decide +kernel

private def box30654_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram13_left.bind (run row30654Orientation.signs 1 0x63b8))).map Grid.toRows)
private def box30654_7_gram14_run0 : Option (Grid 12) := box30654_7_gram14_run0Rows.map Grid.ofRows
private theorem box30654_7_gram14_run0_eq : (box30654_7_gram13_left.bind (run row30654Orientation.signs 1 0x63b8)) = box30654_7_gram14_run0 := by decide +kernel

private theorem box30654_7_gram14_run : box30654_7_gram13_left.bind (run row30654Orientation.signs 1 0x63b8) = box30654_7_gram14_run0 :=
  box30654_7_gram14_run0_eq

private def box30654_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram14_run0 0 0 6 7 (90745389818228) false).map Grid.toRows)
private def box30654_7_gram14_left : Option (Grid 12) := box30654_7_gram14_leftRows.map Grid.ofRows
private theorem box30654_7_gram14_left_eq : splitChild? row30654Orientation.signs box30654_7_gram14_run0 0 0 6 7 (90745389818228) false = box30654_7_gram14_left := by decide +kernel

private def box30654_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram14_run0 0 0 6 7 (90745389818228) true).map Grid.toRows)
private def box30654_7_gram14_right : Option (Grid 12) := box30654_7_gram14_rightRows.map Grid.ofRows
private theorem box30654_7_gram14_right_eq : splitChild? row30654Orientation.signs box30654_7_gram14_run0 0 0 6 7 (90745389818228) true = box30654_7_gram14_right := by decide +kernel

private def box30654_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram14_left.bind (run row30654Orientation.signs 4 0xba72b46264b7b276))).map Grid.toRows)
private def box30654_7_gram15_run0 : Option (Grid 12) := box30654_7_gram15_run0Rows.map Grid.ofRows
private theorem box30654_7_gram15_run0_eq : (box30654_7_gram14_left.bind (run row30654Orientation.signs 4 0xba72b46264b7b276)) = box30654_7_gram15_run0 := by decide +kernel

private theorem box30654_7_gram15_run : box30654_7_gram14_left.bind (run row30654Orientation.signs 4 0xba72b46264b7b276) = box30654_7_gram15_run0 :=
  box30654_7_gram15_run0_eq

private def box30654_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram15_run0 0 0 6 8 (-90745389818229) false).map Grid.toRows)
private def box30654_7_gram15_left : Option (Grid 12) := box30654_7_gram15_leftRows.map Grid.ofRows
private theorem box30654_7_gram15_left_eq : splitChild? row30654Orientation.signs box30654_7_gram15_run0 0 0 6 8 (-90745389818229) false = box30654_7_gram15_left := by decide +kernel

private def box30654_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram15_run0 0 0 6 8 (-90745389818229) true).map Grid.toRows)
private def box30654_7_gram15_right : Option (Grid 12) := box30654_7_gram15_rightRows.map Grid.ofRows
private theorem box30654_7_gram15_right_eq : splitChild? row30654Orientation.signs box30654_7_gram15_run0 0 0 6 8 (-90745389818229) true = box30654_7_gram15_right := by decide +kernel

private def box30654_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram15_left.bind (run row30654Orientation.signs 7 0xba5353b853a8a36563b863a8a586))).map Grid.toRows)
private def box30654_7_gram16_run0 : Option (Grid 12) := box30654_7_gram16_run0Rows.map Grid.ofRows
private theorem box30654_7_gram16_run0_eq : (box30654_7_gram15_left.bind (run row30654Orientation.signs 7 0xba5353b853a8a36563b863a8a586)) = box30654_7_gram16_run0 := by decide +kernel

private theorem box30654_7_gram16_run : box30654_7_gram15_left.bind (run row30654Orientation.signs 7 0xba5353b853a8a36563b863a8a586) = box30654_7_gram16_run0 :=
  box30654_7_gram16_run0_eq

private def box30654_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram16_run0 0 0 6 7 (79145591760653) false).map Grid.toRows)
private def box30654_7_gram16_left : Option (Grid 12) := box30654_7_gram16_leftRows.map Grid.ofRows
private theorem box30654_7_gram16_left_eq : splitChild? row30654Orientation.signs box30654_7_gram16_run0 0 0 6 7 (79145591760653) false = box30654_7_gram16_left := by decide +kernel

private def box30654_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram16_run0 0 0 6 7 (79145591760653) true).map Grid.toRows)
private def box30654_7_gram16_right : Option (Grid 12) := box30654_7_gram16_rightRows.map Grid.ofRows
private theorem box30654_7_gram16_right_eq : splitChild? row30654Orientation.signs box30654_7_gram16_run0 0 0 6 7 (79145591760653) true = box30654_7_gram16_right := by decide +kernel

private def box30654_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram16_left.bind (run row30654Orientation.signs 7 0xa4b9b3a964b775a6b4a6ba76b276))).map Grid.toRows)
private def box30654_7_gram17_run0 : Option (Grid 12) := box30654_7_gram17_run0Rows.map Grid.ofRows
private theorem box30654_7_gram17_run0_eq : (box30654_7_gram16_left.bind (run row30654Orientation.signs 7 0xa4b9b3a964b775a6b4a6ba76b276)) = box30654_7_gram17_run0 := by decide +kernel

private theorem box30654_7_gram17_run : box30654_7_gram16_left.bind (run row30654Orientation.signs 7 0xa4b9b3a964b775a6b4a6ba76b276) = box30654_7_gram17_run0 :=
  box30654_7_gram17_run0_eq

private def box30654_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram17_run0 0 0 6 8 (-102345187875804) false).map Grid.toRows)
private def box30654_7_gram17_left : Option (Grid 12) := box30654_7_gram17_leftRows.map Grid.ofRows
private theorem box30654_7_gram17_left_eq : splitChild? row30654Orientation.signs box30654_7_gram17_run0 0 0 6 8 (-102345187875804) false = box30654_7_gram17_left := by decide +kernel

private def box30654_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram17_run0 0 0 6 8 (-102345187875804) true).map Grid.toRows)
private def box30654_7_gram17_right : Option (Grid 12) := box30654_7_gram17_rightRows.map Grid.ofRows
private theorem box30654_7_gram17_right_eq : splitChild? row30654Orientation.signs box30654_7_gram17_run0 0 0 6 8 (-102345187875804) true = box30654_7_gram17_right := by decide +kernel

private def box30654_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram17_left.bind (run row30654Orientation.signs 22 0x3210317571a421a473b632b6a175a1747154a4b9b3a963b863a853a842a7a2b675a654a6ba86a786a5867586))).map Grid.toRows)
private def box30654_7_gram18_run0 : Option (Grid 12) := box30654_7_gram18_run0Rows.map Grid.ofRows
private theorem box30654_7_gram18_run0_eq : (box30654_7_gram17_left.bind (run row30654Orientation.signs 22 0x3210317571a421a473b632b6a175a1747154a4b9b3a963b863a853a842a7a2b675a654a6ba86a786a5867586)) = box30654_7_gram18_run0 := by decide +kernel

private theorem box30654_7_gram18_run : box30654_7_gram17_left.bind (run row30654Orientation.signs 22 0x3210317571a421a473b632b6a175a1747154a4b9b3a963b863a853a842a7a2b675a654a6ba86a786a5867586) = box30654_7_gram18_run0 :=
  box30654_7_gram18_run0_eq

def box30654_7_gram18 : Tree 12 := .close 22 0x3210317571a421a473b632b6a175a1747154a4b9b3a963b863a853a842a7a2b675a654a6ba86a786a5867586
private theorem box30654_7_gram18_checked : box30654_7_gram18.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box30654_7_gram18_run (by decide +kernel)

private def box30654_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram17_right.bind (run row30654Orientation.signs 24 0x4063408260424051437680b350b3b082b072703232b654a6738684768276805363a853a864a782b6b5a6a786a586b876))).map Grid.toRows)
private def box30654_7_gram19_run0 : Option (Grid 12) := box30654_7_gram19_run0Rows.map Grid.ofRows
private theorem box30654_7_gram19_run0_eq : (box30654_7_gram17_right.bind (run row30654Orientation.signs 24 0x4063408260424051437680b350b3b082b072703232b654a6738684768276805363a853a864a782b6b5a6a786a586b876)) = box30654_7_gram19_run0 := by decide +kernel

private theorem box30654_7_gram19_run : box30654_7_gram17_right.bind (run row30654Orientation.signs 24 0x4063408260424051437680b350b3b082b072703232b654a6738684768276805363a853a864a782b6b5a6a786a586b876) = box30654_7_gram19_run0 :=
  box30654_7_gram19_run0_eq

def box30654_7_gram19 : Tree 12 := .close 24 0x4063408260424051437680b350b3b082b072703232b654a6738684768276805363a853a864a782b6b5a6a786a586b876
private theorem box30654_7_gram19_checked : box30654_7_gram19.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box30654_7_gram19_run (by decide +kernel)

def box30654_7_gram17 : Tree 12 := .split 7 0xa4b9b3a964b775a6b4a6ba76b276 6 8 (-102345187875804) box30654_7_gram18 box30654_7_gram19
private theorem box30654_7_gram17_checked : box30654_7_gram17.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box30654_7_gram17_run box30654_7_gram17_left_eq box30654_7_gram17_right_eq box30654_7_gram18_checked box30654_7_gram19_checked

private def box30654_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram16_right.bind (run row30654Orientation.signs 5 0xa4b964b764a7ba76b276))).map Grid.toRows)
private def box30654_7_gram20_run0 : Option (Grid 12) := box30654_7_gram20_run0Rows.map Grid.ofRows
private theorem box30654_7_gram20_run0_eq : (box30654_7_gram16_right.bind (run row30654Orientation.signs 5 0xa4b964b764a7ba76b276)) = box30654_7_gram20_run0 := by decide +kernel

private theorem box30654_7_gram20_run : box30654_7_gram16_right.bind (run row30654Orientation.signs 5 0xa4b964b764a7ba76b276) = box30654_7_gram20_run0 :=
  box30654_7_gram20_run0_eq

private def box30654_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram20_run0 0 0 6 8 (-102345187875804) false).map Grid.toRows)
private def box30654_7_gram20_left : Option (Grid 12) := box30654_7_gram20_leftRows.map Grid.ofRows
private theorem box30654_7_gram20_left_eq : splitChild? row30654Orientation.signs box30654_7_gram20_run0 0 0 6 8 (-102345187875804) false = box30654_7_gram20_left := by decide +kernel

private def box30654_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram20_run0 0 0 6 8 (-102345187875804) true).map Grid.toRows)
private def box30654_7_gram20_right : Option (Grid 12) := box30654_7_gram20_rightRows.map Grid.ofRows
private theorem box30654_7_gram20_right_eq : splitChild? row30654Orientation.signs box30654_7_gram20_run0 0 0 6 8 (-102345187875804) true = box30654_7_gram20_right := by decide +kernel

private def box30654_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram20_left.bind (run row30654Orientation.signs 15 0x5431312032b6437621a47386a175a165715463b863a853a875a654a6a586))).map Grid.toRows)
private def box30654_7_gram21_run0 : Option (Grid 12) := box30654_7_gram21_run0Rows.map Grid.ofRows
private theorem box30654_7_gram21_run0_eq : (box30654_7_gram20_left.bind (run row30654Orientation.signs 15 0x5431312032b6437621a47386a175a165715463b863a853a875a654a6a586)) = box30654_7_gram21_run0 := by decide +kernel

private theorem box30654_7_gram21_run : box30654_7_gram20_left.bind (run row30654Orientation.signs 15 0x5431312032b6437621a47386a175a165715463b863a853a875a654a6a586) = box30654_7_gram21_run0 :=
  box30654_7_gram21_run0_eq

def box30654_7_gram21 : Tree 12 := .close 15 0x5431312032b6437621a47386a175a165715463b863a853a875a654a6a586
private theorem box30654_7_gram21_checked : box30654_7_gram21.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box30654_7_gram21_run (by decide +kernel)

private def box30654_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram20_right.bind (run row30654Orientation.signs 23 0x53212130312032105276317571a421a432b675867386a175a1657154b3a963a853a8a2b675a654a6a786a5867586))).map Grid.toRows)
private def box30654_7_gram22_run0 : Option (Grid 12) := box30654_7_gram22_run0Rows.map Grid.ofRows
private theorem box30654_7_gram22_run0_eq : (box30654_7_gram20_right.bind (run row30654Orientation.signs 23 0x53212130312032105276317571a421a432b675867386a175a1657154b3a963a853a8a2b675a654a6a786a5867586)) = box30654_7_gram22_run0 := by decide +kernel

private theorem box30654_7_gram22_run : box30654_7_gram20_right.bind (run row30654Orientation.signs 23 0x53212130312032105276317571a421a432b675867386a175a1657154b3a963a853a8a2b675a654a6a786a5867586) = box30654_7_gram22_run0 :=
  box30654_7_gram22_run0_eq

def box30654_7_gram22 : Tree 12 := .close 23 0x53212130312032105276317571a421a432b675867386a175a1657154b3a963a853a8a2b675a654a6a786a5867586
private theorem box30654_7_gram22_checked : box30654_7_gram22.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box30654_7_gram22_run (by decide +kernel)

def box30654_7_gram20 : Tree 12 := .split 5 0xa4b964b764a7ba76b276 6 8 (-102345187875804) box30654_7_gram21 box30654_7_gram22
private theorem box30654_7_gram20_checked : box30654_7_gram20.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram16_right = true :=
  Tree.checkToFrom_split_eq box30654_7_gram20_run box30654_7_gram20_left_eq box30654_7_gram20_right_eq box30654_7_gram21_checked box30654_7_gram22_checked

def box30654_7_gram16 : Tree 12 := .split 7 0xba5353b853a8a36563b863a8a586 6 7 (79145591760653) box30654_7_gram17 box30654_7_gram20
private theorem box30654_7_gram16_checked : box30654_7_gram16.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box30654_7_gram16_run box30654_7_gram16_left_eq box30654_7_gram16_right_eq box30654_7_gram17_checked box30654_7_gram20_checked

private def box30654_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram15_right.bind (run row30654Orientation.signs 3 0x63a875a6a586))).map Grid.toRows)
private def box30654_7_gram23_run0 : Option (Grid 12) := box30654_7_gram23_run0Rows.map Grid.ofRows
private theorem box30654_7_gram23_run0_eq : (box30654_7_gram15_right.bind (run row30654Orientation.signs 3 0x63a875a6a586)) = box30654_7_gram23_run0 := by decide +kernel

private theorem box30654_7_gram23_run : box30654_7_gram15_right.bind (run row30654Orientation.signs 3 0x63a875a6a586) = box30654_7_gram23_run0 :=
  box30654_7_gram23_run0_eq

private def box30654_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram23_run0 0 0 6 8 (-79145591760654) false).map Grid.toRows)
private def box30654_7_gram23_left : Option (Grid 12) := box30654_7_gram23_leftRows.map Grid.ofRows
private theorem box30654_7_gram23_left_eq : splitChild? row30654Orientation.signs box30654_7_gram23_run0 0 0 6 8 (-79145591760654) false = box30654_7_gram23_left := by decide +kernel

private def box30654_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram23_run0 0 0 6 8 (-79145591760654) true).map Grid.toRows)
private def box30654_7_gram23_right : Option (Grid 12) := box30654_7_gram23_rightRows.map Grid.ofRows
private theorem box30654_7_gram23_right_eq : splitChild? row30654Orientation.signs box30654_7_gram23_run0 0 0 6 8 (-79145591760654) true = box30654_7_gram23_right := by decide +kernel

private def box30654_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram23_left.bind (run row30654Orientation.signs 10 0xa4b9b3a963a853a8a3b682b6b4a6ba86a586b876))).map Grid.toRows)
private def box30654_7_gram24_run0 : Option (Grid 12) := box30654_7_gram24_run0Rows.map Grid.ofRows
private theorem box30654_7_gram24_run0_eq : (box30654_7_gram23_left.bind (run row30654Orientation.signs 10 0xa4b9b3a963a853a8a3b682b6b4a6ba86a586b876)) = box30654_7_gram24_run0 := by decide +kernel

private theorem box30654_7_gram24_run : box30654_7_gram23_left.bind (run row30654Orientation.signs 10 0xa4b9b3a963a853a8a3b682b6b4a6ba86a586b876) = box30654_7_gram24_run0 :=
  box30654_7_gram24_run0_eq

private def box30654_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram24_run0 0 0 6 7 (79145591760653) false).map Grid.toRows)
private def box30654_7_gram24_left : Option (Grid 12) := box30654_7_gram24_leftRows.map Grid.ofRows
private theorem box30654_7_gram24_left_eq : splitChild? row30654Orientation.signs box30654_7_gram24_run0 0 0 6 7 (79145591760653) false = box30654_7_gram24_left := by decide +kernel

private def box30654_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram24_run0 0 0 6 7 (79145591760653) true).map Grid.toRows)
private def box30654_7_gram24_right : Option (Grid 12) := box30654_7_gram24_rightRows.map Grid.ofRows
private theorem box30654_7_gram24_right_eq : splitChild? row30654Orientation.signs box30654_7_gram24_run0 0 0 6 7 (79145591760653) true = box30654_7_gram24_right := by decide +kernel

private def box30654_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram24_left.bind (run row30654Orientation.signs 10 0xb062607370827386805363b853b8b876b2768276))).map Grid.toRows)
private def box30654_7_gram25_run0 : Option (Grid 12) := box30654_7_gram25_run0Rows.map Grid.ofRows
private theorem box30654_7_gram25_run0_eq : (box30654_7_gram24_left.bind (run row30654Orientation.signs 10 0xb062607370827386805363b853b8b876b2768276)) = box30654_7_gram25_run0 := by decide +kernel

private theorem box30654_7_gram25_run : box30654_7_gram24_left.bind (run row30654Orientation.signs 10 0xb062607370827386805363b853b8b876b2768276) = box30654_7_gram25_run0 :=
  box30654_7_gram25_run0_eq

private def box30654_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram25_run0 0 0 6 8 (-84945490789442) false).map Grid.toRows)
private def box30654_7_gram25_left : Option (Grid 12) := box30654_7_gram25_leftRows.map Grid.ofRows
private theorem box30654_7_gram25_left_eq : splitChild? row30654Orientation.signs box30654_7_gram25_run0 0 0 6 8 (-84945490789442) false = box30654_7_gram25_left := by decide +kernel

private def box30654_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram25_run0 0 0 6 8 (-84945490789442) true).map Grid.toRows)
private def box30654_7_gram25_right : Option (Grid 12) := box30654_7_gram25_rightRows.map Grid.ofRows
private theorem box30654_7_gram25_right_eq : splitChild? row30654Orientation.signs box30654_7_gram25_run0 0 0 6 8 (-84945490789442) true = box30654_7_gram25_right := by decide +kernel

private def box30654_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram25_left.bind (run row30654Orientation.signs 32 0x804242a14051a24150415421213032b652a68476a1753175a165715480b350b3b05240515041b3a963b853b863a853a864a754a75287a2b652b6b5a6ba86a786a5867586))).map Grid.toRows)
private def box30654_7_gram26_run0 : Option (Grid 12) := box30654_7_gram26_run0Rows.map Grid.ofRows
private theorem box30654_7_gram26_run0_eq : (box30654_7_gram25_left.bind (run row30654Orientation.signs 32 0x804242a14051a24150415421213032b652a68476a1753175a165715480b350b3b05240515041b3a963b853b863a853a864a754a75287a2b652b6b5a6ba86a786a5867586)) = box30654_7_gram26_run0 := by decide +kernel

private def box30654_7_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram26_run0.bind (run row30654Orientation.signs 2 0x804242a1))).map Grid.toRows)
private def box30654_7_gram26_run32 : Option (Grid 12) := box30654_7_gram26_run32Rows.map Grid.ofRows
private theorem box30654_7_gram26_run32_eq : (box30654_7_gram26_run0.bind (run row30654Orientation.signs 2 0x804242a1)) = box30654_7_gram26_run32 := by decide +kernel

private theorem box30654_7_gram26_run : box30654_7_gram25_left.bind (run row30654Orientation.signs 34 0x804242a14051a24150415421213032b652a68476a1753175a165715480b350b3b05240515041b3a963b853b863a853a864a754a75287a2b652b6b5a6ba86a786a5867586) = box30654_7_gram26_run32 :=
  run_from_eq row30654Orientation.signs 32 2 0x804242a14051a24150415421213032b652a68476a1753175a165715480b350b3b05240515041b3a963b853b863a853a864a754a75287a2b652b6b5a6ba86a786a5867586 box30654_7_gram26_run0_eq (box30654_7_gram26_run32_eq)

def box30654_7_gram26 : Tree 12 := .close 34 0x804242a14051a24150415421213032b652a68476a1753175a165715480b350b3b05240515041b3a963b853b863a853a864a754a75287a2b652b6b5a6ba86a786a5867586
private theorem box30654_7_gram26_checked : box30654_7_gram26.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box30654_7_gram26_run (by decide +kernel)

private def box30654_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram25_right.bind (run row30654Orientation.signs 22 0x406340826042405164a754a74386847680b350b3b082a4b9b3a963a853a864a7ba86a786b586a58675868276))).map Grid.toRows)
private def box30654_7_gram27_run0 : Option (Grid 12) := box30654_7_gram27_run0Rows.map Grid.ofRows
private theorem box30654_7_gram27_run0_eq : (box30654_7_gram25_right.bind (run row30654Orientation.signs 22 0x406340826042405164a754a74386847680b350b3b082a4b9b3a963a853a864a7ba86a786b586a58675868276)) = box30654_7_gram27_run0 := by decide +kernel

private theorem box30654_7_gram27_run : box30654_7_gram25_right.bind (run row30654Orientation.signs 22 0x406340826042405164a754a74386847680b350b3b082a4b9b3a963a853a864a7ba86a786b586a58675868276) = box30654_7_gram27_run0 :=
  box30654_7_gram27_run0_eq

def box30654_7_gram27 : Tree 12 := .close 22 0x406340826042405164a754a74386847680b350b3b082a4b9b3a963a853a864a7ba86a786b586a58675868276
private theorem box30654_7_gram27_checked : box30654_7_gram27.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box30654_7_gram27_run (by decide +kernel)

def box30654_7_gram25 : Tree 12 := .split 10 0xb062607370827386805363b853b8b876b2768276 6 8 (-84945490789442) box30654_7_gram26 box30654_7_gram27
private theorem box30654_7_gram25_checked : box30654_7_gram25.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram24_left = true :=
  Tree.checkToFrom_split_eq box30654_7_gram25_run box30654_7_gram25_left_eq box30654_7_gram25_right_eq box30654_7_gram26_checked box30654_7_gram27_checked

private def box30654_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram24_right.bind (run row30654Orientation.signs 27 0x437273514351753131203210317571a421a4a175a16561858175715432b654a6738663b853b864b742b764a7a2b6a7867586b876b276))).map Grid.toRows)
private def box30654_7_gram28_run0 : Option (Grid 12) := box30654_7_gram28_run0Rows.map Grid.ofRows
private theorem box30654_7_gram28_run0_eq : (box30654_7_gram24_right.bind (run row30654Orientation.signs 27 0x437273514351753131203210317571a421a4a175a16561858175715432b654a6738663b853b864b742b764a7a2b6a7867586b876b276)) = box30654_7_gram28_run0 := by decide +kernel

private theorem box30654_7_gram28_run : box30654_7_gram24_right.bind (run row30654Orientation.signs 27 0x437273514351753131203210317571a421a4a175a16561858175715432b654a6738663b853b864b742b764a7a2b6a7867586b876b276) = box30654_7_gram28_run0 :=
  box30654_7_gram28_run0_eq

def box30654_7_gram28 : Tree 12 := .close 27 0x437273514351753131203210317571a421a4a175a16561858175715432b654a6738663b853b864b742b764a7a2b6a7867586b876b276
private theorem box30654_7_gram28_checked : box30654_7_gram28.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram24_right = true :=
  Tree.checkToFrom_close_eq box30654_7_gram28_run (by decide +kernel)

def box30654_7_gram24 : Tree 12 := .split 10 0xa4b9b3a963a853a8a3b682b6b4a6ba86a586b876 6 7 (79145591760653) box30654_7_gram25 box30654_7_gram28
private theorem box30654_7_gram24_checked : box30654_7_gram24.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram23_left = true :=
  Tree.checkToFrom_split_eq box30654_7_gram24_run box30654_7_gram24_left_eq box30654_7_gram24_right_eq box30654_7_gram25_checked box30654_7_gram28_checked

private def box30654_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram23_right.bind (run row30654Orientation.signs 4 0xa3b682b6ba86b876))).map Grid.toRows)
private def box30654_7_gram29_run0 : Option (Grid 12) := box30654_7_gram29_run0Rows.map Grid.ofRows
private theorem box30654_7_gram29_run0_eq : (box30654_7_gram23_right.bind (run row30654Orientation.signs 4 0xa3b682b6ba86b876)) = box30654_7_gram29_run0 := by decide +kernel

private theorem box30654_7_gram29_run : box30654_7_gram23_right.bind (run row30654Orientation.signs 4 0xa3b682b6ba86b876) = box30654_7_gram29_run0 :=
  box30654_7_gram29_run0_eq

private def box30654_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram29_run0 0 0 6 7 (79145591760653) false).map Grid.toRows)
private def box30654_7_gram29_left : Option (Grid 12) := box30654_7_gram29_leftRows.map Grid.ofRows
private theorem box30654_7_gram29_left_eq : splitChild? row30654Orientation.signs box30654_7_gram29_run0 0 0 6 7 (79145591760653) false = box30654_7_gram29_left := by decide +kernel

private def box30654_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram29_run0 0 0 6 7 (79145591760653) true).map Grid.toRows)
private def box30654_7_gram29_right : Option (Grid 12) := box30654_7_gram29_rightRows.map Grid.ofRows
private theorem box30654_7_gram29_right_eq : splitChild? row30654Orientation.signs box30654_7_gram29_run0 0 0 6 7 (79145591760653) true = box30654_7_gram29_right := by decide +kernel

private def box30654_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram29_left.bind (run row30654Orientation.signs 1 0x63b8))).map Grid.toRows)
private def box30654_7_gram30_run0 : Option (Grid 12) := box30654_7_gram30_run0Rows.map Grid.ofRows
private theorem box30654_7_gram30_run0_eq : (box30654_7_gram29_left.bind (run row30654Orientation.signs 1 0x63b8)) = box30654_7_gram30_run0 := by decide +kernel

private theorem box30654_7_gram30_run : box30654_7_gram29_left.bind (run row30654Orientation.signs 1 0x63b8) = box30654_7_gram30_run0 :=
  box30654_7_gram30_run0_eq

private def box30654_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram30_run0 0 0 6 8 (-73345692731867) false).map Grid.toRows)
private def box30654_7_gram30_left : Option (Grid 12) := box30654_7_gram30_leftRows.map Grid.ofRows
private theorem box30654_7_gram30_left_eq : splitChild? row30654Orientation.signs box30654_7_gram30_run0 0 0 6 8 (-73345692731867) false = box30654_7_gram30_left := by decide +kernel

private def box30654_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram30_run0 0 0 6 8 (-73345692731867) true).map Grid.toRows)
private def box30654_7_gram30_right : Option (Grid 12) := box30654_7_gram30_rightRows.map Grid.ofRows
private theorem box30654_7_gram30_right_eq : splitChild? row30654Orientation.signs box30654_7_gram30_run0 0 0 6 8 (-73345692731867) true = box30654_7_gram30_right := by decide +kernel

private def box30654_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram30_left.bind (run row30654Orientation.signs 26 0x5321213031203210317571a421a4738632b5a175a165715454a2a4b9b3a963b842a75287a2b6b5a6ba86a786a5867586b8768276))).map Grid.toRows)
private def box30654_7_gram31_run0 : Option (Grid 12) := box30654_7_gram31_run0Rows.map Grid.ofRows
private theorem box30654_7_gram31_run0_eq : (box30654_7_gram30_left.bind (run row30654Orientation.signs 26 0x5321213031203210317571a421a4738632b5a175a165715454a2a4b9b3a963b842a75287a2b6b5a6ba86a786a5867586b8768276)) = box30654_7_gram31_run0 := by decide +kernel

private theorem box30654_7_gram31_run : box30654_7_gram30_left.bind (run row30654Orientation.signs 26 0x5321213031203210317571a421a4738632b5a175a165715454a2a4b9b3a963b842a75287a2b6b5a6ba86a786a5867586b8768276) = box30654_7_gram31_run0 :=
  box30654_7_gram31_run0_eq

def box30654_7_gram31 : Tree 12 := .close 26 0x5321213031203210317571a421a4738632b5a175a165715454a2a4b9b3a963b842a75287a2b6b5a6ba86a786a5867586b8768276
private theorem box30654_7_gram31_checked : box30654_7_gram31.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box30654_7_gram31_run (by decide +kernel)

private def box30654_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram30_right.bind (run row30654Orientation.signs 24 0x3210317571a421a471a2a152213032b53175a165715454a2a4b9b3a953b85287a2b6b5a6ba86a786a586758673868276))).map Grid.toRows)
private def box30654_7_gram32_run0 : Option (Grid 12) := box30654_7_gram32_run0Rows.map Grid.ofRows
private theorem box30654_7_gram32_run0_eq : (box30654_7_gram30_right.bind (run row30654Orientation.signs 24 0x3210317571a421a471a2a152213032b53175a165715454a2a4b9b3a953b85287a2b6b5a6ba86a786a586758673868276)) = box30654_7_gram32_run0 := by decide +kernel

private theorem box30654_7_gram32_run : box30654_7_gram30_right.bind (run row30654Orientation.signs 24 0x3210317571a421a471a2a152213032b53175a165715454a2a4b9b3a953b85287a2b6b5a6ba86a786a586758673868276) = box30654_7_gram32_run0 :=
  box30654_7_gram32_run0_eq

def box30654_7_gram32 : Tree 12 := .close 24 0x3210317571a421a471a2a152213032b53175a165715454a2a4b9b3a953b85287a2b6b5a6ba86a786a586758673868276
private theorem box30654_7_gram32_checked : box30654_7_gram32.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box30654_7_gram32_run (by decide +kernel)

def box30654_7_gram30 : Tree 12 := .split 1 0x63b8 6 8 (-73345692731867) box30654_7_gram31 box30654_7_gram32
private theorem box30654_7_gram30_checked : box30654_7_gram30.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram29_left = true :=
  Tree.checkToFrom_split_eq box30654_7_gram30_run box30654_7_gram30_left_eq box30654_7_gram30_right_eq box30654_7_gram31_checked box30654_7_gram32_checked

private def box30654_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram29_right.bind (run row30654Orientation.signs 4 0x7082805353b88276))).map Grid.toRows)
private def box30654_7_gram33_run0 : Option (Grid 12) := box30654_7_gram33_run0Rows.map Grid.ofRows
private theorem box30654_7_gram33_run0_eq : (box30654_7_gram29_right.bind (run row30654Orientation.signs 4 0x7082805353b88276)) = box30654_7_gram33_run0 := by decide +kernel

private theorem box30654_7_gram33_run : box30654_7_gram29_right.bind (run row30654Orientation.signs 4 0x7082805353b88276) = box30654_7_gram33_run0 :=
  box30654_7_gram33_run0_eq

private def box30654_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram33_run0 0 0 6 7 (84945490789440) false).map Grid.toRows)
private def box30654_7_gram33_left : Option (Grid 12) := box30654_7_gram33_leftRows.map Grid.ofRows
private theorem box30654_7_gram33_left_eq : splitChild? row30654Orientation.signs box30654_7_gram33_run0 0 0 6 7 (84945490789440) false = box30654_7_gram33_left := by decide +kernel

private def box30654_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram33_run0 0 0 6 7 (84945490789440) true).map Grid.toRows)
private def box30654_7_gram33_right : Option (Grid 12) := box30654_7_gram33_rightRows.map Grid.ofRows
private theorem box30654_7_gram33_right_eq : splitChild? row30654Orientation.signs box30654_7_gram33_run0 0 0 6 7 (84945490789440) true = box30654_7_gram33_right := by decide +kernel

private def box30654_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram33_left.bind (run row30654Orientation.signs 23 0x80424051847680b350b354a2b082b072b052a4b9b3a942b764a742a75287a2b6b5a6a7867586ba76b876b2768276))).map Grid.toRows)
private def box30654_7_gram34_run0 : Option (Grid 12) := box30654_7_gram34_run0Rows.map Grid.ofRows
private theorem box30654_7_gram34_run0_eq : (box30654_7_gram33_left.bind (run row30654Orientation.signs 23 0x80424051847680b350b354a2b082b072b052a4b9b3a942b764a742a75287a2b6b5a6a7867586ba76b876b2768276)) = box30654_7_gram34_run0 := by decide +kernel

private theorem box30654_7_gram34_run : box30654_7_gram33_left.bind (run row30654Orientation.signs 23 0x80424051847680b350b354a2b082b072b052a4b9b3a942b764a742a75287a2b6b5a6a7867586ba76b876b2768276) = box30654_7_gram34_run0 :=
  box30654_7_gram34_run0_eq

def box30654_7_gram34 : Tree 12 := .close 23 0x80424051847680b350b354a2b082b072b052a4b9b3a942b764a742a75287a2b6b5a6a7867586ba76b876b2768276
private theorem box30654_7_gram34_checked : box30654_7_gram34.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram33_left = true :=
  Tree.checkToFrom_close_eq box30654_7_gram34_run (by decide +kernel)

private def box30654_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram33_right.bind (run row30654Orientation.signs 21 0x8042405154a6847680b350b3b082b072b052a4b9b3a964b742b764a742a75287b5a6a7867586b2768276))).map Grid.toRows)
private def box30654_7_gram35_run0 : Option (Grid 12) := box30654_7_gram35_run0Rows.map Grid.ofRows
private theorem box30654_7_gram35_run0_eq : (box30654_7_gram33_right.bind (run row30654Orientation.signs 21 0x8042405154a6847680b350b3b082b072b052a4b9b3a964b742b764a742a75287b5a6a7867586b2768276)) = box30654_7_gram35_run0 := by decide +kernel

private theorem box30654_7_gram35_run : box30654_7_gram33_right.bind (run row30654Orientation.signs 21 0x8042405154a6847680b350b3b082b072b052a4b9b3a964b742b764a742a75287b5a6a7867586b2768276) = box30654_7_gram35_run0 :=
  box30654_7_gram35_run0_eq

def box30654_7_gram35 : Tree 12 := .close 21 0x8042405154a6847680b350b3b082b072b052a4b9b3a964b742b764a742a75287b5a6a7867586b2768276
private theorem box30654_7_gram35_checked : box30654_7_gram35.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram33_right = true :=
  Tree.checkToFrom_close_eq box30654_7_gram35_run (by decide +kernel)

def box30654_7_gram33 : Tree 12 := .split 4 0x7082805353b88276 6 7 (84945490789440) box30654_7_gram34 box30654_7_gram35
private theorem box30654_7_gram33_checked : box30654_7_gram33.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram29_right = true :=
  Tree.checkToFrom_split_eq box30654_7_gram33_run box30654_7_gram33_left_eq box30654_7_gram33_right_eq box30654_7_gram34_checked box30654_7_gram35_checked

def box30654_7_gram29 : Tree 12 := .split 4 0xa3b682b6ba86b876 6 7 (79145591760653) box30654_7_gram30 box30654_7_gram33
private theorem box30654_7_gram29_checked : box30654_7_gram29.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram23_right = true :=
  Tree.checkToFrom_split_eq box30654_7_gram29_run box30654_7_gram29_left_eq box30654_7_gram29_right_eq box30654_7_gram30_checked box30654_7_gram33_checked

def box30654_7_gram23 : Tree 12 := .split 3 0x63a875a6a586 6 8 (-79145591760654) box30654_7_gram24 box30654_7_gram29
private theorem box30654_7_gram23_checked : box30654_7_gram23.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box30654_7_gram23_run box30654_7_gram23_left_eq box30654_7_gram23_right_eq box30654_7_gram24_checked box30654_7_gram29_checked

def box30654_7_gram15 : Tree 12 := .split 4 0xba72b46264b7b276 6 8 (-90745389818229) box30654_7_gram16 box30654_7_gram23
private theorem box30654_7_gram15_checked : box30654_7_gram15.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box30654_7_gram15_run box30654_7_gram15_left_eq box30654_7_gram15_right_eq box30654_7_gram16_checked box30654_7_gram23_checked

private def box30654_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram14_right.bind (run row30654Orientation.signs 9 0xba4264b742b7ba72b46264b796a764a7b276))).map Grid.toRows)
private def box30654_7_gram36_run0 : Option (Grid 12) := box30654_7_gram36_run0Rows.map Grid.ofRows
private theorem box30654_7_gram36_run0_eq : (box30654_7_gram14_right.bind (run row30654Orientation.signs 9 0xba4264b742b7ba72b46264b796a764a7b276)) = box30654_7_gram36_run0 := by decide +kernel

private theorem box30654_7_gram36_run : box30654_7_gram14_right.bind (run row30654Orientation.signs 9 0xba4264b742b7ba72b46264b796a764a7b276) = box30654_7_gram36_run0 :=
  box30654_7_gram36_run0_eq

private def box30654_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram36_run0 0 0 6 8 (-90745389818229) false).map Grid.toRows)
private def box30654_7_gram36_left : Option (Grid 12) := box30654_7_gram36_leftRows.map Grid.ofRows
private theorem box30654_7_gram36_left_eq : splitChild? row30654Orientation.signs box30654_7_gram36_run0 0 0 6 8 (-90745389818229) false = box30654_7_gram36_left := by decide +kernel

private def box30654_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram36_run0 0 0 6 8 (-90745389818229) true).map Grid.toRows)
private def box30654_7_gram36_right : Option (Grid 12) := box30654_7_gram36_rightRows.map Grid.ofRows
private theorem box30654_7_gram36_right_eq : splitChild? row30654Orientation.signs box30654_7_gram36_run0 0 0 6 8 (-90745389818229) true = box30654_7_gram36_right := by decide +kernel

private def box30654_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram36_left.bind (run row30654Orientation.signs 5 0x63a8a36563b863a8a586))).map Grid.toRows)
private def box30654_7_gram37_run0 : Option (Grid 12) := box30654_7_gram37_run0Rows.map Grid.ofRows
private theorem box30654_7_gram37_run0_eq : (box30654_7_gram36_left.bind (run row30654Orientation.signs 5 0x63a8a36563b863a8a586)) = box30654_7_gram37_run0 := by decide +kernel

private theorem box30654_7_gram37_run : box30654_7_gram36_left.bind (run row30654Orientation.signs 5 0x63a8a36563b863a8a586) = box30654_7_gram37_run0 :=
  box30654_7_gram37_run0_eq

private def box30654_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram37_run0 0 0 6 7 (102345187875803) false).map Grid.toRows)
private def box30654_7_gram37_left : Option (Grid 12) := box30654_7_gram37_leftRows.map Grid.ofRows
private theorem box30654_7_gram37_left_eq : splitChild? row30654Orientation.signs box30654_7_gram37_run0 0 0 6 7 (102345187875803) false = box30654_7_gram37_left := by decide +kernel

private def box30654_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram37_run0 0 0 6 7 (102345187875803) true).map Grid.toRows)
private def box30654_7_gram37_right : Option (Grid 12) := box30654_7_gram37_rightRows.map Grid.ofRows
private theorem box30654_7_gram37_right_eq : splitChild? row30654Orientation.signs box30654_7_gram37_run0 0 0 6 7 (102345187875803) true = box30654_7_gram37_right := by decide +kernel

private def box30654_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram37_left.bind (run row30654Orientation.signs 9 0x64a7a764a4b9b3a964b742b7a2b6ba76b276))).map Grid.toRows)
private def box30654_7_gram38_run0 : Option (Grid 12) := box30654_7_gram38_run0Rows.map Grid.ofRows
private theorem box30654_7_gram38_run0_eq : (box30654_7_gram37_left.bind (run row30654Orientation.signs 9 0x64a7a764a4b9b3a964b742b7a2b6ba76b276)) = box30654_7_gram38_run0 := by decide +kernel

private theorem box30654_7_gram38_run : box30654_7_gram37_left.bind (run row30654Orientation.signs 9 0x64a7a764a4b9b3a964b742b7a2b6ba76b276) = box30654_7_gram38_run0 :=
  box30654_7_gram38_run0_eq

private def box30654_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram38_run0 0 0 6 8 (-102345187875804) false).map Grid.toRows)
private def box30654_7_gram38_left : Option (Grid 12) := box30654_7_gram38_leftRows.map Grid.ofRows
private theorem box30654_7_gram38_left_eq : splitChild? row30654Orientation.signs box30654_7_gram38_run0 0 0 6 8 (-102345187875804) false = box30654_7_gram38_left := by decide +kernel

private def box30654_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram38_run0 0 0 6 8 (-102345187875804) true).map Grid.toRows)
private def box30654_7_gram38_right : Option (Grid 12) := box30654_7_gram38_rightRows.map Grid.ofRows
private theorem box30654_7_gram38_right_eq : splitChild? row30654Orientation.signs box30654_7_gram38_run0 0 0 6 8 (-102345187875804) true = box30654_7_gram38_right := by decide +kernel

private def box30654_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram38_left.bind (run row30654Orientation.signs 27 0x432121303120438732b6738631b5b19421848154b46384639143b3a963b853b863a853a84387b5a654a6ba86a586738684768276b863))).map Grid.toRows)
private def box30654_7_gram39_run0 : Option (Grid 12) := box30654_7_gram39_run0Rows.map Grid.ofRows
private theorem box30654_7_gram39_run0_eq : (box30654_7_gram38_left.bind (run row30654Orientation.signs 27 0x432121303120438732b6738631b5b19421848154b46384639143b3a963b853b863a853a84387b5a654a6ba86a586738684768276b863)) = box30654_7_gram39_run0 := by decide +kernel

private theorem box30654_7_gram39_run : box30654_7_gram38_left.bind (run row30654Orientation.signs 27 0x432121303120438732b6738631b5b19421848154b46384639143b3a963b853b863a853a84387b5a654a6ba86a586738684768276b863) = box30654_7_gram39_run0 :=
  box30654_7_gram39_run0_eq

def box30654_7_gram39 : Tree 12 := .close 27 0x432121303120438732b6738631b5b19421848154b46384639143b3a963b853b863a853a84387b5a654a6ba86a586738684768276b863
private theorem box30654_7_gram39_checked : box30654_7_gram39.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram38_left = true :=
  Tree.checkToFrom_close_eq box30654_7_gram39_run (by decide +kernel)

private def box30654_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram38_right.bind (run row30654Orientation.signs 25 0x532121303120321032b6317571a421a463b853b85276a175a16573647154b86363a853a8438775a654a6a586758673868476))).map Grid.toRows)
private def box30654_7_gram40_run0 : Option (Grid 12) := box30654_7_gram40_run0Rows.map Grid.ofRows
private theorem box30654_7_gram40_run0_eq : (box30654_7_gram38_right.bind (run row30654Orientation.signs 25 0x532121303120321032b6317571a421a463b853b85276a175a16573647154b86363a853a8438775a654a6a586758673868476)) = box30654_7_gram40_run0 := by decide +kernel

private theorem box30654_7_gram40_run : box30654_7_gram38_right.bind (run row30654Orientation.signs 25 0x532121303120321032b6317571a421a463b853b85276a175a16573647154b86363a853a8438775a654a6a586758673868476) = box30654_7_gram40_run0 :=
  box30654_7_gram40_run0_eq

def box30654_7_gram40 : Tree 12 := .close 25 0x532121303120321032b6317571a421a463b853b85276a175a16573647154b86363a853a8438775a654a6a586758673868476
private theorem box30654_7_gram40_checked : box30654_7_gram40.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram38_right = true :=
  Tree.checkToFrom_close_eq box30654_7_gram40_run (by decide +kernel)

def box30654_7_gram38 : Tree 12 := .split 9 0x64a7a764a4b9b3a964b742b7a2b6ba76b276 6 8 (-102345187875804) box30654_7_gram39 box30654_7_gram40
private theorem box30654_7_gram38_checked : box30654_7_gram38.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram37_left = true :=
  Tree.checkToFrom_split_eq box30654_7_gram38_run box30654_7_gram38_left_eq box30654_7_gram38_right_eq box30654_7_gram39_checked box30654_7_gram40_checked

private def box30654_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram37_right.bind (run row30654Orientation.signs 32 0x321031b532a421a4b143b462312043878476a175a16532a4b174a764a36471545463614321303120a4b9b3a964b742b764a74387a2b632b6b5a675867386ba76b4768476b276))).map Grid.toRows)
private def box30654_7_gram41_run0 : Option (Grid 12) := box30654_7_gram41_run0Rows.map Grid.ofRows
private theorem box30654_7_gram41_run0_eq : (box30654_7_gram37_right.bind (run row30654Orientation.signs 32 0x321031b532a421a4b143b462312043878476a175a16532a4b174a764a36471545463614321303120a4b9b3a964b742b764a74387a2b632b6b5a675867386ba76b4768476b276)) = box30654_7_gram41_run0 := by decide +kernel

private def box30654_7_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram41_run0.bind (run row30654Orientation.signs 3 0x321031b532a4))).map Grid.toRows)
private def box30654_7_gram41_run32 : Option (Grid 12) := box30654_7_gram41_run32Rows.map Grid.ofRows
private theorem box30654_7_gram41_run32_eq : (box30654_7_gram41_run0.bind (run row30654Orientation.signs 3 0x321031b532a4)) = box30654_7_gram41_run32 := by decide +kernel

private theorem box30654_7_gram41_run : box30654_7_gram37_right.bind (run row30654Orientation.signs 35 0x321031b532a421a4b143b462312043878476a175a16532a4b174a764a36471545463614321303120a4b9b3a964b742b764a74387a2b632b6b5a675867386ba76b4768476b276) = box30654_7_gram41_run32 :=
  run_from_eq row30654Orientation.signs 32 3 0x321031b532a421a4b143b462312043878476a175a16532a4b174a764a36471545463614321303120a4b9b3a964b742b764a74387a2b632b6b5a675867386ba76b4768476b276 box30654_7_gram41_run0_eq (box30654_7_gram41_run32_eq)

def box30654_7_gram41 : Tree 12 := .close 35 0x321031b532a421a4b143b462312043878476a175a16532a4b174a764a36471545463614321303120a4b9b3a964b742b764a74387a2b632b6b5a675867386ba76b4768476b276
private theorem box30654_7_gram41_checked : box30654_7_gram41.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram37_right = true :=
  Tree.checkToFrom_close_eq box30654_7_gram41_run (by decide +kernel)

def box30654_7_gram37 : Tree 12 := .split 5 0x63a8a36563b863a8a586 6 7 (102345187875803) box30654_7_gram38 box30654_7_gram41
private theorem box30654_7_gram37_checked : box30654_7_gram37.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram36_left = true :=
  Tree.checkToFrom_split_eq box30654_7_gram37_run box30654_7_gram37_left_eq box30654_7_gram37_right_eq box30654_7_gram38_checked box30654_7_gram41_checked

private def box30654_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram36_right.bind (run row30654Orientation.signs 5 0x63a8a365a16563a8a586))).map Grid.toRows)
private def box30654_7_gram42_run0 : Option (Grid 12) := box30654_7_gram42_run0Rows.map Grid.ofRows
private theorem box30654_7_gram42_run0_eq : (box30654_7_gram36_right.bind (run row30654Orientation.signs 5 0x63a8a365a16563a8a586)) = box30654_7_gram42_run0 := by decide +kernel

private theorem box30654_7_gram42_run : box30654_7_gram36_right.bind (run row30654Orientation.signs 5 0x63a8a365a16563a8a586) = box30654_7_gram42_run0 :=
  box30654_7_gram42_run0_eq

private def box30654_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram42_run0 0 0 6 7 (102345187875803) false).map Grid.toRows)
private def box30654_7_gram42_left : Option (Grid 12) := box30654_7_gram42_leftRows.map Grid.ofRows
private theorem box30654_7_gram42_left_eq : splitChild? row30654Orientation.signs box30654_7_gram42_run0 0 0 6 7 (102345187875803) false = box30654_7_gram42_left := by decide +kernel

private def box30654_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram42_run0 0 0 6 7 (102345187875803) true).map Grid.toRows)
private def box30654_7_gram42_right : Option (Grid 12) := box30654_7_gram42_rightRows.map Grid.ofRows
private theorem box30654_7_gram42_right_eq : splitChild? row30654Orientation.signs box30654_7_gram42_run0 0 0 6 7 (102345187875803) true = box30654_7_gram42_right := by decide +kernel

private def box30654_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram42_left.bind (run row30654Orientation.signs 10 0xa4b9b3a964b742b7a2b682b6ba86ba76b876b276))).map Grid.toRows)
private def box30654_7_gram43_run0 : Option (Grid 12) := box30654_7_gram43_run0Rows.map Grid.ofRows
private theorem box30654_7_gram43_run0_eq : (box30654_7_gram42_left.bind (run row30654Orientation.signs 10 0xa4b9b3a964b742b7a2b682b6ba86ba76b876b276)) = box30654_7_gram43_run0 := by decide +kernel

private theorem box30654_7_gram43_run : box30654_7_gram42_left.bind (run row30654Orientation.signs 10 0xa4b9b3a964b742b7a2b682b6ba86ba76b876b276) = box30654_7_gram43_run0 :=
  box30654_7_gram43_run0_eq

private def box30654_7_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram43_run0 0 0 6 8 (-79145591760654) false).map Grid.toRows)
private def box30654_7_gram43_left : Option (Grid 12) := box30654_7_gram43_leftRows.map Grid.ofRows
private theorem box30654_7_gram43_left_eq : splitChild? row30654Orientation.signs box30654_7_gram43_run0 0 0 6 8 (-79145591760654) false = box30654_7_gram43_left := by decide +kernel

private def box30654_7_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram43_run0 0 0 6 8 (-79145591760654) true).map Grid.toRows)
private def box30654_7_gram43_right : Option (Grid 12) := box30654_7_gram43_rightRows.map Grid.ofRows
private theorem box30654_7_gram43_right_eq : splitChild? row30654Orientation.signs box30654_7_gram43_run0 0 0 6 8 (-79145591760654) true = box30654_7_gram43_right := by decide +kernel

private def box30654_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram43_left.bind (run row30654Orientation.signs 27 0x5231213031203210317571a421a432b675867386a175a1657364715463b853b863a853a842a775a654a6a786a58675865286b8768276))).map Grid.toRows)
private def box30654_7_gram44_run0 : Option (Grid 12) := box30654_7_gram44_run0Rows.map Grid.ofRows
private theorem box30654_7_gram44_run0_eq : (box30654_7_gram43_left.bind (run row30654Orientation.signs 27 0x5231213031203210317571a421a432b675867386a175a1657364715463b853b863a853a842a775a654a6a786a58675865286b8768276)) = box30654_7_gram44_run0 := by decide +kernel

private theorem box30654_7_gram44_run : box30654_7_gram43_left.bind (run row30654Orientation.signs 27 0x5231213031203210317571a421a432b675867386a175a1657364715463b853b863a853a842a775a654a6a786a58675865286b8768276) = box30654_7_gram44_run0 :=
  box30654_7_gram44_run0_eq

def box30654_7_gram44 : Tree 12 := .close 27 0x5231213031203210317571a421a432b675867386a175a1657364715463b853b863a853a842a775a654a6a786a58675865286b8768276
private theorem box30654_7_gram44_checked : box30654_7_gram44.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram43_left = true :=
  Tree.checkToFrom_close_eq box30654_7_gram44_run (by decide +kernel)

private def box30654_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram43_right.bind (run row30654Orientation.signs 25 0x73515341753131203210317571a421a432b67586738643868476a175a165715463b853b863a875a654a6a786a5867586b876))).map Grid.toRows)
private def box30654_7_gram45_run0 : Option (Grid 12) := box30654_7_gram45_run0Rows.map Grid.ofRows
private theorem box30654_7_gram45_run0_eq : (box30654_7_gram43_right.bind (run row30654Orientation.signs 25 0x73515341753131203210317571a421a432b67586738643868476a175a165715463b853b863a875a654a6a786a5867586b876)) = box30654_7_gram45_run0 := by decide +kernel

private theorem box30654_7_gram45_run : box30654_7_gram43_right.bind (run row30654Orientation.signs 25 0x73515341753131203210317571a421a432b67586738643868476a175a165715463b853b863a875a654a6a786a5867586b876) = box30654_7_gram45_run0 :=
  box30654_7_gram45_run0_eq

def box30654_7_gram45 : Tree 12 := .close 25 0x73515341753131203210317571a421a432b67586738643868476a175a165715463b853b863a875a654a6a786a5867586b876
private theorem box30654_7_gram45_checked : box30654_7_gram45.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram43_right = true :=
  Tree.checkToFrom_close_eq box30654_7_gram45_run (by decide +kernel)

def box30654_7_gram43 : Tree 12 := .split 10 0xa4b9b3a964b742b7a2b682b6ba86ba76b876b276 6 8 (-79145591760654) box30654_7_gram44 box30654_7_gram45
private theorem box30654_7_gram43_checked : box30654_7_gram43.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram42_left = true :=
  Tree.checkToFrom_split_eq box30654_7_gram43_run box30654_7_gram43_left_eq box30654_7_gram43_right_eq box30654_7_gram44_checked box30654_7_gram45_checked

private def box30654_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram42_right.bind (run row30654Orientation.signs 32 0x4321213031203210438631b521a4b19491a2b462213032a964a792a742a792b631b5a175b194a1749174a76497647154a492b46296b796a764a742a797b692b675a654a6a7649764a49296b764a742a797b692b6a49296b796a742a797b692b6a7649764a49296b796a764a742a797b692b6a7649764a49296b796a797b692b6976496b796a764a742a797b6976496b796a7847697b4a7649764a4b9b3a964b742b796a7a2b6b5a67586ba76b476b276a7649764))).map Grid.toRows)
private def box30654_7_gram46_run0 : Option (Grid 12) := box30654_7_gram46_run0Rows.map Grid.ofRows
private theorem box30654_7_gram46_run0_eq : (box30654_7_gram42_right.bind (run row30654Orientation.signs 32 0x4321213031203210438631b521a4b19491a2b462213032a964a792a742a792b631b5a175b194a1749174a76497647154a492b46296b796a764a742a797b692b675a654a6a7649764a49296b764a742a797b692b6a49296b796a742a797b692b6a7649764a49296b796a764a742a797b692b6a7649764a49296b796a797b692b6976496b796a764a742a797b6976496b796a7847697b4a7649764a4b9b3a964b742b796a7a2b6b5a67586ba76b476b276a7649764)) = box30654_7_gram46_run0 := by decide +kernel

private def box30654_7_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram46_run0.bind (run row30654Orientation.signs 32 0x4321213031203210438631b521a4b19491a2b462213032a964a792a742a792b631b5a175b194a1749174a76497647154a492b46296b796a764a742a797b692b675a654a6a7649764a49296b764a742a797b692b6a49296b796a742a797b692b6a7649764a49296b796a764a742a797b692b6a764))).map Grid.toRows)
private def box30654_7_gram46_run32 : Option (Grid 12) := box30654_7_gram46_run32Rows.map Grid.ofRows
private theorem box30654_7_gram46_run32_eq : (box30654_7_gram46_run0.bind (run row30654Orientation.signs 32 0x4321213031203210438631b521a4b19491a2b462213032a964a792a742a792b631b5a175b194a1749174a76497647154a492b46296b796a764a742a797b692b675a654a6a7649764a49296b764a742a797b692b6a49296b796a742a797b692b6a7649764a49296b796a764a742a797b692b6a764)) = box30654_7_gram46_run32 := by decide +kernel

private def box30654_7_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram46_run32.bind (run row30654Orientation.signs 26 0x4321213031203210438631b521a4b19491a2b462213032a964a792a742a792b631b5a175b194a1749174a76497647154a492b462))).map Grid.toRows)
private def box30654_7_gram46_run64 : Option (Grid 12) := box30654_7_gram46_run64Rows.map Grid.ofRows
private theorem box30654_7_gram46_run64_eq : (box30654_7_gram46_run32.bind (run row30654Orientation.signs 26 0x4321213031203210438631b521a4b19491a2b462213032a964a792a742a792b631b5a175b194a1749174a76497647154a492b462)) = box30654_7_gram46_run64 := by decide +kernel

private theorem box30654_7_gram46_run : box30654_7_gram42_right.bind (run row30654Orientation.signs 90 0x4321213031203210438631b521a4b19491a2b462213032a964a792a742a792b631b5a175b194a1749174a76497647154a492b46296b796a764a742a797b692b675a654a6a7649764a49296b764a742a797b692b6a49296b796a742a797b692b6a7649764a49296b796a764a742a797b692b6a7649764a49296b796a797b692b6976496b796a764a742a797b6976496b796a7847697b4a7649764a4b9b3a964b742b796a7a2b6b5a67586ba76b476b276a7649764) = box30654_7_gram46_run64 :=
  run_from_eq row30654Orientation.signs 32 58 0x4321213031203210438631b521a4b19491a2b462213032a964a792a742a792b631b5a175b194a1749174a76497647154a492b46296b796a764a742a797b692b675a654a6a7649764a49296b764a742a797b692b6a49296b796a742a797b692b6a7649764a49296b796a764a742a797b692b6a7649764a49296b796a797b692b6976496b796a764a742a797b6976496b796a7847697b4a7649764a4b9b3a964b742b796a7a2b6b5a67586ba76b476b276a7649764 box30654_7_gram46_run0_eq (run_from_eq row30654Orientation.signs 32 26 0x4321213031203210438631b521a4b19491a2b462213032a964a792a742a792b631b5a175b194a1749174a76497647154a492b46296b796a764a742a797b692b675a654a6a7649764a49296b764a742a797b692b6a49296b796a742a797b692b6a7649764a49296b796a764a742a797b692b6a764 box30654_7_gram46_run32_eq (box30654_7_gram46_run64_eq))

def box30654_7_gram46 : Tree 12 := .close 90 0x4321213031203210438631b521a4b19491a2b462213032a964a792a742a792b631b5a175b194a1749174a76497647154a492b46296b796a764a742a797b692b675a654a6a7649764a49296b764a742a797b692b6a49296b796a742a797b692b6a7649764a49296b796a764a742a797b692b6a7649764a49296b796a797b692b6976496b796a764a742a797b6976496b796a7847697b4a7649764a4b9b3a964b742b796a7a2b6b5a67586ba76b476b276a7649764
private theorem box30654_7_gram46_checked : box30654_7_gram46.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram42_right = true :=
  Tree.checkToFrom_close_eq box30654_7_gram46_run (by decide +kernel)

def box30654_7_gram42 : Tree 12 := .split 5 0x63a8a365a16563a8a586 6 7 (102345187875803) box30654_7_gram43 box30654_7_gram46
private theorem box30654_7_gram42_checked : box30654_7_gram42.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram36_right = true :=
  Tree.checkToFrom_split_eq box30654_7_gram42_run box30654_7_gram42_left_eq box30654_7_gram42_right_eq box30654_7_gram43_checked box30654_7_gram46_checked

def box30654_7_gram36 : Tree 12 := .split 9 0xba4264b742b7ba72b46264b796a764a7b276 6 8 (-90745389818229) box30654_7_gram37 box30654_7_gram42
private theorem box30654_7_gram36_checked : box30654_7_gram36.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram14_right = true :=
  Tree.checkToFrom_split_eq box30654_7_gram36_run box30654_7_gram36_left_eq box30654_7_gram36_right_eq box30654_7_gram37_checked box30654_7_gram42_checked

def box30654_7_gram14 : Tree 12 := .split 1 0x63b8 6 7 (90745389818228) box30654_7_gram15 box30654_7_gram36
private theorem box30654_7_gram14_checked : box30654_7_gram14.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box30654_7_gram14_run box30654_7_gram14_left_eq box30654_7_gram14_right_eq box30654_7_gram15_checked box30654_7_gram36_checked

private def box30654_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram13_right.bind (run row30654Orientation.signs 19 0xa58686a5a58686a5a58686a5a58686a5a365a58686a563b864b782b6a58686a5ba85a5866385))).map Grid.toRows)
private def box30654_7_gram47_run0 : Option (Grid 12) := box30654_7_gram47_run0Rows.map Grid.ofRows
private theorem box30654_7_gram47_run0_eq : (box30654_7_gram13_right.bind (run row30654Orientation.signs 19 0xa58686a5a58686a5a58686a5a58686a5a365a58686a563b864b782b6a58686a5ba85a5866385)) = box30654_7_gram47_run0 := by decide +kernel

private theorem box30654_7_gram47_run : box30654_7_gram13_right.bind (run row30654Orientation.signs 19 0xa58686a5a58686a5a58686a5a58686a5a365a58686a563b864b782b6a58686a5ba85a5866385) = box30654_7_gram47_run0 :=
  box30654_7_gram47_run0_eq

private def box30654_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram47_run0 0 0 6 7 (90745389818228) false).map Grid.toRows)
private def box30654_7_gram47_left : Option (Grid 12) := box30654_7_gram47_leftRows.map Grid.ofRows
private theorem box30654_7_gram47_left_eq : splitChild? row30654Orientation.signs box30654_7_gram47_run0 0 0 6 7 (90745389818228) false = box30654_7_gram47_left := by decide +kernel

private def box30654_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram47_run0 0 0 6 7 (90745389818228) true).map Grid.toRows)
private def box30654_7_gram47_right : Option (Grid 12) := box30654_7_gram47_rightRows.map Grid.ofRows
private theorem box30654_7_gram47_right_eq : splitChild? row30654Orientation.signs box30654_7_gram47_run0 0 0 6 7 (90745389818228) true = box30654_7_gram47_right := by decide +kernel

private def box30654_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram47_left.bind (run row30654Orientation.signs 32 0x54212130321054a732b5317571a421a4528775867386a175715454a2a4b9b3a963b853b842a7a2b6b5a675a6b4a6ba86a78675865286b876b276827686a5a165))).map Grid.toRows)
private def box30654_7_gram48_run0 : Option (Grid 12) := box30654_7_gram48_run0Rows.map Grid.ofRows
private theorem box30654_7_gram48_run0_eq : (box30654_7_gram47_left.bind (run row30654Orientation.signs 32 0x54212130321054a732b5317571a421a4528775867386a175715454a2a4b9b3a963b853b842a7a2b6b5a675a6b4a6ba86a78675865286b876b276827686a5a165)) = box30654_7_gram48_run0 := by decide +kernel

private theorem box30654_7_gram48_run : box30654_7_gram47_left.bind (run row30654Orientation.signs 32 0x54212130321054a732b5317571a421a4528775867386a175715454a2a4b9b3a963b853b842a7a2b6b5a675a6b4a6ba86a78675865286b876b276827686a5a165) = box30654_7_gram48_run0 :=
  box30654_7_gram48_run0_eq

def box30654_7_gram48 : Tree 12 := .close 32 0x54212130321054a732b5317571a421a4528775867386a175715454a2a4b9b3a963b853b842a7a2b6b5a675a6b4a6ba86a78675865286b876b276827686a5a165
private theorem box30654_7_gram48_checked : box30654_7_gram48.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram47_left = true :=
  Tree.checkToFrom_close_eq box30654_7_gram48_run (by decide +kernel)

private def box30654_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram47_right.bind (run row30654Orientation.signs 24 0x321032b6317571a421a475867386a175a165715454a2a4b9b3a963b842b7a2b675a6b4a6ba86a78675865286b2768276))).map Grid.toRows)
private def box30654_7_gram49_run0 : Option (Grid 12) := box30654_7_gram49_run0Rows.map Grid.ofRows
private theorem box30654_7_gram49_run0_eq : (box30654_7_gram47_right.bind (run row30654Orientation.signs 24 0x321032b6317571a421a475867386a175a165715454a2a4b9b3a963b842b7a2b675a6b4a6ba86a78675865286b2768276)) = box30654_7_gram49_run0 := by decide +kernel

private theorem box30654_7_gram49_run : box30654_7_gram47_right.bind (run row30654Orientation.signs 24 0x321032b6317571a421a475867386a175a165715454a2a4b9b3a963b842b7a2b675a6b4a6ba86a78675865286b2768276) = box30654_7_gram49_run0 :=
  box30654_7_gram49_run0_eq

def box30654_7_gram49 : Tree 12 := .close 24 0x321032b6317571a421a475867386a175a165715454a2a4b9b3a963b842b7a2b675a6b4a6ba86a78675865286b2768276
private theorem box30654_7_gram49_checked : box30654_7_gram49.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram47_right = true :=
  Tree.checkToFrom_close_eq box30654_7_gram49_run (by decide +kernel)

def box30654_7_gram47 : Tree 12 := .split 19 0xa58686a5a58686a5a58686a5a58686a5a365a58686a563b864b782b6a58686a5ba85a5866385 6 7 (90745389818228) box30654_7_gram48 box30654_7_gram49
private theorem box30654_7_gram47_checked : box30654_7_gram47.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box30654_7_gram47_run box30654_7_gram47_left_eq box30654_7_gram47_right_eq box30654_7_gram48_checked box30654_7_gram49_checked

def box30654_7_gram13 : Tree 12 := .split 2 0x64a7b276 6 8 (-67545793703079) box30654_7_gram14 box30654_7_gram47
theorem box30654_7_gram13_checked : box30654_7_gram13.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box30654_7_gram13_run box30654_7_gram13_left_eq box30654_7_gram13_right_eq box30654_7_gram14_checked box30654_7_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
