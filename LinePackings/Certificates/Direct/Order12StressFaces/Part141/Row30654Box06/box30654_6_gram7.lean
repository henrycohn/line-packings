module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box06.Bounds

/-! # Gram checks for row 30654 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30654_6_gram7_run : box30654_6_gram1_right.bind (run row30654Orientation.signs 0 0x0) = box30654_6_gram1_right :=
  run_from_zero row30654Orientation.signs 0 box30654_6_gram1_right

private def box30654_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram1_right 0 0 6 8 (-66641564686245) false).map Grid.toRows)
private def box30654_6_gram7_left : Option (Grid 12) := box30654_6_gram7_leftRows.map Grid.ofRows
private theorem box30654_6_gram7_left_eq : splitChild? row30654Orientation.signs box30654_6_gram1_right 0 0 6 8 (-66641564686245) false = box30654_6_gram7_left := by decide +kernel

private def box30654_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram1_right 0 0 6 8 (-66641564686245) true).map Grid.toRows)
private def box30654_6_gram7_right : Option (Grid 12) := box30654_6_gram7_rightRows.map Grid.ofRows
private theorem box30654_6_gram7_right_eq : splitChild? row30654Orientation.signs box30654_6_gram1_right 0 0 6 8 (-66641564686245) true = box30654_6_gram7_right := by decide +kernel

private def box30654_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram7_left.bind (run row30654Orientation.signs 2 0x63b8a586))).map Grid.toRows)
private def box30654_6_gram8_run0 : Option (Grid 12) := box30654_6_gram8_run0Rows.map Grid.ofRows
private theorem box30654_6_gram8_run0_eq : (box30654_6_gram7_left.bind (run row30654Orientation.signs 2 0x63b8a586)) = box30654_6_gram8_run0 := by decide +kernel

private theorem box30654_6_gram8_run : box30654_6_gram7_left.bind (run row30654Orientation.signs 2 0x63b8a586) = box30654_6_gram8_run0 :=
  box30654_6_gram8_run0_eq

private def box30654_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram8_run0 0 0 6 7 (66641564686244) false).map Grid.toRows)
private def box30654_6_gram8_left : Option (Grid 12) := box30654_6_gram8_leftRows.map Grid.ofRows
private theorem box30654_6_gram8_left_eq : splitChild? row30654Orientation.signs box30654_6_gram8_run0 0 0 6 7 (66641564686244) false = box30654_6_gram8_left := by decide +kernel

private def box30654_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram8_run0 0 0 6 7 (66641564686244) true).map Grid.toRows)
private def box30654_6_gram8_right : Option (Grid 12) := box30654_6_gram8_rightRows.map Grid.ofRows
private theorem box30654_6_gram8_right_eq : splitChild? row30654Orientation.signs box30654_6_gram8_run0 0 0 6 7 (66641564686244) true = box30654_6_gram8_right := by decide +kernel

private def box30654_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram8_left.bind (run row30654Orientation.signs 17 0xb27676b2b27676b2b27676b2b27676b2b46263a864a775a6b27676b2ba72b2766472))).map Grid.toRows)
private def box30654_6_gram9_run0 : Option (Grid 12) := box30654_6_gram9_run0Rows.map Grid.ofRows
private theorem box30654_6_gram9_run0_eq : (box30654_6_gram8_left.bind (run row30654Orientation.signs 17 0xb27676b2b27676b2b27676b2b27676b2b46263a864a775a6b27676b2ba72b2766472)) = box30654_6_gram9_run0 := by decide +kernel

private theorem box30654_6_gram9_run : box30654_6_gram8_left.bind (run row30654Orientation.signs 17 0xb27676b2b27676b2b27676b2b27676b2b46263a864a775a6b27676b2ba72b2766472) = box30654_6_gram9_run0 :=
  box30654_6_gram9_run0_eq

private def box30654_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram9_run0 0 0 6 8 (-89930292986378) false).map Grid.toRows)
private def box30654_6_gram9_left : Option (Grid 12) := box30654_6_gram9_leftRows.map Grid.ofRows
private theorem box30654_6_gram9_left_eq : splitChild? row30654Orientation.signs box30654_6_gram9_run0 0 0 6 8 (-89930292986378) false = box30654_6_gram9_left := by decide +kernel

private def box30654_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram9_run0 0 0 6 8 (-89930292986378) true).map Grid.toRows)
private def box30654_6_gram9_right : Option (Grid 12) := box30654_6_gram9_rightRows.map Grid.ofRows
private theorem box30654_6_gram9_right_eq : splitChild? row30654Orientation.signs box30654_6_gram9_run0 0 0 6 8 (-89930292986378) true = box30654_6_gram9_right := by decide +kernel

private def box30654_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram9_left.bind (run row30654Orientation.signs 25 0x8042405154a6847680b350b3b082b072803232b6827632b5b3a963b853b863a853a864a7a3b682b652b6b5a6a586ba76b876))).map Grid.toRows)
private def box30654_6_gram10_run0 : Option (Grid 12) := box30654_6_gram10_run0Rows.map Grid.ofRows
private theorem box30654_6_gram10_run0_eq : (box30654_6_gram9_left.bind (run row30654Orientation.signs 25 0x8042405154a6847680b350b3b082b072803232b6827632b5b3a963b853b863a853a864a7a3b682b652b6b5a6a586ba76b876)) = box30654_6_gram10_run0 := by decide +kernel

private theorem box30654_6_gram10_run : box30654_6_gram9_left.bind (run row30654Orientation.signs 25 0x8042405154a6847680b350b3b082b072803232b6827632b5b3a963b853b863a853a864a7a3b682b652b6b5a6a586ba76b876) = box30654_6_gram10_run0 :=
  box30654_6_gram10_run0_eq

def box30654_6_gram10 : Tree 12 := .close 25 0x8042405154a6847680b350b3b082b072803232b6827632b5b3a963b853b863a853a864a7a3b682b652b6b5a6a586ba76b876
private theorem box30654_6_gram10_checked : box30654_6_gram10.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box30654_6_gram10_run (by decide +kernel)

private def box30654_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram9_right.bind (run row30654Orientation.signs 32 0x80636043408280426042405163b864a7b87684764376827680b350b376b254a2b082b062803263b832b864a742a75287a2b67386ba76b276827632b5a4b9b3a953b863a85287a3b682b6b5a6a786a5867586ba76b87676b2))).map Grid.toRows)
private def box30654_6_gram11_run0 : Option (Grid 12) := box30654_6_gram11_run0Rows.map Grid.ofRows
private theorem box30654_6_gram11_run0_eq : (box30654_6_gram9_right.bind (run row30654Orientation.signs 32 0x80636043408280426042405163b864a7b87684764376827680b350b376b254a2b082b062803263b832b864a742a75287a2b67386ba76b276827632b5a4b9b3a953b863a85287a3b682b6b5a6a786a5867586ba76b87676b2)) = box30654_6_gram11_run0 := by decide +kernel

private def box30654_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram11_run0.bind (run row30654Orientation.signs 12 0x80636043408280426042405163b864a7b876847643768276))).map Grid.toRows)
private def box30654_6_gram11_run32 : Option (Grid 12) := box30654_6_gram11_run32Rows.map Grid.ofRows
private theorem box30654_6_gram11_run32_eq : (box30654_6_gram11_run0.bind (run row30654Orientation.signs 12 0x80636043408280426042405163b864a7b876847643768276)) = box30654_6_gram11_run32 := by decide +kernel

private theorem box30654_6_gram11_run : box30654_6_gram9_right.bind (run row30654Orientation.signs 44 0x80636043408280426042405163b864a7b87684764376827680b350b376b254a2b082b062803263b832b864a742a75287a2b67386ba76b276827632b5a4b9b3a953b863a85287a3b682b6b5a6a786a5867586ba76b87676b2) = box30654_6_gram11_run32 :=
  run_from_eq row30654Orientation.signs 32 12 0x80636043408280426042405163b864a7b87684764376827680b350b376b254a2b082b062803263b832b864a742a75287a2b67386ba76b276827632b5a4b9b3a953b863a85287a3b682b6b5a6a786a5867586ba76b87676b2 box30654_6_gram11_run0_eq (box30654_6_gram11_run32_eq)

def box30654_6_gram11 : Tree 12 := .close 44 0x80636043408280426042405163b864a7b87684764376827680b350b376b254a2b082b062803263b832b864a742a75287a2b67386ba76b276827632b5a4b9b3a953b863a85287a3b682b6b5a6a786a5867586ba76b87676b2
private theorem box30654_6_gram11_checked : box30654_6_gram11.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box30654_6_gram11_run (by decide +kernel)

def box30654_6_gram9 : Tree 12 := .split 17 0xb27676b2b27676b2b27676b2b27676b2b46263a864a775a6b27676b2ba72b2766472 6 8 (-89930292986378) box30654_6_gram10 box30654_6_gram11
private theorem box30654_6_gram9_checked : box30654_6_gram9.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box30654_6_gram9_run box30654_6_gram9_left_eq box30654_6_gram9_right_eq box30654_6_gram10_checked box30654_6_gram11_checked

private def box30654_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram8_right.bind (run row30654Orientation.signs 1 0x64a7))).map Grid.toRows)
private def box30654_6_gram12_run0 : Option (Grid 12) := box30654_6_gram12_run0Rows.map Grid.ofRows
private theorem box30654_6_gram12_run0_eq : (box30654_6_gram8_right.bind (run row30654Orientation.signs 1 0x64a7)) = box30654_6_gram12_run0 := by decide +kernel

private theorem box30654_6_gram12_run : box30654_6_gram8_right.bind (run row30654Orientation.signs 1 0x64a7) = box30654_6_gram12_run0 :=
  box30654_6_gram12_run0_eq

private def box30654_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram12_run0 0 0 6 7 (89930292986377) false).map Grid.toRows)
private def box30654_6_gram12_left : Option (Grid 12) := box30654_6_gram12_leftRows.map Grid.ofRows
private theorem box30654_6_gram12_left_eq : splitChild? row30654Orientation.signs box30654_6_gram12_run0 0 0 6 7 (89930292986377) false = box30654_6_gram12_left := by decide +kernel

private def box30654_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram12_run0 0 0 6 7 (89930292986377) true).map Grid.toRows)
private def box30654_6_gram12_right : Option (Grid 12) := box30654_6_gram12_rightRows.map Grid.ofRows
private theorem box30654_6_gram12_right_eq : splitChild? row30654Orientation.signs box30654_6_gram12_run0 0 0 6 7 (89930292986377) true = box30654_6_gram12_right := by decide +kernel

private def box30654_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram12_left.bind (run row30654Orientation.signs 3 0xba7264b7b276))).map Grid.toRows)
private def box30654_6_gram13_run0 : Option (Grid 12) := box30654_6_gram13_run0Rows.map Grid.ofRows
private theorem box30654_6_gram13_run0_eq : (box30654_6_gram12_left.bind (run row30654Orientation.signs 3 0xba7264b7b276)) = box30654_6_gram13_run0 := by decide +kernel

private theorem box30654_6_gram13_run : box30654_6_gram12_left.bind (run row30654Orientation.signs 3 0xba7264b7b276) = box30654_6_gram13_run0 :=
  box30654_6_gram13_run0_eq

private def box30654_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram13_run0 0 0 6 8 (-89930292986378) false).map Grid.toRows)
private def box30654_6_gram13_left : Option (Grid 12) := box30654_6_gram13_leftRows.map Grid.ofRows
private theorem box30654_6_gram13_left_eq : splitChild? row30654Orientation.signs box30654_6_gram13_run0 0 0 6 8 (-89930292986378) false = box30654_6_gram13_left := by decide +kernel

private def box30654_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram13_run0 0 0 6 8 (-89930292986378) true).map Grid.toRows)
private def box30654_6_gram13_right : Option (Grid 12) := box30654_6_gram13_rightRows.map Grid.ofRows
private theorem box30654_6_gram13_right_eq : splitChild? row30654Orientation.signs box30654_6_gram13_run0 0 0 6 8 (-89930292986378) true = box30654_6_gram13_right := by decide +kernel

private def box30654_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram13_left.bind (run row30654Orientation.signs 4 0xa36563b863a8a586))).map Grid.toRows)
private def box30654_6_gram14_run0 : Option (Grid 12) := box30654_6_gram14_run0Rows.map Grid.ofRows
private theorem box30654_6_gram14_run0_eq : (box30654_6_gram13_left.bind (run row30654Orientation.signs 4 0xa36563b863a8a586)) = box30654_6_gram14_run0 := by decide +kernel

private theorem box30654_6_gram14_run : box30654_6_gram13_left.bind (run row30654Orientation.signs 4 0xa36563b863a8a586) = box30654_6_gram14_run0 :=
  box30654_6_gram14_run0_eq

private def box30654_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram14_run0 0 0 6 7 (78285928836310) false).map Grid.toRows)
private def box30654_6_gram14_left : Option (Grid 12) := box30654_6_gram14_leftRows.map Grid.ofRows
private theorem box30654_6_gram14_left_eq : splitChild? row30654Orientation.signs box30654_6_gram14_run0 0 0 6 7 (78285928836310) false = box30654_6_gram14_left := by decide +kernel

private def box30654_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram14_run0 0 0 6 7 (78285928836310) true).map Grid.toRows)
private def box30654_6_gram14_right : Option (Grid 12) := box30654_6_gram14_rightRows.map Grid.ofRows
private theorem box30654_6_gram14_right_eq : splitChild? row30654Orientation.signs box30654_6_gram14_run0 0 0 6 7 (78285928836310) true = box30654_6_gram14_right := by decide +kernel

private def box30654_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram14_left.bind (run row30654Orientation.signs 7 0xa4b9b3a964b775a6b4a6ba76b276))).map Grid.toRows)
private def box30654_6_gram15_run0 : Option (Grid 12) := box30654_6_gram15_run0Rows.map Grid.ofRows
private theorem box30654_6_gram15_run0_eq : (box30654_6_gram14_left.bind (run row30654Orientation.signs 7 0xa4b9b3a964b775a6b4a6ba76b276)) = box30654_6_gram15_run0 := by decide +kernel

private theorem box30654_6_gram15_run : box30654_6_gram14_left.bind (run row30654Orientation.signs 7 0xa4b9b3a964b775a6b4a6ba76b276) = box30654_6_gram15_run0 :=
  box30654_6_gram15_run0_eq

private def box30654_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram15_run0 0 0 6 8 (-101574657136445) false).map Grid.toRows)
private def box30654_6_gram15_left : Option (Grid 12) := box30654_6_gram15_leftRows.map Grid.ofRows
private theorem box30654_6_gram15_left_eq : splitChild? row30654Orientation.signs box30654_6_gram15_run0 0 0 6 8 (-101574657136445) false = box30654_6_gram15_left := by decide +kernel

private def box30654_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram15_run0 0 0 6 8 (-101574657136445) true).map Grid.toRows)
private def box30654_6_gram15_right : Option (Grid 12) := box30654_6_gram15_rightRows.map Grid.ofRows
private theorem box30654_6_gram15_right_eq : splitChild? row30654Orientation.signs box30654_6_gram15_run0 0 0 6 8 (-101574657136445) true = box30654_6_gram15_right := by decide +kernel

private def box30654_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram15_left.bind (run row30654Orientation.signs 19 0x3210317571a421a473b632b6a175a165715463b853b863a853a8a2b675a654a6a786a5867586))).map Grid.toRows)
private def box30654_6_gram16_run0 : Option (Grid 12) := box30654_6_gram16_run0Rows.map Grid.ofRows
private theorem box30654_6_gram16_run0_eq : (box30654_6_gram15_left.bind (run row30654Orientation.signs 19 0x3210317571a421a473b632b6a175a165715463b853b863a853a8a2b675a654a6a786a5867586)) = box30654_6_gram16_run0 := by decide +kernel

private theorem box30654_6_gram16_run : box30654_6_gram15_left.bind (run row30654Orientation.signs 19 0x3210317571a421a473b632b6a175a165715463b853b863a853a8a2b675a654a6a786a5867586) = box30654_6_gram16_run0 :=
  box30654_6_gram16_run0_eq

def box30654_6_gram16 : Tree 12 := .close 19 0x3210317571a421a473b632b6a175a165715463b853b863a853a8a2b675a654a6a786a5867586
private theorem box30654_6_gram16_checked : box30654_6_gram16.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box30654_6_gram16_run (by decide +kernel)

private def box30654_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram15_right.bind (run row30654Orientation.signs 31 0xa0434082a04280424051437680b350b3a083b082b072703232b654a6a386738684768276805363b853b863a853a864a742a7a2b682b6b5a6a786a586b876))).map Grid.toRows)
private def box30654_6_gram17_run0 : Option (Grid 12) := box30654_6_gram17_run0Rows.map Grid.ofRows
private theorem box30654_6_gram17_run0_eq : (box30654_6_gram15_right.bind (run row30654Orientation.signs 31 0xa0434082a04280424051437680b350b3a083b082b072703232b654a6a386738684768276805363b853b863a853a864a742a7a2b682b6b5a6a786a586b876)) = box30654_6_gram17_run0 := by decide +kernel

private theorem box30654_6_gram17_run : box30654_6_gram15_right.bind (run row30654Orientation.signs 31 0xa0434082a04280424051437680b350b3a083b082b072703232b654a6a386738684768276805363b853b863a853a864a742a7a2b682b6b5a6a786a586b876) = box30654_6_gram17_run0 :=
  box30654_6_gram17_run0_eq

def box30654_6_gram17 : Tree 12 := .close 31 0xa0434082a04280424051437680b350b3a083b082b072703232b654a6a386738684768276805363b853b863a853a864a742a7a2b682b6b5a6a786a586b876
private theorem box30654_6_gram17_checked : box30654_6_gram17.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box30654_6_gram17_run (by decide +kernel)

def box30654_6_gram15 : Tree 12 := .split 7 0xa4b9b3a964b775a6b4a6ba76b276 6 8 (-101574657136445) box30654_6_gram16 box30654_6_gram17
private theorem box30654_6_gram15_checked : box30654_6_gram15.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram14_left = true :=
  Tree.checkToFrom_split_eq box30654_6_gram15_run box30654_6_gram15_left_eq box30654_6_gram15_right_eq box30654_6_gram16_checked box30654_6_gram17_checked

private def box30654_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram14_right.bind (run row30654Orientation.signs 5 0xa4b964b764a7b4a6ba76))).map Grid.toRows)
private def box30654_6_gram18_run0 : Option (Grid 12) := box30654_6_gram18_run0Rows.map Grid.ofRows
private theorem box30654_6_gram18_run0_eq : (box30654_6_gram14_right.bind (run row30654Orientation.signs 5 0xa4b964b764a7b4a6ba76)) = box30654_6_gram18_run0 := by decide +kernel

private theorem box30654_6_gram18_run : box30654_6_gram14_right.bind (run row30654Orientation.signs 5 0xa4b964b764a7b4a6ba76) = box30654_6_gram18_run0 :=
  box30654_6_gram18_run0_eq

private def box30654_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram18_run0 0 0 6 8 (-101574657136445) false).map Grid.toRows)
private def box30654_6_gram18_left : Option (Grid 12) := box30654_6_gram18_leftRows.map Grid.ofRows
private theorem box30654_6_gram18_left_eq : splitChild? row30654Orientation.signs box30654_6_gram18_run0 0 0 6 8 (-101574657136445) false = box30654_6_gram18_left := by decide +kernel

private def box30654_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram18_run0 0 0 6 8 (-101574657136445) true).map Grid.toRows)
private def box30654_6_gram18_right : Option (Grid 12) := box30654_6_gram18_rightRows.map Grid.ofRows
private theorem box30654_6_gram18_right_eq : splitChild? row30654Orientation.signs box30654_6_gram18_run0 0 0 6 8 (-101574657136445) true = box30654_6_gram18_right := by decide +kernel

private def box30654_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram18_left.bind (run row30654Orientation.signs 17 0x5431312032b6437621a463b87386a175a1657154b863b3a963a853a875a654a6a586))).map Grid.toRows)
private def box30654_6_gram19_run0 : Option (Grid 12) := box30654_6_gram19_run0Rows.map Grid.ofRows
private theorem box30654_6_gram19_run0_eq : (box30654_6_gram18_left.bind (run row30654Orientation.signs 17 0x5431312032b6437621a463b87386a175a1657154b863b3a963a853a875a654a6a586)) = box30654_6_gram19_run0 := by decide +kernel

private theorem box30654_6_gram19_run : box30654_6_gram18_left.bind (run row30654Orientation.signs 17 0x5431312032b6437621a463b87386a175a1657154b863b3a963a853a875a654a6a586) = box30654_6_gram19_run0 :=
  box30654_6_gram19_run0_eq

def box30654_6_gram19 : Tree 12 := .close 17 0x5431312032b6437621a463b87386a175a1657154b863b3a963a853a875a654a6a586
private theorem box30654_6_gram19_checked : box30654_6_gram19.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram18_left = true :=
  Tree.checkToFrom_close_eq box30654_6_gram19_run (by decide +kernel)

private def box30654_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram18_right.bind (run row30654Orientation.signs 25 0x53212130312032105276317571a421a432b675867386a175a1657154a4b9b3a963a853a8a2b675a654a6ba86a786a5867586))).map Grid.toRows)
private def box30654_6_gram20_run0 : Option (Grid 12) := box30654_6_gram20_run0Rows.map Grid.ofRows
private theorem box30654_6_gram20_run0_eq : (box30654_6_gram18_right.bind (run row30654Orientation.signs 25 0x53212130312032105276317571a421a432b675867386a175a1657154a4b9b3a963a853a8a2b675a654a6ba86a786a5867586)) = box30654_6_gram20_run0 := by decide +kernel

private theorem box30654_6_gram20_run : box30654_6_gram18_right.bind (run row30654Orientation.signs 25 0x53212130312032105276317571a421a432b675867386a175a1657154a4b9b3a963a853a8a2b675a654a6ba86a786a5867586) = box30654_6_gram20_run0 :=
  box30654_6_gram20_run0_eq

def box30654_6_gram20 : Tree 12 := .close 25 0x53212130312032105276317571a421a432b675867386a175a1657154a4b9b3a963a853a8a2b675a654a6ba86a786a5867586
private theorem box30654_6_gram20_checked : box30654_6_gram20.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box30654_6_gram20_run (by decide +kernel)

def box30654_6_gram18 : Tree 12 := .split 5 0xa4b964b764a7b4a6ba76 6 8 (-101574657136445) box30654_6_gram19 box30654_6_gram20
private theorem box30654_6_gram18_checked : box30654_6_gram18.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram14_right = true :=
  Tree.checkToFrom_split_eq box30654_6_gram18_run box30654_6_gram18_left_eq box30654_6_gram18_right_eq box30654_6_gram19_checked box30654_6_gram20_checked

def box30654_6_gram14 : Tree 12 := .split 4 0xa36563b863a8a586 6 7 (78285928836310) box30654_6_gram15 box30654_6_gram18
private theorem box30654_6_gram14_checked : box30654_6_gram14.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box30654_6_gram14_run box30654_6_gram14_left_eq box30654_6_gram14_right_eq box30654_6_gram15_checked box30654_6_gram18_checked

private def box30654_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram13_right.bind (run row30654Orientation.signs 3 0x63a882b6a586))).map Grid.toRows)
private def box30654_6_gram21_run0 : Option (Grid 12) := box30654_6_gram21_run0Rows.map Grid.ofRows
private theorem box30654_6_gram21_run0_eq : (box30654_6_gram13_right.bind (run row30654Orientation.signs 3 0x63a882b6a586)) = box30654_6_gram21_run0 := by decide +kernel

private theorem box30654_6_gram21_run : box30654_6_gram13_right.bind (run row30654Orientation.signs 3 0x63a882b6a586) = box30654_6_gram21_run0 :=
  box30654_6_gram21_run0_eq

private def box30654_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram21_run0 0 0 6 7 (78285928836310) false).map Grid.toRows)
private def box30654_6_gram21_left : Option (Grid 12) := box30654_6_gram21_leftRows.map Grid.ofRows
private theorem box30654_6_gram21_left_eq : splitChild? row30654Orientation.signs box30654_6_gram21_run0 0 0 6 7 (78285928836310) false = box30654_6_gram21_left := by decide +kernel

private def box30654_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram21_run0 0 0 6 7 (78285928836310) true).map Grid.toRows)
private def box30654_6_gram21_right : Option (Grid 12) := box30654_6_gram21_rightRows.map Grid.ofRows
private theorem box30654_6_gram21_right_eq : splitChild? row30654Orientation.signs box30654_6_gram21_run0 0 0 6 7 (78285928836310) true = box30654_6_gram21_right := by decide +kernel

private def box30654_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram21_left.bind (run row30654Orientation.signs 7 0xa4b9b3a9a3b675a6b4a6ba76b276))).map Grid.toRows)
private def box30654_6_gram22_run0 : Option (Grid 12) := box30654_6_gram22_run0Rows.map Grid.ofRows
private theorem box30654_6_gram22_run0_eq : (box30654_6_gram21_left.bind (run row30654Orientation.signs 7 0xa4b9b3a9a3b675a6b4a6ba76b276)) = box30654_6_gram22_run0 := by decide +kernel

private theorem box30654_6_gram22_run : box30654_6_gram21_left.bind (run row30654Orientation.signs 7 0xa4b9b3a9a3b675a6b4a6ba76b276) = box30654_6_gram22_run0 :=
  box30654_6_gram22_run0_eq

private def box30654_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram22_run0 0 0 6 8 (-78285928836312) false).map Grid.toRows)
private def box30654_6_gram22_left : Option (Grid 12) := box30654_6_gram22_leftRows.map Grid.ofRows
private theorem box30654_6_gram22_left_eq : splitChild? row30654Orientation.signs box30654_6_gram22_run0 0 0 6 8 (-78285928836312) false = box30654_6_gram22_left := by decide +kernel

private def box30654_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram22_run0 0 0 6 8 (-78285928836312) true).map Grid.toRows)
private def box30654_6_gram22_right : Option (Grid 12) := box30654_6_gram22_rightRows.map Grid.ofRows
private theorem box30654_6_gram22_right_eq : splitChild? row30654Orientation.signs box30654_6_gram22_run0 0 0 6 8 (-78285928836312) true = box30654_6_gram22_right := by decide +kernel

private def box30654_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram22_left.bind (run row30654Orientation.signs 32 0x4063408280426042405180b350b3b082b06280b36043405180b550b3b082b06243766073708273868476805363b853b863a853a864a754a7a786b586a5867586b8768276))).map Grid.toRows)
private def box30654_6_gram23_run0 : Option (Grid 12) := box30654_6_gram23_run0Rows.map Grid.ofRows
private theorem box30654_6_gram23_run0_eq : (box30654_6_gram22_left.bind (run row30654Orientation.signs 32 0x4063408280426042405180b350b3b082b06280b36043405180b550b3b082b06243766073708273868476805363b853b863a853a864a754a7a786b586a5867586b8768276)) = box30654_6_gram23_run0 := by decide +kernel

private def box30654_6_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram23_run0.bind (run row30654Orientation.signs 2 0x40634082))).map Grid.toRows)
private def box30654_6_gram23_run32 : Option (Grid 12) := box30654_6_gram23_run32Rows.map Grid.ofRows
private theorem box30654_6_gram23_run32_eq : (box30654_6_gram23_run0.bind (run row30654Orientation.signs 2 0x40634082)) = box30654_6_gram23_run32 := by decide +kernel

private theorem box30654_6_gram23_run : box30654_6_gram22_left.bind (run row30654Orientation.signs 34 0x4063408280426042405180b350b3b082b06280b36043405180b550b3b082b06243766073708273868476805363b853b863a853a864a754a7a786b586a5867586b8768276) = box30654_6_gram23_run32 :=
  run_from_eq row30654Orientation.signs 32 2 0x4063408280426042405180b350b3b082b06280b36043405180b550b3b082b06243766073708273868476805363b853b863a853a864a754a7a786b586a5867586b8768276 box30654_6_gram23_run0_eq (box30654_6_gram23_run32_eq)

def box30654_6_gram23 : Tree 12 := .close 34 0x4063408280426042405180b350b3b082b06280b36043405180b550b3b082b06243766073708273868476805363b853b863a853a864a754a7a786b586a5867586b8768276
private theorem box30654_6_gram23_checked : box30654_6_gram23.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram22_left = true :=
  Tree.checkToFrom_close_eq box30654_6_gram23_run (by decide +kernel)

private def box30654_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram22_right.bind (run row30654Orientation.signs 11 0xa175a16561848476817563b864a7a786a5867586b876))).map Grid.toRows)
private def box30654_6_gram24_run0 : Option (Grid 12) := box30654_6_gram24_run0Rows.map Grid.ofRows
private theorem box30654_6_gram24_run0_eq : (box30654_6_gram22_right.bind (run row30654Orientation.signs 11 0xa175a16561848476817563b864a7a786a5867586b876)) = box30654_6_gram24_run0 := by decide +kernel

private theorem box30654_6_gram24_run : box30654_6_gram22_right.bind (run row30654Orientation.signs 11 0xa175a16561848476817563b864a7a786a5867586b876) = box30654_6_gram24_run0 :=
  box30654_6_gram24_run0_eq

private def box30654_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram24_run0 0 0 6 8 (-72463746761279) false).map Grid.toRows)
private def box30654_6_gram24_left : Option (Grid 12) := box30654_6_gram24_leftRows.map Grid.ofRows
private theorem box30654_6_gram24_left_eq : splitChild? row30654Orientation.signs box30654_6_gram24_run0 0 0 6 8 (-72463746761279) false = box30654_6_gram24_left := by decide +kernel

private def box30654_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram24_run0 0 0 6 8 (-72463746761279) true).map Grid.toRows)
private def box30654_6_gram24_right : Option (Grid 12) := box30654_6_gram24_rightRows.map Grid.ofRows
private theorem box30654_6_gram24_right_eq : splitChild? row30654Orientation.signs box30654_6_gram24_run0 0 0 6 8 (-72463746761279) true = box30654_6_gram24_right := by decide +kernel

private def box30654_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram24_left.bind (run row30654Orientation.signs 25 0x71a5a17471a2a152a142213032b5317571a4715454a2a4b9b3a953b853a85287a2b6b5a6ba86a786a58675867386b8768276))).map Grid.toRows)
private def box30654_6_gram25_run0 : Option (Grid 12) := box30654_6_gram25_run0Rows.map Grid.ofRows
private theorem box30654_6_gram25_run0_eq : (box30654_6_gram24_left.bind (run row30654Orientation.signs 25 0x71a5a17471a2a152a142213032b5317571a4715454a2a4b9b3a953b853a85287a2b6b5a6ba86a786a58675867386b8768276)) = box30654_6_gram25_run0 := by decide +kernel

private theorem box30654_6_gram25_run : box30654_6_gram24_left.bind (run row30654Orientation.signs 25 0x71a5a17471a2a152a142213032b5317571a4715454a2a4b9b3a953b853a85287a2b6b5a6ba86a786a58675867386b8768276) = box30654_6_gram25_run0 :=
  box30654_6_gram25_run0_eq

def box30654_6_gram25 : Tree 12 := .close 25 0x71a5a17471a2a152a142213032b5317571a4715454a2a4b9b3a953b853a85287a2b6b5a6ba86a786a58675867386b8768276
private theorem box30654_6_gram25_checked : box30654_6_gram25.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box30654_6_gram25_run (by decide +kernel)

private def box30654_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram24_right.bind (run row30654Orientation.signs 23 0xa152a1425241213032b5317571a4715454a2a4b9b3a953b842a75287a2b6b5a6ba86a786a58675867386b8768276))).map Grid.toRows)
private def box30654_6_gram26_run0 : Option (Grid 12) := box30654_6_gram26_run0Rows.map Grid.ofRows
private theorem box30654_6_gram26_run0_eq : (box30654_6_gram24_right.bind (run row30654Orientation.signs 23 0xa152a1425241213032b5317571a4715454a2a4b9b3a953b842a75287a2b6b5a6ba86a786a58675867386b8768276)) = box30654_6_gram26_run0 := by decide +kernel

private theorem box30654_6_gram26_run : box30654_6_gram24_right.bind (run row30654Orientation.signs 23 0xa152a1425241213032b5317571a4715454a2a4b9b3a953b842a75287a2b6b5a6ba86a786a58675867386b8768276) = box30654_6_gram26_run0 :=
  box30654_6_gram26_run0_eq

def box30654_6_gram26 : Tree 12 := .close 23 0xa152a1425241213032b5317571a4715454a2a4b9b3a953b842a75287a2b6b5a6ba86a786a58675867386b8768276
private theorem box30654_6_gram26_checked : box30654_6_gram26.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box30654_6_gram26_run (by decide +kernel)

def box30654_6_gram24 : Tree 12 := .split 11 0xa175a16561848476817563b864a7a786a5867586b876 6 8 (-72463746761279) box30654_6_gram25 box30654_6_gram26
private theorem box30654_6_gram24_checked : box30654_6_gram24.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram22_right = true :=
  Tree.checkToFrom_split_eq box30654_6_gram24_run box30654_6_gram24_left_eq box30654_6_gram24_right_eq box30654_6_gram25_checked box30654_6_gram26_checked

def box30654_6_gram22 : Tree 12 := .split 7 0xa4b9b3a9a3b675a6b4a6ba76b276 6 8 (-78285928836312) box30654_6_gram23 box30654_6_gram24
private theorem box30654_6_gram22_checked : box30654_6_gram22.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram21_left = true :=
  Tree.checkToFrom_split_eq box30654_6_gram22_run box30654_6_gram22_left_eq box30654_6_gram22_right_eq box30654_6_gram23_checked box30654_6_gram24_checked

private def box30654_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram21_right.bind (run row30654Orientation.signs 14 0xa4b9b3a964b742b764a7a3b6a2b675a6b4a6ba86a786ba76b876b276))).map Grid.toRows)
private def box30654_6_gram27_run0 : Option (Grid 12) := box30654_6_gram27_run0Rows.map Grid.ofRows
private theorem box30654_6_gram27_run0_eq : (box30654_6_gram21_right.bind (run row30654Orientation.signs 14 0xa4b9b3a964b742b764a7a3b6a2b675a6b4a6ba86a786ba76b876b276)) = box30654_6_gram27_run0 := by decide +kernel

private theorem box30654_6_gram27_run : box30654_6_gram21_right.bind (run row30654Orientation.signs 14 0xa4b9b3a964b742b764a7a3b6a2b675a6b4a6ba86a786ba76b876b276) = box30654_6_gram27_run0 :=
  box30654_6_gram27_run0_eq

private def box30654_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram27_run0 0 0 6 8 (-78285928836312) false).map Grid.toRows)
private def box30654_6_gram27_left : Option (Grid 12) := box30654_6_gram27_leftRows.map Grid.ofRows
private theorem box30654_6_gram27_left_eq : splitChild? row30654Orientation.signs box30654_6_gram27_run0 0 0 6 8 (-78285928836312) false = box30654_6_gram27_left := by decide +kernel

private def box30654_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram27_run0 0 0 6 8 (-78285928836312) true).map Grid.toRows)
private def box30654_6_gram27_right : Option (Grid 12) := box30654_6_gram27_rightRows.map Grid.ofRows
private theorem box30654_6_gram27_right_eq : splitChild? row30654Orientation.signs box30654_6_gram27_run0 0 0 6 8 (-78285928836312) true = box30654_6_gram27_right := by decide +kernel

private def box30654_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram27_left.bind (run row30654Orientation.signs 32 0x51425432435142513251534154315231213031203210317571a421a4a175a1656184715432b654a67386438684768175715463b853b863a853a864a754a6a786a58675865286b8768276))).map Grid.toRows)
private def box30654_6_gram28_run0 : Option (Grid 12) := box30654_6_gram28_run0Rows.map Grid.ofRows
private theorem box30654_6_gram28_run0_eq : (box30654_6_gram27_left.bind (run row30654Orientation.signs 32 0x51425432435142513251534154315231213031203210317571a421a4a175a1656184715432b654a67386438684768175715463b853b863a853a864a754a6a786a58675865286b8768276)) = box30654_6_gram28_run0 := by decide +kernel

private def box30654_6_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram28_run0.bind (run row30654Orientation.signs 5 0x51425432435142513251))).map Grid.toRows)
private def box30654_6_gram28_run32 : Option (Grid 12) := box30654_6_gram28_run32Rows.map Grid.ofRows
private theorem box30654_6_gram28_run32_eq : (box30654_6_gram28_run0.bind (run row30654Orientation.signs 5 0x51425432435142513251)) = box30654_6_gram28_run32 := by decide +kernel

private theorem box30654_6_gram28_run : box30654_6_gram27_left.bind (run row30654Orientation.signs 37 0x51425432435142513251534154315231213031203210317571a421a4a175a1656184715432b654a67386438684768175715463b853b863a853a864a754a6a786a58675865286b8768276) = box30654_6_gram28_run32 :=
  run_from_eq row30654Orientation.signs 32 5 0x51425432435142513251534154315231213031203210317571a421a4a175a1656184715432b654a67386438684768175715463b853b863a853a864a754a6a786a58675865286b8768276 box30654_6_gram28_run0_eq (box30654_6_gram28_run32_eq)

def box30654_6_gram28 : Tree 12 := .close 37 0x51425432435142513251534154315231213031203210317571a421a4a175a1656184715432b654a67386438684768175715463b853b863a853a864a754a6a786a58675865286b8768276
private theorem box30654_6_gram28_checked : box30654_6_gram28.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram27_left = true :=
  Tree.checkToFrom_close_eq box30654_6_gram28_run (by decide +kernel)

private def box30654_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram27_right.bind (run row30654Orientation.signs 3 0xb3a9ba86a586))).map Grid.toRows)
private def box30654_6_gram29_run0 : Option (Grid 12) := box30654_6_gram29_run0Rows.map Grid.ofRows
private theorem box30654_6_gram29_run0_eq : (box30654_6_gram27_right.bind (run row30654Orientation.signs 3 0xb3a9ba86a586)) = box30654_6_gram29_run0 := by decide +kernel

private theorem box30654_6_gram29_run : box30654_6_gram27_right.bind (run row30654Orientation.signs 3 0xb3a9ba86a586) = box30654_6_gram29_run0 :=
  box30654_6_gram29_run0_eq

private def box30654_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram29_run0 0 0 6 7 (84108110911343) false).map Grid.toRows)
private def box30654_6_gram29_left : Option (Grid 12) := box30654_6_gram29_leftRows.map Grid.ofRows
private theorem box30654_6_gram29_left_eq : splitChild? row30654Orientation.signs box30654_6_gram29_run0 0 0 6 7 (84108110911343) false = box30654_6_gram29_left := by decide +kernel

private def box30654_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram29_run0 0 0 6 7 (84108110911343) true).map Grid.toRows)
private def box30654_6_gram29_right : Option (Grid 12) := box30654_6_gram29_rightRows.map Grid.ofRows
private theorem box30654_6_gram29_right_eq : splitChild? row30654Orientation.signs box30654_6_gram29_run0 0 0 6 7 (84108110911343) true = box30654_6_gram29_right := by decide +kernel

private def box30654_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram29_left.bind (run row30654Orientation.signs 16 0x8042405180b350b354a2b082b0728032a4b932b85286ba76b8768476b2768276))).map Grid.toRows)
private def box30654_6_gram30_run0 : Option (Grid 12) := box30654_6_gram30_run0Rows.map Grid.ofRows
private theorem box30654_6_gram30_run0_eq : (box30654_6_gram29_left.bind (run row30654Orientation.signs 16 0x8042405180b350b354a2b082b0728032a4b932b85286ba76b8768476b2768276)) = box30654_6_gram30_run0 := by decide +kernel

private theorem box30654_6_gram30_run : box30654_6_gram29_left.bind (run row30654Orientation.signs 16 0x8042405180b350b354a2b082b0728032a4b932b85286ba76b8768476b2768276) = box30654_6_gram30_run0 :=
  box30654_6_gram30_run0_eq

def box30654_6_gram30 : Tree 12 := .close 16 0x8042405180b350b354a2b082b0728032a4b932b85286ba76b8768476b2768276
private theorem box30654_6_gram30_checked : box30654_6_gram30.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram29_left = true :=
  Tree.checkToFrom_close_eq box30654_6_gram30_run (by decide +kernel)

private def box30654_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram29_right.bind (run row30654Orientation.signs 30 0x50424051504140b842a754a6b476847680b350b3b082b072b0528032a4b9b3a932b864b742b764a7528752b6b5a6ba86a7867586ba76b876b2768276))).map Grid.toRows)
private def box30654_6_gram31_run0 : Option (Grid 12) := box30654_6_gram31_run0Rows.map Grid.ofRows
private theorem box30654_6_gram31_run0_eq : (box30654_6_gram29_right.bind (run row30654Orientation.signs 30 0x50424051504140b842a754a6b476847680b350b3b082b072b0528032a4b9b3a932b864b742b764a7528752b6b5a6ba86a7867586ba76b876b2768276)) = box30654_6_gram31_run0 := by decide +kernel

private theorem box30654_6_gram31_run : box30654_6_gram29_right.bind (run row30654Orientation.signs 30 0x50424051504140b842a754a6b476847680b350b3b082b072b0528032a4b9b3a932b864b742b764a7528752b6b5a6ba86a7867586ba76b876b2768276) = box30654_6_gram31_run0 :=
  box30654_6_gram31_run0_eq

def box30654_6_gram31 : Tree 12 := .close 30 0x50424051504140b842a754a6b476847680b350b3b082b072b0528032a4b9b3a932b864b742b764a7528752b6b5a6ba86a7867586ba76b876b2768276
private theorem box30654_6_gram31_checked : box30654_6_gram31.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram29_right = true :=
  Tree.checkToFrom_close_eq box30654_6_gram31_run (by decide +kernel)

def box30654_6_gram29 : Tree 12 := .split 3 0xb3a9ba86a586 6 7 (84108110911343) box30654_6_gram30 box30654_6_gram31
private theorem box30654_6_gram29_checked : box30654_6_gram29.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram27_right = true :=
  Tree.checkToFrom_split_eq box30654_6_gram29_run box30654_6_gram29_left_eq box30654_6_gram29_right_eq box30654_6_gram30_checked box30654_6_gram31_checked

def box30654_6_gram27 : Tree 12 := .split 14 0xa4b9b3a964b742b764a7a3b6a2b675a6b4a6ba86a786ba76b876b276 6 8 (-78285928836312) box30654_6_gram28 box30654_6_gram29
private theorem box30654_6_gram27_checked : box30654_6_gram27.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram21_right = true :=
  Tree.checkToFrom_split_eq box30654_6_gram27_run box30654_6_gram27_left_eq box30654_6_gram27_right_eq box30654_6_gram28_checked box30654_6_gram29_checked

def box30654_6_gram21 : Tree 12 := .split 3 0x63a882b6a586 6 7 (78285928836310) box30654_6_gram22 box30654_6_gram27
private theorem box30654_6_gram21_checked : box30654_6_gram21.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box30654_6_gram21_run box30654_6_gram21_left_eq box30654_6_gram21_right_eq box30654_6_gram22_checked box30654_6_gram27_checked

def box30654_6_gram13 : Tree 12 := .split 3 0xba7264b7b276 6 8 (-89930292986378) box30654_6_gram14 box30654_6_gram21
private theorem box30654_6_gram13_checked : box30654_6_gram13.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box30654_6_gram13_run box30654_6_gram13_left_eq box30654_6_gram13_right_eq box30654_6_gram14_checked box30654_6_gram21_checked

private def box30654_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram12_right.bind (run row30654Orientation.signs 8 0xba4264b742b7ba72b46264b764a7b276))).map Grid.toRows)
private def box30654_6_gram32_run0 : Option (Grid 12) := box30654_6_gram32_run0Rows.map Grid.ofRows
private theorem box30654_6_gram32_run0_eq : (box30654_6_gram12_right.bind (run row30654Orientation.signs 8 0xba4264b742b7ba72b46264b764a7b276)) = box30654_6_gram32_run0 := by decide +kernel

private theorem box30654_6_gram32_run : box30654_6_gram12_right.bind (run row30654Orientation.signs 8 0xba4264b742b7ba72b46264b764a7b276) = box30654_6_gram32_run0 :=
  box30654_6_gram32_run0_eq

private def box30654_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram32_run0 0 0 6 8 (-89930292986378) false).map Grid.toRows)
private def box30654_6_gram32_left : Option (Grid 12) := box30654_6_gram32_leftRows.map Grid.ofRows
private theorem box30654_6_gram32_left_eq : splitChild? row30654Orientation.signs box30654_6_gram32_run0 0 0 6 8 (-89930292986378) false = box30654_6_gram32_left := by decide +kernel

private def box30654_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram32_run0 0 0 6 8 (-89930292986378) true).map Grid.toRows)
private def box30654_6_gram32_right : Option (Grid 12) := box30654_6_gram32_rightRows.map Grid.ofRows
private theorem box30654_6_gram32_right_eq : splitChild? row30654Orientation.signs box30654_6_gram32_run0 0 0 6 8 (-89930292986378) true = box30654_6_gram32_right := by decide +kernel

private def box30654_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram32_left.bind (run row30654Orientation.signs 5 0x63a8a36563b863a8a586))).map Grid.toRows)
private def box30654_6_gram33_run0 : Option (Grid 12) := box30654_6_gram33_run0Rows.map Grid.ofRows
private theorem box30654_6_gram33_run0_eq : (box30654_6_gram32_left.bind (run row30654Orientation.signs 5 0x63a8a36563b863a8a586)) = box30654_6_gram33_run0 := by decide +kernel

private theorem box30654_6_gram33_run : box30654_6_gram32_left.bind (run row30654Orientation.signs 5 0x63a8a36563b863a8a586) = box30654_6_gram33_run0 :=
  box30654_6_gram33_run0_eq

private def box30654_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram33_run0 0 0 6 7 (101574657136443) false).map Grid.toRows)
private def box30654_6_gram33_left : Option (Grid 12) := box30654_6_gram33_leftRows.map Grid.ofRows
private theorem box30654_6_gram33_left_eq : splitChild? row30654Orientation.signs box30654_6_gram33_run0 0 0 6 7 (101574657136443) false = box30654_6_gram33_left := by decide +kernel

private def box30654_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram33_run0 0 0 6 7 (101574657136443) true).map Grid.toRows)
private def box30654_6_gram33_right : Option (Grid 12) := box30654_6_gram33_rightRows.map Grid.ofRows
private theorem box30654_6_gram33_right_eq : splitChild? row30654Orientation.signs box30654_6_gram33_run0 0 0 6 7 (101574657136443) true = box30654_6_gram33_right := by decide +kernel

private def box30654_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram33_left.bind (run row30654Orientation.signs 9 0x64a7a764a4b9b3a964b742b7a2b6ba76b276))).map Grid.toRows)
private def box30654_6_gram34_run0 : Option (Grid 12) := box30654_6_gram34_run0Rows.map Grid.ofRows
private theorem box30654_6_gram34_run0_eq : (box30654_6_gram33_left.bind (run row30654Orientation.signs 9 0x64a7a764a4b9b3a964b742b7a2b6ba76b276)) = box30654_6_gram34_run0 := by decide +kernel

private theorem box30654_6_gram34_run : box30654_6_gram33_left.bind (run row30654Orientation.signs 9 0x64a7a764a4b9b3a964b742b7a2b6ba76b276) = box30654_6_gram34_run0 :=
  box30654_6_gram34_run0_eq

private def box30654_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram34_run0 0 0 6 8 (-101574657136445) false).map Grid.toRows)
private def box30654_6_gram34_left : Option (Grid 12) := box30654_6_gram34_leftRows.map Grid.ofRows
private theorem box30654_6_gram34_left_eq : splitChild? row30654Orientation.signs box30654_6_gram34_run0 0 0 6 8 (-101574657136445) false = box30654_6_gram34_left := by decide +kernel

private def box30654_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram34_run0 0 0 6 8 (-101574657136445) true).map Grid.toRows)
private def box30654_6_gram34_right : Option (Grid 12) := box30654_6_gram34_rightRows.map Grid.ofRows
private theorem box30654_6_gram34_right_eq : splitChild? row30654Orientation.signs box30654_6_gram34_run0 0 0 6 8 (-101574657136445) true = box30654_6_gram34_right := by decide +kernel

private def box30654_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram34_left.bind (run row30654Orientation.signs 20 0xa4212130312032b6a175a16571543154b3a963b875a863a853a8438754a6ba86a586758673868476))).map Grid.toRows)
private def box30654_6_gram35_run0 : Option (Grid 12) := box30654_6_gram35_run0Rows.map Grid.ofRows
private theorem box30654_6_gram35_run0_eq : (box30654_6_gram34_left.bind (run row30654Orientation.signs 20 0xa4212130312032b6a175a16571543154b3a963b875a863a853a8438754a6ba86a586758673868476)) = box30654_6_gram35_run0 := by decide +kernel

private theorem box30654_6_gram35_run : box30654_6_gram34_left.bind (run row30654Orientation.signs 20 0xa4212130312032b6a175a16571543154b3a963b875a863a853a8438754a6ba86a586758673868476) = box30654_6_gram35_run0 :=
  box30654_6_gram35_run0_eq

def box30654_6_gram35 : Tree 12 := .close 20 0xa4212130312032b6a175a16571543154b3a963b875a863a853a8438754a6ba86a586758673868476
private theorem box30654_6_gram35_checked : box30654_6_gram35.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram34_left = true :=
  Tree.checkToFrom_close_eq box30654_6_gram35_run (by decide +kernel)

private def box30654_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram34_right.bind (run row30654Orientation.signs 23 0xa4212130321032b6a175317571a421a4736463b853b84386a175a1657154b86363a853a875a654a6a58675868476))).map Grid.toRows)
private def box30654_6_gram36_run0 : Option (Grid 12) := box30654_6_gram36_run0Rows.map Grid.ofRows
private theorem box30654_6_gram36_run0_eq : (box30654_6_gram34_right.bind (run row30654Orientation.signs 23 0xa4212130321032b6a175317571a421a4736463b853b84386a175a1657154b86363a853a875a654a6a58675868476)) = box30654_6_gram36_run0 := by decide +kernel

private theorem box30654_6_gram36_run : box30654_6_gram34_right.bind (run row30654Orientation.signs 23 0xa4212130321032b6a175317571a421a4736463b853b84386a175a1657154b86363a853a875a654a6a58675868476) = box30654_6_gram36_run0 :=
  box30654_6_gram36_run0_eq

def box30654_6_gram36 : Tree 12 := .close 23 0xa4212130321032b6a175317571a421a4736463b853b84386a175a1657154b86363a853a875a654a6a58675868476
private theorem box30654_6_gram36_checked : box30654_6_gram36.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram34_right = true :=
  Tree.checkToFrom_close_eq box30654_6_gram36_run (by decide +kernel)

def box30654_6_gram34 : Tree 12 := .split 9 0x64a7a764a4b9b3a964b742b7a2b6ba76b276 6 8 (-101574657136445) box30654_6_gram35 box30654_6_gram36
private theorem box30654_6_gram34_checked : box30654_6_gram34.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram33_left = true :=
  Tree.checkToFrom_split_eq box30654_6_gram34_run box30654_6_gram34_left_eq box30654_6_gram34_right_eq box30654_6_gram35_checked box30654_6_gram36_checked

private def box30654_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram33_right.bind (run row30654Orientation.signs 32 0x321031b521a4b1433120438732b68476a175a165b174715454636143b46221303120a4b9b3a964b742b764a74387a2b632b6b5a675867386ba768476b276a764))).map Grid.toRows)
private def box30654_6_gram37_run0 : Option (Grid 12) := box30654_6_gram37_run0Rows.map Grid.ofRows
private theorem box30654_6_gram37_run0_eq : (box30654_6_gram33_right.bind (run row30654Orientation.signs 32 0x321031b521a4b1433120438732b68476a175a165b174715454636143b46221303120a4b9b3a964b742b764a74387a2b632b6b5a675867386ba768476b276a764)) = box30654_6_gram37_run0 := by decide +kernel

private theorem box30654_6_gram37_run : box30654_6_gram33_right.bind (run row30654Orientation.signs 32 0x321031b521a4b1433120438732b68476a175a165b174715454636143b46221303120a4b9b3a964b742b764a74387a2b632b6b5a675867386ba768476b276a764) = box30654_6_gram37_run0 :=
  box30654_6_gram37_run0_eq

def box30654_6_gram37 : Tree 12 := .close 32 0x321031b521a4b1433120438732b68476a175a165b174715454636143b46221303120a4b9b3a964b742b764a74387a2b632b6b5a675867386ba768476b276a764
private theorem box30654_6_gram37_checked : box30654_6_gram37.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram33_right = true :=
  Tree.checkToFrom_close_eq box30654_6_gram37_run (by decide +kernel)

def box30654_6_gram33 : Tree 12 := .split 5 0x63a8a36563b863a8a586 6 7 (101574657136443) box30654_6_gram34 box30654_6_gram37
private theorem box30654_6_gram33_checked : box30654_6_gram33.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram32_left = true :=
  Tree.checkToFrom_split_eq box30654_6_gram33_run box30654_6_gram33_left_eq box30654_6_gram33_right_eq box30654_6_gram34_checked box30654_6_gram37_checked

private def box30654_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram32_right.bind (run row30654Orientation.signs 2 0x63a8a586))).map Grid.toRows)
private def box30654_6_gram38_run0 : Option (Grid 12) := box30654_6_gram38_run0Rows.map Grid.ofRows
private theorem box30654_6_gram38_run0_eq : (box30654_6_gram32_right.bind (run row30654Orientation.signs 2 0x63a8a586)) = box30654_6_gram38_run0 := by decide +kernel

private theorem box30654_6_gram38_run : box30654_6_gram32_right.bind (run row30654Orientation.signs 2 0x63a8a586) = box30654_6_gram38_run0 :=
  box30654_6_gram38_run0_eq

private def box30654_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram38_run0 0 0 6 7 (101574657136443) false).map Grid.toRows)
private def box30654_6_gram38_left : Option (Grid 12) := box30654_6_gram38_leftRows.map Grid.ofRows
private theorem box30654_6_gram38_left_eq : splitChild? row30654Orientation.signs box30654_6_gram38_run0 0 0 6 7 (101574657136443) false = box30654_6_gram38_left := by decide +kernel

private def box30654_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram38_run0 0 0 6 7 (101574657136443) true).map Grid.toRows)
private def box30654_6_gram38_right : Option (Grid 12) := box30654_6_gram38_rightRows.map Grid.ofRows
private theorem box30654_6_gram38_right_eq : splitChild? row30654Orientation.signs box30654_6_gram38_run0 0 0 6 7 (101574657136443) true = box30654_6_gram38_right := by decide +kernel

private def box30654_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram38_left.bind (run row30654Orientation.signs 12 0xa3b6a4b964b742b7a2b682b675a6ba86a786ba76b876b276))).map Grid.toRows)
private def box30654_6_gram39_run0 : Option (Grid 12) := box30654_6_gram39_run0Rows.map Grid.ofRows
private theorem box30654_6_gram39_run0_eq : (box30654_6_gram38_left.bind (run row30654Orientation.signs 12 0xa3b6a4b964b742b7a2b682b675a6ba86a786ba76b876b276)) = box30654_6_gram39_run0 := by decide +kernel

private theorem box30654_6_gram39_run : box30654_6_gram38_left.bind (run row30654Orientation.signs 12 0xa3b6a4b964b742b7a2b682b675a6ba86a786ba76b876b276) = box30654_6_gram39_run0 :=
  box30654_6_gram39_run0_eq

private def box30654_6_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram39_run0 0 0 6 8 (-78285928836312) false).map Grid.toRows)
private def box30654_6_gram39_left : Option (Grid 12) := box30654_6_gram39_leftRows.map Grid.ofRows
private theorem box30654_6_gram39_left_eq : splitChild? row30654Orientation.signs box30654_6_gram39_run0 0 0 6 8 (-78285928836312) false = box30654_6_gram39_left := by decide +kernel

private def box30654_6_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram39_run0 0 0 6 8 (-78285928836312) true).map Grid.toRows)
private def box30654_6_gram39_right : Option (Grid 12) := box30654_6_gram39_rightRows.map Grid.ofRows
private theorem box30654_6_gram39_right_eq : splitChild? row30654Orientation.signs box30654_6_gram39_run0 0 0 6 8 (-78285928836312) true = box30654_6_gram39_right := by decide +kernel

private def box30654_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram39_left.bind (run row30654Orientation.signs 29 0x5321213031203210317571a421a432b675867386a175a1657364715463b853b863a853a842a752b6b5a675a654a6a786a58675865286b8768276))).map Grid.toRows)
private def box30654_6_gram40_run0 : Option (Grid 12) := box30654_6_gram40_run0Rows.map Grid.ofRows
private theorem box30654_6_gram40_run0_eq : (box30654_6_gram39_left.bind (run row30654Orientation.signs 29 0x5321213031203210317571a421a432b675867386a175a1657364715463b853b863a853a842a752b6b5a675a654a6a786a58675865286b8768276)) = box30654_6_gram40_run0 := by decide +kernel

private theorem box30654_6_gram40_run : box30654_6_gram39_left.bind (run row30654Orientation.signs 29 0x5321213031203210317571a421a432b675867386a175a1657364715463b853b863a853a842a752b6b5a675a654a6a786a58675865286b8768276) = box30654_6_gram40_run0 :=
  box30654_6_gram40_run0_eq

def box30654_6_gram40 : Tree 12 := .close 29 0x5321213031203210317571a421a432b675867386a175a1657364715463b853b863a853a842a752b6b5a675a654a6a786a58675865286b8768276
private theorem box30654_6_gram40_checked : box30654_6_gram40.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram39_left = true :=
  Tree.checkToFrom_close_eq box30654_6_gram40_run (by decide +kernel)

private def box30654_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram39_right.bind (run row30654Orientation.signs 25 0x532121303120321032b6317571a421a47386a175a1657154a4b9b3a963b853b863a854a6ba86a786a58675865286b8768276))).map Grid.toRows)
private def box30654_6_gram41_run0 : Option (Grid 12) := box30654_6_gram41_run0Rows.map Grid.ofRows
private theorem box30654_6_gram41_run0_eq : (box30654_6_gram39_right.bind (run row30654Orientation.signs 25 0x532121303120321032b6317571a421a47386a175a1657154a4b9b3a963b853b863a854a6ba86a786a58675865286b8768276)) = box30654_6_gram41_run0 := by decide +kernel

private theorem box30654_6_gram41_run : box30654_6_gram39_right.bind (run row30654Orientation.signs 25 0x532121303120321032b6317571a421a47386a175a1657154a4b9b3a963b853b863a854a6ba86a786a58675865286b8768276) = box30654_6_gram41_run0 :=
  box30654_6_gram41_run0_eq

def box30654_6_gram41 : Tree 12 := .close 25 0x532121303120321032b6317571a421a47386a175a1657154a4b9b3a963b853b863a854a6ba86a786a58675865286b8768276
private theorem box30654_6_gram41_checked : box30654_6_gram41.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram39_right = true :=
  Tree.checkToFrom_close_eq box30654_6_gram41_run (by decide +kernel)

def box30654_6_gram39 : Tree 12 := .split 12 0xa3b6a4b964b742b7a2b682b675a6ba86a786ba76b876b276 6 8 (-78285928836312) box30654_6_gram40 box30654_6_gram41
private theorem box30654_6_gram39_checked : box30654_6_gram39.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram38_left = true :=
  Tree.checkToFrom_split_eq box30654_6_gram39_run box30654_6_gram39_left_eq box30654_6_gram39_right_eq box30654_6_gram40_checked box30654_6_gram41_checked

private def box30654_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram38_right.bind (run row30654Orientation.signs 22 0x96b796a764a797b6a764976496b796a7976496a79764a4b9b3a964b742b796a7a3b6a2b6b5a6ba76b276a764))).map Grid.toRows)
private def box30654_6_gram42_run0 : Option (Grid 12) := box30654_6_gram42_run0Rows.map Grid.ofRows
private theorem box30654_6_gram42_run0_eq : (box30654_6_gram38_right.bind (run row30654Orientation.signs 22 0x96b796a764a797b6a764976496b796a7976496a79764a4b9b3a964b742b796a7a3b6a2b6b5a6ba76b276a764)) = box30654_6_gram42_run0 := by decide +kernel

private theorem box30654_6_gram42_run : box30654_6_gram38_right.bind (run row30654Orientation.signs 22 0x96b796a764a797b6a764976496b796a7976496a79764a4b9b3a964b742b796a7a3b6a2b6b5a6ba76b276a764) = box30654_6_gram42_run0 :=
  box30654_6_gram42_run0_eq

private def box30654_6_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram42_run0 0 0 6 8 (-78285928836312) false).map Grid.toRows)
private def box30654_6_gram42_left : Option (Grid 12) := box30654_6_gram42_leftRows.map Grid.ofRows
private theorem box30654_6_gram42_left_eq : splitChild? row30654Orientation.signs box30654_6_gram42_run0 0 0 6 8 (-78285928836312) false = box30654_6_gram42_left := by decide +kernel

private def box30654_6_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram42_run0 0 0 6 8 (-78285928836312) true).map Grid.toRows)
private def box30654_6_gram42_right : Option (Grid 12) := box30654_6_gram42_rightRows.map Grid.ofRows
private theorem box30654_6_gram42_right_eq : splitChild? row30654Orientation.signs box30654_6_gram42_run0 0 0 6 8 (-78285928836312) true = box30654_6_gram42_right := by decide +kernel

private def box30654_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram42_left.bind (run row30654Orientation.signs 21 0xa4212130312032b631b5a175a165b19491747154b46263b863a853a842a797b6b5a675a654a6a5867586))).map Grid.toRows)
private def box30654_6_gram43_run0 : Option (Grid 12) := box30654_6_gram43_run0Rows.map Grid.ofRows
private theorem box30654_6_gram43_run0_eq : (box30654_6_gram42_left.bind (run row30654Orientation.signs 21 0xa4212130312032b631b5a175a165b19491747154b46263b863a853a842a797b6b5a675a654a6a5867586)) = box30654_6_gram43_run0 := by decide +kernel

private theorem box30654_6_gram43_run : box30654_6_gram42_left.bind (run row30654Orientation.signs 21 0xa4212130312032b631b5a175a165b19491747154b46263b863a853a842a797b6b5a675a654a6a5867586) = box30654_6_gram43_run0 :=
  box30654_6_gram43_run0_eq

def box30654_6_gram43 : Tree 12 := .close 21 0xa4212130312032b631b5a175a165b19491747154b46263b863a853a842a797b6b5a675a654a6a5867586
private theorem box30654_6_gram43_checked : box30654_6_gram43.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram42_left = true :=
  Tree.checkToFrom_close_eq box30654_6_gram43_run (by decide +kernel)

private def box30654_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram42_right.bind (run row30654Orientation.signs 22 0x321031b521a4b143312021a732b64386a175a165b19491747154b46263b875a654a6a786a5867586b8768476))).map Grid.toRows)
private def box30654_6_gram44_run0 : Option (Grid 12) := box30654_6_gram44_run0Rows.map Grid.ofRows
private theorem box30654_6_gram44_run0_eq : (box30654_6_gram42_right.bind (run row30654Orientation.signs 22 0x321031b521a4b143312021a732b64386a175a165b19491747154b46263b875a654a6a786a5867586b8768476)) = box30654_6_gram44_run0 := by decide +kernel

private theorem box30654_6_gram44_run : box30654_6_gram42_right.bind (run row30654Orientation.signs 22 0x321031b521a4b143312021a732b64386a175a165b19491747154b46263b875a654a6a786a5867586b8768476) = box30654_6_gram44_run0 :=
  box30654_6_gram44_run0_eq

def box30654_6_gram44 : Tree 12 := .close 22 0x321031b521a4b143312021a732b64386a175a165b19491747154b46263b875a654a6a786a5867586b8768476
private theorem box30654_6_gram44_checked : box30654_6_gram44.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram42_right = true :=
  Tree.checkToFrom_close_eq box30654_6_gram44_run (by decide +kernel)

def box30654_6_gram42 : Tree 12 := .split 22 0x96b796a764a797b6a764976496b796a7976496a79764a4b9b3a964b742b796a7a3b6a2b6b5a6ba76b276a764 6 8 (-78285928836312) box30654_6_gram43 box30654_6_gram44
private theorem box30654_6_gram42_checked : box30654_6_gram42.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram38_right = true :=
  Tree.checkToFrom_split_eq box30654_6_gram42_run box30654_6_gram42_left_eq box30654_6_gram42_right_eq box30654_6_gram43_checked box30654_6_gram44_checked

def box30654_6_gram38 : Tree 12 := .split 2 0x63a8a586 6 7 (101574657136443) box30654_6_gram39 box30654_6_gram42
private theorem box30654_6_gram38_checked : box30654_6_gram38.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram32_right = true :=
  Tree.checkToFrom_split_eq box30654_6_gram38_run box30654_6_gram38_left_eq box30654_6_gram38_right_eq box30654_6_gram39_checked box30654_6_gram42_checked

def box30654_6_gram32 : Tree 12 := .split 8 0xba4264b742b7ba72b46264b764a7b276 6 8 (-89930292986378) box30654_6_gram33 box30654_6_gram38
private theorem box30654_6_gram32_checked : box30654_6_gram32.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box30654_6_gram32_run box30654_6_gram32_left_eq box30654_6_gram32_right_eq box30654_6_gram33_checked box30654_6_gram38_checked

def box30654_6_gram12 : Tree 12 := .split 1 0x64a7 6 7 (89930292986377) box30654_6_gram13 box30654_6_gram32
private theorem box30654_6_gram12_checked : box30654_6_gram12.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box30654_6_gram12_run box30654_6_gram12_left_eq box30654_6_gram12_right_eq box30654_6_gram13_checked box30654_6_gram32_checked

def box30654_6_gram8 : Tree 12 := .split 2 0x63b8a586 6 7 (66641564686244) box30654_6_gram9 box30654_6_gram12
private theorem box30654_6_gram8_checked : box30654_6_gram8.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram7_left = true :=
  Tree.checkToFrom_split_eq box30654_6_gram8_run box30654_6_gram8_left_eq box30654_6_gram8_right_eq box30654_6_gram9_checked box30654_6_gram12_checked

private def box30654_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram7_right.bind (run row30654Orientation.signs 7 0xa36563b8a58686a5ba85a5866385))).map Grid.toRows)
private def box30654_6_gram45_run0 : Option (Grid 12) := box30654_6_gram45_run0Rows.map Grid.ofRows
private theorem box30654_6_gram45_run0_eq : (box30654_6_gram7_right.bind (run row30654Orientation.signs 7 0xa36563b8a58686a5ba85a5866385)) = box30654_6_gram45_run0 := by decide +kernel

private theorem box30654_6_gram45_run : box30654_6_gram7_right.bind (run row30654Orientation.signs 7 0xa36563b8a58686a5ba85a5866385) = box30654_6_gram45_run0 :=
  box30654_6_gram45_run0_eq

private def box30654_6_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram45_run0 0 0 6 7 (66641564686244) false).map Grid.toRows)
private def box30654_6_gram45_left : Option (Grid 12) := box30654_6_gram45_leftRows.map Grid.ofRows
private theorem box30654_6_gram45_left_eq : splitChild? row30654Orientation.signs box30654_6_gram45_run0 0 0 6 7 (66641564686244) false = box30654_6_gram45_left := by decide +kernel

private def box30654_6_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram45_run0 0 0 6 7 (66641564686244) true).map Grid.toRows)
private def box30654_6_gram45_right : Option (Grid 12) := box30654_6_gram45_rightRows.map Grid.ofRows
private theorem box30654_6_gram45_right_eq : splitChild? row30654Orientation.signs box30654_6_gram45_run0 0 0 6 7 (66641564686244) true = box30654_6_gram45_right := by decide +kernel

private def box30654_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram45_left.bind (run row30654Orientation.signs 32 0x5421213032b531757154215454a2a4b9b3a953b842a75287a2b6ba86a786b586a58675867386b876b276827686a576b2b4a2a2b682b675a6ba86a586b27686a5))).map Grid.toRows)
private def box30654_6_gram46_run0 : Option (Grid 12) := box30654_6_gram46_run0Rows.map Grid.ofRows
private theorem box30654_6_gram46_run0_eq : (box30654_6_gram45_left.bind (run row30654Orientation.signs 32 0x5421213032b531757154215454a2a4b9b3a953b842a75287a2b6ba86a786b586a58675867386b876b276827686a576b2b4a2a2b682b675a6ba86a586b27686a5)) = box30654_6_gram46_run0 := by decide +kernel

private theorem box30654_6_gram46_run : box30654_6_gram45_left.bind (run row30654Orientation.signs 32 0x5421213032b531757154215454a2a4b9b3a953b842a75287a2b6ba86a786b586a58675867386b876b276827686a576b2b4a2a2b682b675a6ba86a586b27686a5) = box30654_6_gram46_run0 :=
  box30654_6_gram46_run0_eq

def box30654_6_gram46 : Tree 12 := .close 32 0x5421213032b531757154215454a2a4b9b3a953b842a75287a2b6ba86a786b586a58675867386b876b276827686a576b2b4a2a2b682b675a6ba86a586b27686a5
private theorem box30654_6_gram46_checked : box30654_6_gram46.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram45_left = true :=
  Tree.checkToFrom_close_eq box30654_6_gram46_run (by decide +kernel)

private def box30654_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram45_right.bind (run row30654Orientation.signs 21 0xa58686a5a165a4b9b3a9a2b6a58686a5b4a6ba86a58686a5a58686a564b764a782b6a786a586b27686a5))).map Grid.toRows)
private def box30654_6_gram47_run0 : Option (Grid 12) := box30654_6_gram47_run0Rows.map Grid.ofRows
private theorem box30654_6_gram47_run0_eq : (box30654_6_gram45_right.bind (run row30654Orientation.signs 21 0xa58686a5a165a4b9b3a9a2b6a58686a5b4a6ba86a58686a5a58686a564b764a782b6a786a586b27686a5)) = box30654_6_gram47_run0 := by decide +kernel

private theorem box30654_6_gram47_run : box30654_6_gram45_right.bind (run row30654Orientation.signs 21 0xa58686a5a165a4b9b3a9a2b6a58686a5b4a6ba86a58686a5a58686a564b764a782b6a786a586b27686a5) = box30654_6_gram47_run0 :=
  box30654_6_gram47_run0_eq

private def box30654_6_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram47_run0 0 0 6 7 (89930292986377) false).map Grid.toRows)
private def box30654_6_gram47_left : Option (Grid 12) := box30654_6_gram47_leftRows.map Grid.ofRows
private theorem box30654_6_gram47_left_eq : splitChild? row30654Orientation.signs box30654_6_gram47_run0 0 0 6 7 (89930292986377) false = box30654_6_gram47_left := by decide +kernel

private def box30654_6_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_6_gram47_run0 0 0 6 7 (89930292986377) true).map Grid.toRows)
private def box30654_6_gram47_right : Option (Grid 12) := box30654_6_gram47_rightRows.map Grid.ofRows
private theorem box30654_6_gram47_right_eq : splitChild? row30654Orientation.signs box30654_6_gram47_run0 0 0 6 7 (89930292986377) true = box30654_6_gram47_right := by decide +kernel

private def box30654_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram47_left.bind (run row30654Orientation.signs 27 0x54212130321032b5317571a421a454a7528775867386a175715454a263b853b842a752b6b5a675a6ba86a78675865286b876b2768276))).map Grid.toRows)
private def box30654_6_gram48_run0 : Option (Grid 12) := box30654_6_gram48_run0Rows.map Grid.ofRows
private theorem box30654_6_gram48_run0_eq : (box30654_6_gram47_left.bind (run row30654Orientation.signs 27 0x54212130321032b5317571a421a454a7528775867386a175715454a263b853b842a752b6b5a675a6ba86a78675865286b876b2768276)) = box30654_6_gram48_run0 := by decide +kernel

private theorem box30654_6_gram48_run : box30654_6_gram47_left.bind (run row30654Orientation.signs 27 0x54212130321032b5317571a421a454a7528775867386a175715454a263b853b842a752b6b5a675a6ba86a78675865286b876b2768276) = box30654_6_gram48_run0 :=
  box30654_6_gram48_run0_eq

def box30654_6_gram48 : Tree 12 := .close 27 0x54212130321032b5317571a421a454a7528775867386a175715454a263b853b842a752b6b5a675a6ba86a78675865286b876b2768276
private theorem box30654_6_gram48_checked : box30654_6_gram48.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram47_left = true :=
  Tree.checkToFrom_close_eq box30654_6_gram48_run (by decide +kernel)

private def box30654_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_6_gram47_right.bind (run row30654Orientation.signs 23 0x3210317571a421a47586738632b5a175715454a263b853b842b742a7a2b6b5a675a6a78675865286b876b2768276))).map Grid.toRows)
private def box30654_6_gram49_run0 : Option (Grid 12) := box30654_6_gram49_run0Rows.map Grid.ofRows
private theorem box30654_6_gram49_run0_eq : (box30654_6_gram47_right.bind (run row30654Orientation.signs 23 0x3210317571a421a47586738632b5a175715454a263b853b842b742a7a2b6b5a675a6a78675865286b876b2768276)) = box30654_6_gram49_run0 := by decide +kernel

private theorem box30654_6_gram49_run : box30654_6_gram47_right.bind (run row30654Orientation.signs 23 0x3210317571a421a47586738632b5a175715454a263b853b842b742a7a2b6b5a675a6a78675865286b876b2768276) = box30654_6_gram49_run0 :=
  box30654_6_gram49_run0_eq

def box30654_6_gram49 : Tree 12 := .close 23 0x3210317571a421a47586738632b5a175715454a263b853b842b742a7a2b6b5a675a6a78675865286b876b2768276
private theorem box30654_6_gram49_checked : box30654_6_gram49.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram47_right = true :=
  Tree.checkToFrom_close_eq box30654_6_gram49_run (by decide +kernel)

def box30654_6_gram47 : Tree 12 := .split 21 0xa58686a5a165a4b9b3a9a2b6a58686a5b4a6ba86a58686a5a58686a564b764a782b6a786a586b27686a5 6 7 (89930292986377) box30654_6_gram48 box30654_6_gram49
private theorem box30654_6_gram47_checked : box30654_6_gram47.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram45_right = true :=
  Tree.checkToFrom_split_eq box30654_6_gram47_run box30654_6_gram47_left_eq box30654_6_gram47_right_eq box30654_6_gram48_checked box30654_6_gram49_checked

def box30654_6_gram45 : Tree 12 := .split 7 0xa36563b8a58686a5ba85a5866385 6 7 (66641564686244) box30654_6_gram46 box30654_6_gram47
private theorem box30654_6_gram45_checked : box30654_6_gram45.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box30654_6_gram45_run box30654_6_gram45_left_eq box30654_6_gram45_right_eq box30654_6_gram46_checked box30654_6_gram47_checked

def box30654_6_gram7 : Tree 12 := .split 0 0x0 6 8 (-66641564686245) box30654_6_gram8 box30654_6_gram45
theorem box30654_6_gram7_checked : box30654_6_gram7.checkToFrom row30654Orientation.signs (fun _ => false) box30654_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box30654_6_gram7_run box30654_6_gram7_left_eq box30654_6_gram7_right_eq box30654_6_gram8_checked box30654_6_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
