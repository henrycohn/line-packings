module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.Bounds

/-! # Gram checks for row 12112 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_12_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram368_left.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_12_gram369_run0 : Option (Grid 12) := box12112_12_gram369_run0Rows.map Grid.ofRows
private theorem box12112_12_gram369_run0_eq : (box12112_12_gram368_left.bind (run row12112Orientation.signs 1 0x8652)) = box12112_12_gram369_run0 := by decide +kernel

private theorem box12112_12_gram369_run : box12112_12_gram368_left.bind (run row12112Orientation.signs 1 0x8652) = box12112_12_gram369_run0 :=
  box12112_12_gram369_run0_eq

private def box12112_12_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram369_run0 0 0 2 3 (47772496462076) false).map Grid.toRows)
private def box12112_12_gram369_left : Option (Grid 12) := box12112_12_gram369_leftRows.map Grid.ofRows
private theorem box12112_12_gram369_left_eq : splitChild? row12112Orientation.signs box12112_12_gram369_run0 0 0 2 3 (47772496462076) false = box12112_12_gram369_left := by decide +kernel

private def box12112_12_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram369_run0 0 0 2 3 (47772496462076) true).map Grid.toRows)
private def box12112_12_gram369_right : Option (Grid 12) := box12112_12_gram369_rightRows.map Grid.ofRows
private theorem box12112_12_gram369_right_eq : splitChild? row12112Orientation.signs box12112_12_gram369_run0 0 0 2 3 (47772496462076) true = box12112_12_gram369_right := by decide +kernel

private def box12112_12_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram369_left.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_12_gram370_run0 : Option (Grid 12) := box12112_12_gram370_run0Rows.map Grid.ofRows
private theorem box12112_12_gram370_run0_eq : (box12112_12_gram369_left.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_12_gram370_run0 := by decide +kernel

private theorem box12112_12_gram370_run : box12112_12_gram369_left.bind (run row12112Orientation.signs 2 0x72832130) = box12112_12_gram370_run0 :=
  box12112_12_gram370_run0_eq

private def box12112_12_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram370_run0 0 0 3 6 (38275011048465) false).map Grid.toRows)
private def box12112_12_gram370_left : Option (Grid 12) := box12112_12_gram370_leftRows.map Grid.ofRows
private theorem box12112_12_gram370_left_eq : splitChild? row12112Orientation.signs box12112_12_gram370_run0 0 0 3 6 (38275011048465) false = box12112_12_gram370_left := by decide +kernel

private def box12112_12_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram370_run0 0 0 3 6 (38275011048465) true).map Grid.toRows)
private def box12112_12_gram370_right : Option (Grid 12) := box12112_12_gram370_rightRows.map Grid.ofRows
private theorem box12112_12_gram370_right_eq : splitChild? row12112Orientation.signs box12112_12_gram370_run0 0 0 3 6 (38275011048465) true = box12112_12_gram370_right := by decide +kernel

private def box12112_12_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram370_left.bind (run row12112Orientation.signs 8 0x75637683b26351635162863265326132))).map Grid.toRows)
private def box12112_12_gram371_run0 : Option (Grid 12) := box12112_12_gram371_run0Rows.map Grid.ofRows
private theorem box12112_12_gram371_run0_eq : (box12112_12_gram370_left.bind (run row12112Orientation.signs 8 0x75637683b26351635162863265326132)) = box12112_12_gram371_run0 := by decide +kernel

private theorem box12112_12_gram371_run : box12112_12_gram370_left.bind (run row12112Orientation.signs 8 0x75637683b26351635162863265326132) = box12112_12_gram371_run0 :=
  box12112_12_gram371_run0_eq

private def box12112_12_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram371_run0 0 0 2 8 (-182923577977627) false).map Grid.toRows)
private def box12112_12_gram371_left : Option (Grid 12) := box12112_12_gram371_leftRows.map Grid.ofRows
private theorem box12112_12_gram371_left_eq : splitChild? row12112Orientation.signs box12112_12_gram371_run0 0 0 2 8 (-182923577977627) false = box12112_12_gram371_left := by decide +kernel

private def box12112_12_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram371_run0 0 0 2 8 (-182923577977627) true).map Grid.toRows)
private def box12112_12_gram371_right : Option (Grid 12) := box12112_12_gram371_rightRows.map Grid.ofRows
private theorem box12112_12_gram371_right_eq : splitChild? row12112Orientation.signs box12112_12_gram371_run0 0 0 2 8 (-182923577977627) true = box12112_12_gram371_right := by decide +kernel

private def box12112_12_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram371_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_12_gram372_run0 : Option (Grid 12) := box12112_12_gram372_run0Rows.map Grid.ofRows
private theorem box12112_12_gram372_run0_eq : (box12112_12_gram371_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_12_gram372_run0 := by decide +kernel

private theorem box12112_12_gram372_run : box12112_12_gram371_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_12_gram372_run0 :=
  box12112_12_gram372_run0_eq

def box12112_12_gram372 : Tree 12 := .close 1 0x8120
private theorem box12112_12_gram372_checked : box12112_12_gram372.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram371_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram372_run (by decide +kernel)

private def box12112_12_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram371_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_12_gram373_run0 : Option (Grid 12) := box12112_12_gram373_run0Rows.map Grid.ofRows
private theorem box12112_12_gram373_run0_eq : (box12112_12_gram371_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_12_gram373_run0 := by decide +kernel

private theorem box12112_12_gram373_run : box12112_12_gram371_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_12_gram373_run0 :=
  box12112_12_gram373_run0_eq

private def box12112_12_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram373_run0 0 0 2 3 (33918302274027) false).map Grid.toRows)
private def box12112_12_gram373_left : Option (Grid 12) := box12112_12_gram373_leftRows.map Grid.ofRows
private theorem box12112_12_gram373_left_eq : splitChild? row12112Orientation.signs box12112_12_gram373_run0 0 0 2 3 (33918302274027) false = box12112_12_gram373_left := by decide +kernel

private def box12112_12_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram373_run0 0 0 2 3 (33918302274027) true).map Grid.toRows)
private def box12112_12_gram373_right : Option (Grid 12) := box12112_12_gram373_rightRows.map Grid.ofRows
private theorem box12112_12_gram373_right_eq : splitChild? row12112Orientation.signs box12112_12_gram373_run0 0 0 2 3 (33918302274027) true = box12112_12_gram373_right := by decide +kernel

private def box12112_12_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram373_left.bind (run row12112Orientation.signs 8 0x7532728575324210b165728351322130))).map Grid.toRows)
private def box12112_12_gram374_run0 : Option (Grid 12) := box12112_12_gram374_run0Rows.map Grid.ofRows
private theorem box12112_12_gram374_run0_eq : (box12112_12_gram373_left.bind (run row12112Orientation.signs 8 0x7532728575324210b165728351322130)) = box12112_12_gram374_run0 := by decide +kernel

private theorem box12112_12_gram374_run : box12112_12_gram373_left.bind (run row12112Orientation.signs 8 0x7532728575324210b165728351322130) = box12112_12_gram374_run0 :=
  box12112_12_gram374_run0_eq

private def box12112_12_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram374_run0 0 0 3 6 (26281139228100) false).map Grid.toRows)
private def box12112_12_gram374_left : Option (Grid 12) := box12112_12_gram374_leftRows.map Grid.ofRows
private theorem box12112_12_gram374_left_eq : splitChild? row12112Orientation.signs box12112_12_gram374_run0 0 0 3 6 (26281139228100) false = box12112_12_gram374_left := by decide +kernel

private def box12112_12_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram374_run0 0 0 3 6 (26281139228100) true).map Grid.toRows)
private def box12112_12_gram374_right : Option (Grid 12) := box12112_12_gram374_rightRows.map Grid.ofRows
private theorem box12112_12_gram374_right_eq : splitChild? row12112Orientation.signs box12112_12_gram374_run0 0 0 3 6 (26281139228100) true = box12112_12_gram374_right := by decide +kernel

private def box12112_12_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram374_left.bind (run row12112Orientation.signs 18 0x54baa8b5b563b263b372b832b263b372b263b372b263b372b2635163b372506265326132))).map Grid.toRows)
private def box12112_12_gram375_run0 : Option (Grid 12) := box12112_12_gram375_run0Rows.map Grid.ofRows
private theorem box12112_12_gram375_run0_eq : (box12112_12_gram374_left.bind (run row12112Orientation.signs 18 0x54baa8b5b563b263b372b832b263b372b263b372b263b372b2635163b372506265326132)) = box12112_12_gram375_run0 := by decide +kernel

private theorem box12112_12_gram375_run : box12112_12_gram374_left.bind (run row12112Orientation.signs 18 0x54baa8b5b563b263b372b832b263b372b263b372b263b372b2635163b372506265326132) = box12112_12_gram375_run0 :=
  box12112_12_gram375_run0_eq

private def box12112_12_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram375_run0 0 0 2 8 (-171290758699652) false).map Grid.toRows)
private def box12112_12_gram375_left : Option (Grid 12) := box12112_12_gram375_leftRows.map Grid.ofRows
private theorem box12112_12_gram375_left_eq : splitChild? row12112Orientation.signs box12112_12_gram375_run0 0 0 2 8 (-171290758699652) false = box12112_12_gram375_left := by decide +kernel

private def box12112_12_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram375_run0 0 0 2 8 (-171290758699652) true).map Grid.toRows)
private def box12112_12_gram375_right : Option (Grid 12) := box12112_12_gram375_rightRows.map Grid.ofRows
private theorem box12112_12_gram375_right_eq : splitChild? row12112Orientation.signs box12112_12_gram375_run0 0 0 2 8 (-171290758699652) true = box12112_12_gram375_right := by decide +kernel

private def box12112_12_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram375_left.bind (run row12112Orientation.signs 32 0x51bab1a4a1949183b5635163b45343b2b3729362b432b13242b14251431054ba538693659265b1a4b563b263b372a172b432b132713242514051a721431054baa2b89586a8b5a7b5a2857285a194b5637563b26351638653b372a17291727132405153869286a8b5a7b5a28572859265768375837283b5635163865353825082b83286328132))).map Grid.toRows)
private def box12112_12_gram376_run0 : Option (Grid 12) := box12112_12_gram376_run0Rows.map Grid.ofRows
private theorem box12112_12_gram376_run0_eq : (box12112_12_gram375_left.bind (run row12112Orientation.signs 32 0x51bab1a4a1949183b5635163b45343b2b3729362b432b13242b14251431054ba538693659265b1a4b563b263b372a172b432b132713242514051a721431054baa2b89586a8b5a7b5a2857285a194b5637563b26351638653b372a17291727132405153869286a8b5a7b5a28572859265768375837283b5635163865353825082b83286328132)) = box12112_12_gram376_run0 := by decide +kernel

private def box12112_12_gram376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram376_run0.bind (run row12112Orientation.signs 32 0x51bab1a4a1949183b5635163b45343b2b3729362b432b13242b14251431054ba538693659265b1a4b563b263b372a172b432b132713242514051a721431054baa2b89586a8b5))).map Grid.toRows)
private def box12112_12_gram376_run32 : Option (Grid 12) := box12112_12_gram376_run32Rows.map Grid.ofRows
private theorem box12112_12_gram376_run32_eq : (box12112_12_gram376_run0.bind (run row12112Orientation.signs 32 0x51bab1a4a1949183b5635163b45343b2b3729362b432b13242b14251431054ba538693659265b1a4b563b263b372a172b432b132713242514051a721431054baa2b89586a8b5)) = box12112_12_gram376_run32 := by decide +kernel

private def box12112_12_gram376_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram376_run32.bind (run row12112Orientation.signs 3 0x51bab1a4a194))).map Grid.toRows)
private def box12112_12_gram376_run64 : Option (Grid 12) := box12112_12_gram376_run64Rows.map Grid.ofRows
private theorem box12112_12_gram376_run64_eq : (box12112_12_gram376_run32.bind (run row12112Orientation.signs 3 0x51bab1a4a194)) = box12112_12_gram376_run64 := by decide +kernel

private theorem box12112_12_gram376_run : box12112_12_gram375_left.bind (run row12112Orientation.signs 67 0x51bab1a4a1949183b5635163b45343b2b3729362b432b13242b14251431054ba538693659265b1a4b563b263b372a172b432b132713242514051a721431054baa2b89586a8b5a7b5a2857285a194b5637563b26351638653b372a17291727132405153869286a8b5a7b5a28572859265768375837283b5635163865353825082b83286328132) = box12112_12_gram376_run64 :=
  run_from_eq row12112Orientation.signs 32 35 0x51bab1a4a1949183b5635163b45343b2b3729362b432b13242b14251431054ba538693659265b1a4b563b263b372a172b432b132713242514051a721431054baa2b89586a8b5a7b5a2857285a194b5637563b26351638653b372a17291727132405153869286a8b5a7b5a28572859265768375837283b5635163865353825082b83286328132 box12112_12_gram376_run0_eq (run_from_eq row12112Orientation.signs 32 3 0x51bab1a4a1949183b5635163b45343b2b3729362b432b13242b14251431054ba538693659265b1a4b563b263b372a172b432b132713242514051a721431054baa2b89586a8b5 box12112_12_gram376_run32_eq (box12112_12_gram376_run64_eq))

def box12112_12_gram376 : Tree 12 := .close 67 0x51bab1a4a1949183b5635163b45343b2b3729362b432b13242b14251431054ba538693659265b1a4b563b263b372a172b432b132713242514051a721431054baa2b89586a8b5a7b5a2857285a194b5637563b26351638653b372a17291727132405153869286a8b5a7b5a28572859265768375837283b5635163865353825082b83286328132
private theorem box12112_12_gram376_checked : box12112_12_gram376.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram375_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram376_run (by decide +kernel)

private def box12112_12_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram375_right.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a34142314310a3b5b56343b2b372a17271324251405154baa3b6a7b5b563b263a6b2b372b4324251431054baa2857285b563b263b3727532405172855082))).map Grid.toRows)
private def box12112_12_gram377_run0 : Option (Grid 12) := box12112_12_gram377_run0Rows.map Grid.ofRows
private theorem box12112_12_gram377_run0_eq : (box12112_12_gram375_right.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a34142314310a3b5b56343b2b372a17271324251405154baa3b6a7b5b563b263a6b2b372b4324251431054baa2857285b563b263b3727532405172855082)) = box12112_12_gram377_run0 := by decide +kernel

private def box12112_12_gram377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram377_run0.bind (run row12112Orientation.signs 3 0xb1a4b432b132))).map Grid.toRows)
private def box12112_12_gram377_run32 : Option (Grid 12) := box12112_12_gram377_run32Rows.map Grid.ofRows
private theorem box12112_12_gram377_run32_eq : (box12112_12_gram377_run0.bind (run row12112Orientation.signs 3 0xb1a4b432b132)) = box12112_12_gram377_run32 := by decide +kernel

private theorem box12112_12_gram377_run : box12112_12_gram375_right.bind (run row12112Orientation.signs 35 0xb1a4b432b132a132a34142314310a3b5b56343b2b372a17271324251405154baa3b6a7b5b563b263a6b2b372b4324251431054baa2857285b563b263b3727532405172855082) = box12112_12_gram377_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb1a4b432b132a132a34142314310a3b5b56343b2b372a17271324251405154baa3b6a7b5b563b263a6b2b372b4324251431054baa2857285b563b263b3727532405172855082 box12112_12_gram377_run0_eq (box12112_12_gram377_run32_eq)

def box12112_12_gram377 : Tree 12 := .close 35 0xb1a4b432b132a132a34142314310a3b5b56343b2b372a17271324251405154baa3b6a7b5b563b263a6b2b372b4324251431054baa2857285b563b263b3727532405172855082
private theorem box12112_12_gram377_checked : box12112_12_gram377.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram375_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram377_run (by decide +kernel)

def box12112_12_gram375 : Tree 12 := .split 18 0x54baa8b5b563b263b372b832b263b372b263b372b263b372b2635163b372506265326132 2 8 (-171290758699652) box12112_12_gram376 box12112_12_gram377
private theorem box12112_12_gram375_checked : box12112_12_gram375.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram374_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram375_run box12112_12_gram375_left_eq box12112_12_gram375_right_eq box12112_12_gram376_checked box12112_12_gram377_checked

private def box12112_12_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram374_right.bind (run row12112Orientation.signs 16 0xa8b5b563b372b83254bab563b263b372b263b372b263b372b263516365326132))).map Grid.toRows)
private def box12112_12_gram378_run0 : Option (Grid 12) := box12112_12_gram378_run0Rows.map Grid.ofRows
private theorem box12112_12_gram378_run0_eq : (box12112_12_gram374_right.bind (run row12112Orientation.signs 16 0xa8b5b563b372b83254bab563b263b372b263b372b263b372b263516365326132)) = box12112_12_gram378_run0 := by decide +kernel

private theorem box12112_12_gram378_run : box12112_12_gram374_right.bind (run row12112Orientation.signs 16 0xa8b5b563b372b83254bab563b263b372b263b372b263b372b263516365326132) = box12112_12_gram378_run0 :=
  box12112_12_gram378_run0_eq

private def box12112_12_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram378_run0 0 0 2 8 (-171290758699652) false).map Grid.toRows)
private def box12112_12_gram378_left : Option (Grid 12) := box12112_12_gram378_leftRows.map Grid.ofRows
private theorem box12112_12_gram378_left_eq : splitChild? row12112Orientation.signs box12112_12_gram378_run0 0 0 2 8 (-171290758699652) false = box12112_12_gram378_left := by decide +kernel

private def box12112_12_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram378_run0 0 0 2 8 (-171290758699652) true).map Grid.toRows)
private def box12112_12_gram378_right : Option (Grid 12) := box12112_12_gram378_rightRows.map Grid.ofRows
private theorem box12112_12_gram378_right_eq : splitChild? row12112Orientation.signs box12112_12_gram378_run0 0 0 2 8 (-171290758699652) true = box12112_12_gram378_right := by decide +kernel

private def box12112_12_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram378_left.bind (run row12112Orientation.signs 31 0x51bab1a4b563b372a172b432b13271324251431054baa2b8b563b263a7b2b372405154baa2b8a8b5a7b5a285728575837283b5635163506353825082b832))).map Grid.toRows)
private def box12112_12_gram379_run0 : Option (Grid 12) := box12112_12_gram379_run0Rows.map Grid.ofRows
private theorem box12112_12_gram379_run0_eq : (box12112_12_gram378_left.bind (run row12112Orientation.signs 31 0x51bab1a4b563b372a172b432b13271324251431054baa2b8b563b263a7b2b372405154baa2b8a8b5a7b5a285728575837283b5635163506353825082b832)) = box12112_12_gram379_run0 := by decide +kernel

private theorem box12112_12_gram379_run : box12112_12_gram378_left.bind (run row12112Orientation.signs 31 0x51bab1a4b563b372a172b432b13271324251431054baa2b8b563b263a7b2b372405154baa2b8a8b5a7b5a285728575837283b5635163506353825082b832) = box12112_12_gram379_run0 :=
  box12112_12_gram379_run0_eq

def box12112_12_gram379 : Tree 12 := .close 31 0x51bab1a4b563b372a172b432b13271324251431054baa2b8b563b263a7b2b372405154baa2b8a8b5a7b5a285728575837283b5635163506353825082b832
private theorem box12112_12_gram379_checked : box12112_12_gram379.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram378_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram379_run (by decide +kernel)

private def box12112_12_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram378_right.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a34142314310a28543b2b372a172b4324251403154baa8b5a7b5a3b5a285b563b26343b2b372b4324251431054baa3b6b563b263b372405172855082))).map Grid.toRows)
private def box12112_12_gram380_run0 : Option (Grid 12) := box12112_12_gram380_run0Rows.map Grid.ofRows
private theorem box12112_12_gram380_run0_eq : (box12112_12_gram378_right.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a34142314310a28543b2b372a172b4324251403154baa8b5a7b5a3b5a285b563b26343b2b372b4324251431054baa3b6b563b263b372405172855082)) = box12112_12_gram380_run0 := by decide +kernel

private def box12112_12_gram380_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram380_run0.bind (run row12112Orientation.signs 2 0xb1a4b432))).map Grid.toRows)
private def box12112_12_gram380_run32 : Option (Grid 12) := box12112_12_gram380_run32Rows.map Grid.ofRows
private theorem box12112_12_gram380_run32_eq : (box12112_12_gram380_run0.bind (run row12112Orientation.signs 2 0xb1a4b432)) = box12112_12_gram380_run32 := by decide +kernel

private theorem box12112_12_gram380_run : box12112_12_gram378_right.bind (run row12112Orientation.signs 34 0xb1a4b432b132a132a34142314310a28543b2b372a172b4324251403154baa8b5a7b5a3b5a285b563b26343b2b372b4324251431054baa3b6b563b263b372405172855082) = box12112_12_gram380_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb1a4b432b132a132a34142314310a28543b2b372a172b4324251403154baa8b5a7b5a3b5a285b563b26343b2b372b4324251431054baa3b6b563b263b372405172855082 box12112_12_gram380_run0_eq (box12112_12_gram380_run32_eq)

def box12112_12_gram380 : Tree 12 := .close 34 0xb1a4b432b132a132a34142314310a28543b2b372a172b4324251403154baa8b5a7b5a3b5a285b563b26343b2b372b4324251431054baa3b6b563b263b372405172855082
private theorem box12112_12_gram380_checked : box12112_12_gram380.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram378_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram380_run (by decide +kernel)

def box12112_12_gram378 : Tree 12 := .split 16 0xa8b5b563b372b83254bab563b263b372b263b372b263b372b263516365326132 2 8 (-171290758699652) box12112_12_gram379 box12112_12_gram380
private theorem box12112_12_gram378_checked : box12112_12_gram378.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram374_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram378_run box12112_12_gram378_left_eq box12112_12_gram378_right_eq box12112_12_gram379_checked box12112_12_gram380_checked

def box12112_12_gram374 : Tree 12 := .split 8 0x7532728575324210b165728351322130 3 6 (26281139228100) box12112_12_gram375 box12112_12_gram378
private theorem box12112_12_gram374_checked : box12112_12_gram374.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram373_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram374_run box12112_12_gram374_left_eq box12112_12_gram374_right_eq box12112_12_gram375_checked box12112_12_gram378_checked

private def box12112_12_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram373_right.bind (run row12112Orientation.signs 32 0x21baa1b6b1a5b563b263a653a253b372b172a321a3b7a387a194b263b372a172a251a941a72172859183b263a17293629271a2517521b3877285a1947283918371839362b1628152b832753281326132513292712130))).map Grid.toRows)
private def box12112_12_gram381_run0 : Option (Grid 12) := box12112_12_gram381_run0Rows.map Grid.ofRows
private theorem box12112_12_gram381_run0_eq : (box12112_12_gram373_right.bind (run row12112Orientation.signs 32 0x21baa1b6b1a5b563b263a653a253b372b172a321a3b7a387a194b263b372a172a251a941a72172859183b263a17293629271a2517521b3877285a1947283918371839362b1628152b832753281326132513292712130)) = box12112_12_gram381_run0 := by decide +kernel

private def box12112_12_gram381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram381_run0.bind (run row12112Orientation.signs 11 0x21baa1b6b1a5b563b263a653a253b372b172a321a3b7))).map Grid.toRows)
private def box12112_12_gram381_run32 : Option (Grid 12) := box12112_12_gram381_run32Rows.map Grid.ofRows
private theorem box12112_12_gram381_run32_eq : (box12112_12_gram381_run0.bind (run row12112Orientation.signs 11 0x21baa1b6b1a5b563b263a653a253b372b172a321a3b7)) = box12112_12_gram381_run32 := by decide +kernel

private theorem box12112_12_gram381_run : box12112_12_gram373_right.bind (run row12112Orientation.signs 43 0x21baa1b6b1a5b563b263a653a253b372b172a321a3b7a387a194b263b372a172a251a941a72172859183b263a17293629271a2517521b3877285a1947283918371839362b1628152b832753281326132513292712130) = box12112_12_gram381_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x21baa1b6b1a5b563b263a653a253b372b172a321a3b7a387a194b263b372a172a251a941a72172859183b263a17293629271a2517521b3877285a1947283918371839362b1628152b832753281326132513292712130 box12112_12_gram381_run0_eq (box12112_12_gram381_run32_eq)

def box12112_12_gram381 : Tree 12 := .close 43 0x21baa1b6b1a5b563b263a653a253b372b172a321a3b7a387a194b263b372a172a251a941a72172859183b263a17293629271a2517521b3877285a1947283918371839362b1628152b832753281326132513292712130
private theorem box12112_12_gram381_checked : box12112_12_gram381.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram373_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram381_run (by decide +kernel)

def box12112_12_gram373 : Tree 12 := .split 1 0x7285 2 3 (33918302274027) box12112_12_gram374 box12112_12_gram381
private theorem box12112_12_gram373_checked : box12112_12_gram373.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram371_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram373_run box12112_12_gram373_left_eq box12112_12_gram373_right_eq box12112_12_gram374_checked box12112_12_gram381_checked

def box12112_12_gram371 : Tree 12 := .split 8 0x75637683b26351635162863265326132 2 8 (-182923577977627) box12112_12_gram372 box12112_12_gram373
private theorem box12112_12_gram371_checked : box12112_12_gram371.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram370_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram371_run box12112_12_gram371_left_eq box12112_12_gram371_right_eq box12112_12_gram372_checked box12112_12_gram373_checked

private def box12112_12_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram370_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132))).map Grid.toRows)
private def box12112_12_gram382_run0 : Option (Grid 12) := box12112_12_gram382_run0Rows.map Grid.ofRows
private theorem box12112_12_gram382_run0_eq : (box12112_12_gram370_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132)) = box12112_12_gram382_run0 := by decide +kernel

private theorem box12112_12_gram382_run : box12112_12_gram370_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132) = box12112_12_gram382_run0 :=
  box12112_12_gram382_run0_eq

private def box12112_12_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram382_run0 0 0 2 8 (-182923577977627) false).map Grid.toRows)
private def box12112_12_gram382_left : Option (Grid 12) := box12112_12_gram382_leftRows.map Grid.ofRows
private theorem box12112_12_gram382_left_eq : splitChild? row12112Orientation.signs box12112_12_gram382_run0 0 0 2 8 (-182923577977627) false = box12112_12_gram382_left := by decide +kernel

private def box12112_12_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram382_run0 0 0 2 8 (-182923577977627) true).map Grid.toRows)
private def box12112_12_gram382_right : Option (Grid 12) := box12112_12_gram382_rightRows.map Grid.ofRows
private theorem box12112_12_gram382_right_eq : splitChild? row12112Orientation.signs box12112_12_gram382_run0 0 0 2 8 (-182923577977627) true = box12112_12_gram382_right := by decide +kernel

private def box12112_12_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram382_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_12_gram383_run0 : Option (Grid 12) := box12112_12_gram383_run0Rows.map Grid.ofRows
private theorem box12112_12_gram383_run0_eq : (box12112_12_gram382_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_12_gram383_run0 := by decide +kernel

private theorem box12112_12_gram383_run : box12112_12_gram382_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_12_gram383_run0 :=
  box12112_12_gram383_run0_eq

def box12112_12_gram383 : Tree 12 := .close 1 0x8120
private theorem box12112_12_gram383_checked : box12112_12_gram383.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram382_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram383_run (by decide +kernel)

private def box12112_12_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram382_right.bind (run row12112Orientation.signs 15 0xb263b3727285b263b37275327285b173b263b37275327285b26375327285))).map Grid.toRows)
private def box12112_12_gram384_run0 : Option (Grid 12) := box12112_12_gram384_run0Rows.map Grid.ofRows
private theorem box12112_12_gram384_run0_eq : (box12112_12_gram382_right.bind (run row12112Orientation.signs 15 0xb263b3727285b263b37275327285b173b263b37275327285b26375327285)) = box12112_12_gram384_run0 := by decide +kernel

private theorem box12112_12_gram384_run : box12112_12_gram382_right.bind (run row12112Orientation.signs 15 0xb263b3727285b263b37275327285b173b263b37275327285b26375327285) = box12112_12_gram384_run0 :=
  box12112_12_gram384_run0_eq

private def box12112_12_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram384_run0 0 0 2 3 (33918302274027) false).map Grid.toRows)
private def box12112_12_gram384_left : Option (Grid 12) := box12112_12_gram384_leftRows.map Grid.ofRows
private theorem box12112_12_gram384_left_eq : splitChild? row12112Orientation.signs box12112_12_gram384_run0 0 0 2 3 (33918302274027) false = box12112_12_gram384_left := by decide +kernel

private def box12112_12_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram384_run0 0 0 2 3 (33918302274027) true).map Grid.toRows)
private def box12112_12_gram384_right : Option (Grid 12) := box12112_12_gram384_rightRows.map Grid.ofRows
private theorem box12112_12_gram384_right_eq : splitChild? row12112Orientation.signs box12112_12_gram384_run0 0 0 2 3 (33918302274027) true = box12112_12_gram384_right := by decide +kernel

private def box12112_12_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram384_left.bind (run row12112Orientation.signs 21 0xa285b372a8b5b563b263b83276b2b3727285b263b3727532421072857283b263b3727532653251322130))).map Grid.toRows)
private def box12112_12_gram385_run0 : Option (Grid 12) := box12112_12_gram385_run0Rows.map Grid.ofRows
private theorem box12112_12_gram385_run0_eq : (box12112_12_gram384_left.bind (run row12112Orientation.signs 21 0xa285b372a8b5b563b263b83276b2b3727285b263b3727532421072857283b263b3727532653251322130)) = box12112_12_gram385_run0 := by decide +kernel

private theorem box12112_12_gram385_run : box12112_12_gram384_left.bind (run row12112Orientation.signs 21 0xa285b372a8b5b563b263b83276b2b3727285b263b3727532421072857283b263b3727532653251322130) = box12112_12_gram385_run0 :=
  box12112_12_gram385_run0_eq

private def box12112_12_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram385_run0 0 0 3 6 (50268882868830) false).map Grid.toRows)
private def box12112_12_gram385_left : Option (Grid 12) := box12112_12_gram385_leftRows.map Grid.ofRows
private theorem box12112_12_gram385_left_eq : splitChild? row12112Orientation.signs box12112_12_gram385_run0 0 0 3 6 (50268882868830) false = box12112_12_gram385_left := by decide +kernel

private def box12112_12_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram385_run0 0 0 3 6 (50268882868830) true).map Grid.toRows)
private def box12112_12_gram385_right : Option (Grid 12) := box12112_12_gram385_rightRows.map Grid.ofRows
private theorem box12112_12_gram385_right_eq : splitChild? row12112Orientation.signs box12112_12_gram385_run0 0 0 3 6 (50268882868830) true = box12112_12_gram385_right := by decide +kernel

private def box12112_12_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram385_left.bind (run row12112Orientation.signs 22 0xa3b6a6b2b37254baa8b57285b5637563b26376b2b372b263b372b8327285756376b2b372b263516365326132))).map Grid.toRows)
private def box12112_12_gram386_run0 : Option (Grid 12) := box12112_12_gram386_run0Rows.map Grid.ofRows
private theorem box12112_12_gram386_run0_eq : (box12112_12_gram385_left.bind (run row12112Orientation.signs 22 0xa3b6a6b2b37254baa8b57285b5637563b26376b2b372b263b372b8327285756376b2b372b263516365326132)) = box12112_12_gram386_run0 := by decide +kernel

private theorem box12112_12_gram386_run : box12112_12_gram385_left.bind (run row12112Orientation.signs 22 0xa3b6a6b2b37254baa8b57285b5637563b26376b2b372b263b372b8327285756376b2b372b263516365326132) = box12112_12_gram386_run0 :=
  box12112_12_gram386_run0_eq

private def box12112_12_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram386_run0 0 0 2 8 (-171290758699652) false).map Grid.toRows)
private def box12112_12_gram386_left : Option (Grid 12) := box12112_12_gram386_leftRows.map Grid.ofRows
private theorem box12112_12_gram386_left_eq : splitChild? row12112Orientation.signs box12112_12_gram386_run0 0 0 2 8 (-171290758699652) false = box12112_12_gram386_left := by decide +kernel

private def box12112_12_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram386_run0 0 0 2 8 (-171290758699652) true).map Grid.toRows)
private def box12112_12_gram386_right : Option (Grid 12) := box12112_12_gram386_rightRows.map Grid.ofRows
private theorem box12112_12_gram386_right_eq : splitChild? row12112Orientation.signs box12112_12_gram386_run0 0 0 2 8 (-171290758699652) true = box12112_12_gram386_right := by decide +kernel

private def box12112_12_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram386_left.bind (run row12112Orientation.signs 30 0x51bab1a4b432b132a132a3414310a3b243b2a172a3524251405154baa2b85386a8b5a7b5a285728575837283b56351635063865353825082b8328632))).map Grid.toRows)
private def box12112_12_gram387_run0 : Option (Grid 12) := box12112_12_gram387_run0Rows.map Grid.ofRows
private theorem box12112_12_gram387_run0_eq : (box12112_12_gram386_left.bind (run row12112Orientation.signs 30 0x51bab1a4b432b132a132a3414310a3b243b2a172a3524251405154baa2b85386a8b5a7b5a285728575837283b56351635063865353825082b8328632)) = box12112_12_gram387_run0 := by decide +kernel

private theorem box12112_12_gram387_run : box12112_12_gram386_left.bind (run row12112Orientation.signs 30 0x51bab1a4b432b132a132a3414310a3b243b2a172a3524251405154baa2b85386a8b5a7b5a285728575837283b56351635063865353825082b8328632) = box12112_12_gram387_run0 :=
  box12112_12_gram387_run0_eq

def box12112_12_gram387 : Tree 12 := .close 30 0x51bab1a4b432b132a132a3414310a3b243b2a172a3524251405154baa2b85386a8b5a7b5a285728575837283b56351635063865353825082b8328632
private theorem box12112_12_gram387_checked : box12112_12_gram387.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram386_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram387_run (by decide +kernel)

private def box12112_12_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram386_right.bind (run row12112Orientation.signs 28 0xb1a4b432b132a132a3414231431043b2b372a17271324251403154baa7b5a3b543b2b4324251431054baa3b6b563b263b372405172855082))).map Grid.toRows)
private def box12112_12_gram388_run0 : Option (Grid 12) := box12112_12_gram388_run0Rows.map Grid.ofRows
private theorem box12112_12_gram388_run0_eq : (box12112_12_gram386_right.bind (run row12112Orientation.signs 28 0xb1a4b432b132a132a3414231431043b2b372a17271324251403154baa7b5a3b543b2b4324251431054baa3b6b563b263b372405172855082)) = box12112_12_gram388_run0 := by decide +kernel

private theorem box12112_12_gram388_run : box12112_12_gram386_right.bind (run row12112Orientation.signs 28 0xb1a4b432b132a132a3414231431043b2b372a17271324251403154baa7b5a3b543b2b4324251431054baa3b6b563b263b372405172855082) = box12112_12_gram388_run0 :=
  box12112_12_gram388_run0_eq

def box12112_12_gram388 : Tree 12 := .close 28 0xb1a4b432b132a132a3414231431043b2b372a17271324251403154baa7b5a3b543b2b4324251431054baa3b6b563b263b372405172855082
private theorem box12112_12_gram388_checked : box12112_12_gram388.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram386_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram388_run (by decide +kernel)

def box12112_12_gram386 : Tree 12 := .split 22 0xa3b6a6b2b37254baa8b57285b5637563b26376b2b372b263b372b8327285756376b2b372b263516365326132 2 8 (-171290758699652) box12112_12_gram387 box12112_12_gram388
private theorem box12112_12_gram386_checked : box12112_12_gram386.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram385_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram386_run box12112_12_gram386_left_eq box12112_12_gram386_right_eq box12112_12_gram387_checked box12112_12_gram388_checked

private def box12112_12_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram385_right.bind (run row12112Orientation.signs 32 0x51bab1a5b563b372b132a132a3b8a2b8a8b5a2857285b873b5637563b26376b2a3b2b372b362a352a152a2b8a3b6a8b5728572b3b873b5637563b2635163b36265326132))).map Grid.toRows)
private def box12112_12_gram389_run0 : Option (Grid 12) := box12112_12_gram389_run0Rows.map Grid.ofRows
private theorem box12112_12_gram389_run0_eq : (box12112_12_gram385_right.bind (run row12112Orientation.signs 32 0x51bab1a5b563b372b132a132a3b8a2b8a8b5a2857285b873b5637563b26376b2a3b2b372b362a352a152a2b8a3b6a8b5728572b3b873b5637563b2635163b36265326132)) = box12112_12_gram389_run0 := by decide +kernel

private def box12112_12_gram389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram389_run0.bind (run row12112Orientation.signs 2 0x51bab1a5))).map Grid.toRows)
private def box12112_12_gram389_run32 : Option (Grid 12) := box12112_12_gram389_run32Rows.map Grid.ofRows
private theorem box12112_12_gram389_run32_eq : (box12112_12_gram389_run0.bind (run row12112Orientation.signs 2 0x51bab1a5)) = box12112_12_gram389_run32 := by decide +kernel

private theorem box12112_12_gram389_run : box12112_12_gram385_right.bind (run row12112Orientation.signs 34 0x51bab1a5b563b372b132a132a3b8a2b8a8b5a2857285b873b5637563b26376b2a3b2b372b362a352a152a2b8a3b6a8b5728572b3b873b5637563b2635163b36265326132) = box12112_12_gram389_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x51bab1a5b563b372b132a132a3b8a2b8a8b5a2857285b873b5637563b26376b2a3b2b372b362a352a152a2b8a3b6a8b5728572b3b873b5637563b2635163b36265326132 box12112_12_gram389_run0_eq (box12112_12_gram389_run32_eq)

def box12112_12_gram389 : Tree 12 := .close 34 0x51bab1a5b563b372b132a132a3b8a2b8a8b5a2857285b873b5637563b26376b2a3b2b372b362a352a152a2b8a3b6a8b5728572b3b873b5637563b2635163b36265326132
private theorem box12112_12_gram389_checked : box12112_12_gram389.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram385_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram389_run (by decide +kernel)

def box12112_12_gram385 : Tree 12 := .split 21 0xa285b372a8b5b563b263b83276b2b3727285b263b3727532421072857283b263b3727532653251322130 3 6 (50268882868830) box12112_12_gram386 box12112_12_gram389
private theorem box12112_12_gram385_checked : box12112_12_gram385.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram384_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram385_run box12112_12_gram385_left_eq box12112_12_gram385_right_eq box12112_12_gram386_checked box12112_12_gram389_checked

private def box12112_12_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram384_right.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183b563b3729362a152b132a2b19271b321b1a57285a1949183b563b263b372a17293627532b13271329271a2857285b263b3727532728572837183b263b372815275326532813251322130))).map Grid.toRows)
private def box12112_12_gram390_run0 : Option (Grid 12) := box12112_12_gram390_run0Rows.map Grid.ofRows
private theorem box12112_12_gram390_run0_eq : (box12112_12_gram384_right.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183b563b3729362a152b132a2b19271b321b1a57285a1949183b563b263b372a17293627532b13271329271a2857285b263b3727532728572837183b263b372815275326532813251322130)) = box12112_12_gram390_run0 := by decide +kernel

private def box12112_12_gram390_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram390_run0.bind (run row12112Orientation.signs 9 0x51bab1a5a1949183b563b3729362a152b132))).map Grid.toRows)
private def box12112_12_gram390_run32 : Option (Grid 12) := box12112_12_gram390_run32Rows.map Grid.ofRows
private theorem box12112_12_gram390_run32_eq : (box12112_12_gram390_run0.bind (run row12112Orientation.signs 9 0x51bab1a5a1949183b563b3729362a152b132)) = box12112_12_gram390_run32 := by decide +kernel

private theorem box12112_12_gram390_run : box12112_12_gram384_right.bind (run row12112Orientation.signs 41 0x51bab1a5a1949183b563b3729362a152b132a2b19271b321b1a57285a1949183b563b263b372a17293627532b13271329271a2857285b263b3727532728572837183b263b372815275326532813251322130) = box12112_12_gram390_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x51bab1a5a1949183b563b3729362a152b132a2b19271b321b1a57285a1949183b563b263b372a17293627532b13271329271a2857285b263b3727532728572837183b263b372815275326532813251322130 box12112_12_gram390_run0_eq (box12112_12_gram390_run32_eq)

def box12112_12_gram390 : Tree 12 := .close 41 0x51bab1a5a1949183b563b3729362a152b132a2b19271b321b1a57285a1949183b563b263b372a17293627532b13271329271a2857285b263b3727532728572837183b263b372815275326532813251322130
private theorem box12112_12_gram390_checked : box12112_12_gram390.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram384_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram390_run (by decide +kernel)

def box12112_12_gram384 : Tree 12 := .split 15 0xb263b3727285b263b37275327285b173b263b37275327285b26375327285 2 3 (33918302274027) box12112_12_gram385 box12112_12_gram390
private theorem box12112_12_gram384_checked : box12112_12_gram384.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram382_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram384_run box12112_12_gram384_left_eq box12112_12_gram384_right_eq box12112_12_gram385_checked box12112_12_gram390_checked

def box12112_12_gram382 : Tree 12 := .split 6 0x756376835163516265326132 2 8 (-182923577977627) box12112_12_gram383 box12112_12_gram384
private theorem box12112_12_gram382_checked : box12112_12_gram382.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram370_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram382_run box12112_12_gram382_left_eq box12112_12_gram382_right_eq box12112_12_gram383_checked box12112_12_gram384_checked

def box12112_12_gram370 : Tree 12 := .split 2 0x72832130 3 6 (38275011048465) box12112_12_gram371 box12112_12_gram382
private theorem box12112_12_gram370_checked : box12112_12_gram370.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram369_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram370_run box12112_12_gram370_left_eq box12112_12_gram370_right_eq box12112_12_gram371_checked box12112_12_gram382_checked

private def box12112_12_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram369_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_12_gram391_run0 : Option (Grid 12) := box12112_12_gram391_run0Rows.map Grid.ofRows
private theorem box12112_12_gram391_run0_eq : (box12112_12_gram369_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_12_gram391_run0 := by decide +kernel

private theorem box12112_12_gram391_run : box12112_12_gram369_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_12_gram391_run0 :=
  box12112_12_gram391_run0_eq

def box12112_12_gram391 : Tree 12 := .close 1 0x8032
private theorem box12112_12_gram391_checked : box12112_12_gram391.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram369_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram391_run (by decide +kernel)

def box12112_12_gram369 : Tree 12 := .split 1 0x8652 2 3 (47772496462076) box12112_12_gram370 box12112_12_gram391
theorem box12112_12_gram369_checked : box12112_12_gram369.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram368_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram369_run box12112_12_gram369_left_eq box12112_12_gram369_right_eq box12112_12_gram370_checked box12112_12_gram391_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
