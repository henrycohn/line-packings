module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.Bounds

/-! # Gram checks for row 12112 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_13_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram376_left.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_13_gram377_run0 : Option (Grid 12) := box12112_13_gram377_run0Rows.map Grid.ofRows
private theorem box12112_13_gram377_run0_eq : (box12112_13_gram376_left.bind (run row12112Orientation.signs 1 0x8652)) = box12112_13_gram377_run0 := by decide +kernel

private theorem box12112_13_gram377_run : box12112_13_gram376_left.bind (run row12112Orientation.signs 1 0x8652) = box12112_13_gram377_run0 :=
  box12112_13_gram377_run0_eq

private def box12112_13_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram377_run0 0 0 2 3 (47749254982126) false).map Grid.toRows)
private def box12112_13_gram377_left : Option (Grid 12) := box12112_13_gram377_leftRows.map Grid.ofRows
private theorem box12112_13_gram377_left_eq : splitChild? row12112Orientation.signs box12112_13_gram377_run0 0 0 2 3 (47749254982126) false = box12112_13_gram377_left := by decide +kernel

private def box12112_13_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram377_run0 0 0 2 3 (47749254982126) true).map Grid.toRows)
private def box12112_13_gram377_right : Option (Grid 12) := box12112_13_gram377_rightRows.map Grid.ofRows
private theorem box12112_13_gram377_right_eq : splitChild? row12112Orientation.signs box12112_13_gram377_run0 0 0 2 3 (47749254982126) true = box12112_13_gram377_right := by decide +kernel

private def box12112_13_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram377_left.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_13_gram378_run0 : Option (Grid 12) := box12112_13_gram378_run0Rows.map Grid.ofRows
private theorem box12112_13_gram378_run0_eq : (box12112_13_gram377_left.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_13_gram378_run0 := by decide +kernel

private theorem box12112_13_gram378_run : box12112_13_gram377_left.bind (run row12112Orientation.signs 2 0x72832130) = box12112_13_gram378_run0 :=
  box12112_13_gram378_run0_eq

private def box12112_13_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram378_run0 0 0 3 6 (38655760805523) false).map Grid.toRows)
private def box12112_13_gram378_left : Option (Grid 12) := box12112_13_gram378_leftRows.map Grid.ofRows
private theorem box12112_13_gram378_left_eq : splitChild? row12112Orientation.signs box12112_13_gram378_run0 0 0 3 6 (38655760805523) false = box12112_13_gram378_left := by decide +kernel

private def box12112_13_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram378_run0 0 0 3 6 (38655760805523) true).map Grid.toRows)
private def box12112_13_gram378_right : Option (Grid 12) := box12112_13_gram378_rightRows.map Grid.ofRows
private theorem box12112_13_gram378_right_eq : splitChild? row12112Orientation.signs box12112_13_gram378_run0 0 0 3 6 (38655760805523) true = box12112_13_gram378_right := by decide +kernel

private def box12112_13_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram378_left.bind (run row12112Orientation.signs 7 0x75637683b2635162863265326132))).map Grid.toRows)
private def box12112_13_gram379_run0 : Option (Grid 12) := box12112_13_gram379_run0Rows.map Grid.ofRows
private theorem box12112_13_gram379_run0_eq : (box12112_13_gram378_left.bind (run row12112Orientation.signs 7 0x75637683b2635162863265326132)) = box12112_13_gram379_run0 := by decide +kernel

private theorem box12112_13_gram379_run : box12112_13_gram378_left.bind (run row12112Orientation.signs 7 0x75637683b2635162863265326132) = box12112_13_gram379_run0 :=
  box12112_13_gram379_run0_eq

private def box12112_13_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram379_run0 0 0 2 8 (-183152831718296) false).map Grid.toRows)
private def box12112_13_gram379_left : Option (Grid 12) := box12112_13_gram379_leftRows.map Grid.ofRows
private theorem box12112_13_gram379_left_eq : splitChild? row12112Orientation.signs box12112_13_gram379_run0 0 0 2 8 (-183152831718296) false = box12112_13_gram379_left := by decide +kernel

private def box12112_13_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram379_run0 0 0 2 8 (-183152831718296) true).map Grid.toRows)
private def box12112_13_gram379_right : Option (Grid 12) := box12112_13_gram379_rightRows.map Grid.ofRows
private theorem box12112_13_gram379_right_eq : splitChild? row12112Orientation.signs box12112_13_gram379_run0 0 0 2 8 (-183152831718296) true = box12112_13_gram379_right := by decide +kernel

private def box12112_13_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram379_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_13_gram380_run0 : Option (Grid 12) := box12112_13_gram380_run0Rows.map Grid.ofRows
private theorem box12112_13_gram380_run0_eq : (box12112_13_gram379_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_13_gram380_run0 := by decide +kernel

private theorem box12112_13_gram380_run : box12112_13_gram379_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_13_gram380_run0 :=
  box12112_13_gram380_run0_eq

def box12112_13_gram380 : Tree 12 := .close 1 0x8120
private theorem box12112_13_gram380_checked : box12112_13_gram380.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram379_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram380_run (by decide +kernel)

private def box12112_13_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram379_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_13_gram381_run0 : Option (Grid 12) := box12112_13_gram381_run0Rows.map Grid.ofRows
private theorem box12112_13_gram381_run0_eq : (box12112_13_gram379_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_13_gram381_run0 := by decide +kernel

private theorem box12112_13_gram381_run : box12112_13_gram379_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_13_gram381_run0 :=
  box12112_13_gram381_run0_eq

private def box12112_13_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram381_run0 0 0 2 3 (34177183659594) false).map Grid.toRows)
private def box12112_13_gram381_left : Option (Grid 12) := box12112_13_gram381_leftRows.map Grid.ofRows
private theorem box12112_13_gram381_left_eq : splitChild? row12112Orientation.signs box12112_13_gram381_run0 0 0 2 3 (34177183659594) false = box12112_13_gram381_left := by decide +kernel

private def box12112_13_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram381_run0 0 0 2 3 (34177183659594) true).map Grid.toRows)
private def box12112_13_gram381_right : Option (Grid 12) := box12112_13_gram381_rightRows.map Grid.ofRows
private theorem box12112_13_gram381_right_eq : splitChild? row12112Orientation.signs box12112_13_gram381_run0 0 0 2 3 (34177183659594) true = box12112_13_gram381_right := by decide +kernel

private def box12112_13_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram381_left.bind (run row12112Orientation.signs 11 0x728575327285b173b372753242107285728375322130))).map Grid.toRows)
private def box12112_13_gram382_run0 : Option (Grid 12) := box12112_13_gram382_run0Rows.map Grid.ofRows
private theorem box12112_13_gram382_run0_eq : (box12112_13_gram381_left.bind (run row12112Orientation.signs 11 0x728575327285b173b372753242107285728375322130)) = box12112_13_gram382_run0 := by decide +kernel

private theorem box12112_13_gram382_run : box12112_13_gram381_left.bind (run row12112Orientation.signs 11 0x728575327285b173b372753242107285728375322130) = box12112_13_gram382_run0 :=
  box12112_13_gram382_run0_eq

private def box12112_13_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram382_run0 0 0 3 6 (26675891256843) false).map Grid.toRows)
private def box12112_13_gram382_left : Option (Grid 12) := box12112_13_gram382_leftRows.map Grid.ofRows
private theorem box12112_13_gram382_left_eq : splitChild? row12112Orientation.signs box12112_13_gram382_run0 0 0 3 6 (26675891256843) false = box12112_13_gram382_left := by decide +kernel

private def box12112_13_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram382_run0 0 0 3 6 (26675891256843) true).map Grid.toRows)
private def box12112_13_gram382_right : Option (Grid 12) := box12112_13_gram382_rightRows.map Grid.ofRows
private theorem box12112_13_gram382_right_eq : splitChild? row12112Orientation.signs box12112_13_gram382_run0 0 0 3 6 (26675891256843) true = box12112_13_gram382_right := by decide +kernel

private def box12112_13_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram382_left.bind (run row12112Orientation.signs 14 0x54ba9265b563b263b372b263b372b263b372b2635163653261326032))).map Grid.toRows)
private def box12112_13_gram383_run0 : Option (Grid 12) := box12112_13_gram383_run0Rows.map Grid.ofRows
private theorem box12112_13_gram383_run0_eq : (box12112_13_gram382_left.bind (run row12112Orientation.signs 14 0x54ba9265b563b263b372b263b372b263b372b2635163653261326032)) = box12112_13_gram383_run0 := by decide +kernel

private theorem box12112_13_gram383_run : box12112_13_gram382_left.bind (run row12112Orientation.signs 14 0x54ba9265b563b263b372b263b372b263b372b2635163653261326032) = box12112_13_gram383_run0 :=
  box12112_13_gram383_run0_eq

private def box12112_13_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram383_run0 0 0 2 8 (-171542280333922) false).map Grid.toRows)
private def box12112_13_gram383_left : Option (Grid 12) := box12112_13_gram383_leftRows.map Grid.ofRows
private theorem box12112_13_gram383_left_eq : splitChild? row12112Orientation.signs box12112_13_gram383_run0 0 0 2 8 (-171542280333922) false = box12112_13_gram383_left := by decide +kernel

private def box12112_13_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram383_run0 0 0 2 8 (-171542280333922) true).map Grid.toRows)
private def box12112_13_gram383_right : Option (Grid 12) := box12112_13_gram383_rightRows.map Grid.ofRows
private theorem box12112_13_gram383_right_eq : splitChild? row12112Orientation.signs box12112_13_gram383_run0 0 0 2 8 (-171542280333922) true = box12112_13_gram383_right := by decide +kernel

private def box12112_13_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram383_left.bind (run row12112Orientation.signs 32 0x51bab1a4a1949183b5635163b372a1729362b432b13271324251a721431054baa2b85386a8b5a7b5a285728593659265a194b5637563b26351638653b372a172917276327132405154baa2b8958653869286a8b5a7b5a2857285926575837283b563516350638653958253825082b83286328132))).map Grid.toRows)
private def box12112_13_gram384_run0 : Option (Grid 12) := box12112_13_gram384_run0Rows.map Grid.ofRows
private theorem box12112_13_gram384_run0_eq : (box12112_13_gram383_left.bind (run row12112Orientation.signs 32 0x51bab1a4a1949183b5635163b372a1729362b432b13271324251a721431054baa2b85386a8b5a7b5a285728593659265a194b5637563b26351638653b372a172917276327132405154baa2b8958653869286a8b5a7b5a2857285926575837283b563516350638653958253825082b83286328132)) = box12112_13_gram384_run0 := by decide +kernel

private def box12112_13_gram384_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram384_run0.bind (run row12112Orientation.signs 26 0x51bab1a4a1949183b5635163b372a1729362b432b13271324251a721431054baa2b85386a8b5a7b5a285728593659265a194b563))).map Grid.toRows)
private def box12112_13_gram384_run32 : Option (Grid 12) := box12112_13_gram384_run32Rows.map Grid.ofRows
private theorem box12112_13_gram384_run32_eq : (box12112_13_gram384_run0.bind (run row12112Orientation.signs 26 0x51bab1a4a1949183b5635163b372a1729362b432b13271324251a721431054baa2b85386a8b5a7b5a285728593659265a194b563)) = box12112_13_gram384_run32 := by decide +kernel

private theorem box12112_13_gram384_run : box12112_13_gram383_left.bind (run row12112Orientation.signs 58 0x51bab1a4a1949183b5635163b372a1729362b432b13271324251a721431054baa2b85386a8b5a7b5a285728593659265a194b5637563b26351638653b372a172917276327132405154baa2b8958653869286a8b5a7b5a2857285926575837283b563516350638653958253825082b83286328132) = box12112_13_gram384_run32 :=
  run_from_eq row12112Orientation.signs 32 26 0x51bab1a4a1949183b5635163b372a1729362b432b13271324251a721431054baa2b85386a8b5a7b5a285728593659265a194b5637563b26351638653b372a172917276327132405154baa2b8958653869286a8b5a7b5a2857285926575837283b563516350638653958253825082b83286328132 box12112_13_gram384_run0_eq (box12112_13_gram384_run32_eq)

def box12112_13_gram384 : Tree 12 := .close 58 0x51bab1a4a1949183b5635163b372a1729362b432b13271324251a721431054baa2b85386a8b5a7b5a285728593659265a194b5637563b26351638653b372a172917276327132405154baa2b8958653869286a8b5a7b5a2857285926575837283b563516350638653958253825082b83286328132
private theorem box12112_13_gram384_checked : box12112_13_gram384.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram383_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram384_run (by decide +kernel)

private def box12112_13_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram383_right.bind (run row12112Orientation.signs 23 0xb1a4a154b432431054bab432b13242314031431043b2b3724251405154bab43242514310b263b372405172855082))).map Grid.toRows)
private def box12112_13_gram385_run0 : Option (Grid 12) := box12112_13_gram385_run0Rows.map Grid.ofRows
private theorem box12112_13_gram385_run0_eq : (box12112_13_gram383_right.bind (run row12112Orientation.signs 23 0xb1a4a154b432431054bab432b13242314031431043b2b3724251405154bab43242514310b263b372405172855082)) = box12112_13_gram385_run0 := by decide +kernel

private theorem box12112_13_gram385_run : box12112_13_gram383_right.bind (run row12112Orientation.signs 23 0xb1a4a154b432431054bab432b13242314031431043b2b3724251405154bab43242514310b263b372405172855082) = box12112_13_gram385_run0 :=
  box12112_13_gram385_run0_eq

def box12112_13_gram385 : Tree 12 := .close 23 0xb1a4a154b432431054bab432b13242314031431043b2b3724251405154bab43242514310b263b372405172855082
private theorem box12112_13_gram385_checked : box12112_13_gram385.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram383_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram385_run (by decide +kernel)

def box12112_13_gram383 : Tree 12 := .split 14 0x54ba9265b563b263b372b263b372b263b372b2635163653261326032 2 8 (-171542280333922) box12112_13_gram384 box12112_13_gram385
private theorem box12112_13_gram383_checked : box12112_13_gram383.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram382_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram383_run box12112_13_gram383_left_eq box12112_13_gram383_right_eq box12112_13_gram384_checked box12112_13_gram385_checked

private def box12112_13_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram382_right.bind (run row12112Orientation.signs 19 0x54baa8b5b563b263b372b263a6b2b372b263b372b263b372b263b372b2635163506265326132))).map Grid.toRows)
private def box12112_13_gram386_run0 : Option (Grid 12) := box12112_13_gram386_run0Rows.map Grid.ofRows
private theorem box12112_13_gram386_run0_eq : (box12112_13_gram382_right.bind (run row12112Orientation.signs 19 0x54baa8b5b563b263b372b263a6b2b372b263b372b263b372b263b372b2635163506265326132)) = box12112_13_gram386_run0 := by decide +kernel

private theorem box12112_13_gram386_run : box12112_13_gram382_right.bind (run row12112Orientation.signs 19 0x54baa8b5b563b263b372b263a6b2b372b263b372b263b372b263b372b2635163506265326132) = box12112_13_gram386_run0 :=
  box12112_13_gram386_run0_eq

private def box12112_13_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram386_run0 0 0 2 8 (-171542280333922) false).map Grid.toRows)
private def box12112_13_gram386_left : Option (Grid 12) := box12112_13_gram386_leftRows.map Grid.ofRows
private theorem box12112_13_gram386_left_eq : splitChild? row12112Orientation.signs box12112_13_gram386_run0 0 0 2 8 (-171542280333922) false = box12112_13_gram386_left := by decide +kernel

private def box12112_13_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram386_run0 0 0 2 8 (-171542280333922) true).map Grid.toRows)
private def box12112_13_gram386_right : Option (Grid 12) := box12112_13_gram386_rightRows.map Grid.ofRows
private theorem box12112_13_gram386_right_eq : splitChild? row12112Orientation.signs box12112_13_gram386_run0 0 0 2 8 (-171542280333922) true = box12112_13_gram386_right := by decide +kernel

private def box12112_13_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram386_left.bind (run row12112Orientation.signs 32 0x51bab1a4b432b132a1324251431054baa2b8a8b5a3b5a285a365b563b2635163b372a172653271324051a3b75386a8b5a7b5a285728575837283b563865353825082b8328632))).map Grid.toRows)
private def box12112_13_gram387_run0 : Option (Grid 12) := box12112_13_gram387_run0Rows.map Grid.ofRows
private theorem box12112_13_gram387_run0_eq : (box12112_13_gram386_left.bind (run row12112Orientation.signs 32 0x51bab1a4b432b132a1324251431054baa2b8a8b5a3b5a285a365b563b2635163b372a172653271324051a3b75386a8b5a7b5a285728575837283b563865353825082b8328632)) = box12112_13_gram387_run0 := by decide +kernel

private def box12112_13_gram387_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram387_run0.bind (run row12112Orientation.signs 3 0x51bab1a4b432))).map Grid.toRows)
private def box12112_13_gram387_run32 : Option (Grid 12) := box12112_13_gram387_run32Rows.map Grid.ofRows
private theorem box12112_13_gram387_run32_eq : (box12112_13_gram387_run0.bind (run row12112Orientation.signs 3 0x51bab1a4b432)) = box12112_13_gram387_run32 := by decide +kernel

private theorem box12112_13_gram387_run : box12112_13_gram386_left.bind (run row12112Orientation.signs 35 0x51bab1a4b432b132a1324251431054baa2b8a8b5a3b5a285a365b563b2635163b372a172653271324051a3b75386a8b5a7b5a285728575837283b563865353825082b8328632) = box12112_13_gram387_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x51bab1a4b432b132a1324251431054baa2b8a8b5a3b5a285a365b563b2635163b372a172653271324051a3b75386a8b5a7b5a285728575837283b563865353825082b8328632 box12112_13_gram387_run0_eq (box12112_13_gram387_run32_eq)

def box12112_13_gram387 : Tree 12 := .close 35 0x51bab1a4b432b132a1324251431054baa2b8a8b5a3b5a285a365b563b2635163b372a172653271324051a3b75386a8b5a7b5a285728575837283b563865353825082b8328632
private theorem box12112_13_gram387_checked : box12112_13_gram387.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram386_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram387_run (by decide +kernel)

private def box12112_13_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram386_right.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a34142314310b26343b2b372a172b43271324251405154baa7b5a3b5a285b563b263b372b4324251431054baa3b6a8b57285b563b263b3727532405172855082))).map Grid.toRows)
private def box12112_13_gram388_run0 : Option (Grid 12) := box12112_13_gram388_run0Rows.map Grid.ofRows
private theorem box12112_13_gram388_run0_eq : (box12112_13_gram386_right.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a34142314310b26343b2b372a172b43271324251405154baa7b5a3b5a285b563b263b372b4324251431054baa3b6a8b57285b563b263b3727532405172855082)) = box12112_13_gram388_run0 := by decide +kernel

private def box12112_13_gram388_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram388_run0.bind (run row12112Orientation.signs 4 0xb1a4b432b132a132))).map Grid.toRows)
private def box12112_13_gram388_run32 : Option (Grid 12) := box12112_13_gram388_run32Rows.map Grid.ofRows
private theorem box12112_13_gram388_run32_eq : (box12112_13_gram388_run0.bind (run row12112Orientation.signs 4 0xb1a4b432b132a132)) = box12112_13_gram388_run32 := by decide +kernel

private theorem box12112_13_gram388_run : box12112_13_gram386_right.bind (run row12112Orientation.signs 36 0xb1a4b432b132a132a34142314310b26343b2b372a172b43271324251405154baa7b5a3b5a285b563b263b372b4324251431054baa3b6a8b57285b563b263b3727532405172855082) = box12112_13_gram388_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb1a4b432b132a132a34142314310b26343b2b372a172b43271324251405154baa7b5a3b5a285b563b263b372b4324251431054baa3b6a8b57285b563b263b3727532405172855082 box12112_13_gram388_run0_eq (box12112_13_gram388_run32_eq)

def box12112_13_gram388 : Tree 12 := .close 36 0xb1a4b432b132a132a34142314310b26343b2b372a172b43271324251405154baa7b5a3b5a285b563b263b372b4324251431054baa3b6a8b57285b563b263b3727532405172855082
private theorem box12112_13_gram388_checked : box12112_13_gram388.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram386_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram388_run (by decide +kernel)

def box12112_13_gram386 : Tree 12 := .split 19 0x54baa8b5b563b263b372b263a6b2b372b263b372b263b372b263b372b2635163506265326132 2 8 (-171542280333922) box12112_13_gram387 box12112_13_gram388
private theorem box12112_13_gram386_checked : box12112_13_gram386.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram382_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram386_run box12112_13_gram386_left_eq box12112_13_gram386_right_eq box12112_13_gram387_checked box12112_13_gram388_checked

def box12112_13_gram382 : Tree 12 := .split 11 0x728575327285b173b372753242107285728375322130 3 6 (26675891256843) box12112_13_gram383 box12112_13_gram386
private theorem box12112_13_gram382_checked : box12112_13_gram382.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram381_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram382_run box12112_13_gram382_left_eq box12112_13_gram382_right_eq box12112_13_gram383_checked box12112_13_gram386_checked

private def box12112_13_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram381_right.bind (run row12112Orientation.signs 32 0x21baa1b6b1a5b563b263a653a253b372b172a321a3b7a387a194b263b372a172a251a941a72172859183b263a17293629271a2517521b3877285a1947283918371839362b1628152b832753281326132513292712130))).map Grid.toRows)
private def box12112_13_gram389_run0 : Option (Grid 12) := box12112_13_gram389_run0Rows.map Grid.ofRows
private theorem box12112_13_gram389_run0_eq : (box12112_13_gram381_right.bind (run row12112Orientation.signs 32 0x21baa1b6b1a5b563b263a653a253b372b172a321a3b7a387a194b263b372a172a251a941a72172859183b263a17293629271a2517521b3877285a1947283918371839362b1628152b832753281326132513292712130)) = box12112_13_gram389_run0 := by decide +kernel

private def box12112_13_gram389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram389_run0.bind (run row12112Orientation.signs 11 0x21baa1b6b1a5b563b263a653a253b372b172a321a3b7))).map Grid.toRows)
private def box12112_13_gram389_run32 : Option (Grid 12) := box12112_13_gram389_run32Rows.map Grid.ofRows
private theorem box12112_13_gram389_run32_eq : (box12112_13_gram389_run0.bind (run row12112Orientation.signs 11 0x21baa1b6b1a5b563b263a653a253b372b172a321a3b7)) = box12112_13_gram389_run32 := by decide +kernel

private theorem box12112_13_gram389_run : box12112_13_gram381_right.bind (run row12112Orientation.signs 43 0x21baa1b6b1a5b563b263a653a253b372b172a321a3b7a387a194b263b372a172a251a941a72172859183b263a17293629271a2517521b3877285a1947283918371839362b1628152b832753281326132513292712130) = box12112_13_gram389_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x21baa1b6b1a5b563b263a653a253b372b172a321a3b7a387a194b263b372a172a251a941a72172859183b263a17293629271a2517521b3877285a1947283918371839362b1628152b832753281326132513292712130 box12112_13_gram389_run0_eq (box12112_13_gram389_run32_eq)

def box12112_13_gram389 : Tree 12 := .close 43 0x21baa1b6b1a5b563b263a653a253b372b172a321a3b7a387a194b263b372a172a251a941a72172859183b263a17293629271a2517521b3877285a1947283918371839362b1628152b832753281326132513292712130
private theorem box12112_13_gram389_checked : box12112_13_gram389.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram381_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram389_run (by decide +kernel)

def box12112_13_gram381 : Tree 12 := .split 1 0x7285 2 3 (34177183659594) box12112_13_gram382 box12112_13_gram389
private theorem box12112_13_gram381_checked : box12112_13_gram381.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram379_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram381_run box12112_13_gram381_left_eq box12112_13_gram381_right_eq box12112_13_gram382_checked box12112_13_gram389_checked

def box12112_13_gram379 : Tree 12 := .split 7 0x75637683b2635162863265326132 2 8 (-183152831718296) box12112_13_gram380 box12112_13_gram381
private theorem box12112_13_gram379_checked : box12112_13_gram379.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram378_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram379_run box12112_13_gram379_left_eq box12112_13_gram379_right_eq box12112_13_gram380_checked box12112_13_gram381_checked

private def box12112_13_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram378_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132))).map Grid.toRows)
private def box12112_13_gram390_run0 : Option (Grid 12) := box12112_13_gram390_run0Rows.map Grid.ofRows
private theorem box12112_13_gram390_run0_eq : (box12112_13_gram378_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132)) = box12112_13_gram390_run0 := by decide +kernel

private theorem box12112_13_gram390_run : box12112_13_gram378_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132) = box12112_13_gram390_run0 :=
  box12112_13_gram390_run0_eq

private def box12112_13_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram390_run0 0 0 2 8 (-183152831718296) false).map Grid.toRows)
private def box12112_13_gram390_left : Option (Grid 12) := box12112_13_gram390_leftRows.map Grid.ofRows
private theorem box12112_13_gram390_left_eq : splitChild? row12112Orientation.signs box12112_13_gram390_run0 0 0 2 8 (-183152831718296) false = box12112_13_gram390_left := by decide +kernel

private def box12112_13_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram390_run0 0 0 2 8 (-183152831718296) true).map Grid.toRows)
private def box12112_13_gram390_right : Option (Grid 12) := box12112_13_gram390_rightRows.map Grid.ofRows
private theorem box12112_13_gram390_right_eq : splitChild? row12112Orientation.signs box12112_13_gram390_run0 0 0 2 8 (-183152831718296) true = box12112_13_gram390_right := by decide +kernel

private def box12112_13_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram390_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_13_gram391_run0 : Option (Grid 12) := box12112_13_gram391_run0Rows.map Grid.ofRows
private theorem box12112_13_gram391_run0_eq : (box12112_13_gram390_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_13_gram391_run0 := by decide +kernel

private theorem box12112_13_gram391_run : box12112_13_gram390_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_13_gram391_run0 :=
  box12112_13_gram391_run0_eq

def box12112_13_gram391 : Tree 12 := .close 1 0x8120
private theorem box12112_13_gram391_checked : box12112_13_gram391.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram390_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram391_run (by decide +kernel)

private def box12112_13_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram390_right.bind (run row12112Orientation.signs 15 0xb263b3727285b173b263b37275327285b263b37275327285b26375327285))).map Grid.toRows)
private def box12112_13_gram392_run0 : Option (Grid 12) := box12112_13_gram392_run0Rows.map Grid.ofRows
private theorem box12112_13_gram392_run0_eq : (box12112_13_gram390_right.bind (run row12112Orientation.signs 15 0xb263b3727285b173b263b37275327285b263b37275327285b26375327285)) = box12112_13_gram392_run0 := by decide +kernel

private theorem box12112_13_gram392_run : box12112_13_gram390_right.bind (run row12112Orientation.signs 15 0xb263b3727285b173b263b37275327285b263b37275327285b26375327285) = box12112_13_gram392_run0 :=
  box12112_13_gram392_run0_eq

private def box12112_13_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram392_run0 0 0 2 3 (34177183659594) false).map Grid.toRows)
private def box12112_13_gram392_left : Option (Grid 12) := box12112_13_gram392_leftRows.map Grid.ofRows
private theorem box12112_13_gram392_left_eq : splitChild? row12112Orientation.signs box12112_13_gram392_run0 0 0 2 3 (34177183659594) false = box12112_13_gram392_left := by decide +kernel

private def box12112_13_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram392_run0 0 0 2 3 (34177183659594) true).map Grid.toRows)
private def box12112_13_gram392_right : Option (Grid 12) := box12112_13_gram392_rightRows.map Grid.ofRows
private theorem box12112_13_gram392_right_eq : splitChild? row12112Orientation.signs box12112_13_gram392_run0 0 0 2 3 (34177183659594) true = box12112_13_gram392_right := by decide +kernel

private def box12112_13_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram392_left.bind (run row12112Orientation.signs 24 0xa285a6b276b2b372a8b5a285b563b263b372b8327285b263b37275327285b263b372753242107283b263653251322130))).map Grid.toRows)
private def box12112_13_gram393_run0 : Option (Grid 12) := box12112_13_gram393_run0Rows.map Grid.ofRows
private theorem box12112_13_gram393_run0_eq : (box12112_13_gram392_left.bind (run row12112Orientation.signs 24 0xa285a6b276b2b372a8b5a285b563b263b372b8327285b263b37275327285b263b372753242107283b263653251322130)) = box12112_13_gram393_run0 := by decide +kernel

private theorem box12112_13_gram393_run : box12112_13_gram392_left.bind (run row12112Orientation.signs 24 0xa285a6b276b2b372a8b5a285b563b263b372b8327285b263b37275327285b263b372753242107283b263653251322130) = box12112_13_gram393_run0 :=
  box12112_13_gram393_run0_eq

private def box12112_13_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram393_run0 0 0 3 6 (50635630354203) false).map Grid.toRows)
private def box12112_13_gram393_left : Option (Grid 12) := box12112_13_gram393_leftRows.map Grid.ofRows
private theorem box12112_13_gram393_left_eq : splitChild? row12112Orientation.signs box12112_13_gram393_run0 0 0 3 6 (50635630354203) false = box12112_13_gram393_left := by decide +kernel

private def box12112_13_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram393_run0 0 0 3 6 (50635630354203) true).map Grid.toRows)
private def box12112_13_gram393_right : Option (Grid 12) := box12112_13_gram393_rightRows.map Grid.ofRows
private theorem box12112_13_gram393_right_eq : splitChild? row12112Orientation.signs box12112_13_gram393_run0 0 0 3 6 (50635630354203) true = box12112_13_gram393_right := by decide +kernel

private def box12112_13_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram393_left.bind (run row12112Orientation.signs 13 0xb263b37254baa8b57285b563756376b2b2635163506365326132))).map Grid.toRows)
private def box12112_13_gram394_run0 : Option (Grid 12) := box12112_13_gram394_run0Rows.map Grid.ofRows
private theorem box12112_13_gram394_run0_eq : (box12112_13_gram393_left.bind (run row12112Orientation.signs 13 0xb263b37254baa8b57285b563756376b2b2635163506365326132)) = box12112_13_gram394_run0 := by decide +kernel

private theorem box12112_13_gram394_run : box12112_13_gram393_left.bind (run row12112Orientation.signs 13 0xb263b37254baa8b57285b563756376b2b2635163506365326132) = box12112_13_gram394_run0 :=
  box12112_13_gram394_run0_eq

private def box12112_13_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram394_run0 0 0 2 8 (-171542280333922) false).map Grid.toRows)
private def box12112_13_gram394_left : Option (Grid 12) := box12112_13_gram394_leftRows.map Grid.ofRows
private theorem box12112_13_gram394_left_eq : splitChild? row12112Orientation.signs box12112_13_gram394_run0 0 0 2 8 (-171542280333922) false = box12112_13_gram394_left := by decide +kernel

private def box12112_13_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram394_run0 0 0 2 8 (-171542280333922) true).map Grid.toRows)
private def box12112_13_gram394_right : Option (Grid 12) := box12112_13_gram394_rightRows.map Grid.ofRows
private theorem box12112_13_gram394_right_eq : splitChild? row12112Orientation.signs box12112_13_gram394_run0 0 0 2 8 (-171542280333922) true = box12112_13_gram394_right := by decide +kernel

private def box12112_13_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram394_left.bind (run row12112Orientation.signs 27 0x51bab1a4b563b432b132a13242514310a3b2b372a172a3524051a2b8a3b7a8b5a7b5a2857285a36575837283b56353825082b372b832))).map Grid.toRows)
private def box12112_13_gram395_run0 : Option (Grid 12) := box12112_13_gram395_run0Rows.map Grid.ofRows
private theorem box12112_13_gram395_run0_eq : (box12112_13_gram394_left.bind (run row12112Orientation.signs 27 0x51bab1a4b563b432b132a13242514310a3b2b372a172a3524051a2b8a3b7a8b5a7b5a2857285a36575837283b56353825082b372b832)) = box12112_13_gram395_run0 := by decide +kernel

private theorem box12112_13_gram395_run : box12112_13_gram394_left.bind (run row12112Orientation.signs 27 0x51bab1a4b563b432b132a13242514310a3b2b372a172a3524051a2b8a3b7a8b5a7b5a2857285a36575837283b56353825082b372b832) = box12112_13_gram395_run0 :=
  box12112_13_gram395_run0_eq

def box12112_13_gram395 : Tree 12 := .close 27 0x51bab1a4b563b432b132a13242514310a3b2b372a172a3524051a2b8a3b7a8b5a7b5a2857285a36575837283b56353825082b372b832
private theorem box12112_13_gram395_checked : box12112_13_gram395.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram394_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram395_run (by decide +kernel)

private def box12112_13_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram394_right.bind (run row12112Orientation.signs 27 0xb1a4b432b132a132a34142314310a28543b2b372a1724251405154baa7b5a3b5b563b263b43242514310a3b6b3727132405172855082))).map Grid.toRows)
private def box12112_13_gram396_run0 : Option (Grid 12) := box12112_13_gram396_run0Rows.map Grid.ofRows
private theorem box12112_13_gram396_run0_eq : (box12112_13_gram394_right.bind (run row12112Orientation.signs 27 0xb1a4b432b132a132a34142314310a28543b2b372a1724251405154baa7b5a3b5b563b263b43242514310a3b6b3727132405172855082)) = box12112_13_gram396_run0 := by decide +kernel

private theorem box12112_13_gram396_run : box12112_13_gram394_right.bind (run row12112Orientation.signs 27 0xb1a4b432b132a132a34142314310a28543b2b372a1724251405154baa7b5a3b5b563b263b43242514310a3b6b3727132405172855082) = box12112_13_gram396_run0 :=
  box12112_13_gram396_run0_eq

def box12112_13_gram396 : Tree 12 := .close 27 0xb1a4b432b132a132a34142314310a28543b2b372a1724251405154baa7b5a3b5b563b263b43242514310a3b6b3727132405172855082
private theorem box12112_13_gram396_checked : box12112_13_gram396.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram394_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram396_run (by decide +kernel)

def box12112_13_gram394 : Tree 12 := .split 13 0xb263b37254baa8b57285b563756376b2b2635163506365326132 2 8 (-171542280333922) box12112_13_gram395 box12112_13_gram396
private theorem box12112_13_gram394_checked : box12112_13_gram394.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram393_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram394_run box12112_13_gram394_left_eq box12112_13_gram394_right_eq box12112_13_gram395_checked box12112_13_gram396_checked

private def box12112_13_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram393_right.bind (run row12112Orientation.signs 32 0x325151bab1a5b563b372b132a132a3b8a2b8a8b5a2857285b873b5637563b263a3b2b372b362a352a152a2b8a3b6a8b5728576b3b873b5637563b2635163b36265326132))).map Grid.toRows)
private def box12112_13_gram397_run0 : Option (Grid 12) := box12112_13_gram397_run0Rows.map Grid.ofRows
private theorem box12112_13_gram397_run0_eq : (box12112_13_gram393_right.bind (run row12112Orientation.signs 32 0x325151bab1a5b563b372b132a132a3b8a2b8a8b5a2857285b873b5637563b263a3b2b372b362a352a152a2b8a3b6a8b5728576b3b873b5637563b2635163b36265326132)) = box12112_13_gram397_run0 := by decide +kernel

private def box12112_13_gram397_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram397_run0.bind (run row12112Orientation.signs 2 0x325151ba))).map Grid.toRows)
private def box12112_13_gram397_run32 : Option (Grid 12) := box12112_13_gram397_run32Rows.map Grid.ofRows
private theorem box12112_13_gram397_run32_eq : (box12112_13_gram397_run0.bind (run row12112Orientation.signs 2 0x325151ba)) = box12112_13_gram397_run32 := by decide +kernel

private theorem box12112_13_gram397_run : box12112_13_gram393_right.bind (run row12112Orientation.signs 34 0x325151bab1a5b563b372b132a132a3b8a2b8a8b5a2857285b873b5637563b263a3b2b372b362a352a152a2b8a3b6a8b5728576b3b873b5637563b2635163b36265326132) = box12112_13_gram397_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x325151bab1a5b563b372b132a132a3b8a2b8a8b5a2857285b873b5637563b263a3b2b372b362a352a152a2b8a3b6a8b5728576b3b873b5637563b2635163b36265326132 box12112_13_gram397_run0_eq (box12112_13_gram397_run32_eq)

def box12112_13_gram397 : Tree 12 := .close 34 0x325151bab1a5b563b372b132a132a3b8a2b8a8b5a2857285b873b5637563b263a3b2b372b362a352a152a2b8a3b6a8b5728576b3b873b5637563b2635163b36265326132
private theorem box12112_13_gram397_checked : box12112_13_gram397.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram393_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram397_run (by decide +kernel)

def box12112_13_gram393 : Tree 12 := .split 24 0xa285a6b276b2b372a8b5a285b563b263b372b8327285b263b37275327285b263b372753242107283b263653251322130 3 6 (50635630354203) box12112_13_gram394 box12112_13_gram397
private theorem box12112_13_gram393_checked : box12112_13_gram393.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram392_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram393_run box12112_13_gram393_left_eq box12112_13_gram393_right_eq box12112_13_gram394_checked box12112_13_gram397_checked

private def box12112_13_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram392_right.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183b563b3729362a152b132a2b19271b321b1a57285a1949183b563b263b372a17293627532b13271329271a721a2857285a1949183b263b37293627532728572837183b263b3728152753265328132513292712130))).map Grid.toRows)
private def box12112_13_gram398_run0 : Option (Grid 12) := box12112_13_gram398_run0Rows.map Grid.ofRows
private theorem box12112_13_gram398_run0_eq : (box12112_13_gram392_right.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183b563b3729362a152b132a2b19271b321b1a57285a1949183b563b263b372a17293627532b13271329271a721a2857285a1949183b263b37293627532728572837183b263b3728152753265328132513292712130)) = box12112_13_gram398_run0 := by decide +kernel

private def box12112_13_gram398_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram398_run0.bind (run row12112Orientation.signs 14 0x51bab1a5a1949183b563b3729362a152b132a2b19271b321b1a57285))).map Grid.toRows)
private def box12112_13_gram398_run32 : Option (Grid 12) := box12112_13_gram398_run32Rows.map Grid.ofRows
private theorem box12112_13_gram398_run32_eq : (box12112_13_gram398_run0.bind (run row12112Orientation.signs 14 0x51bab1a5a1949183b563b3729362a152b132a2b19271b321b1a57285)) = box12112_13_gram398_run32 := by decide +kernel

private theorem box12112_13_gram398_run : box12112_13_gram392_right.bind (run row12112Orientation.signs 46 0x51bab1a5a1949183b563b3729362a152b132a2b19271b321b1a57285a1949183b563b263b372a17293627532b13271329271a721a2857285a1949183b263b37293627532728572837183b263b3728152753265328132513292712130) = box12112_13_gram398_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x51bab1a5a1949183b563b3729362a152b132a2b19271b321b1a57285a1949183b563b263b372a17293627532b13271329271a721a2857285a1949183b263b37293627532728572837183b263b3728152753265328132513292712130 box12112_13_gram398_run0_eq (box12112_13_gram398_run32_eq)

def box12112_13_gram398 : Tree 12 := .close 46 0x51bab1a5a1949183b563b3729362a152b132a2b19271b321b1a57285a1949183b563b263b372a17293627532b13271329271a721a2857285a1949183b263b37293627532728572837183b263b3728152753265328132513292712130
private theorem box12112_13_gram398_checked : box12112_13_gram398.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram392_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram398_run (by decide +kernel)

def box12112_13_gram392 : Tree 12 := .split 15 0xb263b3727285b173b263b37275327285b263b37275327285b26375327285 2 3 (34177183659594) box12112_13_gram393 box12112_13_gram398
private theorem box12112_13_gram392_checked : box12112_13_gram392.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram390_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram392_run box12112_13_gram392_left_eq box12112_13_gram392_right_eq box12112_13_gram393_checked box12112_13_gram398_checked

def box12112_13_gram390 : Tree 12 := .split 6 0x756376835163516265326132 2 8 (-183152831718296) box12112_13_gram391 box12112_13_gram392
private theorem box12112_13_gram390_checked : box12112_13_gram390.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram378_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram390_run box12112_13_gram390_left_eq box12112_13_gram390_right_eq box12112_13_gram391_checked box12112_13_gram392_checked

def box12112_13_gram378 : Tree 12 := .split 2 0x72832130 3 6 (38655760805523) box12112_13_gram379 box12112_13_gram390
private theorem box12112_13_gram378_checked : box12112_13_gram378.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram377_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram378_run box12112_13_gram378_left_eq box12112_13_gram378_right_eq box12112_13_gram379_checked box12112_13_gram390_checked

private def box12112_13_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram377_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_13_gram399_run0 : Option (Grid 12) := box12112_13_gram399_run0Rows.map Grid.ofRows
private theorem box12112_13_gram399_run0_eq : (box12112_13_gram377_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_13_gram399_run0 := by decide +kernel

private theorem box12112_13_gram399_run : box12112_13_gram377_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_13_gram399_run0 :=
  box12112_13_gram399_run0_eq

def box12112_13_gram399 : Tree 12 := .close 1 0x8032
private theorem box12112_13_gram399_checked : box12112_13_gram399.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram377_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram399_run (by decide +kernel)

def box12112_13_gram377 : Tree 12 := .split 1 0x8652 2 3 (47749254982126) box12112_13_gram378 box12112_13_gram399
theorem box12112_13_gram377_checked : box12112_13_gram377.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram376_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram377_run box12112_13_gram377_left_eq box12112_13_gram377_right_eq box12112_13_gram378_checked box12112_13_gram399_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
