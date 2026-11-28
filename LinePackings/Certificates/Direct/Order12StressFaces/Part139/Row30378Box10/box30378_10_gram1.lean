module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box10.Bounds

/-! # Gram checks for row 30378 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30378_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_10_gram0_left.bind (run row30378Orientation.signs 6 0x9086726087a998a770839873))).map Grid.toRows)
private def box30378_10_gram1_run0 : Option (Grid 12) := box30378_10_gram1_run0Rows.map Grid.ofRows
private theorem box30378_10_gram1_run0_eq : (box30378_10_gram0_left.bind (run row30378Orientation.signs 6 0x9086726087a998a770839873)) = box30378_10_gram1_run0 := by decide +kernel

private theorem box30378_10_gram1_run : box30378_10_gram0_left.bind (run row30378Orientation.signs 6 0x9086726087a998a770839873) = box30378_10_gram1_run0 :=
  box30378_10_gram1_run0_eq

private def box30378_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_10_gram1_run0 0 0 7 8 (91426428896561) false).map Grid.toRows)
private def box30378_10_gram1_left : Option (Grid 12) := box30378_10_gram1_leftRows.map Grid.ofRows
private theorem box30378_10_gram1_left_eq : splitChild? row30378Orientation.signs box30378_10_gram1_run0 0 0 7 8 (91426428896561) false = box30378_10_gram1_left := by decide +kernel

private def box30378_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_10_gram1_run0 0 0 7 8 (91426428896561) true).map Grid.toRows)
private def box30378_10_gram1_right : Option (Grid 12) := box30378_10_gram1_rightRows.map Grid.ofRows
private theorem box30378_10_gram1_right_eq : splitChild? row30378Orientation.signs box30378_10_gram1_run0 0 0 7 8 (91426428896561) true = box30378_10_gram1_right := by decide +kernel

private def box30378_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_10_gram1_left.bind (run row30378Orientation.signs 8 0xb9839873b3a997a8b39898a7a3879873))).map Grid.toRows)
private def box30378_10_gram2_run0 : Option (Grid 12) := box30378_10_gram2_run0Rows.map Grid.ofRows
private theorem box30378_10_gram2_run0_eq : (box30378_10_gram1_left.bind (run row30378Orientation.signs 8 0xb9839873b3a997a8b39898a7a3879873)) = box30378_10_gram2_run0 := by decide +kernel

private theorem box30378_10_gram2_run : box30378_10_gram1_left.bind (run row30378Orientation.signs 8 0xb9839873b3a997a8b39898a7a3879873) = box30378_10_gram2_run0 :=
  box30378_10_gram2_run0_eq

def box30378_10_gram2 : Tree 12 := .close 8 0xb9839873b3a997a8b39898a7a3879873
private theorem box30378_10_gram2_checked : box30378_10_gram2.checkToFrom row30378Orientation.signs (fun _ => false) box30378_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box30378_10_gram2_run (by decide +kernel)

private def box30378_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_10_gram1_right.bind (run row30378Orientation.signs 2 0xa073a387))).map Grid.toRows)
private def box30378_10_gram3_run0 : Option (Grid 12) := box30378_10_gram3_run0Rows.map Grid.ofRows
private theorem box30378_10_gram3_run0_eq : (box30378_10_gram1_right.bind (run row30378Orientation.signs 2 0xa073a387)) = box30378_10_gram3_run0 := by decide +kernel

private theorem box30378_10_gram3_run : box30378_10_gram1_right.bind (run row30378Orientation.signs 2 0xa073a387) = box30378_10_gram3_run0 :=
  box30378_10_gram3_run0_eq

private def box30378_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_10_gram3_run0 0 0 7 11 (51883833561901) false).map Grid.toRows)
private def box30378_10_gram3_left : Option (Grid 12) := box30378_10_gram3_leftRows.map Grid.ofRows
private theorem box30378_10_gram3_left_eq : splitChild? row30378Orientation.signs box30378_10_gram3_run0 0 0 7 11 (51883833561901) false = box30378_10_gram3_left := by decide +kernel

private def box30378_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_10_gram3_run0 0 0 7 11 (51883833561901) true).map Grid.toRows)
private def box30378_10_gram3_right : Option (Grid 12) := box30378_10_gram3_rightRows.map Grid.ofRows
private theorem box30378_10_gram3_right_eq : splitChild? row30378Orientation.signs box30378_10_gram3_run0 0 0 7 11 (51883833561901) true = box30378_10_gram3_right := by decide +kernel

private def box30378_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_10_gram3_left.bind (run row30378Orientation.signs 4 0xb3a9759896b775b6))).map Grid.toRows)
private def box30378_10_gram4_run0 : Option (Grid 12) := box30378_10_gram4_run0Rows.map Grid.ofRows
private theorem box30378_10_gram4_run0_eq : (box30378_10_gram3_left.bind (run row30378Orientation.signs 4 0xb3a9759896b775b6)) = box30378_10_gram4_run0 := by decide +kernel

private theorem box30378_10_gram4_run : box30378_10_gram3_left.bind (run row30378Orientation.signs 4 0xb3a9759896b775b6) = box30378_10_gram4_run0 :=
  box30378_10_gram4_run0_eq

private def box30378_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_10_gram4_run0 0 0 7 8 (109029854928367) false).map Grid.toRows)
private def box30378_10_gram4_left : Option (Grid 12) := box30378_10_gram4_leftRows.map Grid.ofRows
private theorem box30378_10_gram4_left_eq : splitChild? row30378Orientation.signs box30378_10_gram4_run0 0 0 7 8 (109029854928367) false = box30378_10_gram4_left := by decide +kernel

private def box30378_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_10_gram4_run0 0 0 7 8 (109029854928367) true).map Grid.toRows)
private def box30378_10_gram4_right : Option (Grid 12) := box30378_10_gram4_rightRows.map Grid.ofRows
private theorem box30378_10_gram4_right_eq : splitChild? row30378Orientation.signs box30378_10_gram4_run0 0 0 7 8 (109029854928367) true = box30378_10_gram4_right := by decide +kernel

private def box30378_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_10_gram4_left.bind (run row30378Orientation.signs 17 0x62877286827687b586b582b5b785b275b2656572756265b7b2867286827672b575b8))).map Grid.toRows)
private def box30378_10_gram5_run0 : Option (Grid 12) := box30378_10_gram5_run0Rows.map Grid.ofRows
private theorem box30378_10_gram5_run0_eq : (box30378_10_gram4_left.bind (run row30378Orientation.signs 17 0x62877286827687b586b582b5b785b275b2656572756265b7b2867286827672b575b8)) = box30378_10_gram5_run0 := by decide +kernel

private theorem box30378_10_gram5_run : box30378_10_gram4_left.bind (run row30378Orientation.signs 17 0x62877286827687b586b582b5b785b275b2656572756265b7b2867286827672b575b8) = box30378_10_gram5_run0 :=
  box30378_10_gram5_run0_eq

def box30378_10_gram5 : Tree 12 := .close 17 0x62877286827687b586b582b5b785b275b2656572756265b7b2867286827672b575b8
private theorem box30378_10_gram5_checked : box30378_10_gram5.checkToFrom row30378Orientation.signs (fun _ => false) box30378_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box30378_10_gram5_run (by decide +kernel)

private def box30378_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_10_gram4_right.bind (run row30378Orientation.signs 9 0x509365b7a597908675b853b8b3a7b387a387))).map Grid.toRows)
private def box30378_10_gram6_run0 : Option (Grid 12) := box30378_10_gram6_run0Rows.map Grid.ofRows
private theorem box30378_10_gram6_run0_eq : (box30378_10_gram4_right.bind (run row30378Orientation.signs 9 0x509365b7a597908675b853b8b3a7b387a387)) = box30378_10_gram6_run0 := by decide +kernel

private theorem box30378_10_gram6_run : box30378_10_gram4_right.bind (run row30378Orientation.signs 9 0x509365b7a597908675b853b8b3a7b387a387) = box30378_10_gram6_run0 :=
  box30378_10_gram6_run0_eq

private def box30378_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_10_gram6_run0 0 0 7 11 (38144776213075) false).map Grid.toRows)
private def box30378_10_gram6_left : Option (Grid 12) := box30378_10_gram6_leftRows.map Grid.ofRows
private theorem box30378_10_gram6_left_eq : splitChild? row30378Orientation.signs box30378_10_gram6_run0 0 0 7 11 (38144776213075) false = box30378_10_gram6_left := by decide +kernel

private def box30378_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_10_gram6_run0 0 0 7 11 (38144776213075) true).map Grid.toRows)
private def box30378_10_gram6_right : Option (Grid 12) := box30378_10_gram6_rightRows.map Grid.ofRows
private theorem box30378_10_gram6_right_eq : splitChild? row30378Orientation.signs box30378_10_gram6_run0 0 0 7 11 (38144776213075) true = box30378_10_gram6_right := by decide +kernel

private def box30378_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_10_gram6_left.bind (run row30378Orientation.signs 32 0x82909280982098b792b7908787b582b57295b2759275809397839873807370b2759270829752b280923032a898b795b7a2b792b7908682b572b5b27580937063975375926052b280928096b795b765b79086b276b076729592758093509375929280923070b832a895b792869086a276b07672b580936052326092309086b093509397839853605275b853b898b7a6b796b795b765b763b7b3a7ba87b38775b6))).map Grid.toRows)
private def box30378_10_gram7_run0 : Option (Grid 12) := box30378_10_gram7_run0Rows.map Grid.ofRows
private theorem box30378_10_gram7_run0_eq : (box30378_10_gram6_left.bind (run row30378Orientation.signs 32 0x82909280982098b792b7908787b582b57295b2759275809397839873807370b2759270829752b280923032a898b795b7a2b792b7908682b572b5b27580937063975375926052b280928096b795b765b79086b276b076729592758093509375929280923070b832a895b792869086a276b07672b580936052326092309086b093509397839853605275b853b898b7a6b796b795b765b763b7b3a7ba87b38775b6)) = box30378_10_gram7_run0 := by decide +kernel

private def box30378_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_10_gram7_run0.bind (run row30378Orientation.signs 32 0x82909280982098b792b7908787b582b57295b2759275809397839873807370b2759270829752b280923032a898b795b7a2b792b7908682b572b5b27580937063975375926052b280928096b795b765b79086b276b07672959275809350937592))).map Grid.toRows)
private def box30378_10_gram7_run32 : Option (Grid 12) := box30378_10_gram7_run32Rows.map Grid.ofRows
private theorem box30378_10_gram7_run32_eq : (box30378_10_gram7_run0.bind (run row30378Orientation.signs 32 0x82909280982098b792b7908787b582b57295b2759275809397839873807370b2759270829752b280923032a898b795b7a2b792b7908682b572b5b27580937063975375926052b280928096b795b765b79086b276b07672959275809350937592)) = box30378_10_gram7_run32 := by decide +kernel

private def box30378_10_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_10_gram7_run32.bind (run row30378Orientation.signs 16 0x82909280982098b792b7908787b582b57295b2759275809397839873807370b2))).map Grid.toRows)
private def box30378_10_gram7_run64 : Option (Grid 12) := box30378_10_gram7_run64Rows.map Grid.ofRows
private theorem box30378_10_gram7_run64_eq : (box30378_10_gram7_run32.bind (run row30378Orientation.signs 16 0x82909280982098b792b7908787b582b57295b2759275809397839873807370b2)) = box30378_10_gram7_run64 := by decide +kernel

private theorem box30378_10_gram7_run : box30378_10_gram6_left.bind (run row30378Orientation.signs 80 0x82909280982098b792b7908787b582b57295b2759275809397839873807370b2759270829752b280923032a898b795b7a2b792b7908682b572b5b27580937063975375926052b280928096b795b765b79086b276b076729592758093509375929280923070b832a895b792869086a276b07672b580936052326092309086b093509397839853605275b853b898b7a6b796b795b765b763b7b3a7ba87b38775b6) = box30378_10_gram7_run64 :=
  run_from_eq row30378Orientation.signs 32 48 0x82909280982098b792b7908787b582b57295b2759275809397839873807370b2759270829752b280923032a898b795b7a2b792b7908682b572b5b27580937063975375926052b280928096b795b765b79086b276b076729592758093509375929280923070b832a895b792869086a276b07672b580936052326092309086b093509397839853605275b853b898b7a6b796b795b765b763b7b3a7ba87b38775b6 box30378_10_gram7_run0_eq (run_from_eq row30378Orientation.signs 32 16 0x82909280982098b792b7908787b582b57295b2759275809397839873807370b2759270829752b280923032a898b795b7a2b792b7908682b572b5b27580937063975375926052b280928096b795b765b79086b276b07672959275809350937592 box30378_10_gram7_run32_eq (box30378_10_gram7_run64_eq))

def box30378_10_gram7 : Tree 12 := .close 80 0x82909280982098b792b7908787b582b57295b2759275809397839873807370b2759270829752b280923032a898b795b7a2b792b7908682b572b5b27580937063975375926052b280928096b795b765b79086b276b076729592758093509375929280923070b832a895b792869086a276b07672b580936052326092309086b093509397839853605275b853b898b7a6b796b795b765b763b7b3a7ba87b38775b6
private theorem box30378_10_gram7_checked : box30378_10_gram7.checkToFrom row30378Orientation.signs (fun _ => false) box30378_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box30378_10_gram7_run (by decide +kernel)

private def box30378_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_10_gram6_right.bind (run row30378Orientation.signs 24 0xa051a1b0a530b0a9b08790a6a09680935093a073a063605265ba65a953a8a9b798b7a6b796b7a5b795b763b7ba8775b6))).map Grid.toRows)
private def box30378_10_gram8_run0 : Option (Grid 12) := box30378_10_gram8_run0Rows.map Grid.ofRows
private theorem box30378_10_gram8_run0_eq : (box30378_10_gram6_right.bind (run row30378Orientation.signs 24 0xa051a1b0a530b0a9b08790a6a09680935093a073a063605265ba65a953a8a9b798b7a6b796b7a5b795b763b7ba8775b6)) = box30378_10_gram8_run0 := by decide +kernel

private theorem box30378_10_gram8_run : box30378_10_gram6_right.bind (run row30378Orientation.signs 24 0xa051a1b0a530b0a9b08790a6a09680935093a073a063605265ba65a953a8a9b798b7a6b796b7a5b795b763b7ba8775b6) = box30378_10_gram8_run0 :=
  box30378_10_gram8_run0_eq

def box30378_10_gram8 : Tree 12 := .close 24 0xa051a1b0a530b0a9b08790a6a09680935093a073a063605265ba65a953a8a9b798b7a6b796b7a5b795b763b7ba8775b6
private theorem box30378_10_gram8_checked : box30378_10_gram8.checkToFrom row30378Orientation.signs (fun _ => false) box30378_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box30378_10_gram8_run (by decide +kernel)

def box30378_10_gram6 : Tree 12 := .split 9 0x509365b7a597908675b853b8b3a7b387a387 7 11 (38144776213075) box30378_10_gram7 box30378_10_gram8
private theorem box30378_10_gram6_checked : box30378_10_gram6.checkToFrom row30378Orientation.signs (fun _ => false) box30378_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box30378_10_gram6_run box30378_10_gram6_left_eq box30378_10_gram6_right_eq box30378_10_gram7_checked box30378_10_gram8_checked

def box30378_10_gram4 : Tree 12 := .split 4 0xb3a9759896b775b6 7 8 (109029854928367) box30378_10_gram5 box30378_10_gram6
private theorem box30378_10_gram4_checked : box30378_10_gram4.checkToFrom row30378Orientation.signs (fun _ => false) box30378_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box30378_10_gram4_run box30378_10_gram4_left_eq box30378_10_gram4_right_eq box30378_10_gram5_checked box30378_10_gram6_checked

private def box30378_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_10_gram3_right.bind (run row30378Orientation.signs 27 0x90535062652065ba60a9a5b853a8a9b7a6b796b7a5b7ba9775b690a6a086509397baa3b9b7a965a9a5b87598a9b7a6b796b7b3a7ba97))).map Grid.toRows)
private def box30378_10_gram9_run0 : Option (Grid 12) := box30378_10_gram9_run0Rows.map Grid.ofRows
private theorem box30378_10_gram9_run0_eq : (box30378_10_gram3_right.bind (run row30378Orientation.signs 27 0x90535062652065ba60a9a5b853a8a9b7a6b796b7a5b7ba9775b690a6a086509397baa3b9b7a965a9a5b87598a9b7a6b796b7b3a7ba97)) = box30378_10_gram9_run0 := by decide +kernel

private theorem box30378_10_gram9_run : box30378_10_gram3_right.bind (run row30378Orientation.signs 27 0x90535062652065ba60a9a5b853a8a9b7a6b796b7a5b7ba9775b690a6a086509397baa3b9b7a965a9a5b87598a9b7a6b796b7b3a7ba97) = box30378_10_gram9_run0 :=
  box30378_10_gram9_run0_eq

def box30378_10_gram9 : Tree 12 := .close 27 0x90535062652065ba60a9a5b853a8a9b7a6b796b7a5b7ba9775b690a6a086509397baa3b9b7a965a9a5b87598a9b7a6b796b7b3a7ba97
private theorem box30378_10_gram9_checked : box30378_10_gram9.checkToFrom row30378Orientation.signs (fun _ => false) box30378_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box30378_10_gram9_run (by decide +kernel)

def box30378_10_gram3 : Tree 12 := .split 2 0xa073a387 7 11 (51883833561901) box30378_10_gram4 box30378_10_gram9
private theorem box30378_10_gram3_checked : box30378_10_gram3.checkToFrom row30378Orientation.signs (fun _ => false) box30378_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box30378_10_gram3_run box30378_10_gram3_left_eq box30378_10_gram3_right_eq box30378_10_gram4_checked box30378_10_gram9_checked

def box30378_10_gram1 : Tree 12 := .split 6 0x9086726087a998a770839873 7 8 (91426428896561) box30378_10_gram2 box30378_10_gram3
theorem box30378_10_gram1_checked : box30378_10_gram1.checkToFrom row30378Orientation.signs (fun _ => false) box30378_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box30378_10_gram1_run box30378_10_gram1_left_eq box30378_10_gram1_right_eq box30378_10_gram2_checked box30378_10_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
