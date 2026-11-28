module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

/-! # Gram checks for row 36647 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_7_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram514_right.bind (run row36647Orientation.signs 5 0x95a69276915495627652))).map Grid.toRows)
private def box36647_7_gram546_run0 : Option (Grid 11) := box36647_7_gram546_run0Rows.map Grid.ofRows
private theorem box36647_7_gram546_run0_eq : (box36647_7_gram514_right.bind (run row36647Orientation.signs 5 0x95a69276915495627652)) = box36647_7_gram546_run0 := by decide +kernel

private theorem box36647_7_gram546_run : box36647_7_gram514_right.bind (run row36647Orientation.signs 5 0x95a69276915495627652) = box36647_7_gram546_run0 :=
  box36647_7_gram546_run0_eq

private def box36647_7_gram546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram546_run0 0 0 4 6 (-146971197012410) false).map Grid.toRows)
private def box36647_7_gram546_left : Option (Grid 11) := box36647_7_gram546_leftRows.map Grid.ofRows
private theorem box36647_7_gram546_left_eq : splitChild? row36647Orientation.signs box36647_7_gram546_run0 0 0 4 6 (-146971197012410) false = box36647_7_gram546_left := by decide +kernel

private def box36647_7_gram546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram546_run0 0 0 4 6 (-146971197012410) true).map Grid.toRows)
private def box36647_7_gram546_right : Option (Grid 11) := box36647_7_gram546_rightRows.map Grid.ofRows
private theorem box36647_7_gram546_right_eq : splitChild? row36647Orientation.signs box36647_7_gram546_run0 0 0 4 6 (-146971197012410) true = box36647_7_gram546_right := by decide +kernel

private def box36647_7_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram546_left.bind (run row36647Orientation.signs 3 0xa49674658654))).map Grid.toRows)
private def box36647_7_gram547_run0 : Option (Grid 11) := box36647_7_gram547_run0Rows.map Grid.ofRows
private theorem box36647_7_gram547_run0_eq : (box36647_7_gram546_left.bind (run row36647Orientation.signs 3 0xa49674658654)) = box36647_7_gram547_run0 := by decide +kernel

private theorem box36647_7_gram547_run : box36647_7_gram546_left.bind (run row36647Orientation.signs 3 0xa49674658654) = box36647_7_gram547_run0 :=
  box36647_7_gram547_run0_eq

private def box36647_7_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram547_run0 0 0 5 6 (172313925735362) false).map Grid.toRows)
private def box36647_7_gram547_left : Option (Grid 11) := box36647_7_gram547_leftRows.map Grid.ofRows
private theorem box36647_7_gram547_left_eq : splitChild? row36647Orientation.signs box36647_7_gram547_run0 0 0 5 6 (172313925735362) false = box36647_7_gram547_left := by decide +kernel

private def box36647_7_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram547_run0 0 0 5 6 (172313925735362) true).map Grid.toRows)
private def box36647_7_gram547_right : Option (Grid 11) := box36647_7_gram547_rightRows.map Grid.ofRows
private theorem box36647_7_gram547_right_eq : splitChild? row36647Orientation.signs box36647_7_gram547_run0 0 0 5 6 (172313925735362) true = box36647_7_gram547_right := by decide +kernel

private def box36647_7_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram547_left.bind (run row36647Orientation.signs 8 0x86a585a682a6825471a26152425142a521a5a265))).map Grid.toRows)
private def box36647_7_gram548_run0 : Option (Grid 11) := box36647_7_gram548_run0Rows.map Grid.ofRows
private theorem box36647_7_gram548_run0_eq : (box36647_7_gram547_left.bind (run row36647Orientation.signs 8 0x86a585a682a6825471a26152425142a521a5a265)) = box36647_7_gram548_run0 := by decide +kernel

private def box36647_7_gram548_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram548_run0.bind (run row36647Orientation.signs 2 0x86a585a6))).map Grid.toRows)
private def box36647_7_gram548_run8 : Option (Grid 11) := box36647_7_gram548_run8Rows.map Grid.ofRows
private theorem box36647_7_gram548_run8_eq : (box36647_7_gram548_run0.bind (run row36647Orientation.signs 2 0x86a585a6)) = box36647_7_gram548_run8 := by decide +kernel

private theorem box36647_7_gram548_run : box36647_7_gram547_left.bind (run row36647Orientation.signs 10 0x86a585a682a6825471a26152425142a521a5a265) = box36647_7_gram548_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x86a585a682a6825471a26152425142a521a5a265 box36647_7_gram548_run0_eq (box36647_7_gram548_run8_eq)

private def box36647_7_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram548_run8 0 0 4 5 (121628468289456) false).map Grid.toRows)
private def box36647_7_gram548_left : Option (Grid 11) := box36647_7_gram548_leftRows.map Grid.ofRows
private theorem box36647_7_gram548_left_eq : splitChild? row36647Orientation.signs box36647_7_gram548_run8 0 0 4 5 (121628468289456) false = box36647_7_gram548_left := by decide +kernel

private def box36647_7_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram548_run8 0 0 4 5 (121628468289456) true).map Grid.toRows)
private def box36647_7_gram548_right : Option (Grid 11) := box36647_7_gram548_rightRows.map Grid.ofRows
private theorem box36647_7_gram548_right_eq : splitChild? row36647Orientation.signs box36647_7_gram548_run8 0 0 4 5 (121628468289456) true = box36647_7_gram548_right := by decide +kernel

private def box36647_7_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram548_left.bind (run row36647Orientation.signs 8 0x9371936163515341312063a843a87195716532a49154a4929562a45261529542a34292a1a961425121a943a842966194915491a2a4929562a34292a1a9619154956292a142969154956292a16175a964915471544372a4524251))).map Grid.toRows)
private def box36647_7_gram549_run0 : Option (Grid 11) := box36647_7_gram549_run0Rows.map Grid.ofRows
private theorem box36647_7_gram549_run0_eq : (box36647_7_gram548_left.bind (run row36647Orientation.signs 8 0x9371936163515341312063a843a87195716532a49154a4929562a45261529542a34292a1a961425121a943a842966194915491a2a4929562a34292a1a9619154956292a142969154956292a16175a964915471544372a4524251)) = box36647_7_gram549_run0 := by decide +kernel

private def box36647_7_gram549_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram549_run0.bind (run row36647Orientation.signs 8 0x9371936163515341312063a843a87195716532a49154a4929562a45261529542a34292a1a961425121a943a842966194915491a2a4929562a34292a1a9619154956292a1429691549562))).map Grid.toRows)
private def box36647_7_gram549_run8 : Option (Grid 11) := box36647_7_gram549_run8Rows.map Grid.ofRows
private theorem box36647_7_gram549_run8_eq : (box36647_7_gram549_run0.bind (run row36647Orientation.signs 8 0x9371936163515341312063a843a87195716532a49154a4929562a45261529542a34292a1a961425121a943a842966194915491a2a4929562a34292a1a9619154956292a1429691549562)) = box36647_7_gram549_run8 := by decide +kernel

private def box36647_7_gram549_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram549_run8.bind (run row36647Orientation.signs 8 0x9371936163515341312063a843a87195716532a49154a4929562a45261529542a34292a1a961425121a943a842966194915491a2a4929562a342))).map Grid.toRows)
private def box36647_7_gram549_run16 : Option (Grid 11) := box36647_7_gram549_run16Rows.map Grid.ofRows
private theorem box36647_7_gram549_run16_eq : (box36647_7_gram549_run8.bind (run row36647Orientation.signs 8 0x9371936163515341312063a843a87195716532a49154a4929562a45261529542a34292a1a961425121a943a842966194915491a2a4929562a342)) = box36647_7_gram549_run16 := by decide +kernel

private def box36647_7_gram549_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram549_run16.bind (run row36647Orientation.signs 8 0x9371936163515341312063a843a87195716532a49154a4929562a45261529542a34292a1a961425121a9))).map Grid.toRows)
private def box36647_7_gram549_run24 : Option (Grid 11) := box36647_7_gram549_run24Rows.map Grid.ofRows
private theorem box36647_7_gram549_run24_eq : (box36647_7_gram549_run16.bind (run row36647Orientation.signs 8 0x9371936163515341312063a843a87195716532a49154a4929562a45261529542a34292a1a961425121a9)) = box36647_7_gram549_run24 := by decide +kernel

private def box36647_7_gram549_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram549_run24.bind (run row36647Orientation.signs 8 0x9371936163515341312063a843a87195716532a49154a4929562))).map Grid.toRows)
private def box36647_7_gram549_run32 : Option (Grid 11) := box36647_7_gram549_run32Rows.map Grid.ofRows
private theorem box36647_7_gram549_run32_eq : (box36647_7_gram549_run24.bind (run row36647Orientation.signs 8 0x9371936163515341312063a843a87195716532a49154a4929562)) = box36647_7_gram549_run32 := by decide +kernel

private def box36647_7_gram549_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram549_run32.bind (run row36647Orientation.signs 5 0x93719361635153413120))).map Grid.toRows)
private def box36647_7_gram549_run40 : Option (Grid 11) := box36647_7_gram549_run40Rows.map Grid.ofRows
private theorem box36647_7_gram549_run40_eq : (box36647_7_gram549_run32.bind (run row36647Orientation.signs 5 0x93719361635153413120)) = box36647_7_gram549_run40 := by decide +kernel

private theorem box36647_7_gram549_run : box36647_7_gram548_left.bind (run row36647Orientation.signs 45 0x9371936163515341312063a843a87195716532a49154a4929562a45261529542a34292a1a961425121a943a842966194915491a2a4929562a34292a1a9619154956292a142969154956292a16175a964915471544372a4524251) = box36647_7_gram549_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x9371936163515341312063a843a87195716532a49154a4929562a45261529542a34292a1a961425121a943a842966194915491a2a4929562a34292a1a9619154956292a142969154956292a16175a964915471544372a4524251 box36647_7_gram549_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x9371936163515341312063a843a87195716532a49154a4929562a45261529542a34292a1a961425121a943a842966194915491a2a4929562a34292a1a9619154956292a1429691549562 box36647_7_gram549_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x9371936163515341312063a843a87195716532a49154a4929562a45261529542a34292a1a961425121a943a842966194915491a2a4929562a342 box36647_7_gram549_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x9371936163515341312063a843a87195716532a49154a4929562a45261529542a34292a1a961425121a9 box36647_7_gram549_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x9371936163515341312063a843a87195716532a49154a4929562 box36647_7_gram549_run32_eq (box36647_7_gram549_run40_eq)))))

def box36647_7_gram549 : Tree 11 := .close 45 0x9371936163515341312063a843a87195716532a49154a4929562a45261529542a34292a1a961425121a943a842966194915491a2a4929562a34292a1a9619154956292a142969154956292a16175a964915471544372a4524251
private theorem box36647_7_gram549_checked : box36647_7_gram549.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram548_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram549_run (by decide +kernel)

private def box36647_7_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram548_right.bind (run row36647Orientation.signs 8 0xa654a492a94292a1a961425121a9a986927686a542a56175986486547654915471548542a45174514251))).map Grid.toRows)
private def box36647_7_gram550_run0 : Option (Grid 11) := box36647_7_gram550_run0Rows.map Grid.ofRows
private theorem box36647_7_gram550_run0_eq : (box36647_7_gram548_right.bind (run row36647Orientation.signs 8 0xa654a492a94292a1a961425121a9a986927686a542a56175986486547654915471548542a45174514251)) = box36647_7_gram550_run0 := by decide +kernel

private def box36647_7_gram550_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram550_run0.bind (run row36647Orientation.signs 8 0xa654a492a94292a1a961425121a9a986927686a542a561759864))).map Grid.toRows)
private def box36647_7_gram550_run8 : Option (Grid 11) := box36647_7_gram550_run8Rows.map Grid.ofRows
private theorem box36647_7_gram550_run8_eq : (box36647_7_gram550_run0.bind (run row36647Orientation.signs 8 0xa654a492a94292a1a961425121a9a986927686a542a561759864)) = box36647_7_gram550_run8 := by decide +kernel

private def box36647_7_gram550_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram550_run8.bind (run row36647Orientation.signs 5 0xa654a492a94292a1a961))).map Grid.toRows)
private def box36647_7_gram550_run16 : Option (Grid 11) := box36647_7_gram550_run16Rows.map Grid.ofRows
private theorem box36647_7_gram550_run16_eq : (box36647_7_gram550_run8.bind (run row36647Orientation.signs 5 0xa654a492a94292a1a961)) = box36647_7_gram550_run16 := by decide +kernel

private theorem box36647_7_gram550_run : box36647_7_gram548_right.bind (run row36647Orientation.signs 21 0xa654a492a94292a1a961425121a9a986927686a542a56175986486547654915471548542a45174514251) = box36647_7_gram550_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0xa654a492a94292a1a961425121a9a986927686a542a56175986486547654915471548542a45174514251 box36647_7_gram550_run0_eq (run_from_eq row36647Orientation.signs 8 5 0xa654a492a94292a1a961425121a9a986927686a542a561759864 box36647_7_gram550_run8_eq (box36647_7_gram550_run16_eq))

def box36647_7_gram550 : Tree 11 := .close 21 0xa654a492a94292a1a961425121a9a986927686a542a56175986486547654915471548542a45174514251
private theorem box36647_7_gram550_checked : box36647_7_gram550.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram548_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram550_run (by decide +kernel)

def box36647_7_gram548 : Tree 11 := .split 10 0x86a585a682a6825471a26152425142a521a5a265 4 5 (121628468289456) box36647_7_gram549 box36647_7_gram550
private theorem box36647_7_gram548_checked : box36647_7_gram548.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram547_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram548_run box36647_7_gram548_left_eq box36647_7_gram548_right_eq box36647_7_gram549_checked box36647_7_gram550_checked

private def box36647_7_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram547_right.bind (run row36647Orientation.signs 1 0x9465))).map Grid.toRows)
private def box36647_7_gram551_run0 : Option (Grid 11) := box36647_7_gram551_run0Rows.map Grid.ofRows
private theorem box36647_7_gram551_run0_eq : (box36647_7_gram547_right.bind (run row36647Orientation.signs 1 0x9465)) = box36647_7_gram551_run0 := by decide +kernel

private theorem box36647_7_gram551_run : box36647_7_gram547_right.bind (run row36647Orientation.signs 1 0x9465) = box36647_7_gram551_run0 :=
  box36647_7_gram551_run0_eq

def box36647_7_gram551 : Tree 11 := .close 1 0x9465
private theorem box36647_7_gram551_checked : box36647_7_gram551.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram547_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram551_run (by decide +kernel)

def box36647_7_gram547 : Tree 11 := .split 3 0xa49674658654 5 6 (172313925735362) box36647_7_gram548 box36647_7_gram551
private theorem box36647_7_gram547_checked : box36647_7_gram547.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram546_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram547_run box36647_7_gram547_left_eq box36647_7_gram547_right_eq box36647_7_gram548_checked box36647_7_gram551_checked

private def box36647_7_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram546_right.bind (run row36647Orientation.signs 1 0xa964))).map Grid.toRows)
private def box36647_7_gram552_run0 : Option (Grid 11) := box36647_7_gram552_run0Rows.map Grid.ofRows
private theorem box36647_7_gram552_run0_eq : (box36647_7_gram546_right.bind (run row36647Orientation.signs 1 0xa964)) = box36647_7_gram552_run0 := by decide +kernel

private theorem box36647_7_gram552_run : box36647_7_gram546_right.bind (run row36647Orientation.signs 1 0xa964) = box36647_7_gram552_run0 :=
  box36647_7_gram552_run0_eq

private def box36647_7_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram552_run0 0 0 5 6 (172313925735362) false).map Grid.toRows)
private def box36647_7_gram552_left : Option (Grid 11) := box36647_7_gram552_leftRows.map Grid.ofRows
private theorem box36647_7_gram552_left_eq : splitChild? row36647Orientation.signs box36647_7_gram552_run0 0 0 5 6 (172313925735362) false = box36647_7_gram552_left := by decide +kernel

private def box36647_7_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram552_run0 0 0 5 6 (172313925735362) true).map Grid.toRows)
private def box36647_7_gram552_right : Option (Grid 11) := box36647_7_gram552_rightRows.map Grid.ofRows
private theorem box36647_7_gram552_right_eq : splitChild? row36647Orientation.signs box36647_7_gram552_run0 0 0 5 6 (172313925735362) true = box36647_7_gram552_right := by decide +kernel

private def box36647_7_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram552_left.bind (run row36647Orientation.signs 8 0x6294926464924251542121a94296927692a47694a2649154a49295627462a452a94292a1a961425121a942966194915491a29562a45292a1a96142966194a96491549562a45292a174514296a964915471a29562a452615292a1425142a621a5a265))).map Grid.toRows)
private def box36647_7_gram553_run0 : Option (Grid 11) := box36647_7_gram553_run0Rows.map Grid.ofRows
private theorem box36647_7_gram553_run0_eq : (box36647_7_gram552_left.bind (run row36647Orientation.signs 8 0x6294926464924251542121a94296927692a47694a2649154a49295627462a452a94292a1a961425121a942966194915491a29562a45292a1a96142966194a96491549562a45292a174514296a964915471a29562a452615292a1425142a621a5a265)) = box36647_7_gram553_run0 := by decide +kernel

private def box36647_7_gram553_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram553_run0.bind (run row36647Orientation.signs 8 0x6294926464924251542121a94296927692a47694a2649154a49295627462a452a94292a1a961425121a942966194915491a29562a45292a1a96142966194a96491549562a45292a174514296a964915471a2))).map Grid.toRows)
private def box36647_7_gram553_run8 : Option (Grid 11) := box36647_7_gram553_run8Rows.map Grid.ofRows
private theorem box36647_7_gram553_run8_eq : (box36647_7_gram553_run0.bind (run row36647Orientation.signs 8 0x6294926464924251542121a94296927692a47694a2649154a49295627462a452a94292a1a961425121a942966194915491a29562a45292a1a96142966194a96491549562a45292a174514296a964915471a2)) = box36647_7_gram553_run8 := by decide +kernel

private def box36647_7_gram553_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram553_run8.bind (run row36647Orientation.signs 8 0x6294926464924251542121a94296927692a47694a2649154a49295627462a452a94292a1a961425121a942966194915491a29562a45292a1a96142966194a9649154))).map Grid.toRows)
private def box36647_7_gram553_run16 : Option (Grid 11) := box36647_7_gram553_run16Rows.map Grid.ofRows
private theorem box36647_7_gram553_run16_eq : (box36647_7_gram553_run8.bind (run row36647Orientation.signs 8 0x6294926464924251542121a94296927692a47694a2649154a49295627462a452a94292a1a961425121a942966194915491a29562a45292a1a96142966194a9649154)) = box36647_7_gram553_run16 := by decide +kernel

private def box36647_7_gram553_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram553_run16.bind (run row36647Orientation.signs 8 0x6294926464924251542121a94296927692a47694a2649154a49295627462a452a94292a1a961425121a942966194915491a2))).map Grid.toRows)
private def box36647_7_gram553_run24 : Option (Grid 11) := box36647_7_gram553_run24Rows.map Grid.ofRows
private theorem box36647_7_gram553_run24_eq : (box36647_7_gram553_run16.bind (run row36647Orientation.signs 8 0x6294926464924251542121a94296927692a47694a2649154a49295627462a452a94292a1a961425121a942966194915491a2)) = box36647_7_gram553_run24 := by decide +kernel

private def box36647_7_gram553_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram553_run24.bind (run row36647Orientation.signs 8 0x6294926464924251542121a94296927692a47694a2649154a49295627462a452a942))).map Grid.toRows)
private def box36647_7_gram553_run32 : Option (Grid 11) := box36647_7_gram553_run32Rows.map Grid.ofRows
private theorem box36647_7_gram553_run32_eq : (box36647_7_gram553_run24.bind (run row36647Orientation.signs 8 0x6294926464924251542121a94296927692a47694a2649154a49295627462a452a942)) = box36647_7_gram553_run32 := by decide +kernel

private def box36647_7_gram553_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram553_run32.bind (run row36647Orientation.signs 8 0x6294926464924251542121a94296927692a4))).map Grid.toRows)
private def box36647_7_gram553_run40 : Option (Grid 11) := box36647_7_gram553_run40Rows.map Grid.ofRows
private theorem box36647_7_gram553_run40_eq : (box36647_7_gram553_run32.bind (run row36647Orientation.signs 8 0x6294926464924251542121a94296927692a4)) = box36647_7_gram553_run40 := by decide +kernel

private def box36647_7_gram553_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram553_run40.bind (run row36647Orientation.signs 1 0x6294))).map Grid.toRows)
private def box36647_7_gram553_run48 : Option (Grid 11) := box36647_7_gram553_run48Rows.map Grid.ofRows
private theorem box36647_7_gram553_run48_eq : (box36647_7_gram553_run40.bind (run row36647Orientation.signs 1 0x6294)) = box36647_7_gram553_run48 := by decide +kernel

private theorem box36647_7_gram553_run : box36647_7_gram552_left.bind (run row36647Orientation.signs 49 0x6294926464924251542121a94296927692a47694a2649154a49295627462a452a94292a1a961425121a942966194915491a29562a45292a1a96142966194a96491549562a45292a174514296a964915471a29562a452615292a1425142a621a5a265) = box36647_7_gram553_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0x6294926464924251542121a94296927692a47694a2649154a49295627462a452a94292a1a961425121a942966194915491a29562a45292a1a96142966194a96491549562a45292a174514296a964915471a29562a452615292a1425142a621a5a265 box36647_7_gram553_run0_eq (run_from_eq row36647Orientation.signs 8 33 0x6294926464924251542121a94296927692a47694a2649154a49295627462a452a94292a1a961425121a942966194915491a29562a45292a1a96142966194a96491549562a45292a174514296a964915471a2 box36647_7_gram553_run8_eq (run_from_eq row36647Orientation.signs 8 25 0x6294926464924251542121a94296927692a47694a2649154a49295627462a452a94292a1a961425121a942966194915491a29562a45292a1a96142966194a9649154 box36647_7_gram553_run16_eq (run_from_eq row36647Orientation.signs 8 17 0x6294926464924251542121a94296927692a47694a2649154a49295627462a452a94292a1a961425121a942966194915491a2 box36647_7_gram553_run24_eq (run_from_eq row36647Orientation.signs 8 9 0x6294926464924251542121a94296927692a47694a2649154a49295627462a452a942 box36647_7_gram553_run32_eq (run_from_eq row36647Orientation.signs 8 1 0x6294926464924251542121a94296927692a4 box36647_7_gram553_run40_eq (box36647_7_gram553_run48_eq))))))

def box36647_7_gram553 : Tree 11 := .close 49 0x6294926464924251542121a94296927692a47694a2649154a49295627462a452a94292a1a961425121a942966194915491a29562a45292a1a96142966194a96491549562a45292a174514296a964915471a29562a452615292a1425142a621a5a265
private theorem box36647_7_gram553_checked : box36647_7_gram553.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram552_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram553_run (by decide +kernel)

private def box36647_7_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram552_right.bind (run row36647Orientation.signs 8 0x4296926464727642425121a94296746292a1a96176a5a9649154a752a4526152425195a642a561a521a5a265))).map Grid.toRows)
private def box36647_7_gram554_run0 : Option (Grid 11) := box36647_7_gram554_run0Rows.map Grid.ofRows
private theorem box36647_7_gram554_run0_eq : (box36647_7_gram552_right.bind (run row36647Orientation.signs 8 0x4296926464727642425121a94296746292a1a96176a5a9649154a752a4526152425195a642a561a521a5a265)) = box36647_7_gram554_run0 := by decide +kernel

private def box36647_7_gram554_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram554_run0.bind (run row36647Orientation.signs 8 0x4296926464727642425121a94296746292a1a96176a5a9649154a752))).map Grid.toRows)
private def box36647_7_gram554_run8 : Option (Grid 11) := box36647_7_gram554_run8Rows.map Grid.ofRows
private theorem box36647_7_gram554_run8_eq : (box36647_7_gram554_run0.bind (run row36647Orientation.signs 8 0x4296926464727642425121a94296746292a1a96176a5a9649154a752)) = box36647_7_gram554_run8 := by decide +kernel

private def box36647_7_gram554_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram554_run8.bind (run row36647Orientation.signs 6 0x4296926464727642425121a9))).map Grid.toRows)
private def box36647_7_gram554_run16 : Option (Grid 11) := box36647_7_gram554_run16Rows.map Grid.ofRows
private theorem box36647_7_gram554_run16_eq : (box36647_7_gram554_run8.bind (run row36647Orientation.signs 6 0x4296926464727642425121a9)) = box36647_7_gram554_run16 := by decide +kernel

private theorem box36647_7_gram554_run : box36647_7_gram552_right.bind (run row36647Orientation.signs 22 0x4296926464727642425121a94296746292a1a96176a5a9649154a752a4526152425195a642a561a521a5a265) = box36647_7_gram554_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x4296926464727642425121a94296746292a1a96176a5a9649154a752a4526152425195a642a561a521a5a265 box36647_7_gram554_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x4296926464727642425121a94296746292a1a96176a5a9649154a752 box36647_7_gram554_run8_eq (box36647_7_gram554_run16_eq))

def box36647_7_gram554 : Tree 11 := .close 22 0x4296926464727642425121a94296746292a1a96176a5a9649154a752a4526152425195a642a561a521a5a265
private theorem box36647_7_gram554_checked : box36647_7_gram554.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram552_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram554_run (by decide +kernel)

def box36647_7_gram552 : Tree 11 := .split 1 0xa964 5 6 (172313925735362) box36647_7_gram553 box36647_7_gram554
private theorem box36647_7_gram552_checked : box36647_7_gram552.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram546_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram552_run box36647_7_gram552_left_eq box36647_7_gram552_right_eq box36647_7_gram553_checked box36647_7_gram554_checked

def box36647_7_gram546 : Tree 11 := .split 5 0x95a69276915495627652 4 6 (-146971197012410) box36647_7_gram547 box36647_7_gram552
theorem box36647_7_gram546_checked : box36647_7_gram546.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram514_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram546_run box36647_7_gram546_left_eq box36647_7_gram546_right_eq box36647_7_gram547_checked box36647_7_gram552_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
