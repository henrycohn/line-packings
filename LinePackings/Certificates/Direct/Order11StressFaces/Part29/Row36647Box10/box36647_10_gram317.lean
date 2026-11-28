module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

/-! # Gram checks for row 36647 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_10_gram317_run : box36647_10_gram281_right.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram281_right :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram281_right

private def box36647_10_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram281_right 0 0 4 6 (-173895602054987) false).map Grid.toRows)
private def box36647_10_gram317_left : Option (Grid 11) := box36647_10_gram317_leftRows.map Grid.ofRows
private theorem box36647_10_gram317_left_eq : splitChild? row36647Orientation.signs box36647_10_gram281_right 0 0 4 6 (-173895602054987) false = box36647_10_gram317_left := by decide +kernel

private def box36647_10_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram281_right 0 0 4 6 (-173895602054987) true).map Grid.toRows)
private def box36647_10_gram317_right : Option (Grid 11) := box36647_10_gram317_rightRows.map Grid.ofRows
private theorem box36647_10_gram317_right_eq : splitChild? row36647Orientation.signs box36647_10_gram281_right 0 0 4 6 (-173895602054987) true = box36647_10_gram317_right := by decide +kernel

private def box36647_10_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram317_left.bind (run row36647Orientation.signs 5 0xa96485a682a6a4968694))).map Grid.toRows)
private def box36647_10_gram318_run0 : Option (Grid 11) := box36647_10_gram318_run0Rows.map Grid.ofRows
private theorem box36647_10_gram318_run0_eq : (box36647_10_gram317_left.bind (run row36647Orientation.signs 5 0xa96485a682a6a4968694)) = box36647_10_gram318_run0 := by decide +kernel

private theorem box36647_10_gram318_run : box36647_10_gram317_left.bind (run row36647Orientation.signs 5 0xa96485a682a6a4968694) = box36647_10_gram318_run0 :=
  box36647_10_gram318_run0_eq

private def box36647_10_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram318_run0 0 0 4 5 (36117040247763) false).map Grid.toRows)
private def box36647_10_gram318_left : Option (Grid 11) := box36647_10_gram318_leftRows.map Grid.ofRows
private theorem box36647_10_gram318_left_eq : splitChild? row36647Orientation.signs box36647_10_gram318_run0 0 0 4 5 (36117040247763) false = box36647_10_gram318_left := by decide +kernel

private def box36647_10_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram318_run0 0 0 4 5 (36117040247763) true).map Grid.toRows)
private def box36647_10_gram318_right : Option (Grid 11) := box36647_10_gram318_rightRows.map Grid.ofRows
private theorem box36647_10_gram318_right_eq : splitChild? row36647Orientation.signs box36647_10_gram318_run0 0 0 4 5 (36117040247763) true = box36647_10_gram318_right := by decide +kernel

private theorem box36647_10_gram319_run : box36647_10_gram318_left.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram318_left :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram318_left

private def box36647_10_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram318_left 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram319_left : Option (Grid 11) := box36647_10_gram319_leftRows.map Grid.ofRows
private theorem box36647_10_gram319_left_eq : splitChild? row36647Orientation.signs box36647_10_gram318_left 0 0 4 6 (-186420925855644) false = box36647_10_gram319_left := by decide +kernel

private def box36647_10_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram318_left 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram319_right : Option (Grid 11) := box36647_10_gram319_rightRows.map Grid.ofRows
private theorem box36647_10_gram319_right_eq : splitChild? row36647Orientation.signs box36647_10_gram318_left 0 0 4 6 (-186420925855644) true = box36647_10_gram319_right := by decide +kernel

private def box36647_10_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram319_left.bind (run row36647Orientation.signs 8 0x42969254425121a9429692a1a9616194915486949564))).map Grid.toRows)
private def box36647_10_gram320_run0 : Option (Grid 11) := box36647_10_gram320_run0Rows.map Grid.ofRows
private theorem box36647_10_gram320_run0_eq : (box36647_10_gram319_left.bind (run row36647Orientation.signs 8 0x42969254425121a9429692a1a9616194915486949564)) = box36647_10_gram320_run0 := by decide +kernel

private def box36647_10_gram320_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram320_run0.bind (run row36647Orientation.signs 3 0x429692544251))).map Grid.toRows)
private def box36647_10_gram320_run8 : Option (Grid 11) := box36647_10_gram320_run8Rows.map Grid.ofRows
private theorem box36647_10_gram320_run8_eq : (box36647_10_gram320_run0.bind (run row36647Orientation.signs 3 0x429692544251)) = box36647_10_gram320_run8 := by decide +kernel

private theorem box36647_10_gram320_run : box36647_10_gram319_left.bind (run row36647Orientation.signs 11 0x42969254425121a9429692a1a9616194915486949564) = box36647_10_gram320_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x42969254425121a9429692a1a9616194915486949564 box36647_10_gram320_run0_eq (box36647_10_gram320_run8_eq)

private def box36647_10_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram320_run8 0 0 5 6 (161370278254329) false).map Grid.toRows)
private def box36647_10_gram320_left : Option (Grid 11) := box36647_10_gram320_leftRows.map Grid.ofRows
private theorem box36647_10_gram320_left_eq : splitChild? row36647Orientation.signs box36647_10_gram320_run8 0 0 5 6 (161370278254329) false = box36647_10_gram320_left := by decide +kernel

private def box36647_10_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram320_run8 0 0 5 6 (161370278254329) true).map Grid.toRows)
private def box36647_10_gram320_right : Option (Grid 11) := box36647_10_gram320_rightRows.map Grid.ofRows
private theorem box36647_10_gram320_right_eq : splitChild? row36647Orientation.signs box36647_10_gram320_run8 0 0 5 6 (161370278254329) true = box36647_10_gram320_right := by decide +kernel

private def box36647_10_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram320_left.bind (run row36647Orientation.signs 8 0x85a6867282a9985485a6867282a9429698549254823085a64296925450626052a961615242514296a265216592546154))).map Grid.toRows)
private def box36647_10_gram321_run0 : Option (Grid 11) := box36647_10_gram321_run0Rows.map Grid.ofRows
private theorem box36647_10_gram321_run0_eq : (box36647_10_gram320_left.bind (run row36647Orientation.signs 8 0x85a6867282a9985485a6867282a9429698549254823085a64296925450626052a961615242514296a265216592546154)) = box36647_10_gram321_run0 := by decide +kernel

private def box36647_10_gram321_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram321_run0.bind (run row36647Orientation.signs 8 0x85a6867282a9985485a6867282a9429698549254823085a64296925450626052))).map Grid.toRows)
private def box36647_10_gram321_run8 : Option (Grid 11) := box36647_10_gram321_run8Rows.map Grid.ofRows
private theorem box36647_10_gram321_run8_eq : (box36647_10_gram321_run0.bind (run row36647Orientation.signs 8 0x85a6867282a9985485a6867282a9429698549254823085a64296925450626052)) = box36647_10_gram321_run8 := by decide +kernel

private def box36647_10_gram321_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram321_run8.bind (run row36647Orientation.signs 8 0x85a6867282a9985485a6867282a94296))).map Grid.toRows)
private def box36647_10_gram321_run16 : Option (Grid 11) := box36647_10_gram321_run16Rows.map Grid.ofRows
private theorem box36647_10_gram321_run16_eq : (box36647_10_gram321_run8.bind (run row36647Orientation.signs 8 0x85a6867282a9985485a6867282a94296)) = box36647_10_gram321_run16 := by decide +kernel

private theorem box36647_10_gram321_run : box36647_10_gram320_left.bind (run row36647Orientation.signs 24 0x85a6867282a9985485a6867282a9429698549254823085a64296925450626052a961615242514296a265216592546154) = box36647_10_gram321_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x85a6867282a9985485a6867282a9429698549254823085a64296925450626052a961615242514296a265216592546154 box36647_10_gram321_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x85a6867282a9985485a6867282a9429698549254823085a64296925450626052 box36647_10_gram321_run8_eq (box36647_10_gram321_run16_eq))

private def box36647_10_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram321_run16 0 0 4 5 (29854378347435) false).map Grid.toRows)
private def box36647_10_gram321_left : Option (Grid 11) := box36647_10_gram321_leftRows.map Grid.ofRows
private theorem box36647_10_gram321_left_eq : splitChild? row36647Orientation.signs box36647_10_gram321_run16 0 0 4 5 (29854378347435) false = box36647_10_gram321_left := by decide +kernel

private def box36647_10_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram321_run16 0 0 4 5 (29854378347435) true).map Grid.toRows)
private def box36647_10_gram321_right : Option (Grid 11) := box36647_10_gram321_rightRows.map Grid.ofRows
private theorem box36647_10_gram321_right_eq : splitChild? row36647Orientation.signs box36647_10_gram321_run16 0 0 4 5 (29854378347435) true = box36647_10_gram321_right := by decide +kernel

private def box36647_10_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram321_left.bind (run row36647Orientation.signs 8 0x408540655084605250424081405185415021812082a95084985421544081a961405180415021812085a982a981a94296a1659854925491546154215480546152a961506140518041502181a985a64265619495648654915481546154215442514051))).map Grid.toRows)
private def box36647_10_gram322_run0 : Option (Grid 11) := box36647_10_gram322_run0Rows.map Grid.ofRows
private theorem box36647_10_gram322_run0_eq : (box36647_10_gram321_left.bind (run row36647Orientation.signs 8 0x408540655084605250424081405185415021812082a95084985421544081a961405180415021812085a982a981a94296a1659854925491546154215480546152a961506140518041502181a985a64265619495648654915481546154215442514051)) = box36647_10_gram322_run0 := by decide +kernel

private def box36647_10_gram322_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram322_run0.bind (run row36647Orientation.signs 8 0x408540655084605250424081405185415021812082a95084985421544081a961405180415021812085a982a981a94296a1659854925491546154215480546152a961506140518041502181a985a642656194))).map Grid.toRows)
private def box36647_10_gram322_run8 : Option (Grid 11) := box36647_10_gram322_run8Rows.map Grid.ofRows
private theorem box36647_10_gram322_run8_eq : (box36647_10_gram322_run0.bind (run row36647Orientation.signs 8 0x408540655084605250424081405185415021812082a95084985421544081a961405180415021812085a982a981a94296a1659854925491546154215480546152a961506140518041502181a985a642656194)) = box36647_10_gram322_run8 := by decide +kernel

private def box36647_10_gram322_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram322_run8.bind (run row36647Orientation.signs 8 0x408540655084605250424081405185415021812082a95084985421544081a961405180415021812085a982a981a94296a1659854925491546154215480546152a961))).map Grid.toRows)
private def box36647_10_gram322_run16 : Option (Grid 11) := box36647_10_gram322_run16Rows.map Grid.ofRows
private theorem box36647_10_gram322_run16_eq : (box36647_10_gram322_run8.bind (run row36647Orientation.signs 8 0x408540655084605250424081405185415021812082a95084985421544081a961405180415021812085a982a981a94296a1659854925491546154215480546152a961)) = box36647_10_gram322_run16 := by decide +kernel

private def box36647_10_gram322_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram322_run16.bind (run row36647Orientation.signs 8 0x408540655084605250424081405185415021812082a95084985421544081a961405180415021812085a982a981a94296a165))).map Grid.toRows)
private def box36647_10_gram322_run24 : Option (Grid 11) := box36647_10_gram322_run24Rows.map Grid.ofRows
private theorem box36647_10_gram322_run24_eq : (box36647_10_gram322_run16.bind (run row36647Orientation.signs 8 0x408540655084605250424081405185415021812082a95084985421544081a961405180415021812085a982a981a94296a165)) = box36647_10_gram322_run24 := by decide +kernel

private def box36647_10_gram322_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram322_run24.bind (run row36647Orientation.signs 8 0x408540655084605250424081405185415021812082a95084985421544081a9614051))).map Grid.toRows)
private def box36647_10_gram322_run32 : Option (Grid 11) := box36647_10_gram322_run32Rows.map Grid.ofRows
private theorem box36647_10_gram322_run32_eq : (box36647_10_gram322_run24.bind (run row36647Orientation.signs 8 0x408540655084605250424081405185415021812082a95084985421544081a9614051)) = box36647_10_gram322_run32 := by decide +kernel

private def box36647_10_gram322_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram322_run32.bind (run row36647Orientation.signs 8 0x408540655084605250424081405185415021))).map Grid.toRows)
private def box36647_10_gram322_run40 : Option (Grid 11) := box36647_10_gram322_run40Rows.map Grid.ofRows
private theorem box36647_10_gram322_run40_eq : (box36647_10_gram322_run32.bind (run row36647Orientation.signs 8 0x408540655084605250424081405185415021)) = box36647_10_gram322_run40 := by decide +kernel

private def box36647_10_gram322_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram322_run40.bind (run row36647Orientation.signs 1 0x4085))).map Grid.toRows)
private def box36647_10_gram322_run48 : Option (Grid 11) := box36647_10_gram322_run48Rows.map Grid.ofRows
private theorem box36647_10_gram322_run48_eq : (box36647_10_gram322_run40.bind (run row36647Orientation.signs 1 0x4085)) = box36647_10_gram322_run48 := by decide +kernel

private theorem box36647_10_gram322_run : box36647_10_gram321_left.bind (run row36647Orientation.signs 49 0x408540655084605250424081405185415021812082a95084985421544081a961405180415021812085a982a981a94296a1659854925491546154215480546152a961506140518041502181a985a64265619495648654915481546154215442514051) = box36647_10_gram322_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0x408540655084605250424081405185415021812082a95084985421544081a961405180415021812085a982a981a94296a1659854925491546154215480546152a961506140518041502181a985a64265619495648654915481546154215442514051 box36647_10_gram322_run0_eq (run_from_eq row36647Orientation.signs 8 33 0x408540655084605250424081405185415021812082a95084985421544081a961405180415021812085a982a981a94296a1659854925491546154215480546152a961506140518041502181a985a642656194 box36647_10_gram322_run8_eq (run_from_eq row36647Orientation.signs 8 25 0x408540655084605250424081405185415021812082a95084985421544081a961405180415021812085a982a981a94296a1659854925491546154215480546152a961 box36647_10_gram322_run16_eq (run_from_eq row36647Orientation.signs 8 17 0x408540655084605250424081405185415021812082a95084985421544081a961405180415021812085a982a981a94296a165 box36647_10_gram322_run24_eq (run_from_eq row36647Orientation.signs 8 9 0x408540655084605250424081405185415021812082a95084985421544081a9614051 box36647_10_gram322_run32_eq (run_from_eq row36647Orientation.signs 8 1 0x408540655084605250424081405185415021 box36647_10_gram322_run40_eq (box36647_10_gram322_run48_eq))))))

def box36647_10_gram322 : Tree 11 := .close 49 0x408540655084605250424081405185415021812082a95084985421544081a961405180415021812085a982a981a94296a1659854925491546154215480546152a961506140518041502181a985a64265619495648654915481546154215442514051
private theorem box36647_10_gram322_checked : box36647_10_gram322.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram321_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram322_run (by decide +kernel)

private def box36647_10_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram321_right.bind (run row36647Orientation.signs 8 0x60a5a0845084a482605250424081405150218120821085a982a9508498548154215480544081a96140518041502185a9429692549154815421546152a961405185a981a94296a4656194956492549154615421544251))).map Grid.toRows)
private def box36647_10_gram323_run0 : Option (Grid 11) := box36647_10_gram323_run0Rows.map Grid.ofRows
private theorem box36647_10_gram323_run0_eq : (box36647_10_gram321_right.bind (run row36647Orientation.signs 8 0x60a5a0845084a482605250424081405150218120821085a982a9508498548154215480544081a96140518041502185a9429692549154815421546152a961405185a981a94296a4656194956492549154615421544251)) = box36647_10_gram323_run0 := by decide +kernel

private def box36647_10_gram323_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram323_run0.bind (run row36647Orientation.signs 8 0x60a5a0845084a482605250424081405150218120821085a982a9508498548154215480544081a96140518041502185a9429692549154815421546152a961405185a981a94296))).map Grid.toRows)
private def box36647_10_gram323_run8 : Option (Grid 11) := box36647_10_gram323_run8Rows.map Grid.ofRows
private theorem box36647_10_gram323_run8_eq : (box36647_10_gram323_run0.bind (run row36647Orientation.signs 8 0x60a5a0845084a482605250424081405150218120821085a982a9508498548154215480544081a96140518041502185a9429692549154815421546152a961405185a981a94296)) = box36647_10_gram323_run8 := by decide +kernel

private def box36647_10_gram323_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram323_run8.bind (run row36647Orientation.signs 8 0x60a5a0845084a482605250424081405150218120821085a982a9508498548154215480544081a96140518041502185a9429692549154))).map Grid.toRows)
private def box36647_10_gram323_run16 : Option (Grid 11) := box36647_10_gram323_run16Rows.map Grid.ofRows
private theorem box36647_10_gram323_run16_eq : (box36647_10_gram323_run8.bind (run row36647Orientation.signs 8 0x60a5a0845084a482605250424081405150218120821085a982a9508498548154215480544081a96140518041502185a9429692549154)) = box36647_10_gram323_run16 := by decide +kernel

private def box36647_10_gram323_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram323_run16.bind (run row36647Orientation.signs 8 0x60a5a0845084a482605250424081405150218120821085a982a9508498548154215480544081))).map Grid.toRows)
private def box36647_10_gram323_run24 : Option (Grid 11) := box36647_10_gram323_run24Rows.map Grid.ofRows
private theorem box36647_10_gram323_run24_eq : (box36647_10_gram323_run16.bind (run row36647Orientation.signs 8 0x60a5a0845084a482605250424081405150218120821085a982a9508498548154215480544081)) = box36647_10_gram323_run24 := by decide +kernel

private def box36647_10_gram323_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram323_run24.bind (run row36647Orientation.signs 8 0x60a5a0845084a4826052504240814051502181208210))).map Grid.toRows)
private def box36647_10_gram323_run32 : Option (Grid 11) := box36647_10_gram323_run32Rows.map Grid.ofRows
private theorem box36647_10_gram323_run32_eq : (box36647_10_gram323_run24.bind (run row36647Orientation.signs 8 0x60a5a0845084a4826052504240814051502181208210)) = box36647_10_gram323_run32 := by decide +kernel

private def box36647_10_gram323_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram323_run32.bind (run row36647Orientation.signs 3 0x60a5a0845084))).map Grid.toRows)
private def box36647_10_gram323_run40 : Option (Grid 11) := box36647_10_gram323_run40Rows.map Grid.ofRows
private theorem box36647_10_gram323_run40_eq : (box36647_10_gram323_run32.bind (run row36647Orientation.signs 3 0x60a5a0845084)) = box36647_10_gram323_run40 := by decide +kernel

private theorem box36647_10_gram323_run : box36647_10_gram321_right.bind (run row36647Orientation.signs 43 0x60a5a0845084a482605250424081405150218120821085a982a9508498548154215480544081a96140518041502185a9429692549154815421546152a961405185a981a94296a4656194956492549154615421544251) = box36647_10_gram323_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x60a5a0845084a482605250424081405150218120821085a982a9508498548154215480544081a96140518041502185a9429692549154815421546152a961405185a981a94296a4656194956492549154615421544251 box36647_10_gram323_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x60a5a0845084a482605250424081405150218120821085a982a9508498548154215480544081a96140518041502185a9429692549154815421546152a961405185a981a94296 box36647_10_gram323_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x60a5a0845084a482605250424081405150218120821085a982a9508498548154215480544081a96140518041502185a9429692549154 box36647_10_gram323_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x60a5a0845084a482605250424081405150218120821085a982a9508498548154215480544081 box36647_10_gram323_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x60a5a0845084a4826052504240814051502181208210 box36647_10_gram323_run32_eq (box36647_10_gram323_run40_eq)))))

def box36647_10_gram323 : Tree 11 := .close 43 0x60a5a0845084a482605250424081405150218120821085a982a9508498548154215480544081a96140518041502185a9429692549154815421546152a961405185a981a94296a4656194956492549154615421544251
private theorem box36647_10_gram323_checked : box36647_10_gram323.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram321_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram323_run (by decide +kernel)

def box36647_10_gram321 : Tree 11 := .split 24 0x85a6867282a9985485a6867282a9429698549254823085a64296925450626052a961615242514296a265216592546154 4 5 (29854378347435) box36647_10_gram322 box36647_10_gram323
private theorem box36647_10_gram321_checked : box36647_10_gram321.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram320_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram321_run box36647_10_gram321_left_eq box36647_10_gram321_right_eq box36647_10_gram322_checked box36647_10_gram323_checked

private def box36647_10_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram320_right.bind (run row36647Orientation.signs 8 0x40a8a495a0655084a982508260525042408150614051804150218120821082a99854815421548054615240518041502185a981a94296985492542154a961405121a985a64296619492549154425121a94296a465a265956492546154))).map Grid.toRows)
private def box36647_10_gram324_run0 : Option (Grid 11) := box36647_10_gram324_run0Rows.map Grid.ofRows
private theorem box36647_10_gram324_run0_eq : (box36647_10_gram320_right.bind (run row36647Orientation.signs 8 0x40a8a495a0655084a982508260525042408150614051804150218120821082a99854815421548054615240518041502185a981a94296985492542154a961405121a985a64296619492549154425121a94296a465a265956492546154)) = box36647_10_gram324_run0 := by decide +kernel

private def box36647_10_gram324_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram324_run0.bind (run row36647Orientation.signs 8 0x40a8a495a0655084a982508260525042408150614051804150218120821082a99854815421548054615240518041502185a981a94296985492542154a961405121a985a64296619492549154))).map Grid.toRows)
private def box36647_10_gram324_run8 : Option (Grid 11) := box36647_10_gram324_run8Rows.map Grid.ofRows
private theorem box36647_10_gram324_run8_eq : (box36647_10_gram324_run0.bind (run row36647Orientation.signs 8 0x40a8a495a0655084a982508260525042408150614051804150218120821082a99854815421548054615240518041502185a981a94296985492542154a961405121a985a64296619492549154)) = box36647_10_gram324_run8 := by decide +kernel

private def box36647_10_gram324_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram324_run8.bind (run row36647Orientation.signs 8 0x40a8a495a0655084a982508260525042408150614051804150218120821082a99854815421548054615240518041502185a981a94296985492542154))).map Grid.toRows)
private def box36647_10_gram324_run16 : Option (Grid 11) := box36647_10_gram324_run16Rows.map Grid.ofRows
private theorem box36647_10_gram324_run16_eq : (box36647_10_gram324_run8.bind (run row36647Orientation.signs 8 0x40a8a495a0655084a982508260525042408150614051804150218120821082a99854815421548054615240518041502185a981a94296985492542154)) = box36647_10_gram324_run16 := by decide +kernel

private def box36647_10_gram324_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram324_run16.bind (run row36647Orientation.signs 8 0x40a8a495a0655084a982508260525042408150614051804150218120821082a9985481542154805461524051))).map Grid.toRows)
private def box36647_10_gram324_run24 : Option (Grid 11) := box36647_10_gram324_run24Rows.map Grid.ofRows
private theorem box36647_10_gram324_run24_eq : (box36647_10_gram324_run16.bind (run row36647Orientation.signs 8 0x40a8a495a0655084a982508260525042408150614051804150218120821082a9985481542154805461524051)) = box36647_10_gram324_run24 := by decide +kernel

private def box36647_10_gram324_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram324_run24.bind (run row36647Orientation.signs 8 0x40a8a495a0655084a982508260525042408150614051804150218120))).map Grid.toRows)
private def box36647_10_gram324_run32 : Option (Grid 11) := box36647_10_gram324_run32Rows.map Grid.ofRows
private theorem box36647_10_gram324_run32_eq : (box36647_10_gram324_run24.bind (run row36647Orientation.signs 8 0x40a8a495a0655084a982508260525042408150614051804150218120)) = box36647_10_gram324_run32 := by decide +kernel

private def box36647_10_gram324_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram324_run32.bind (run row36647Orientation.signs 6 0x40a8a495a0655084a9825082))).map Grid.toRows)
private def box36647_10_gram324_run40 : Option (Grid 11) := box36647_10_gram324_run40Rows.map Grid.ofRows
private theorem box36647_10_gram324_run40_eq : (box36647_10_gram324_run32.bind (run row36647Orientation.signs 6 0x40a8a495a0655084a9825082)) = box36647_10_gram324_run40 := by decide +kernel

private theorem box36647_10_gram324_run : box36647_10_gram320_right.bind (run row36647Orientation.signs 46 0x40a8a495a0655084a982508260525042408150614051804150218120821082a99854815421548054615240518041502185a981a94296985492542154a961405121a985a64296619492549154425121a94296a465a265956492546154) = box36647_10_gram324_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x40a8a495a0655084a982508260525042408150614051804150218120821082a99854815421548054615240518041502185a981a94296985492542154a961405121a985a64296619492549154425121a94296a465a265956492546154 box36647_10_gram324_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x40a8a495a0655084a982508260525042408150614051804150218120821082a99854815421548054615240518041502185a981a94296985492542154a961405121a985a64296619492549154 box36647_10_gram324_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x40a8a495a0655084a982508260525042408150614051804150218120821082a99854815421548054615240518041502185a981a94296985492542154 box36647_10_gram324_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x40a8a495a0655084a982508260525042408150614051804150218120821082a9985481542154805461524051 box36647_10_gram324_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x40a8a495a0655084a982508260525042408150614051804150218120 box36647_10_gram324_run32_eq (box36647_10_gram324_run40_eq)))))

def box36647_10_gram324 : Tree 11 := .close 46 0x40a8a495a0655084a982508260525042408150614051804150218120821082a99854815421548054615240518041502185a981a94296985492542154a961405121a985a64296619492549154425121a94296a465a265956492546154
private theorem box36647_10_gram324_checked : box36647_10_gram324.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram320_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram324_run (by decide +kernel)

def box36647_10_gram320 : Tree 11 := .split 11 0x42969254425121a9429692a1a9616194915486949564 5 6 (161370278254329) box36647_10_gram321 box36647_10_gram324
private theorem box36647_10_gram320_checked : box36647_10_gram320.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram319_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram320_run box36647_10_gram320_left_eq box36647_10_gram320_right_eq box36647_10_gram321_checked box36647_10_gram324_checked

private def box36647_10_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram319_right.bind (run row36647Orientation.signs 8 0x21a9a964a465a45242969254429692544296925442969254425121a642966194915492a6a96495646154))).map Grid.toRows)
private def box36647_10_gram325_run0 : Option (Grid 11) := box36647_10_gram325_run0Rows.map Grid.ofRows
private theorem box36647_10_gram325_run0_eq : (box36647_10_gram319_right.bind (run row36647Orientation.signs 8 0x21a9a964a465a45242969254429692544296925442969254425121a642966194915492a6a96495646154)) = box36647_10_gram325_run0 := by decide +kernel

private def box36647_10_gram325_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram325_run0.bind (run row36647Orientation.signs 8 0x21a9a964a465a452429692544296925442969254429692544251))).map Grid.toRows)
private def box36647_10_gram325_run8 : Option (Grid 11) := box36647_10_gram325_run8Rows.map Grid.ofRows
private theorem box36647_10_gram325_run8_eq : (box36647_10_gram325_run0.bind (run row36647Orientation.signs 8 0x21a9a964a465a452429692544296925442969254429692544251)) = box36647_10_gram325_run8 := by decide +kernel

private def box36647_10_gram325_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram325_run8.bind (run row36647Orientation.signs 5 0x21a9a964a465a4524296))).map Grid.toRows)
private def box36647_10_gram325_run16 : Option (Grid 11) := box36647_10_gram325_run16Rows.map Grid.ofRows
private theorem box36647_10_gram325_run16_eq : (box36647_10_gram325_run8.bind (run row36647Orientation.signs 5 0x21a9a964a465a4524296)) = box36647_10_gram325_run16 := by decide +kernel

private theorem box36647_10_gram325_run : box36647_10_gram319_right.bind (run row36647Orientation.signs 21 0x21a9a964a465a45242969254429692544296925442969254425121a642966194915492a6a96495646154) = box36647_10_gram325_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x21a9a964a465a45242969254429692544296925442969254425121a642966194915492a6a96495646154 box36647_10_gram325_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x21a9a964a465a452429692544296925442969254429692544251 box36647_10_gram325_run8_eq (box36647_10_gram325_run16_eq))

private def box36647_10_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram325_run16 0 0 5 6 (161370278254329) false).map Grid.toRows)
private def box36647_10_gram325_left : Option (Grid 11) := box36647_10_gram325_leftRows.map Grid.ofRows
private theorem box36647_10_gram325_left_eq : splitChild? row36647Orientation.signs box36647_10_gram325_run16 0 0 5 6 (161370278254329) false = box36647_10_gram325_left := by decide +kernel

private def box36647_10_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram325_run16 0 0 5 6 (161370278254329) true).map Grid.toRows)
private def box36647_10_gram325_right : Option (Grid 11) := box36647_10_gram325_rightRows.map Grid.ofRows
private theorem box36647_10_gram325_right_eq : splitChild? row36647Orientation.signs box36647_10_gram325_run16 0 0 5 6 (161370278254329) true = box36647_10_gram325_right := by decide +kernel

private def box36647_10_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram325_left.bind (run row36647Orientation.signs 8 0x40a84081a06180418120821082a998546052a9615061804185a981a9a165985461546152a9614051502185a686a42154a45261524251a465a265426521656152))).map Grid.toRows)
private def box36647_10_gram326_run0 : Option (Grid 11) := box36647_10_gram326_run0Rows.map Grid.ofRows
private theorem box36647_10_gram326_run0_eq : (box36647_10_gram325_left.bind (run row36647Orientation.signs 8 0x40a84081a06180418120821082a998546052a9615061804185a981a9a165985461546152a9614051502185a686a42154a45261524251a465a265426521656152)) = box36647_10_gram326_run0 := by decide +kernel

private def box36647_10_gram326_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram326_run0.bind (run row36647Orientation.signs 8 0x40a84081a06180418120821082a998546052a9615061804185a981a9a165985461546152a9614051502185a686a42154))).map Grid.toRows)
private def box36647_10_gram326_run8 : Option (Grid 11) := box36647_10_gram326_run8Rows.map Grid.ofRows
private theorem box36647_10_gram326_run8_eq : (box36647_10_gram326_run0.bind (run row36647Orientation.signs 8 0x40a84081a06180418120821082a998546052a9615061804185a981a9a165985461546152a9614051502185a686a42154)) = box36647_10_gram326_run8 := by decide +kernel

private def box36647_10_gram326_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram326_run8.bind (run row36647Orientation.signs 8 0x40a84081a06180418120821082a998546052a9615061804185a981a9a1659854))).map Grid.toRows)
private def box36647_10_gram326_run16 : Option (Grid 11) := box36647_10_gram326_run16Rows.map Grid.ofRows
private theorem box36647_10_gram326_run16_eq : (box36647_10_gram326_run8.bind (run row36647Orientation.signs 8 0x40a84081a06180418120821082a998546052a9615061804185a981a9a1659854)) = box36647_10_gram326_run16 := by decide +kernel

private def box36647_10_gram326_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram326_run16.bind (run row36647Orientation.signs 8 0x40a84081a06180418120821082a99854))).map Grid.toRows)
private def box36647_10_gram326_run24 : Option (Grid 11) := box36647_10_gram326_run24Rows.map Grid.ofRows
private theorem box36647_10_gram326_run24_eq : (box36647_10_gram326_run16.bind (run row36647Orientation.signs 8 0x40a84081a06180418120821082a99854)) = box36647_10_gram326_run24 := by decide +kernel

private theorem box36647_10_gram326_run : box36647_10_gram325_left.bind (run row36647Orientation.signs 32 0x40a84081a06180418120821082a998546052a9615061804185a981a9a165985461546152a9614051502185a686a42154a45261524251a465a265426521656152) = box36647_10_gram326_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x40a84081a06180418120821082a998546052a9615061804185a981a9a165985461546152a9614051502185a686a42154a45261524251a465a265426521656152 box36647_10_gram326_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x40a84081a06180418120821082a998546052a9615061804185a981a9a165985461546152a9614051502185a686a42154 box36647_10_gram326_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x40a84081a06180418120821082a998546052a9615061804185a981a9a1659854 box36647_10_gram326_run16_eq (box36647_10_gram326_run24_eq)))

def box36647_10_gram326 : Tree 11 := .close 32 0x40a84081a06180418120821082a998546052a9615061804185a981a9a165985461546152a9614051502185a686a42154a45261524251a465a265426521656152
private theorem box36647_10_gram326_checked : box36647_10_gram326.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram325_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram326_run (by decide +kernel)

private def box36647_10_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram325_right.bind (run row36647Orientation.signs 8 0x4085504240818120821085a982a998548054a961506140518041502185a981a9985421546152a961405185a94296985492542154615242962165619492549154425185a621a6a2659564))).map Grid.toRows)
private def box36647_10_gram327_run0 : Option (Grid 11) := box36647_10_gram327_run0Rows.map Grid.ofRows
private theorem box36647_10_gram327_run0_eq : (box36647_10_gram325_right.bind (run row36647Orientation.signs 8 0x4085504240818120821085a982a998548054a961506140518041502185a981a9985421546152a961405185a94296985492542154615242962165619492549154425185a621a6a2659564)) = box36647_10_gram327_run0 := by decide +kernel

private def box36647_10_gram327_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram327_run0.bind (run row36647Orientation.signs 8 0x4085504240818120821085a982a998548054a961506140518041502185a981a9985421546152a961405185a94296985492542154615242962165))).map Grid.toRows)
private def box36647_10_gram327_run8 : Option (Grid 11) := box36647_10_gram327_run8Rows.map Grid.ofRows
private theorem box36647_10_gram327_run8_eq : (box36647_10_gram327_run0.bind (run row36647Orientation.signs 8 0x4085504240818120821085a982a998548054a961506140518041502185a981a9985421546152a961405185a94296985492542154615242962165)) = box36647_10_gram327_run8 := by decide +kernel

private def box36647_10_gram327_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram327_run8.bind (run row36647Orientation.signs 8 0x4085504240818120821085a982a998548054a961506140518041502185a981a9985421546152a9614051))).map Grid.toRows)
private def box36647_10_gram327_run16 : Option (Grid 11) := box36647_10_gram327_run16Rows.map Grid.ofRows
private theorem box36647_10_gram327_run16_eq : (box36647_10_gram327_run8.bind (run row36647Orientation.signs 8 0x4085504240818120821085a982a998548054a961506140518041502185a981a9985421546152a9614051)) = box36647_10_gram327_run16 := by decide +kernel

private def box36647_10_gram327_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram327_run16.bind (run row36647Orientation.signs 8 0x4085504240818120821085a982a998548054a961506140518041))).map Grid.toRows)
private def box36647_10_gram327_run24 : Option (Grid 11) := box36647_10_gram327_run24Rows.map Grid.ofRows
private theorem box36647_10_gram327_run24_eq : (box36647_10_gram327_run16.bind (run row36647Orientation.signs 8 0x4085504240818120821085a982a998548054a961506140518041)) = box36647_10_gram327_run24 := by decide +kernel

private def box36647_10_gram327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram327_run24.bind (run row36647Orientation.signs 5 0x40855042408181208210))).map Grid.toRows)
private def box36647_10_gram327_run32 : Option (Grid 11) := box36647_10_gram327_run32Rows.map Grid.ofRows
private theorem box36647_10_gram327_run32_eq : (box36647_10_gram327_run24.bind (run row36647Orientation.signs 5 0x40855042408181208210)) = box36647_10_gram327_run32 := by decide +kernel

private theorem box36647_10_gram327_run : box36647_10_gram325_right.bind (run row36647Orientation.signs 37 0x4085504240818120821085a982a998548054a961506140518041502185a981a9985421546152a961405185a94296985492542154615242962165619492549154425185a621a6a2659564) = box36647_10_gram327_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x4085504240818120821085a982a998548054a961506140518041502185a981a9985421546152a961405185a94296985492542154615242962165619492549154425185a621a6a2659564 box36647_10_gram327_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x4085504240818120821085a982a998548054a961506140518041502185a981a9985421546152a961405185a94296985492542154615242962165 box36647_10_gram327_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x4085504240818120821085a982a998548054a961506140518041502185a981a9985421546152a9614051 box36647_10_gram327_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x4085504240818120821085a982a998548054a961506140518041 box36647_10_gram327_run24_eq (box36647_10_gram327_run32_eq))))

def box36647_10_gram327 : Tree 11 := .close 37 0x4085504240818120821085a982a998548054a961506140518041502185a981a9985421546152a961405185a94296985492542154615242962165619492549154425185a621a6a2659564
private theorem box36647_10_gram327_checked : box36647_10_gram327.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram325_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram327_run (by decide +kernel)

def box36647_10_gram325 : Tree 11 := .split 21 0x21a9a964a465a45242969254429692544296925442969254425121a642966194915492a6a96495646154 5 6 (161370278254329) box36647_10_gram326 box36647_10_gram327
private theorem box36647_10_gram325_checked : box36647_10_gram325.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram319_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram325_run box36647_10_gram325_left_eq box36647_10_gram325_right_eq box36647_10_gram326_checked box36647_10_gram327_checked

def box36647_10_gram319 : Tree 11 := .split 0 0x0 4 6 (-186420925855644) box36647_10_gram320 box36647_10_gram325
private theorem box36647_10_gram319_checked : box36647_10_gram319.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram318_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram319_run box36647_10_gram319_left_eq box36647_10_gram319_right_eq box36647_10_gram320_checked box36647_10_gram325_checked

private def box36647_10_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram318_right.bind (run row36647Orientation.signs 8 0x4296925442969254429692544296925442969254429692a16194915495644251))).map Grid.toRows)
private def box36647_10_gram328_run0 : Option (Grid 11) := box36647_10_gram328_run0Rows.map Grid.ofRows
private theorem box36647_10_gram328_run0_eq : (box36647_10_gram318_right.bind (run row36647Orientation.signs 8 0x4296925442969254429692544296925442969254429692a16194915495644251)) = box36647_10_gram328_run0 := by decide +kernel

private def box36647_10_gram328_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram328_run0.bind (run row36647Orientation.signs 8 0x42969254429692544296925442969254))).map Grid.toRows)
private def box36647_10_gram328_run8 : Option (Grid 11) := box36647_10_gram328_run8Rows.map Grid.ofRows
private theorem box36647_10_gram328_run8_eq : (box36647_10_gram328_run0.bind (run row36647Orientation.signs 8 0x42969254429692544296925442969254)) = box36647_10_gram328_run8 := by decide +kernel

private theorem box36647_10_gram328_run : box36647_10_gram318_right.bind (run row36647Orientation.signs 16 0x4296925442969254429692544296925442969254429692a16194915495644251) = box36647_10_gram328_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x4296925442969254429692544296925442969254429692a16194915495644251 box36647_10_gram328_run0_eq (box36647_10_gram328_run8_eq)

private def box36647_10_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram328_run8 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram328_left : Option (Grid 11) := box36647_10_gram328_leftRows.map Grid.ofRows
private theorem box36647_10_gram328_left_eq : splitChild? row36647Orientation.signs box36647_10_gram328_run8 0 0 4 6 (-186420925855644) false = box36647_10_gram328_left := by decide +kernel

private def box36647_10_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram328_run8 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram328_right : Option (Grid 11) := box36647_10_gram328_rightRows.map Grid.ofRows
private theorem box36647_10_gram328_right_eq : splitChild? row36647Orientation.signs box36647_10_gram328_run8 0 0 4 6 (-186420925855644) true = box36647_10_gram328_right := by decide +kernel

private def box36647_10_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram328_left.bind (run row36647Orientation.signs 8 0xa0989085a065a0845084985480549062605240525042a96150414085805461525042408185a94296927698547654925481542154a961804185a974966152a9614051429698547654925421546152502185a981a97496429692542154a961425121a94296619492549154a96142969864956492546154))).map Grid.toRows)
private def box36647_10_gram329_run0 : Option (Grid 11) := box36647_10_gram329_run0Rows.map Grid.ofRows
private theorem box36647_10_gram329_run0_eq : (box36647_10_gram328_left.bind (run row36647Orientation.signs 8 0xa0989085a065a0845084985480549062605240525042a96150414085805461525042408185a94296927698547654925481542154a961804185a974966152a9614051429698547654925421546152502185a981a97496429692542154a961425121a94296619492549154a96142969864956492546154)) = box36647_10_gram329_run0 := by decide +kernel

private def box36647_10_gram329_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram329_run0.bind (run row36647Orientation.signs 8 0xa0989085a065a0845084985480549062605240525042a96150414085805461525042408185a94296927698547654925481542154a961804185a974966152a9614051429698547654925421546152502185a981a97496429692542154a961425121a942966194))).map Grid.toRows)
private def box36647_10_gram329_run8 : Option (Grid 11) := box36647_10_gram329_run8Rows.map Grid.ofRows
private theorem box36647_10_gram329_run8_eq : (box36647_10_gram329_run0.bind (run row36647Orientation.signs 8 0xa0989085a065a0845084985480549062605240525042a96150414085805461525042408185a94296927698547654925481542154a961804185a974966152a9614051429698547654925421546152502185a981a97496429692542154a961425121a942966194)) = box36647_10_gram329_run8 := by decide +kernel

private def box36647_10_gram329_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram329_run8.bind (run row36647Orientation.signs 8 0xa0989085a065a0845084985480549062605240525042a96150414085805461525042408185a94296927698547654925481542154a961804185a974966152a9614051429698547654925421546152502185a981a97496))).map Grid.toRows)
private def box36647_10_gram329_run16 : Option (Grid 11) := box36647_10_gram329_run16Rows.map Grid.ofRows
private theorem box36647_10_gram329_run16_eq : (box36647_10_gram329_run8.bind (run row36647Orientation.signs 8 0xa0989085a065a0845084985480549062605240525042a96150414085805461525042408185a94296927698547654925481542154a961804185a974966152a9614051429698547654925421546152502185a981a97496)) = box36647_10_gram329_run16 := by decide +kernel

private def box36647_10_gram329_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram329_run16.bind (run row36647Orientation.signs 8 0xa0989085a065a0845084985480549062605240525042a96150414085805461525042408185a94296927698547654925481542154a961804185a974966152a961405142969854))).map Grid.toRows)
private def box36647_10_gram329_run24 : Option (Grid 11) := box36647_10_gram329_run24Rows.map Grid.ofRows
private theorem box36647_10_gram329_run24_eq : (box36647_10_gram329_run16.bind (run row36647Orientation.signs 8 0xa0989085a065a0845084985480549062605240525042a96150414085805461525042408185a94296927698547654925481542154a961804185a974966152a961405142969854)) = box36647_10_gram329_run24 := by decide +kernel

private def box36647_10_gram329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram329_run24.bind (run row36647Orientation.signs 8 0xa0989085a065a0845084985480549062605240525042a96150414085805461525042408185a94296927698547654925481542154a961))).map Grid.toRows)
private def box36647_10_gram329_run32 : Option (Grid 11) := box36647_10_gram329_run32Rows.map Grid.ofRows
private theorem box36647_10_gram329_run32_eq : (box36647_10_gram329_run24.bind (run row36647Orientation.signs 8 0xa0989085a065a0845084985480549062605240525042a96150414085805461525042408185a94296927698547654925481542154a961)) = box36647_10_gram329_run32 := by decide +kernel

private def box36647_10_gram329_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram329_run32.bind (run row36647Orientation.signs 8 0xa0989085a065a0845084985480549062605240525042a96150414085805461525042408185a9))).map Grid.toRows)
private def box36647_10_gram329_run40 : Option (Grid 11) := box36647_10_gram329_run40Rows.map Grid.ofRows
private theorem box36647_10_gram329_run40_eq : (box36647_10_gram329_run32.bind (run row36647Orientation.signs 8 0xa0989085a065a0845084985480549062605240525042a96150414085805461525042408185a9)) = box36647_10_gram329_run40 := by decide +kernel

private def box36647_10_gram329_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram329_run40.bind (run row36647Orientation.signs 8 0xa0989085a065a0845084985480549062605240525042))).map Grid.toRows)
private def box36647_10_gram329_run48 : Option (Grid 11) := box36647_10_gram329_run48Rows.map Grid.ofRows
private theorem box36647_10_gram329_run48_eq : (box36647_10_gram329_run40.bind (run row36647Orientation.signs 8 0xa0989085a065a0845084985480549062605240525042)) = box36647_10_gram329_run48 := by decide +kernel

private def box36647_10_gram329_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram329_run48.bind (run row36647Orientation.signs 3 0xa0989085a065))).map Grid.toRows)
private def box36647_10_gram329_run56 : Option (Grid 11) := box36647_10_gram329_run56Rows.map Grid.ofRows
private theorem box36647_10_gram329_run56_eq : (box36647_10_gram329_run48.bind (run row36647Orientation.signs 3 0xa0989085a065)) = box36647_10_gram329_run56 := by decide +kernel

private theorem box36647_10_gram329_run : box36647_10_gram328_left.bind (run row36647Orientation.signs 59 0xa0989085a065a0845084985480549062605240525042a96150414085805461525042408185a94296927698547654925481542154a961804185a974966152a9614051429698547654925421546152502185a981a97496429692542154a961425121a94296619492549154a96142969864956492546154) = box36647_10_gram329_run56 :=
  run_from_eq row36647Orientation.signs 8 51 0xa0989085a065a0845084985480549062605240525042a96150414085805461525042408185a94296927698547654925481542154a961804185a974966152a9614051429698547654925421546152502185a981a97496429692542154a961425121a94296619492549154a96142969864956492546154 box36647_10_gram329_run0_eq (run_from_eq row36647Orientation.signs 8 43 0xa0989085a065a0845084985480549062605240525042a96150414085805461525042408185a94296927698547654925481542154a961804185a974966152a9614051429698547654925421546152502185a981a97496429692542154a961425121a942966194 box36647_10_gram329_run8_eq (run_from_eq row36647Orientation.signs 8 35 0xa0989085a065a0845084985480549062605240525042a96150414085805461525042408185a94296927698547654925481542154a961804185a974966152a9614051429698547654925421546152502185a981a97496 box36647_10_gram329_run16_eq (run_from_eq row36647Orientation.signs 8 27 0xa0989085a065a0845084985480549062605240525042a96150414085805461525042408185a94296927698547654925481542154a961804185a974966152a961405142969854 box36647_10_gram329_run24_eq (run_from_eq row36647Orientation.signs 8 19 0xa0989085a065a0845084985480549062605240525042a96150414085805461525042408185a94296927698547654925481542154a961 box36647_10_gram329_run32_eq (run_from_eq row36647Orientation.signs 8 11 0xa0989085a065a0845084985480549062605240525042a96150414085805461525042408185a9 box36647_10_gram329_run40_eq (run_from_eq row36647Orientation.signs 8 3 0xa0989085a065a0845084985480549062605240525042 box36647_10_gram329_run48_eq (box36647_10_gram329_run56_eq)))))))

def box36647_10_gram329 : Tree 11 := .close 59 0xa0989085a065a0845084985480549062605240525042a96150414085805461525042408185a94296927698547654925481542154a961804185a974966152a9614051429698547654925421546152502185a981a97496429692542154a961425121a94296619492549154a96142969864956492546154
private theorem box36647_10_gram329_checked : box36647_10_gram329.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram328_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram329_run (by decide +kernel)

private def box36647_10_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram328_right.bind (run row36647Orientation.signs 8 0x508440525042504185a942964085985492544081804150218154215485a9429698549254a9614051502185a981a94296985492546152a96121546152425185a921a942969254a961425121a94296619492549154a9616194986495646154))).map Grid.toRows)
private def box36647_10_gram330_run0 : Option (Grid 11) := box36647_10_gram330_run0Rows.map Grid.ofRows
private theorem box36647_10_gram330_run0_eq : (box36647_10_gram328_right.bind (run row36647Orientation.signs 8 0x508440525042504185a942964085985492544081804150218154215485a9429698549254a9614051502185a981a94296985492546152a96121546152425185a921a942969254a961425121a94296619492549154a9616194986495646154)) = box36647_10_gram330_run0 := by decide +kernel

private def box36647_10_gram330_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram330_run0.bind (run row36647Orientation.signs 8 0x508440525042504185a942964085985492544081804150218154215485a9429698549254a9614051502185a981a94296985492546152a96121546152425185a921a942969254a961425121a94296))).map Grid.toRows)
private def box36647_10_gram330_run8 : Option (Grid 11) := box36647_10_gram330_run8Rows.map Grid.ofRows
private theorem box36647_10_gram330_run8_eq : (box36647_10_gram330_run0.bind (run row36647Orientation.signs 8 0x508440525042504185a942964085985492544081804150218154215485a9429698549254a9614051502185a981a94296985492546152a96121546152425185a921a942969254a961425121a94296)) = box36647_10_gram330_run8 := by decide +kernel

private def box36647_10_gram330_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram330_run8.bind (run row36647Orientation.signs 8 0x508440525042504185a942964085985492544081804150218154215485a9429698549254a9614051502185a981a94296985492546152a961215461524251))).map Grid.toRows)
private def box36647_10_gram330_run16 : Option (Grid 11) := box36647_10_gram330_run16Rows.map Grid.ofRows
private theorem box36647_10_gram330_run16_eq : (box36647_10_gram330_run8.bind (run row36647Orientation.signs 8 0x508440525042504185a942964085985492544081804150218154215485a9429698549254a9614051502185a981a94296985492546152a961215461524251)) = box36647_10_gram330_run16 := by decide +kernel

private def box36647_10_gram330_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram330_run16.bind (run row36647Orientation.signs 8 0x508440525042504185a942964085985492544081804150218154215485a9429698549254a9614051502185a981a9))).map Grid.toRows)
private def box36647_10_gram330_run24 : Option (Grid 11) := box36647_10_gram330_run24Rows.map Grid.ofRows
private theorem box36647_10_gram330_run24_eq : (box36647_10_gram330_run16.bind (run row36647Orientation.signs 8 0x508440525042504185a942964085985492544081804150218154215485a9429698549254a9614051502185a981a9)) = box36647_10_gram330_run24 := by decide +kernel

private def box36647_10_gram330_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram330_run24.bind (run row36647Orientation.signs 8 0x508440525042504185a942964085985492544081804150218154215485a9))).map Grid.toRows)
private def box36647_10_gram330_run32 : Option (Grid 11) := box36647_10_gram330_run32Rows.map Grid.ofRows
private theorem box36647_10_gram330_run32_eq : (box36647_10_gram330_run24.bind (run row36647Orientation.signs 8 0x508440525042504185a942964085985492544081804150218154215485a9)) = box36647_10_gram330_run32 := by decide +kernel

private def box36647_10_gram330_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram330_run32.bind (run row36647Orientation.signs 7 0x508440525042504185a942964085))).map Grid.toRows)
private def box36647_10_gram330_run40 : Option (Grid 11) := box36647_10_gram330_run40Rows.map Grid.ofRows
private theorem box36647_10_gram330_run40_eq : (box36647_10_gram330_run32.bind (run row36647Orientation.signs 7 0x508440525042504185a942964085)) = box36647_10_gram330_run40 := by decide +kernel

private theorem box36647_10_gram330_run : box36647_10_gram328_right.bind (run row36647Orientation.signs 47 0x508440525042504185a942964085985492544081804150218154215485a9429698549254a9614051502185a981a94296985492546152a96121546152425185a921a942969254a961425121a94296619492549154a9616194986495646154) = box36647_10_gram330_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x508440525042504185a942964085985492544081804150218154215485a9429698549254a9614051502185a981a94296985492546152a96121546152425185a921a942969254a961425121a94296619492549154a9616194986495646154 box36647_10_gram330_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x508440525042504185a942964085985492544081804150218154215485a9429698549254a9614051502185a981a94296985492546152a96121546152425185a921a942969254a961425121a94296 box36647_10_gram330_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x508440525042504185a942964085985492544081804150218154215485a9429698549254a9614051502185a981a94296985492546152a961215461524251 box36647_10_gram330_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x508440525042504185a942964085985492544081804150218154215485a9429698549254a9614051502185a981a9 box36647_10_gram330_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x508440525042504185a942964085985492544081804150218154215485a9 box36647_10_gram330_run32_eq (box36647_10_gram330_run40_eq)))))

def box36647_10_gram330 : Tree 11 := .close 47 0x508440525042504185a942964085985492544081804150218154215485a9429698549254a9614051502185a981a94296985492546152a96121546152425185a921a942969254a961425121a94296619492549154a9616194986495646154
private theorem box36647_10_gram330_checked : box36647_10_gram330.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram328_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram330_run (by decide +kernel)

def box36647_10_gram328 : Tree 11 := .split 16 0x4296925442969254429692544296925442969254429692a16194915495644251 4 6 (-186420925855644) box36647_10_gram329 box36647_10_gram330
private theorem box36647_10_gram328_checked : box36647_10_gram328.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram318_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram328_run box36647_10_gram328_left_eq box36647_10_gram328_right_eq box36647_10_gram329_checked box36647_10_gram330_checked

def box36647_10_gram318 : Tree 11 := .split 5 0xa96485a682a6a4968694 4 5 (36117040247763) box36647_10_gram319 box36647_10_gram328
private theorem box36647_10_gram318_checked : box36647_10_gram318.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram317_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram318_run box36647_10_gram318_left_eq box36647_10_gram318_right_eq box36647_10_gram319_checked box36647_10_gram328_checked

private theorem box36647_10_gram331_run : box36647_10_gram317_right.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram317_right :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram317_right

private def box36647_10_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram317_right 0 0 4 5 (36117040247763) false).map Grid.toRows)
private def box36647_10_gram331_left : Option (Grid 11) := box36647_10_gram331_leftRows.map Grid.ofRows
private theorem box36647_10_gram331_left_eq : splitChild? row36647Orientation.signs box36647_10_gram317_right 0 0 4 5 (36117040247763) false = box36647_10_gram331_left := by decide +kernel

private def box36647_10_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram317_right 0 0 4 5 (36117040247763) true).map Grid.toRows)
private def box36647_10_gram331_right : Option (Grid 11) := box36647_10_gram331_rightRows.map Grid.ofRows
private theorem box36647_10_gram331_right_eq : splitChild? row36647Orientation.signs box36647_10_gram317_right 0 0 4 5 (36117040247763) true = box36647_10_gram331_right := by decide +kernel

private def box36647_10_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram331_left.bind (run row36647Orientation.signs 3 0x915461529564))).map Grid.toRows)
private def box36647_10_gram332_run0 : Option (Grid 11) := box36647_10_gram332_run0Rows.map Grid.ofRows
private theorem box36647_10_gram332_run0_eq : (box36647_10_gram331_left.bind (run row36647Orientation.signs 3 0x915461529564)) = box36647_10_gram332_run0 := by decide +kernel

private theorem box36647_10_gram332_run : box36647_10_gram331_left.bind (run row36647Orientation.signs 3 0x915461529564) = box36647_10_gram332_run0 :=
  box36647_10_gram332_run0_eq

private def box36647_10_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram332_run0 0 0 4 6 (-161370278254331) false).map Grid.toRows)
private def box36647_10_gram332_left : Option (Grid 11) := box36647_10_gram332_leftRows.map Grid.ofRows
private theorem box36647_10_gram332_left_eq : splitChild? row36647Orientation.signs box36647_10_gram332_run0 0 0 4 6 (-161370278254331) false = box36647_10_gram332_left := by decide +kernel

private def box36647_10_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram332_run0 0 0 4 6 (-161370278254331) true).map Grid.toRows)
private def box36647_10_gram332_right : Option (Grid 11) := box36647_10_gram332_rightRows.map Grid.ofRows
private theorem box36647_10_gram332_right_eq : splitChild? row36647Orientation.signs box36647_10_gram332_run0 0 0 4 6 (-161370278254331) true = box36647_10_gram332_right := by decide +kernel

private def box36647_10_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram332_left.bind (run row36647Orientation.signs 8 0x85a931203210804181a9a96140515021312061529254215485424251429621659254425182a921a64265a964615221a64296a46561949864925491546152425182a642a621a6a496869461949564))).map Grid.toRows)
private def box36647_10_gram333_run0 : Option (Grid 11) := box36647_10_gram333_run0Rows.map Grid.ofRows
private theorem box36647_10_gram333_run0_eq : (box36647_10_gram332_left.bind (run row36647Orientation.signs 8 0x85a931203210804181a9a96140515021312061529254215485424251429621659254425182a921a64265a964615221a64296a46561949864925491546152425182a642a621a6a496869461949564)) = box36647_10_gram333_run0 := by decide +kernel

private def box36647_10_gram333_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram333_run0.bind (run row36647Orientation.signs 8 0x85a931203210804181a9a96140515021312061529254215485424251429621659254425182a921a64265a964615221a64296a46561949864925491546152))).map Grid.toRows)
private def box36647_10_gram333_run8 : Option (Grid 11) := box36647_10_gram333_run8Rows.map Grid.ofRows
private theorem box36647_10_gram333_run8_eq : (box36647_10_gram333_run0.bind (run row36647Orientation.signs 8 0x85a931203210804181a9a96140515021312061529254215485424251429621659254425182a921a64265a964615221a64296a46561949864925491546152)) = box36647_10_gram333_run8 := by decide +kernel

private def box36647_10_gram333_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram333_run8.bind (run row36647Orientation.signs 8 0x85a931203210804181a9a96140515021312061529254215485424251429621659254425182a921a64265a9646152))).map Grid.toRows)
private def box36647_10_gram333_run16 : Option (Grid 11) := box36647_10_gram333_run16Rows.map Grid.ofRows
private theorem box36647_10_gram333_run16_eq : (box36647_10_gram333_run8.bind (run row36647Orientation.signs 8 0x85a931203210804181a9a96140515021312061529254215485424251429621659254425182a921a64265a9646152)) = box36647_10_gram333_run16 := by decide +kernel

private def box36647_10_gram333_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram333_run16.bind (run row36647Orientation.signs 8 0x85a931203210804181a9a961405150213120615292542154854242514296))).map Grid.toRows)
private def box36647_10_gram333_run24 : Option (Grid 11) := box36647_10_gram333_run24Rows.map Grid.ofRows
private theorem box36647_10_gram333_run24_eq : (box36647_10_gram333_run16.bind (run row36647Orientation.signs 8 0x85a931203210804181a9a961405150213120615292542154854242514296)) = box36647_10_gram333_run24 := by decide +kernel

private def box36647_10_gram333_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram333_run24.bind (run row36647Orientation.signs 7 0x85a931203210804181a9a9614051))).map Grid.toRows)
private def box36647_10_gram333_run32 : Option (Grid 11) := box36647_10_gram333_run32Rows.map Grid.ofRows
private theorem box36647_10_gram333_run32_eq : (box36647_10_gram333_run24.bind (run row36647Orientation.signs 7 0x85a931203210804181a9a9614051)) = box36647_10_gram333_run32 := by decide +kernel

private theorem box36647_10_gram333_run : box36647_10_gram332_left.bind (run row36647Orientation.signs 39 0x85a931203210804181a9a96140515021312061529254215485424251429621659254425182a921a64265a964615221a64296a46561949864925491546152425182a642a621a6a496869461949564) = box36647_10_gram333_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x85a931203210804181a9a96140515021312061529254215485424251429621659254425182a921a64265a964615221a64296a46561949864925491546152425182a642a621a6a496869461949564 box36647_10_gram333_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x85a931203210804181a9a96140515021312061529254215485424251429621659254425182a921a64265a964615221a64296a46561949864925491546152 box36647_10_gram333_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x85a931203210804181a9a96140515021312061529254215485424251429621659254425182a921a64265a9646152 box36647_10_gram333_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x85a931203210804181a9a961405150213120615292542154854242514296 box36647_10_gram333_run24_eq (box36647_10_gram333_run32_eq))))

private def box36647_10_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram333_run32 0 0 5 6 (161370278254329) false).map Grid.toRows)
private def box36647_10_gram333_left : Option (Grid 11) := box36647_10_gram333_leftRows.map Grid.ofRows
private theorem box36647_10_gram333_left_eq : splitChild? row36647Orientation.signs box36647_10_gram333_run32 0 0 5 6 (161370278254329) false = box36647_10_gram333_left := by decide +kernel

private def box36647_10_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram333_run32 0 0 5 6 (161370278254329) true).map Grid.toRows)
private def box36647_10_gram333_right : Option (Grid 11) := box36647_10_gram333_rightRows.map Grid.ofRows
private theorem box36647_10_gram333_right_eq : splitChild? row36647Orientation.signs box36647_10_gram333_run32 0 0 5 6 (161370278254329) true = box36647_10_gram333_right := by decide +kernel

private def box36647_10_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram333_left.bind (run row36647Orientation.signs 8 0x421040a8806586a486942154a462a45264526052a461a06150616021502185a9a465a2654265a16521659564985461546452615260525061))).map Grid.toRows)
private def box36647_10_gram334_run0 : Option (Grid 11) := box36647_10_gram334_run0Rows.map Grid.ofRows
private theorem box36647_10_gram334_run0_eq : (box36647_10_gram333_left.bind (run row36647Orientation.signs 8 0x421040a8806586a486942154a462a45264526052a461a06150616021502185a9a465a2654265a16521659564985461546452615260525061)) = box36647_10_gram334_run0 := by decide +kernel

private def box36647_10_gram334_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram334_run0.bind (run row36647Orientation.signs 8 0x421040a8806586a486942154a462a45264526052a461a06150616021502185a9a465a2654265a165))).map Grid.toRows)
private def box36647_10_gram334_run8 : Option (Grid 11) := box36647_10_gram334_run8Rows.map Grid.ofRows
private theorem box36647_10_gram334_run8_eq : (box36647_10_gram334_run0.bind (run row36647Orientation.signs 8 0x421040a8806586a486942154a462a45264526052a461a06150616021502185a9a465a2654265a165)) = box36647_10_gram334_run8 := by decide +kernel

private def box36647_10_gram334_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram334_run8.bind (run row36647Orientation.signs 8 0x421040a8806586a486942154a462a45264526052a461a061))).map Grid.toRows)
private def box36647_10_gram334_run16 : Option (Grid 11) := box36647_10_gram334_run16Rows.map Grid.ofRows
private theorem box36647_10_gram334_run16_eq : (box36647_10_gram334_run8.bind (run row36647Orientation.signs 8 0x421040a8806586a486942154a462a45264526052a461a061)) = box36647_10_gram334_run16 := by decide +kernel

private def box36647_10_gram334_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram334_run16.bind (run row36647Orientation.signs 4 0x421040a8806586a4))).map Grid.toRows)
private def box36647_10_gram334_run24 : Option (Grid 11) := box36647_10_gram334_run24Rows.map Grid.ofRows
private theorem box36647_10_gram334_run24_eq : (box36647_10_gram334_run16.bind (run row36647Orientation.signs 4 0x421040a8806586a4)) = box36647_10_gram334_run24 := by decide +kernel

private theorem box36647_10_gram334_run : box36647_10_gram333_left.bind (run row36647Orientation.signs 28 0x421040a8806586a486942154a462a45264526052a461a06150616021502185a9a465a2654265a16521659564985461546452615260525061) = box36647_10_gram334_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x421040a8806586a486942154a462a45264526052a461a06150616021502185a9a465a2654265a16521659564985461546452615260525061 box36647_10_gram334_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x421040a8806586a486942154a462a45264526052a461a06150616021502185a9a465a2654265a165 box36647_10_gram334_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x421040a8806586a486942154a462a45264526052a461a061 box36647_10_gram334_run16_eq (box36647_10_gram334_run24_eq)))

def box36647_10_gram334 : Tree 11 := .close 28 0x421040a8806586a486942154a462a45264526052a461a06150616021502185a9a465a2654265a16521659564985461546452615260525061
private theorem box36647_10_gram334_checked : box36647_10_gram334.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram333_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram334_run (by decide +kernel)

private def box36647_10_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram333_right.bind (run row36647Orientation.signs 8 0x60a550848054a0836052a342504240815061405150218120821085a982a981a943a8927676a561949854915421548054a752a452a961a3213120321085a9a465a26542656194956498549154956231203210))).map Grid.toRows)
private def box36647_10_gram335_run0 : Option (Grid 11) := box36647_10_gram335_run0Rows.map Grid.ofRows
private theorem box36647_10_gram335_run0_eq : (box36647_10_gram333_right.bind (run row36647Orientation.signs 8 0x60a550848054a0836052a342504240815061405150218120821085a982a981a943a8927676a561949854915421548054a752a452a961a3213120321085a9a465a26542656194956498549154956231203210)) = box36647_10_gram335_run0 := by decide +kernel

private def box36647_10_gram335_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram335_run0.bind (run row36647Orientation.signs 8 0x60a550848054a0836052a342504240815061405150218120821085a982a981a943a8927676a561949854915421548054a752a452a961a3213120321085a9a465a265))).map Grid.toRows)
private def box36647_10_gram335_run8 : Option (Grid 11) := box36647_10_gram335_run8Rows.map Grid.ofRows
private theorem box36647_10_gram335_run8_eq : (box36647_10_gram335_run0.bind (run row36647Orientation.signs 8 0x60a550848054a0836052a342504240815061405150218120821085a982a981a943a8927676a561949854915421548054a752a452a961a3213120321085a9a465a265)) = box36647_10_gram335_run8 := by decide +kernel

private def box36647_10_gram335_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram335_run8.bind (run row36647Orientation.signs 8 0x60a550848054a0836052a342504240815061405150218120821085a982a981a943a8927676a561949854915421548054a752))).map Grid.toRows)
private def box36647_10_gram335_run16 : Option (Grid 11) := box36647_10_gram335_run16Rows.map Grid.ofRows
private theorem box36647_10_gram335_run16_eq : (box36647_10_gram335_run8.bind (run row36647Orientation.signs 8 0x60a550848054a0836052a342504240815061405150218120821085a982a981a943a8927676a561949854915421548054a752)) = box36647_10_gram335_run16 := by decide +kernel

private def box36647_10_gram335_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram335_run16.bind (run row36647Orientation.signs 8 0x60a550848054a0836052a342504240815061405150218120821085a982a981a943a8))).map Grid.toRows)
private def box36647_10_gram335_run24 : Option (Grid 11) := box36647_10_gram335_run24Rows.map Grid.ofRows
private theorem box36647_10_gram335_run24_eq : (box36647_10_gram335_run16.bind (run row36647Orientation.signs 8 0x60a550848054a0836052a342504240815061405150218120821085a982a981a943a8)) = box36647_10_gram335_run24 := by decide +kernel

private def box36647_10_gram335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram335_run24.bind (run row36647Orientation.signs 8 0x60a550848054a0836052a342504240815061))).map Grid.toRows)
private def box36647_10_gram335_run32 : Option (Grid 11) := box36647_10_gram335_run32Rows.map Grid.ofRows
private theorem box36647_10_gram335_run32_eq : (box36647_10_gram335_run24.bind (run row36647Orientation.signs 8 0x60a550848054a0836052a342504240815061)) = box36647_10_gram335_run32 := by decide +kernel

private def box36647_10_gram335_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram335_run32.bind (run row36647Orientation.signs 1 0x60a5))).map Grid.toRows)
private def box36647_10_gram335_run40 : Option (Grid 11) := box36647_10_gram335_run40Rows.map Grid.ofRows
private theorem box36647_10_gram335_run40_eq : (box36647_10_gram335_run32.bind (run row36647Orientation.signs 1 0x60a5)) = box36647_10_gram335_run40 := by decide +kernel

private theorem box36647_10_gram335_run : box36647_10_gram333_right.bind (run row36647Orientation.signs 41 0x60a550848054a0836052a342504240815061405150218120821085a982a981a943a8927676a561949854915421548054a752a452a961a3213120321085a9a465a26542656194956498549154956231203210) = box36647_10_gram335_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x60a550848054a0836052a342504240815061405150218120821085a982a981a943a8927676a561949854915421548054a752a452a961a3213120321085a9a465a26542656194956498549154956231203210 box36647_10_gram335_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x60a550848054a0836052a342504240815061405150218120821085a982a981a943a8927676a561949854915421548054a752a452a961a3213120321085a9a465a265 box36647_10_gram335_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x60a550848054a0836052a342504240815061405150218120821085a982a981a943a8927676a561949854915421548054a752 box36647_10_gram335_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x60a550848054a0836052a342504240815061405150218120821085a982a981a943a8 box36647_10_gram335_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x60a550848054a0836052a342504240815061 box36647_10_gram335_run32_eq (box36647_10_gram335_run40_eq)))))

def box36647_10_gram335 : Tree 11 := .close 41 0x60a550848054a0836052a342504240815061405150218120821085a982a981a943a8927676a561949854915421548054a752a452a961a3213120321085a9a465a26542656194956498549154956231203210
private theorem box36647_10_gram335_checked : box36647_10_gram335.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram333_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram335_run (by decide +kernel)

def box36647_10_gram333 : Tree 11 := .split 39 0x85a931203210804181a9a96140515021312061529254215485424251429621659254425182a921a64265a964615221a64296a46561949864925491546152425182a642a621a6a496869461949564 5 6 (161370278254329) box36647_10_gram334 box36647_10_gram335
private theorem box36647_10_gram333_checked : box36647_10_gram333.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram332_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram333_run box36647_10_gram333_left_eq box36647_10_gram333_right_eq box36647_10_gram334_checked box36647_10_gram335_checked

private def box36647_10_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram332_right.bind (run row36647Orientation.signs 7 0x52646542425142a621a6a4656194))).map Grid.toRows)
private def box36647_10_gram336_run0 : Option (Grid 11) := box36647_10_gram336_run0Rows.map Grid.ofRows
private theorem box36647_10_gram336_run0_eq : (box36647_10_gram332_right.bind (run row36647Orientation.signs 7 0x52646542425142a621a6a4656194)) = box36647_10_gram336_run0 := by decide +kernel

private theorem box36647_10_gram336_run : box36647_10_gram332_right.bind (run row36647Orientation.signs 7 0x52646542425142a621a6a4656194) = box36647_10_gram336_run0 :=
  box36647_10_gram336_run0_eq

def box36647_10_gram336 : Tree 11 := .close 7 0x52646542425142a621a6a4656194
private theorem box36647_10_gram336_checked : box36647_10_gram336.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram332_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram336_run (by decide +kernel)

def box36647_10_gram332 : Tree 11 := .split 3 0x915461529564 4 6 (-161370278254331) box36647_10_gram333 box36647_10_gram336
private theorem box36647_10_gram332_checked : box36647_10_gram332.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram331_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram332_run box36647_10_gram332_left_eq box36647_10_gram332_right_eq box36647_10_gram333_checked box36647_10_gram336_checked

private def box36647_10_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram331_right.bind (run row36647Orientation.signs 3 0x615291549564))).map Grid.toRows)
private def box36647_10_gram337_run0 : Option (Grid 11) := box36647_10_gram337_run0Rows.map Grid.ofRows
private theorem box36647_10_gram337_run0_eq : (box36647_10_gram331_right.bind (run row36647Orientation.signs 3 0x615291549564)) = box36647_10_gram337_run0 := by decide +kernel

private theorem box36647_10_gram337_run : box36647_10_gram331_right.bind (run row36647Orientation.signs 3 0x615291549564) = box36647_10_gram337_run0 :=
  box36647_10_gram337_run0_eq

private def box36647_10_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram337_run0 0 0 4 6 (-161370278254331) false).map Grid.toRows)
private def box36647_10_gram337_left : Option (Grid 11) := box36647_10_gram337_leftRows.map Grid.ofRows
private theorem box36647_10_gram337_left_eq : splitChild? row36647Orientation.signs box36647_10_gram337_run0 0 0 4 6 (-161370278254331) false = box36647_10_gram337_left := by decide +kernel

private def box36647_10_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram337_run0 0 0 4 6 (-161370278254331) true).map Grid.toRows)
private def box36647_10_gram337_right : Option (Grid 11) := box36647_10_gram337_rightRows.map Grid.ofRows
private theorem box36647_10_gram337_right_eq : splitChild? row36647Orientation.signs box36647_10_gram337_run0 0 0 4 6 (-161370278254331) true = box36647_10_gram337_right := by decide +kernel

private def box36647_10_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram337_left.bind (run row36647Orientation.signs 8 0x804140218120821082a94296a265926498542154805495624052654240518041502185a981a94296926498542154a9614051502185a942969254215461528542a961425182a921a94296615292a1a96121a66194a9649864915482a69564))).map Grid.toRows)
private def box36647_10_gram338_run0 : Option (Grid 11) := box36647_10_gram338_run0Rows.map Grid.ofRows
private theorem box36647_10_gram338_run0_eq : (box36647_10_gram337_left.bind (run row36647Orientation.signs 8 0x804140218120821082a94296a265926498542154805495624052654240518041502185a981a94296926498542154a9614051502185a942969254215461528542a961425182a921a94296615292a1a96121a66194a9649864915482a69564)) = box36647_10_gram338_run0 := by decide +kernel

private def box36647_10_gram338_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram338_run0.bind (run row36647Orientation.signs 8 0x804140218120821082a94296a265926498542154805495624052654240518041502185a981a94296926498542154a9614051502185a942969254215461528542a961425182a921a94296615292a1))).map Grid.toRows)
private def box36647_10_gram338_run8 : Option (Grid 11) := box36647_10_gram338_run8Rows.map Grid.ofRows
private theorem box36647_10_gram338_run8_eq : (box36647_10_gram338_run0.bind (run row36647Orientation.signs 8 0x804140218120821082a94296a265926498542154805495624052654240518041502185a981a94296926498542154a9614051502185a942969254215461528542a961425182a921a94296615292a1)) = box36647_10_gram338_run8 := by decide +kernel

private def box36647_10_gram338_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram338_run8.bind (run row36647Orientation.signs 8 0x804140218120821082a94296a265926498542154805495624052654240518041502185a981a94296926498542154a9614051502185a94296925421546152))).map Grid.toRows)
private def box36647_10_gram338_run16 : Option (Grid 11) := box36647_10_gram338_run16Rows.map Grid.ofRows
private theorem box36647_10_gram338_run16_eq : (box36647_10_gram338_run8.bind (run row36647Orientation.signs 8 0x804140218120821082a94296a265926498542154805495624052654240518041502185a981a94296926498542154a9614051502185a94296925421546152)) = box36647_10_gram338_run16 := by decide +kernel

private def box36647_10_gram338_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram338_run16.bind (run row36647Orientation.signs 8 0x804140218120821082a94296a265926498542154805495624052654240518041502185a981a94296926498542154))).map Grid.toRows)
private def box36647_10_gram338_run24 : Option (Grid 11) := box36647_10_gram338_run24Rows.map Grid.ofRows
private theorem box36647_10_gram338_run24_eq : (box36647_10_gram338_run16.bind (run row36647Orientation.signs 8 0x804140218120821082a94296a265926498542154805495624052654240518041502185a981a94296926498542154)) = box36647_10_gram338_run24 := by decide +kernel

private def box36647_10_gram338_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram338_run24.bind (run row36647Orientation.signs 8 0x804140218120821082a94296a26592649854215480549562405265424051))).map Grid.toRows)
private def box36647_10_gram338_run32 : Option (Grid 11) := box36647_10_gram338_run32Rows.map Grid.ofRows
private theorem box36647_10_gram338_run32_eq : (box36647_10_gram338_run24.bind (run row36647Orientation.signs 8 0x804140218120821082a94296a26592649854215480549562405265424051)) = box36647_10_gram338_run32 := by decide +kernel

private def box36647_10_gram338_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram338_run32.bind (run row36647Orientation.signs 7 0x804140218120821082a94296a265))).map Grid.toRows)
private def box36647_10_gram338_run40 : Option (Grid 11) := box36647_10_gram338_run40Rows.map Grid.ofRows
private theorem box36647_10_gram338_run40_eq : (box36647_10_gram338_run32.bind (run row36647Orientation.signs 7 0x804140218120821082a94296a265)) = box36647_10_gram338_run40 := by decide +kernel

private theorem box36647_10_gram338_run : box36647_10_gram337_left.bind (run row36647Orientation.signs 47 0x804140218120821082a94296a265926498542154805495624052654240518041502185a981a94296926498542154a9614051502185a942969254215461528542a961425182a921a94296615292a1a96121a66194a9649864915482a69564) = box36647_10_gram338_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x804140218120821082a94296a265926498542154805495624052654240518041502185a981a94296926498542154a9614051502185a942969254215461528542a961425182a921a94296615292a1a96121a66194a9649864915482a69564 box36647_10_gram338_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x804140218120821082a94296a265926498542154805495624052654240518041502185a981a94296926498542154a9614051502185a942969254215461528542a961425182a921a94296615292a1 box36647_10_gram338_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x804140218120821082a94296a265926498542154805495624052654240518041502185a981a94296926498542154a9614051502185a94296925421546152 box36647_10_gram338_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x804140218120821082a94296a265926498542154805495624052654240518041502185a981a94296926498542154 box36647_10_gram338_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x804140218120821082a94296a26592649854215480549562405265424051 box36647_10_gram338_run32_eq (box36647_10_gram338_run40_eq)))))

def box36647_10_gram338 : Tree 11 := .close 47 0x804140218120821082a94296a265926498542154805495624052654240518041502185a981a94296926498542154a9614051502185a942969254215461528542a961425182a921a94296615292a1a96121a66194a9649864915482a69564
private theorem box36647_10_gram338_checked : box36647_10_gram338.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram337_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram338_run (by decide +kernel)

private def box36647_10_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram337_right.bind (run row36647Orientation.signs 8 0x65424251426521656194915442a621a6a46561949564))).map Grid.toRows)
private def box36647_10_gram339_run0 : Option (Grid 11) := box36647_10_gram339_run0Rows.map Grid.ofRows
private theorem box36647_10_gram339_run0_eq : (box36647_10_gram337_right.bind (run row36647Orientation.signs 8 0x65424251426521656194915442a621a6a46561949564)) = box36647_10_gram339_run0 := by decide +kernel

private def box36647_10_gram339_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram339_run0.bind (run row36647Orientation.signs 3 0x654242514265))).map Grid.toRows)
private def box36647_10_gram339_run8 : Option (Grid 11) := box36647_10_gram339_run8Rows.map Grid.ofRows
private theorem box36647_10_gram339_run8_eq : (box36647_10_gram339_run0.bind (run row36647Orientation.signs 3 0x654242514265)) = box36647_10_gram339_run8 := by decide +kernel

private theorem box36647_10_gram339_run : box36647_10_gram337_right.bind (run row36647Orientation.signs 11 0x65424251426521656194915442a621a6a46561949564) = box36647_10_gram339_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x65424251426521656194915442a621a6a46561949564 box36647_10_gram339_run0_eq (box36647_10_gram339_run8_eq)

def box36647_10_gram339 : Tree 11 := .close 11 0x65424251426521656194915442a621a6a46561949564
private theorem box36647_10_gram339_checked : box36647_10_gram339.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram337_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram339_run (by decide +kernel)

def box36647_10_gram337 : Tree 11 := .split 3 0x615291549564 4 6 (-161370278254331) box36647_10_gram338 box36647_10_gram339
private theorem box36647_10_gram337_checked : box36647_10_gram337.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram331_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram337_run box36647_10_gram337_left_eq box36647_10_gram337_right_eq box36647_10_gram338_checked box36647_10_gram339_checked

def box36647_10_gram331 : Tree 11 := .split 0 0x0 4 5 (36117040247763) box36647_10_gram332 box36647_10_gram337
private theorem box36647_10_gram331_checked : box36647_10_gram331.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram317_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram331_run box36647_10_gram331_left_eq box36647_10_gram331_right_eq box36647_10_gram332_checked box36647_10_gram337_checked

def box36647_10_gram317 : Tree 11 := .split 0 0x0 4 6 (-173895602054987) box36647_10_gram318 box36647_10_gram331
theorem box36647_10_gram317_checked : box36647_10_gram317.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram281_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram317_run box36647_10_gram317_left_eq box36647_10_gram317_right_eq box36647_10_gram318_checked box36647_10_gram331_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
