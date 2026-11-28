module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box11.Bounds

/-! # Gram checks for row 30378 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30378_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_11_gram0_left.bind (run row30378Orientation.signs 5 0x908687a998a770839873))).map Grid.toRows)
private def box30378_11_gram1_run0 : Option (Grid 12) := box30378_11_gram1_run0Rows.map Grid.ofRows
private theorem box30378_11_gram1_run0_eq : (box30378_11_gram0_left.bind (run row30378Orientation.signs 5 0x908687a998a770839873)) = box30378_11_gram1_run0 := by decide +kernel

private theorem box30378_11_gram1_run : box30378_11_gram0_left.bind (run row30378Orientation.signs 5 0x908687a998a770839873) = box30378_11_gram1_run0 :=
  box30378_11_gram1_run0_eq

private def box30378_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_11_gram1_run0 0 0 7 8 (93238120993014) false).map Grid.toRows)
private def box30378_11_gram1_left : Option (Grid 12) := box30378_11_gram1_leftRows.map Grid.ofRows
private theorem box30378_11_gram1_left_eq : splitChild? row30378Orientation.signs box30378_11_gram1_run0 0 0 7 8 (93238120993014) false = box30378_11_gram1_left := by decide +kernel

private def box30378_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_11_gram1_run0 0 0 7 8 (93238120993014) true).map Grid.toRows)
private def box30378_11_gram1_right : Option (Grid 12) := box30378_11_gram1_rightRows.map Grid.ofRows
private theorem box30378_11_gram1_right_eq : splitChild? row30378Orientation.signs box30378_11_gram1_run0 0 0 7 8 (93238120993014) true = box30378_11_gram1_right := by decide +kernel

private def box30378_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_11_gram1_left.bind (run row30378Orientation.signs 3 0x83a9a3879873))).map Grid.toRows)
private def box30378_11_gram2_run0 : Option (Grid 12) := box30378_11_gram2_run0Rows.map Grid.ofRows
private theorem box30378_11_gram2_run0_eq : (box30378_11_gram1_left.bind (run row30378Orientation.signs 3 0x83a9a3879873)) = box30378_11_gram2_run0 := by decide +kernel

private theorem box30378_11_gram2_run : box30378_11_gram1_left.bind (run row30378Orientation.signs 3 0x83a9a3879873) = box30378_11_gram2_run0 :=
  box30378_11_gram2_run0_eq

def box30378_11_gram2 : Tree 12 := .close 3 0x83a9a3879873
private theorem box30378_11_gram2_checked : box30378_11_gram2.checkToFrom row30378Orientation.signs (fun _ => false) box30378_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box30378_11_gram2_run (by decide +kernel)

private def box30378_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_11_gram1_right.bind (run row30378Orientation.signs 3 0xa073b3a9a387))).map Grid.toRows)
private def box30378_11_gram3_run0 : Option (Grid 12) := box30378_11_gram3_run0Rows.map Grid.ofRows
private theorem box30378_11_gram3_run0_eq : (box30378_11_gram1_right.bind (run row30378Orientation.signs 3 0xa073b3a9a387)) = box30378_11_gram3_run0 := by decide +kernel

private theorem box30378_11_gram3_run : box30378_11_gram1_right.bind (run row30378Orientation.signs 3 0xa073b3a9a387) = box30378_11_gram3_run0 :=
  box30378_11_gram3_run0_eq

private def box30378_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_11_gram3_run0 0 0 7 11 (50049143073933) false).map Grid.toRows)
private def box30378_11_gram3_left : Option (Grid 12) := box30378_11_gram3_leftRows.map Grid.ofRows
private theorem box30378_11_gram3_left_eq : splitChild? row30378Orientation.signs box30378_11_gram3_run0 0 0 7 11 (50049143073933) false = box30378_11_gram3_left := by decide +kernel

private def box30378_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_11_gram3_run0 0 0 7 11 (50049143073933) true).map Grid.toRows)
private def box30378_11_gram3_right : Option (Grid 12) := box30378_11_gram3_rightRows.map Grid.ofRows
private theorem box30378_11_gram3_right_eq : splitChild? row30378Orientation.signs box30378_11_gram3_run0 0 0 7 11 (50049143073933) true = box30378_11_gram3_right := by decide +kernel

private def box30378_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_11_gram3_left.bind (run row30378Orientation.signs 5 0x92b67598a6b796b775b6))).map Grid.toRows)
private def box30378_11_gram4_run0 : Option (Grid 12) := box30378_11_gram4_run0Rows.map Grid.ofRows
private theorem box30378_11_gram4_run0_eq : (box30378_11_gram3_left.bind (run row30378Orientation.signs 5 0x92b67598a6b796b775b6)) = box30378_11_gram4_run0 := by decide +kernel

private theorem box30378_11_gram4_run : box30378_11_gram3_left.bind (run row30378Orientation.signs 5 0x92b67598a6b796b775b6) = box30378_11_gram4_run0 :=
  box30378_11_gram4_run0_eq

private def box30378_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_11_gram4_run0 0 0 7 8 (110366257208255) false).map Grid.toRows)
private def box30378_11_gram4_left : Option (Grid 12) := box30378_11_gram4_leftRows.map Grid.ofRows
private theorem box30378_11_gram4_left_eq : splitChild? row30378Orientation.signs box30378_11_gram4_run0 0 0 7 8 (110366257208255) false = box30378_11_gram4_left := by decide +kernel

private def box30378_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_11_gram4_run0 0 0 7 8 (110366257208255) true).map Grid.toRows)
private def box30378_11_gram4_right : Option (Grid 12) := box30378_11_gram4_rightRows.map Grid.ofRows
private theorem box30378_11_gram4_right_eq : splitChild? row30378Orientation.signs box30378_11_gram4_run0 0 0 7 8 (110366257208255) true = box30378_11_gram4_right := by decide +kernel

private def box30378_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_11_gram4_left.bind (run row30378Orientation.signs 32 0x80b990b898b7b097b076b78580937093987390739053759270825072506297526052923032b850b832a8709895b7a2b792b7ba87a387b08772869086a27687b582b5b275b265b093809350937063657275626052b3a9a9b796b795b765b763a7a69792867286908672b55093978375b853b898b7b3a7ba87b387a387908670869873))).map Grid.toRows)
private def box30378_11_gram5_run0 : Option (Grid 12) := box30378_11_gram5_run0Rows.map Grid.ofRows
private theorem box30378_11_gram5_run0_eq : (box30378_11_gram4_left.bind (run row30378Orientation.signs 32 0x80b990b898b7b097b076b78580937093987390739053759270825072506297526052923032b850b832a8709895b7a2b792b7ba87a387b08772869086a27687b582b5b275b265b093809350937063657275626052b3a9a9b796b795b765b763a7a69792867286908672b55093978375b853b898b7b3a7ba87b387a387908670869873)) = box30378_11_gram5_run0 := by decide +kernel

private def box30378_11_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_11_gram5_run0.bind (run row30378Orientation.signs 32 0x80b990b898b7b097b076b78580937093987390739053759270825072506297526052923032b850b832a8709895b7a2b792b7ba87a387b08772869086a27687b582b5))).map Grid.toRows)
private def box30378_11_gram5_run32 : Option (Grid 12) := box30378_11_gram5_run32Rows.map Grid.ofRows
private theorem box30378_11_gram5_run32_eq : (box30378_11_gram5_run0.bind (run row30378Orientation.signs 32 0x80b990b898b7b097b076b78580937093987390739053759270825072506297526052923032b850b832a8709895b7a2b792b7ba87a387b08772869086a27687b582b5)) = box30378_11_gram5_run32 := by decide +kernel

private def box30378_11_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_11_gram5_run32.bind (run row30378Orientation.signs 1 0x80b9))).map Grid.toRows)
private def box30378_11_gram5_run64 : Option (Grid 12) := box30378_11_gram5_run64Rows.map Grid.ofRows
private theorem box30378_11_gram5_run64_eq : (box30378_11_gram5_run32.bind (run row30378Orientation.signs 1 0x80b9)) = box30378_11_gram5_run64 := by decide +kernel

private theorem box30378_11_gram5_run : box30378_11_gram4_left.bind (run row30378Orientation.signs 65 0x80b990b898b7b097b076b78580937093987390739053759270825072506297526052923032b850b832a8709895b7a2b792b7ba87a387b08772869086a27687b582b5b275b265b093809350937063657275626052b3a9a9b796b795b765b763a7a69792867286908672b55093978375b853b898b7b3a7ba87b387a387908670869873) = box30378_11_gram5_run64 :=
  run_from_eq row30378Orientation.signs 32 33 0x80b990b898b7b097b076b78580937093987390739053759270825072506297526052923032b850b832a8709895b7a2b792b7ba87a387b08772869086a27687b582b5b275b265b093809350937063657275626052b3a9a9b796b795b765b763a7a69792867286908672b55093978375b853b898b7b3a7ba87b387a387908670869873 box30378_11_gram5_run0_eq (run_from_eq row30378Orientation.signs 32 1 0x80b990b898b7b097b076b78580937093987390739053759270825072506297526052923032b850b832a8709895b7a2b792b7ba87a387b08772869086a27687b582b5 box30378_11_gram5_run32_eq (box30378_11_gram5_run64_eq))

def box30378_11_gram5 : Tree 12 := .close 65 0x80b990b898b7b097b076b78580937093987390739053759270825072506297526052923032b850b832a8709895b7a2b792b7ba87a387b08772869086a27687b582b5b275b265b093809350937063657275626052b3a9a9b796b795b765b763a7a69792867286908672b55093978375b853b898b7b3a7ba87b387a387908670869873
private theorem box30378_11_gram5_checked : box30378_11_gram5.checkToFrom row30378Orientation.signs (fun _ => false) box30378_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box30378_11_gram5_run (by decide +kernel)

private def box30378_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_11_gram4_right.bind (run row30378Orientation.signs 9 0x509365b7a597908675b853b8b3a7b387a387))).map Grid.toRows)
private def box30378_11_gram6_run0 : Option (Grid 12) := box30378_11_gram6_run0Rows.map Grid.ofRows
private theorem box30378_11_gram6_run0_eq : (box30378_11_gram4_right.bind (run row30378Orientation.signs 9 0x509365b7a597908675b853b8b3a7b387a387)) = box30378_11_gram6_run0 := by decide +kernel

private theorem box30378_11_gram6_run : box30378_11_gram4_right.bind (run row30378Orientation.signs 9 0x509365b7a597908675b853b8b3a7b387a387) = box30378_11_gram6_run0 :=
  box30378_11_gram6_run0_eq

private def box30378_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_11_gram6_run0 0 0 7 11 (37772556739515) false).map Grid.toRows)
private def box30378_11_gram6_left : Option (Grid 12) := box30378_11_gram6_leftRows.map Grid.ofRows
private theorem box30378_11_gram6_left_eq : splitChild? row30378Orientation.signs box30378_11_gram6_run0 0 0 7 11 (37772556739515) false = box30378_11_gram6_left := by decide +kernel

private def box30378_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_11_gram6_run0 0 0 7 11 (37772556739515) true).map Grid.toRows)
private def box30378_11_gram6_right : Option (Grid 12) := box30378_11_gram6_rightRows.map Grid.ofRows
private theorem box30378_11_gram6_right_eq : splitChild? row30378Orientation.signs box30378_11_gram6_run0 0 0 7 11 (37772556739515) true = box30378_11_gram6_right := by decide +kernel

private def box30378_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_11_gram6_left.bind (run row30378Orientation.signs 32 0x709397839083987380739053507297527052923070b850b832a898b795b782b572b55093978397537592b082b280923032a898b795b7a2b792b79086b07682b572b5b2757063975375926052b280928095b765b79086b276729580935093759292809230928690868073605270b850b832a898b796b795b765b7b0873286a276b07672b5b0935093978370639853605297ba75b853b8709898b7a6b795b765b763b7b3a7ba87b387))).map Grid.toRows)
private def box30378_11_gram7_run0 : Option (Grid 12) := box30378_11_gram7_run0Rows.map Grid.ofRows
private theorem box30378_11_gram7_run0_eq : (box30378_11_gram6_left.bind (run row30378Orientation.signs 32 0x709397839083987380739053507297527052923070b850b832a898b795b782b572b55093978397537592b082b280923032a898b795b7a2b792b79086b07682b572b5b2757063975375926052b280928095b765b79086b276729580935093759292809230928690868073605270b850b832a898b796b795b765b7b0873286a276b07672b5b0935093978370639853605297ba75b853b8709898b7a6b795b765b763b7b3a7ba87b387)) = box30378_11_gram7_run0 := by decide +kernel

private def box30378_11_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_11_gram7_run0.bind (run row30378Orientation.signs 32 0x709397839083987380739053507297527052923070b850b832a898b795b782b572b55093978397537592b082b280923032a898b795b7a2b792b79086b07682b572b5b2757063975375926052b280928095b765b79086b27672958093509375929280923092869086))).map Grid.toRows)
private def box30378_11_gram7_run32 : Option (Grid 12) := box30378_11_gram7_run32Rows.map Grid.ofRows
private theorem box30378_11_gram7_run32_eq : (box30378_11_gram7_run0.bind (run row30378Orientation.signs 32 0x709397839083987380739053507297527052923070b850b832a898b795b782b572b55093978397537592b082b280923032a898b795b7a2b792b79086b07682b572b5b2757063975375926052b280928095b765b79086b27672958093509375929280923092869086)) = box30378_11_gram7_run32 := by decide +kernel

private def box30378_11_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_11_gram7_run32.bind (run row30378Orientation.signs 20 0x709397839083987380739053507297527052923070b850b832a898b795b782b572b5509397839753))).map Grid.toRows)
private def box30378_11_gram7_run64 : Option (Grid 12) := box30378_11_gram7_run64Rows.map Grid.ofRows
private theorem box30378_11_gram7_run64_eq : (box30378_11_gram7_run32.bind (run row30378Orientation.signs 20 0x709397839083987380739053507297527052923070b850b832a898b795b782b572b5509397839753)) = box30378_11_gram7_run64 := by decide +kernel

private theorem box30378_11_gram7_run : box30378_11_gram6_left.bind (run row30378Orientation.signs 84 0x709397839083987380739053507297527052923070b850b832a898b795b782b572b55093978397537592b082b280923032a898b795b7a2b792b79086b07682b572b5b2757063975375926052b280928095b765b79086b276729580935093759292809230928690868073605270b850b832a898b796b795b765b7b0873286a276b07672b5b0935093978370639853605297ba75b853b8709898b7a6b795b765b763b7b3a7ba87b387) = box30378_11_gram7_run64 :=
  run_from_eq row30378Orientation.signs 32 52 0x709397839083987380739053507297527052923070b850b832a898b795b782b572b55093978397537592b082b280923032a898b795b7a2b792b79086b07682b572b5b2757063975375926052b280928095b765b79086b276729580935093759292809230928690868073605270b850b832a898b796b795b765b7b0873286a276b07672b5b0935093978370639853605297ba75b853b8709898b7a6b795b765b763b7b3a7ba87b387 box30378_11_gram7_run0_eq (run_from_eq row30378Orientation.signs 32 20 0x709397839083987380739053507297527052923070b850b832a898b795b782b572b55093978397537592b082b280923032a898b795b7a2b792b79086b07682b572b5b2757063975375926052b280928095b765b79086b27672958093509375929280923092869086 box30378_11_gram7_run32_eq (box30378_11_gram7_run64_eq))

def box30378_11_gram7 : Tree 12 := .close 84 0x709397839083987380739053507297527052923070b850b832a898b795b782b572b55093978397537592b082b280923032a898b795b7a2b792b79086b07682b572b5b2757063975375926052b280928095b765b79086b276729580935093759292809230928690868073605270b850b832a898b796b795b765b7b0873286a276b07672b5b0935093978370639853605297ba75b853b8709898b7a6b795b765b763b7b3a7ba87b387
private theorem box30378_11_gram7_checked : box30378_11_gram7.checkToFrom row30378Orientation.signs (fun _ => false) box30378_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box30378_11_gram7_run (by decide +kernel)

private def box30378_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_11_gram6_right.bind (run row30378Orientation.signs 24 0xa051a1b0a530a096a086b093a0935093b062605265ba65a953b8a9b7a6b796b7a5b795b7b3a7ba87b38775b6b27672b5))).map Grid.toRows)
private def box30378_11_gram8_run0 : Option (Grid 12) := box30378_11_gram8_run0Rows.map Grid.ofRows
private theorem box30378_11_gram8_run0_eq : (box30378_11_gram6_right.bind (run row30378Orientation.signs 24 0xa051a1b0a530a096a086b093a0935093b062605265ba65a953b8a9b7a6b796b7a5b795b7b3a7ba87b38775b6b27672b5)) = box30378_11_gram8_run0 := by decide +kernel

private theorem box30378_11_gram8_run : box30378_11_gram6_right.bind (run row30378Orientation.signs 24 0xa051a1b0a530a096a086b093a0935093b062605265ba65a953b8a9b7a6b796b7a5b795b7b3a7ba87b38775b6b27672b5) = box30378_11_gram8_run0 :=
  box30378_11_gram8_run0_eq

def box30378_11_gram8 : Tree 12 := .close 24 0xa051a1b0a530a096a086b093a0935093b062605265ba65a953b8a9b7a6b796b7a5b795b7b3a7ba87b38775b6b27672b5
private theorem box30378_11_gram8_checked : box30378_11_gram8.checkToFrom row30378Orientation.signs (fun _ => false) box30378_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box30378_11_gram8_run (by decide +kernel)

def box30378_11_gram6 : Tree 12 := .split 9 0x509365b7a597908675b853b8b3a7b387a387 7 11 (37772556739515) box30378_11_gram7 box30378_11_gram8
private theorem box30378_11_gram6_checked : box30378_11_gram6.checkToFrom row30378Orientation.signs (fun _ => false) box30378_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box30378_11_gram6_run box30378_11_gram6_left_eq box30378_11_gram6_right_eq box30378_11_gram7_checked box30378_11_gram8_checked

def box30378_11_gram4 : Tree 12 := .split 5 0x92b67598a6b796b775b6 7 8 (110366257208255) box30378_11_gram5 box30378_11_gram6
private theorem box30378_11_gram4_checked : box30378_11_gram4.checkToFrom row30378Orientation.signs (fun _ => false) box30378_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box30378_11_gram4_run box30378_11_gram4_left_eq box30378_11_gram4_right_eq box30378_11_gram5_checked box30378_11_gram6_checked

private def box30378_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_11_gram3_right.bind (run row30378Orientation.signs 26 0x6052652065ba60a9a5b850b8a9b7a6b796b7ba97a697b0a690a6a086b076509397bab7a965a9a5b853b8a9b7a6b796b7b3a7ba97))).map Grid.toRows)
private def box30378_11_gram9_run0 : Option (Grid 12) := box30378_11_gram9_run0Rows.map Grid.ofRows
private theorem box30378_11_gram9_run0_eq : (box30378_11_gram3_right.bind (run row30378Orientation.signs 26 0x6052652065ba60a9a5b850b8a9b7a6b796b7ba97a697b0a690a6a086b076509397bab7a965a9a5b853b8a9b7a6b796b7b3a7ba97)) = box30378_11_gram9_run0 := by decide +kernel

private theorem box30378_11_gram9_run : box30378_11_gram3_right.bind (run row30378Orientation.signs 26 0x6052652065ba60a9a5b850b8a9b7a6b796b7ba97a697b0a690a6a086b076509397bab7a965a9a5b853b8a9b7a6b796b7b3a7ba97) = box30378_11_gram9_run0 :=
  box30378_11_gram9_run0_eq

def box30378_11_gram9 : Tree 12 := .close 26 0x6052652065ba60a9a5b850b8a9b7a6b796b7ba97a697b0a690a6a086b076509397bab7a965a9a5b853b8a9b7a6b796b7b3a7ba97
private theorem box30378_11_gram9_checked : box30378_11_gram9.checkToFrom row30378Orientation.signs (fun _ => false) box30378_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box30378_11_gram9_run (by decide +kernel)

def box30378_11_gram3 : Tree 12 := .split 3 0xa073b3a9a387 7 11 (50049143073933) box30378_11_gram4 box30378_11_gram9
private theorem box30378_11_gram3_checked : box30378_11_gram3.checkToFrom row30378Orientation.signs (fun _ => false) box30378_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box30378_11_gram3_run box30378_11_gram3_left_eq box30378_11_gram3_right_eq box30378_11_gram4_checked box30378_11_gram9_checked

def box30378_11_gram1 : Tree 12 := .split 5 0x908687a998a770839873 7 8 (93238120993014) box30378_11_gram2 box30378_11_gram3
theorem box30378_11_gram1_checked : box30378_11_gram1.checkToFrom row30378Orientation.signs (fun _ => false) box30378_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box30378_11_gram1_run box30378_11_gram1_left_eq box30378_11_gram1_right_eq box30378_11_gram2_checked box30378_11_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
