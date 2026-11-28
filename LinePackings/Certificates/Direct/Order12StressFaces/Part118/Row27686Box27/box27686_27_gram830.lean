module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_27_gram830_run : box27686_27_gram806_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram806_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram806_right

private def box27686_27_gram830_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram806_right 0 0 1 7 (-84708178831133) false).map Grid.toRows)
private def box27686_27_gram830_left : Option (Grid 12) := box27686_27_gram830_leftRows.map Grid.ofRows
private theorem box27686_27_gram830_left_eq : splitChild? row27686Orientation.signs box27686_27_gram806_right 0 0 1 7 (-84708178831133) false = box27686_27_gram830_left := by decide +kernel

private def box27686_27_gram830_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram806_right 0 0 1 7 (-84708178831133) true).map Grid.toRows)
private def box27686_27_gram830_right : Option (Grid 12) := box27686_27_gram830_rightRows.map Grid.ofRows
private theorem box27686_27_gram830_right_eq : splitChild? row27686Orientation.signs box27686_27_gram806_right 0 0 1 7 (-84708178831133) true = box27686_27_gram830_right := by decide +kernel

private def box27686_27_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram830_left.bind (run row27686Orientation.signs 7 0x973140319143a371637143717031))).map Grid.toRows)
private def box27686_27_gram831_run0 : Option (Grid 12) := box27686_27_gram831_run0Rows.map Grid.ofRows
private theorem box27686_27_gram831_run0_eq : (box27686_27_gram830_left.bind (run row27686Orientation.signs 7 0x973140319143a371637143717031)) = box27686_27_gram831_run0 := by decide +kernel

private theorem box27686_27_gram831_run : box27686_27_gram830_left.bind (run row27686Orientation.signs 7 0x973140319143a371637143717031) = box27686_27_gram831_run0 :=
  box27686_27_gram831_run0_eq

private def box27686_27_gram831_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram831_run0 0 0 1 10 (129705310144092) false).map Grid.toRows)
private def box27686_27_gram831_left : Option (Grid 12) := box27686_27_gram831_leftRows.map Grid.ofRows
private theorem box27686_27_gram831_left_eq : splitChild? row27686Orientation.signs box27686_27_gram831_run0 0 0 1 10 (129705310144092) false = box27686_27_gram831_left := by decide +kernel

private def box27686_27_gram831_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram831_run0 0 0 1 10 (129705310144092) true).map Grid.toRows)
private def box27686_27_gram831_right : Option (Grid 12) := box27686_27_gram831_rightRows.map Grid.ofRows
private theorem box27686_27_gram831_right_eq : splitChild? row27686Orientation.signs box27686_27_gram831_run0 0 0 1 10 (129705310144092) true = box27686_27_gram831_right := by decide +kernel

private def box27686_27_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram831_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b7a8b792ba32874192a0b398b26598a392a3b573a27352738173b78187413270a9409740b398b198b794917498a390a3b19397838173a0738471a051705187415031a940b39898a387a390a38493a9839873a073507398715371a341a940974087a3a07375a1a471a371a341))).map Grid.toRows)
private def box27686_27_gram832_run0 : Option (Grid 12) := box27686_27_gram832_run0Rows.map Grid.ofRows
private theorem box27686_27_gram832_run0_eq : (box27686_27_gram831_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b7a8b792ba32874192a0b398b26598a392a3b573a27352738173b78187413270a9409740b398b198b794917498a390a3b19397838173a0738471a051705187415031a940b39898a387a390a38493a9839873a073507398715371a341a940974087a3a07375a1a471a371a341)) = box27686_27_gram832_run0 := by decide +kernel

private def box27686_27_gram832_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram832_run0.bind (run row27686Orientation.signs 27 0x52b6b265b573b273b732b7a8b792ba32874192a0b398b26598a392a3b573a27352738173b78187413270a9409740b398b198b7949174))).map Grid.toRows)
private def box27686_27_gram832_run32 : Option (Grid 12) := box27686_27_gram832_run32Rows.map Grid.ofRows
private theorem box27686_27_gram832_run32_eq : (box27686_27_gram832_run0.bind (run row27686Orientation.signs 27 0x52b6b265b573b273b732b7a8b792ba32874192a0b398b26598a392a3b573a27352738173b78187413270a9409740b398b198b7949174)) = box27686_27_gram832_run32 := by decide +kernel

private theorem box27686_27_gram832_run : box27686_27_gram831_left.bind (run row27686Orientation.signs 59 0x52b6b265b573b273b732b7a8b792ba32874192a0b398b26598a392a3b573a27352738173b78187413270a9409740b398b198b794917498a390a3b19397838173a0738471a051705187415031a940b39898a387a390a38493a9839873a073507398715371a341a940974087a3a07375a1a471a371a341) = box27686_27_gram832_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x52b6b265b573b273b732b7a8b792ba32874192a0b398b26598a392a3b573a27352738173b78187413270a9409740b398b198b794917498a390a3b19397838173a0738471a051705187415031a940b39898a387a390a38493a9839873a073507398715371a341a940974087a3a07375a1a471a371a341 box27686_27_gram832_run0_eq (box27686_27_gram832_run32_eq)

def box27686_27_gram832 : Tree 12 := .close 59 0x52b6b265b573b273b732b7a8b792ba32874192a0b398b26598a392a3b573a27352738173b78187413270a9409740b398b198b794917498a390a3b19397838173a0738471a051705187415031a940b39898a387a390a38493a9839873a073507398715371a341a940974087a3a07375a1a471a371a341
private theorem box27686_27_gram832_checked : box27686_27_gram832.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram831_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram832_run (by decide +kernel)

private def box27686_27_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram831_right.bind (run row27686Orientation.signs 17 0x98408493984090a3a07380738471a341a94084a7a67587a3a07387a175a1a471a341))).map Grid.toRows)
private def box27686_27_gram833_run0 : Option (Grid 12) := box27686_27_gram833_run0Rows.map Grid.ofRows
private theorem box27686_27_gram833_run0_eq : (box27686_27_gram831_right.bind (run row27686Orientation.signs 17 0x98408493984090a3a07380738471a341a94084a7a67587a3a07387a175a1a471a341)) = box27686_27_gram833_run0 := by decide +kernel

private theorem box27686_27_gram833_run : box27686_27_gram831_right.bind (run row27686Orientation.signs 17 0x98408493984090a3a07380738471a341a94084a7a67587a3a07387a175a1a471a341) = box27686_27_gram833_run0 :=
  box27686_27_gram833_run0_eq

private def box27686_27_gram833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram833_run0 0 0 3 7 (14642421266281) false).map Grid.toRows)
private def box27686_27_gram833_left : Option (Grid 12) := box27686_27_gram833_leftRows.map Grid.ofRows
private theorem box27686_27_gram833_left_eq : splitChild? row27686Orientation.signs box27686_27_gram833_run0 0 0 3 7 (14642421266281) false = box27686_27_gram833_left := by decide +kernel

private def box27686_27_gram833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram833_run0 0 0 3 7 (14642421266281) true).map Grid.toRows)
private def box27686_27_gram833_right : Option (Grid 12) := box27686_27_gram833_rightRows.map Grid.ofRows
private theorem box27686_27_gram833_right_eq : splitChild? row27686Orientation.signs box27686_27_gram833_run0 0 0 3 7 (14642421266281) true = box27686_27_gram833_right := by decide +kernel

private def box27686_27_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram833_left.bind (run row27686Orientation.signs 32 0x769396737692637297627691967196b861a57692a6218621914086b996b861a596a39671a6218621a94061a59873827381737692a62192a0974061a590a38793a6536352974097a387a392a3a983a27352732173a0736372a34132709143a371537143717031))).map Grid.toRows)
private def box27686_27_gram834_run0 : Option (Grid 12) := box27686_27_gram834_run0Rows.map Grid.ofRows
private theorem box27686_27_gram834_run0_eq : (box27686_27_gram833_left.bind (run row27686Orientation.signs 32 0x769396737692637297627691967196b861a57692a6218621914086b996b861a596a39671a6218621a94061a59873827381737692a62192a0974061a590a38793a6536352974097a387a392a3a983a27352732173a0736372a34132709143a371537143717031)) = box27686_27_gram834_run0 := by decide +kernel

private def box27686_27_gram834_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram834_run0.bind (run row27686Orientation.signs 19 0x769396737692637297627691967196b861a57692a6218621914086b996b861a596a39671a621))).map Grid.toRows)
private def box27686_27_gram834_run32 : Option (Grid 12) := box27686_27_gram834_run32Rows.map Grid.ofRows
private theorem box27686_27_gram834_run32_eq : (box27686_27_gram834_run0.bind (run row27686Orientation.signs 19 0x769396737692637297627691967196b861a57692a6218621914086b996b861a596a39671a621)) = box27686_27_gram834_run32 := by decide +kernel

private theorem box27686_27_gram834_run : box27686_27_gram833_left.bind (run row27686Orientation.signs 51 0x769396737692637297627691967196b861a57692a6218621914086b996b861a596a39671a6218621a94061a59873827381737692a62192a0974061a590a38793a6536352974097a387a392a3a983a27352732173a0736372a34132709143a371537143717031) = box27686_27_gram834_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x769396737692637297627691967196b861a57692a6218621914086b996b861a596a39671a6218621a94061a59873827381737692a62192a0974061a590a38793a6536352974097a387a392a3a983a27352732173a0736372a34132709143a371537143717031 box27686_27_gram834_run0_eq (box27686_27_gram834_run32_eq)

def box27686_27_gram834 : Tree 12 := .close 51 0x769396737692637297627691967196b861a57692a6218621914086b996b861a596a39671a6218621a94061a59873827381737692a62192a0974061a590a38793a6536352974097a387a392a3a983a27352732173a0736372a34132709143a371537143717031
private theorem box27686_27_gram834_checked : box27686_27_gram834.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram833_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram834_run (by decide +kernel)

private def box27686_27_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram833_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a59673769296718261a621862186b996b861a596a398738273817376929671a6218621a940914061a5879382738173a6537692967263528741974092a390a397839873a27352738173217363728471403192a03270a940974087a38493a983a0739143a3716371537143717031))).map Grid.toRows)
private def box27686_27_gram835_run0 : Option (Grid 12) := box27686_27_gram835_run0Rows.map Grid.ofRows
private theorem box27686_27_gram835_run0_eq : (box27686_27_gram833_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a59673769296718261a621862186b996b861a596a398738273817376929671a6218621a940914061a5879382738173a6537692967263528741974092a390a397839873a27352738173217363728471403192a03270a940974087a38493a983a0739143a3716371537143717031)) = box27686_27_gram835_run0 := by decide +kernel

private def box27686_27_gram835_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram835_run0.bind (run row27686Orientation.signs 27 0x862186b996b898b661a59673769296718261a621862186b996b861a596a398738273817376929671a6218621a940914061a587938273))).map Grid.toRows)
private def box27686_27_gram835_run32 : Option (Grid 12) := box27686_27_gram835_run32Rows.map Grid.ofRows
private theorem box27686_27_gram835_run32_eq : (box27686_27_gram835_run0.bind (run row27686Orientation.signs 27 0x862186b996b898b661a59673769296718261a621862186b996b861a596a398738273817376929671a6218621a940914061a587938273)) = box27686_27_gram835_run32 := by decide +kernel

private theorem box27686_27_gram835_run : box27686_27_gram833_right.bind (run row27686Orientation.signs 59 0x862186b996b898b661a59673769296718261a621862186b996b861a596a398738273817376929671a6218621a940914061a5879382738173a6537692967263528741974092a390a397839873a27352738173217363728471403192a03270a940974087a38493a983a0739143a3716371537143717031) = box27686_27_gram835_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x862186b996b898b661a59673769296718261a621862186b996b861a596a398738273817376929671a6218621a940914061a5879382738173a6537692967263528741974092a390a397839873a27352738173217363728471403192a03270a940974087a38493a983a0739143a3716371537143717031 box27686_27_gram835_run0_eq (box27686_27_gram835_run32_eq)

def box27686_27_gram835 : Tree 12 := .close 59 0x862186b996b898b661a59673769296718261a621862186b996b861a596a398738273817376929671a6218621a940914061a5879382738173a6537692967263528741974092a390a397839873a27352738173217363728471403192a03270a940974087a38493a983a0739143a3716371537143717031
private theorem box27686_27_gram835_checked : box27686_27_gram835.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram833_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram835_run (by decide +kernel)

def box27686_27_gram833 : Tree 12 := .split 17 0x98408493984090a3a07380738471a341a94084a7a67587a3a07387a175a1a471a341 3 7 (14642421266281) box27686_27_gram834 box27686_27_gram835
private theorem box27686_27_gram833_checked : box27686_27_gram833.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram831_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram833_run box27686_27_gram833_left_eq box27686_27_gram833_right_eq box27686_27_gram834_checked box27686_27_gram835_checked

def box27686_27_gram831 : Tree 12 := .split 7 0x973140319143a371637143717031 1 10 (129705310144092) box27686_27_gram832 box27686_27_gram833
private theorem box27686_27_gram831_checked : box27686_27_gram831.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram830_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram831_run box27686_27_gram831_left_eq box27686_27_gram831_right_eq box27686_27_gram832_checked box27686_27_gram833_checked

private def box27686_27_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram830_right.bind (run row27686Orientation.signs 8 0x537140313270914375a1637143717031))).map Grid.toRows)
private def box27686_27_gram836_run0 : Option (Grid 12) := box27686_27_gram836_run0Rows.map Grid.ofRows
private theorem box27686_27_gram836_run0_eq : (box27686_27_gram830_right.bind (run row27686Orientation.signs 8 0x537140313270914375a1637143717031)) = box27686_27_gram836_run0 := by decide +kernel

private theorem box27686_27_gram836_run : box27686_27_gram830_right.bind (run row27686Orientation.signs 8 0x537140313270914375a1637143717031) = box27686_27_gram836_run0 :=
  box27686_27_gram836_run0_eq

private def box27686_27_gram836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram836_run0 0 0 1 10 (129705310144092) false).map Grid.toRows)
private def box27686_27_gram836_left : Option (Grid 12) := box27686_27_gram836_leftRows.map Grid.ofRows
private theorem box27686_27_gram836_left_eq : splitChild? row27686Orientation.signs box27686_27_gram836_run0 0 0 1 10 (129705310144092) false = box27686_27_gram836_left := by decide +kernel

private def box27686_27_gram836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram836_run0 0 0 1 10 (129705310144092) true).map Grid.toRows)
private def box27686_27_gram836_right : Option (Grid 12) := box27686_27_gram836_rightRows.map Grid.ofRows
private theorem box27686_27_gram836_right_eq : splitChild? row27686Orientation.signs box27686_27_gram836_run0 0 0 1 10 (129705310144092) true = box27686_27_gram836_right := by decide +kernel

private def box27686_27_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram836_left.bind (run row27686Orientation.signs 28 0x847170518741849381735031a9409840632087a3a0738073507360528471547153717051a34184a7a67587a35273507387a175a1a471a371))).map Grid.toRows)
private def box27686_27_gram837_run0 : Option (Grid 12) := box27686_27_gram837_run0Rows.map Grid.ofRows
private theorem box27686_27_gram837_run0_eq : (box27686_27_gram836_left.bind (run row27686Orientation.signs 28 0x847170518741849381735031a9409840632087a3a0738073507360528471547153717051a34184a7a67587a35273507387a175a1a471a371)) = box27686_27_gram837_run0 := by decide +kernel

private theorem box27686_27_gram837_run : box27686_27_gram836_left.bind (run row27686Orientation.signs 28 0x847170518741849381735031a9409840632087a3a0738073507360528471547153717051a34184a7a67587a35273507387a175a1a471a371) = box27686_27_gram837_run0 :=
  box27686_27_gram837_run0_eq

private def box27686_27_gram837_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram837_run0 0 0 3 7 (14642421266281) false).map Grid.toRows)
private def box27686_27_gram837_left : Option (Grid 12) := box27686_27_gram837_leftRows.map Grid.ofRows
private theorem box27686_27_gram837_left_eq : splitChild? row27686Orientation.signs box27686_27_gram837_run0 0 0 3 7 (14642421266281) false = box27686_27_gram837_left := by decide +kernel

private def box27686_27_gram837_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram837_run0 0 0 3 7 (14642421266281) true).map Grid.toRows)
private def box27686_27_gram837_right : Option (Grid 12) := box27686_27_gram837_rightRows.map Grid.ofRows
private theorem box27686_27_gram837_right_eq : splitChild? row27686Orientation.signs box27686_27_gram837_run0 0 0 3 7 (14642421266281) true = box27686_27_gram837_right := by decide +kernel

private def box27686_27_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram837_left.bind (run row27686Orientation.signs 32 0xa9659574a693975395626352967192a0a94096b861a5a62186219840914061a592a390a3a9839783a2738273527381732173a0738073a6537653635284718741a34140313270a94097a387a390a38493a98352738173a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram838_run0 : Option (Grid 12) := box27686_27_gram838_run0Rows.map Grid.ofRows
private theorem box27686_27_gram838_run0_eq : (box27686_27_gram837_left.bind (run row27686Orientation.signs 32 0xa9659574a693975395626352967192a0a94096b861a5a62186219840914061a592a390a3a9839783a2738273527381732173a0738073a6537653635284718741a34140313270a94097a387a390a38493a98352738173a3715371437170313270)) = box27686_27_gram838_run0 := by decide +kernel

private def box27686_27_gram838_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram838_run0.bind (run row27686Orientation.signs 16 0xa9659574a693975395626352967192a0a94096b861a5a62186219840914061a5))).map Grid.toRows)
private def box27686_27_gram838_run32 : Option (Grid 12) := box27686_27_gram838_run32Rows.map Grid.ofRows
private theorem box27686_27_gram838_run32_eq : (box27686_27_gram838_run0.bind (run row27686Orientation.signs 16 0xa9659574a693975395626352967192a0a94096b861a5a62186219840914061a5)) = box27686_27_gram838_run32 := by decide +kernel

private theorem box27686_27_gram838_run : box27686_27_gram837_left.bind (run row27686Orientation.signs 48 0xa9659574a693975395626352967192a0a94096b861a5a62186219840914061a592a390a3a9839783a2738273527381732173a0738073a6537653635284718741a34140313270a94097a387a390a38493a98352738173a3715371437170313270) = box27686_27_gram838_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0xa9659574a693975395626352967192a0a94096b861a5a62186219840914061a592a390a3a9839783a2738273527381732173a0738073a6537653635284718741a34140313270a94097a387a390a38493a98352738173a3715371437170313270 box27686_27_gram838_run0_eq (box27686_27_gram838_run32_eq)

def box27686_27_gram838 : Tree 12 := .close 48 0xa9659574a693975395626352967192a0a94096b861a5a62186219840914061a592a390a3a9839783a2738273527381732173a0738073a6537653635284718741a34140313270a94097a387a390a38493a98352738173a3715371437170313270
private theorem box27686_27_gram838_checked : box27686_27_gram838.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram837_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram838_run (by decide +kernel)

private def box27686_27_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram837_right.bind (run row27686Orientation.signs 32 0x10838173807281628732826186b996b861a598a396a3827381732173635296718741a62186213270a9409840974061a590a3a2738273527381732173a0738073a653765363527051874140313270a94097a387a390a38493a98352738173a0735073a37163715371437170313270))).map Grid.toRows)
private def box27686_27_gram839_run0 : Option (Grid 12) := box27686_27_gram839_run0Rows.map Grid.ofRows
private theorem box27686_27_gram839_run0_eq : (box27686_27_gram837_right.bind (run row27686Orientation.signs 32 0x10838173807281628732826186b996b861a598a396a3827381732173635296718741a62186213270a9409840974061a590a3a2738273527381732173a0738073a653765363527051874140313270a94097a387a390a38493a98352738173a0735073a37163715371437170313270)) = box27686_27_gram839_run0 := by decide +kernel

private def box27686_27_gram839_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram839_run0.bind (run row27686Orientation.signs 23 0x10838173807281628732826186b996b861a598a396a3827381732173635296718741a62186213270a94098409740))).map Grid.toRows)
private def box27686_27_gram839_run32 : Option (Grid 12) := box27686_27_gram839_run32Rows.map Grid.ofRows
private theorem box27686_27_gram839_run32_eq : (box27686_27_gram839_run0.bind (run row27686Orientation.signs 23 0x10838173807281628732826186b996b861a598a396a3827381732173635296718741a62186213270a94098409740)) = box27686_27_gram839_run32 := by decide +kernel

private theorem box27686_27_gram839_run : box27686_27_gram837_right.bind (run row27686Orientation.signs 55 0x10838173807281628732826186b996b861a598a396a3827381732173635296718741a62186213270a9409840974061a590a3a2738273527381732173a0738073a653765363527051874140313270a94097a387a390a38493a98352738173a0735073a37163715371437170313270) = box27686_27_gram839_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x10838173807281628732826186b996b861a598a396a3827381732173635296718741a62186213270a9409840974061a590a3a2738273527381732173a0738073a653765363527051874140313270a94097a387a390a38493a98352738173a0735073a37163715371437170313270 box27686_27_gram839_run0_eq (box27686_27_gram839_run32_eq)

def box27686_27_gram839 : Tree 12 := .close 55 0x10838173807281628732826186b996b861a598a396a3827381732173635296718741a62186213270a9409840974061a590a3a2738273527381732173a0738073a653765363527051874140313270a94097a387a390a38493a98352738173a0735073a37163715371437170313270
private theorem box27686_27_gram839_checked : box27686_27_gram839.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram837_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram839_run (by decide +kernel)

def box27686_27_gram837 : Tree 12 := .split 28 0x847170518741849381735031a9409840632087a3a0738073507360528471547153717051a34184a7a67587a35273507387a175a1a471a371 3 7 (14642421266281) box27686_27_gram838 box27686_27_gram839
private theorem box27686_27_gram837_checked : box27686_27_gram837.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram836_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram837_run box27686_27_gram837_left_eq box27686_27_gram837_right_eq box27686_27_gram838_checked box27686_27_gram839_checked

private def box27686_27_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram836_right.bind (run row27686Orientation.signs 19 0xa940984084715031632087a3807360525371a34184a787a35273a073507387a175a1a471a341))).map Grid.toRows)
private def box27686_27_gram840_run0 : Option (Grid 12) := box27686_27_gram840_run0Rows.map Grid.ofRows
private theorem box27686_27_gram840_run0_eq : (box27686_27_gram836_right.bind (run row27686Orientation.signs 19 0xa940984084715031632087a3807360525371a34184a787a35273a073507387a175a1a471a341)) = box27686_27_gram840_run0 := by decide +kernel

private theorem box27686_27_gram840_run : box27686_27_gram836_right.bind (run row27686Orientation.signs 19 0xa940984084715031632087a3807360525371a34184a787a35273a073507387a175a1a471a341) = box27686_27_gram840_run0 :=
  box27686_27_gram840_run0_eq

private def box27686_27_gram840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram840_run0 0 0 3 7 (14642421266281) false).map Grid.toRows)
private def box27686_27_gram840_left : Option (Grid 12) := box27686_27_gram840_leftRows.map Grid.ofRows
private theorem box27686_27_gram840_left_eq : splitChild? row27686Orientation.signs box27686_27_gram840_run0 0 0 3 7 (14642421266281) false = box27686_27_gram840_left := by decide +kernel

private def box27686_27_gram840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram840_run0 0 0 3 7 (14642421266281) true).map Grid.toRows)
private def box27686_27_gram840_right : Option (Grid 12) := box27686_27_gram840_rightRows.map Grid.ofRows
private theorem box27686_27_gram840_right_eq : splitChild? row27686Orientation.signs box27686_27_gram840_run0 0 0 3 7 (14642421266281) true = box27686_27_gram840_right := by decide +kernel

private def box27686_27_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram840_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a6219873827398409740914061a590a38493a983a2732173a0738073a653765363528471a34197313270984087a375a3849352739143a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram841_run0 : Option (Grid 12) := box27686_27_gram841_run0Rows.map Grid.ofRows
private theorem box27686_27_gram841_run0_eq : (box27686_27_gram840_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a6219873827398409740914061a590a38493a983a2732173a0738073a653765363528471a34197313270984087a375a3849352739143a3715371437170313270)) = box27686_27_gram841_run0 := by decide +kernel

private def box27686_27_gram841_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram841_run0.bind (run row27686Orientation.signs 7 0x61a5a62161a5a62161a5a62161a5))).map Grid.toRows)
private def box27686_27_gram841_run32 : Option (Grid 12) := box27686_27_gram841_run32Rows.map Grid.ofRows
private theorem box27686_27_gram841_run32_eq : (box27686_27_gram841_run0.bind (run row27686Orientation.signs 7 0x61a5a62161a5a62161a5a62161a5)) = box27686_27_gram841_run32 := by decide +kernel

private theorem box27686_27_gram841_run : box27686_27_gram840_left.bind (run row27686Orientation.signs 39 0x61a5a62161a5a62161a5a62161a5a6219873827398409740914061a590a38493a983a2732173a0738073a653765363528471a34197313270984087a375a3849352739143a3715371437170313270) = box27686_27_gram841_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x61a5a62161a5a62161a5a62161a5a6219873827398409740914061a590a38493a983a2732173a0738073a653765363528471a34197313270984087a375a3849352739143a3715371437170313270 box27686_27_gram841_run0_eq (box27686_27_gram841_run32_eq)

private def box27686_27_gram841_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram841_run32 0 0 1 7 (-79060369421840) false).map Grid.toRows)
private def box27686_27_gram841_left : Option (Grid 12) := box27686_27_gram841_leftRows.map Grid.ofRows
private theorem box27686_27_gram841_left_eq : splitChild? row27686Orientation.signs box27686_27_gram841_run32 0 0 1 7 (-79060369421840) false = box27686_27_gram841_left := by decide +kernel

private def box27686_27_gram841_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram841_run32 0 0 1 7 (-79060369421840) true).map Grid.toRows)
private def box27686_27_gram841_right : Option (Grid 12) := box27686_27_gram841_rightRows.map Grid.ofRows
private theorem box27686_27_gram841_right_eq : splitChild? row27686Orientation.signs box27686_27_gram841_run32 0 0 1 7 (-79060369421840) true = box27686_27_gram841_right := by decide +kernel

private def box27686_27_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram841_left.bind (run row27686Orientation.signs 28 0x862186b996b861a5987382738173217382a19671a62186217621827032709740914087a390a380a3a983a2732173a0739143a37143717031))).map Grid.toRows)
private def box27686_27_gram842_run0 : Option (Grid 12) := box27686_27_gram842_run0Rows.map Grid.ofRows
private theorem box27686_27_gram842_run0_eq : (box27686_27_gram841_left.bind (run row27686Orientation.signs 28 0x862186b996b861a5987382738173217382a19671a62186217621827032709740914087a390a380a3a983a2732173a0739143a37143717031)) = box27686_27_gram842_run0 := by decide +kernel

private theorem box27686_27_gram842_run : box27686_27_gram841_left.bind (run row27686Orientation.signs 28 0x862186b996b861a5987382738173217382a19671a62186217621827032709740914087a390a380a3a983a2732173a0739143a37143717031) = box27686_27_gram842_run0 :=
  box27686_27_gram842_run0_eq

def box27686_27_gram842 : Tree 12 := .close 28 0x862186b996b861a5987382738173217382a19671a62186217621827032709740914087a390a380a3a983a2732173a0739143a37143717031
private theorem box27686_27_gram842_checked : box27686_27_gram842.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram841_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram842_run (by decide +kernel)

private def box27686_27_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram841_right.bind (run row27686Orientation.signs 32 0x76919671976176909740914096b898b661a590a39873a07360726052763296717051973150314031a62186217621632182703270a9409740914086b961a587a375a390a380a3a983a2738273527381732173a0738073914387a175a19671a3715371437197317031a6217621))).map Grid.toRows)
private def box27686_27_gram843_run0 : Option (Grid 12) := box27686_27_gram843_run0Rows.map Grid.ofRows
private theorem box27686_27_gram843_run0_eq : (box27686_27_gram841_right.bind (run row27686Orientation.signs 32 0x76919671976176909740914096b898b661a590a39873a07360726052763296717051973150314031a62186217621632182703270a9409740914086b961a587a375a390a380a3a983a2738273527381732173a0738073914387a175a19671a3715371437197317031a6217621)) = box27686_27_gram843_run0 := by decide +kernel

private def box27686_27_gram843_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram843_run0.bind (run row27686Orientation.signs 22 0x76919671976176909740914096b898b661a590a39873a07360726052763296717051973150314031a6218621))).map Grid.toRows)
private def box27686_27_gram843_run32 : Option (Grid 12) := box27686_27_gram843_run32Rows.map Grid.ofRows
private theorem box27686_27_gram843_run32_eq : (box27686_27_gram843_run0.bind (run row27686Orientation.signs 22 0x76919671976176909740914096b898b661a590a39873a07360726052763296717051973150314031a6218621)) = box27686_27_gram843_run32 := by decide +kernel

private theorem box27686_27_gram843_run : box27686_27_gram841_right.bind (run row27686Orientation.signs 54 0x76919671976176909740914096b898b661a590a39873a07360726052763296717051973150314031a62186217621632182703270a9409740914086b961a587a375a390a380a3a983a2738273527381732173a0738073914387a175a19671a3715371437197317031a6217621) = box27686_27_gram843_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x76919671976176909740914096b898b661a590a39873a07360726052763296717051973150314031a62186217621632182703270a9409740914086b961a587a375a390a380a3a983a2738273527381732173a0738073914387a175a19671a3715371437197317031a6217621 box27686_27_gram843_run0_eq (box27686_27_gram843_run32_eq)

def box27686_27_gram843 : Tree 12 := .close 54 0x76919671976176909740914096b898b661a590a39873a07360726052763296717051973150314031a62186217621632182703270a9409740914086b961a587a375a390a380a3a983a2738273527381732173a0738073914387a175a19671a3715371437197317031a6217621
private theorem box27686_27_gram843_checked : box27686_27_gram843.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram841_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram843_run (by decide +kernel)

def box27686_27_gram841 : Tree 12 := .split 39 0x61a5a62161a5a62161a5a62161a5a6219873827398409740914061a590a38493a983a2732173a0738073a653765363528471a34197313270984087a375a3849352739143a3715371437170313270 1 7 (-79060369421840) box27686_27_gram842 box27686_27_gram843
private theorem box27686_27_gram841_checked : box27686_27_gram841.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram840_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram841_run box27686_27_gram841_left_eq box27686_27_gram841_right_eq box27686_27_gram842_checked box27686_27_gram843_checked

private def box27686_27_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram840_right.bind (run row27686Orientation.signs 32 0x86b996b898b661a592a390a3a9839671a621862186b996b898b661a596718261a6218621762186b996b861a596718261a6218621762186b996b861a596718261a6218621762186b996b861a596718261a6218621762186b961a596718261a62176219740914086b961a590a398739671a6217621a9409740914061a590a376a2a621a94061a5a62161a590a36052a621a940984061a58493a983a273827352732173a6536352a05140313270984087a390a38493a9835273a073807350739143a37153714371973170313270))).map Grid.toRows)
private def box27686_27_gram844_run0 : Option (Grid 12) := box27686_27_gram844_run0Rows.map Grid.ofRows
private theorem box27686_27_gram844_run0_eq : (box27686_27_gram840_right.bind (run row27686Orientation.signs 32 0x86b996b898b661a592a390a3a9839671a621862186b996b898b661a596718261a6218621762186b996b861a596718261a6218621762186b996b861a596718261a6218621762186b996b861a596718261a6218621762186b961a596718261a62176219740914086b961a590a398739671a6217621a9409740914061a590a376a2a621a94061a5a62161a590a36052a621a940984061a58493a983a273827352732173a6536352a05140313270984087a390a38493a9835273a073807350739143a37153714371973170313270)) = box27686_27_gram844_run0 := by decide +kernel

private def box27686_27_gram844_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram844_run0.bind (run row27686Orientation.signs 32 0x86b996b898b661a592a390a3a9839671a621862186b996b898b661a596718261a6218621762186b996b861a596718261a6218621762186b996b861a596718261a6218621762186b996b861a596718261a6218621762186b961a596718261a62176219740914086b961a590a398739671a6217621a9409740914061a590a376a2a621a94061a5a62161a590a3))).map Grid.toRows)
private def box27686_27_gram844_run32 : Option (Grid 12) := box27686_27_gram844_run32Rows.map Grid.ofRows
private theorem box27686_27_gram844_run32_eq : (box27686_27_gram844_run0.bind (run row27686Orientation.signs 32 0x86b996b898b661a592a390a3a9839671a621862186b996b898b661a596718261a6218621762186b996b861a596718261a6218621762186b996b861a596718261a6218621762186b996b861a596718261a6218621762186b961a596718261a62176219740914086b961a590a398739671a6217621a9409740914061a590a376a2a621a94061a5a62161a590a3)) = box27686_27_gram844_run32 := by decide +kernel

private def box27686_27_gram844_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram844_run32.bind (run row27686Orientation.signs 32 0x86b996b898b661a592a390a3a9839671a621862186b996b898b661a596718261a6218621762186b996b861a596718261a6218621762186b996b861a596718261a6218621762186b996b861a5))).map Grid.toRows)
private def box27686_27_gram844_run64 : Option (Grid 12) := box27686_27_gram844_run64Rows.map Grid.ofRows
private theorem box27686_27_gram844_run64_eq : (box27686_27_gram844_run32.bind (run row27686Orientation.signs 32 0x86b996b898b661a592a390a3a9839671a621862186b996b898b661a596718261a6218621762186b996b861a596718261a6218621762186b996b861a596718261a6218621762186b996b861a5)) = box27686_27_gram844_run64 := by decide +kernel

private def box27686_27_gram844_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram844_run64.bind (run row27686Orientation.signs 6 0x86b996b898b661a592a390a3))).map Grid.toRows)
private def box27686_27_gram844_run96 : Option (Grid 12) := box27686_27_gram844_run96Rows.map Grid.ofRows
private theorem box27686_27_gram844_run96_eq : (box27686_27_gram844_run64.bind (run row27686Orientation.signs 6 0x86b996b898b661a592a390a3)) = box27686_27_gram844_run96 := by decide +kernel

private theorem box27686_27_gram844_run : box27686_27_gram840_right.bind (run row27686Orientation.signs 102 0x86b996b898b661a592a390a3a9839671a621862186b996b898b661a596718261a6218621762186b996b861a596718261a6218621762186b996b861a596718261a6218621762186b996b861a596718261a6218621762186b961a596718261a62176219740914086b961a590a398739671a6217621a9409740914061a590a376a2a621a94061a5a62161a590a36052a621a940984061a58493a983a273827352732173a6536352a05140313270984087a390a38493a9835273a073807350739143a37153714371973170313270) = box27686_27_gram844_run96 :=
  run_from_eq row27686Orientation.signs 32 70 0x86b996b898b661a592a390a3a9839671a621862186b996b898b661a596718261a6218621762186b996b861a596718261a6218621762186b996b861a596718261a6218621762186b996b861a596718261a6218621762186b961a596718261a62176219740914086b961a590a398739671a6217621a9409740914061a590a376a2a621a94061a5a62161a590a36052a621a940984061a58493a983a273827352732173a6536352a05140313270984087a390a38493a9835273a073807350739143a37153714371973170313270 box27686_27_gram844_run0_eq (run_from_eq row27686Orientation.signs 32 38 0x86b996b898b661a592a390a3a9839671a621862186b996b898b661a596718261a6218621762186b996b861a596718261a6218621762186b996b861a596718261a6218621762186b996b861a596718261a6218621762186b961a596718261a62176219740914086b961a590a398739671a6217621a9409740914061a590a376a2a621a94061a5a62161a590a3 box27686_27_gram844_run32_eq (run_from_eq row27686Orientation.signs 32 6 0x86b996b898b661a592a390a3a9839671a621862186b996b898b661a596718261a6218621762186b996b861a596718261a6218621762186b996b861a596718261a6218621762186b996b861a5 box27686_27_gram844_run64_eq (box27686_27_gram844_run96_eq)))

private def box27686_27_gram844_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram844_run96 0 0 1 7 (-79060369421840) false).map Grid.toRows)
private def box27686_27_gram844_left : Option (Grid 12) := box27686_27_gram844_leftRows.map Grid.ofRows
private theorem box27686_27_gram844_left_eq : splitChild? row27686Orientation.signs box27686_27_gram844_run96 0 0 1 7 (-79060369421840) false = box27686_27_gram844_left := by decide +kernel

private def box27686_27_gram844_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram844_run96 0 0 1 7 (-79060369421840) true).map Grid.toRows)
private def box27686_27_gram844_right : Option (Grid 12) := box27686_27_gram844_rightRows.map Grid.ofRows
private theorem box27686_27_gram844_right_eq : splitChild? row27686Orientation.signs box27686_27_gram844_run96 0 0 1 7 (-79060369421840) true = box27686_27_gram844_right := by decide +kernel

private def box27686_27_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram844_left.bind (run row27686Orientation.signs 24 0x97617690974060a996b898b696a5a67597a390a3a983a07395439143956275a196715471a371537143717031762192a0))).map Grid.toRows)
private def box27686_27_gram845_run0 : Option (Grid 12) := box27686_27_gram845_run0Rows.map Grid.ofRows
private theorem box27686_27_gram845_run0_eq : (box27686_27_gram844_left.bind (run row27686Orientation.signs 24 0x97617690974060a996b898b696a5a67597a390a3a983a07395439143956275a196715471a371537143717031762192a0)) = box27686_27_gram845_run0 := by decide +kernel

private theorem box27686_27_gram845_run : box27686_27_gram844_left.bind (run row27686Orientation.signs 24 0x97617690974060a996b898b696a5a67597a390a3a983a07395439143956275a196715471a371537143717031762192a0) = box27686_27_gram845_run0 :=
  box27686_27_gram845_run0_eq

def box27686_27_gram845 : Tree 12 := .close 24 0x97617690974060a996b898b696a5a67597a390a3a983a07395439143956275a196715471a371537143717031762192a0
private theorem box27686_27_gram845_checked : box27686_27_gram845.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram844_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram845_run (by decide +kernel)

private def box27686_27_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram844_right.bind (run row27686Orientation.signs 22 0x976176909740914060a996b898b690a3a9839873a07391439671a37143719731703186217621a94097409140))).map Grid.toRows)
private def box27686_27_gram846_run0 : Option (Grid 12) := box27686_27_gram846_run0Rows.map Grid.ofRows
private theorem box27686_27_gram846_run0_eq : (box27686_27_gram844_right.bind (run row27686Orientation.signs 22 0x976176909740914060a996b898b690a3a9839873a07391439671a37143719731703186217621a94097409140)) = box27686_27_gram846_run0 := by decide +kernel

private theorem box27686_27_gram846_run : box27686_27_gram844_right.bind (run row27686Orientation.signs 22 0x976176909740914060a996b898b690a3a9839873a07391439671a37143719731703186217621a94097409140) = box27686_27_gram846_run0 :=
  box27686_27_gram846_run0_eq

def box27686_27_gram846 : Tree 12 := .close 22 0x976176909740914060a996b898b690a3a9839873a07391439671a37143719731703186217621a94097409140
private theorem box27686_27_gram846_checked : box27686_27_gram846.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram844_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram846_run (by decide +kernel)

def box27686_27_gram844 : Tree 12 := .split 102 0x86b996b898b661a592a390a3a9839671a621862186b996b898b661a596718261a6218621762186b996b861a596718261a6218621762186b996b861a596718261a6218621762186b996b861a596718261a6218621762186b961a596718261a62176219740914086b961a590a398739671a6217621a9409740914061a590a376a2a621a94061a5a62161a590a36052a621a940984061a58493a983a273827352732173a6536352a05140313270984087a390a38493a9835273a073807350739143a37153714371973170313270 1 7 (-79060369421840) box27686_27_gram845 box27686_27_gram846
private theorem box27686_27_gram844_checked : box27686_27_gram844.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram840_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram844_run box27686_27_gram844_left_eq box27686_27_gram844_right_eq box27686_27_gram845_checked box27686_27_gram846_checked

def box27686_27_gram840 : Tree 12 := .split 19 0xa940984084715031632087a3807360525371a34184a787a35273a073507387a175a1a471a341 3 7 (14642421266281) box27686_27_gram841 box27686_27_gram844
private theorem box27686_27_gram840_checked : box27686_27_gram840.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram836_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram840_run box27686_27_gram840_left_eq box27686_27_gram840_right_eq box27686_27_gram841_checked box27686_27_gram844_checked

def box27686_27_gram836 : Tree 12 := .split 8 0x537140313270914375a1637143717031 1 10 (129705310144092) box27686_27_gram837 box27686_27_gram840
private theorem box27686_27_gram836_checked : box27686_27_gram836.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram830_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram836_run box27686_27_gram836_left_eq box27686_27_gram836_right_eq box27686_27_gram837_checked box27686_27_gram840_checked

def box27686_27_gram830 : Tree 12 := .split 0 0x0 1 7 (-84708178831133) box27686_27_gram831 box27686_27_gram836
theorem box27686_27_gram830_checked : box27686_27_gram830.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram806_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram830_run box27686_27_gram830_left_eq box27686_27_gram830_right_eq box27686_27_gram831_checked box27686_27_gram836_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
