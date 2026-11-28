module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8291 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8291_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8291Pattern row8291Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box8291_8_start : Option (Grid 12) := box8291_8_startRows.map Grid.ofRows
private theorem box8291_8_start_eq : (some (angleStart row8291Pattern row8291Cuts (206743370393976, 207112806300908))) = box8291_8_start := by decide +kernel

private def box8291_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_8_start.bind (run row8291Orientation.signs 17 0x32107031b964714343714021214087a9b4a892a682a6a28651a4a864b2548341a041))).map Grid.toRows)
private def box8291_8_gram0_run0 : Option (Grid 12) := box8291_8_gram0_run0Rows.map Grid.ofRows
private theorem box8291_8_gram0_run0_eq : (box8291_8_start.bind (run row8291Orientation.signs 17 0x32107031b964714343714021214087a9b4a892a682a6a28651a4a864b2548341a041)) = box8291_8_gram0_run0 := by decide +kernel

private theorem box8291_8_gram0_run : box8291_8_start.bind (run row8291Orientation.signs 17 0x32107031b964714343714021214087a9b4a892a682a6a28651a4a864b2548341a041) = box8291_8_gram0_run0 :=
  box8291_8_gram0_run0_eq

private def box8291_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_8_gram0_run0 0 0 0 6 (114671920349500) false).map Grid.toRows)
private def box8291_8_gram0_left : Option (Grid 12) := box8291_8_gram0_leftRows.map Grid.ofRows
private theorem box8291_8_gram0_left_eq : splitChild? row8291Orientation.signs box8291_8_gram0_run0 0 0 0 6 (114671920349500) false = box8291_8_gram0_left := by decide +kernel

private def box8291_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_8_gram0_run0 0 0 0 6 (114671920349500) true).map Grid.toRows)
private def box8291_8_gram0_right : Option (Grid 12) := box8291_8_gram0_rightRows.map Grid.ofRows
private theorem box8291_8_gram0_right_eq : splitChild? row8291Orientation.signs box8291_8_gram0_run0 0 0 0 6 (114671920349500) true = box8291_8_gram0_right := by decide +kernel

private theorem box8291_8_gram1_run : box8291_8_gram0_left.bind (run row8291Orientation.signs 0 0x0) = box8291_8_gram0_left :=
  run_from_zero row8291Orientation.signs 0 box8291_8_gram0_left

private def box8291_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_8_gram0_left 0 0 0 4 (80056553395009) false).map Grid.toRows)
private def box8291_8_gram1_left : Option (Grid 12) := box8291_8_gram1_leftRows.map Grid.ofRows
private theorem box8291_8_gram1_left_eq : splitChild? row8291Orientation.signs box8291_8_gram0_left 0 0 0 4 (80056553395009) false = box8291_8_gram1_left := by decide +kernel

private def box8291_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_8_gram0_left 0 0 0 4 (80056553395009) true).map Grid.toRows)
private def box8291_8_gram1_right : Option (Grid 12) := box8291_8_gram1_rightRows.map Grid.ofRows
private theorem box8291_8_gram1_right_eq : splitChild? row8291Orientation.signs box8291_8_gram0_left 0 0 0 4 (80056553395009) true = box8291_8_gram1_right := by decide +kernel

private def box8291_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_8_gram1_left.bind (run row8291Orientation.signs 3 0x904180413240))).map Grid.toRows)
private def box8291_8_gram2_run0 : Option (Grid 12) := box8291_8_gram2_run0Rows.map Grid.ofRows
private theorem box8291_8_gram2_run0_eq : (box8291_8_gram1_left.bind (run row8291Orientation.signs 3 0x904180413240)) = box8291_8_gram2_run0 := by decide +kernel

private theorem box8291_8_gram2_run : box8291_8_gram1_left.bind (run row8291Orientation.signs 3 0x904180413240) = box8291_8_gram2_run0 :=
  box8291_8_gram2_run0_eq

private def box8291_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_8_gram2_run0 0 0 0 6 (68451477373796) false).map Grid.toRows)
private def box8291_8_gram2_left : Option (Grid 12) := box8291_8_gram2_leftRows.map Grid.ofRows
private theorem box8291_8_gram2_left_eq : splitChild? row8291Orientation.signs box8291_8_gram2_run0 0 0 0 6 (68451477373796) false = box8291_8_gram2_left := by decide +kernel

private def box8291_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_8_gram2_run0 0 0 0 6 (68451477373796) true).map Grid.toRows)
private def box8291_8_gram2_right : Option (Grid 12) := box8291_8_gram2_rightRows.map Grid.ofRows
private theorem box8291_8_gram2_right_eq : splitChild? row8291Orientation.signs box8291_8_gram2_run0 0 0 0 6 (68451477373796) true = box8291_8_gram2_right := by decide +kernel

private def box8291_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_8_gram2_left.bind (run row8291Orientation.signs 9 0x64306310431060a840a6a096a08690646320))).map Grid.toRows)
private def box8291_8_gram3_run0 : Option (Grid 12) := box8291_8_gram3_run0Rows.map Grid.ofRows
private theorem box8291_8_gram3_run0_eq : (box8291_8_gram2_left.bind (run row8291Orientation.signs 9 0x64306310431060a840a6a096a08690646320)) = box8291_8_gram3_run0 := by decide +kernel

private theorem box8291_8_gram3_run : box8291_8_gram2_left.bind (run row8291Orientation.signs 9 0x64306310431060a840a6a096a08690646320) = box8291_8_gram3_run0 :=
  box8291_8_gram3_run0_eq

def box8291_8_gram3 : Tree 12 := .close 9 0x64306310431060a840a6a096a08690646320
private theorem box8291_8_gram3_checked : box8291_8_gram3.checkToFrom row8291Orientation.signs (fun _ => false) box8291_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box8291_8_gram3_run (by decide +kernel)

private def box8291_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_8_gram2_right.bind (run row8291Orientation.signs 1 0x8062))).map Grid.toRows)
private def box8291_8_gram4_run0 : Option (Grid 12) := box8291_8_gram4_run0Rows.map Grid.ofRows
private theorem box8291_8_gram4_run0_eq : (box8291_8_gram2_right.bind (run row8291Orientation.signs 1 0x8062)) = box8291_8_gram4_run0 := by decide +kernel

private theorem box8291_8_gram4_run : box8291_8_gram2_right.bind (run row8291Orientation.signs 1 0x8062) = box8291_8_gram4_run0 :=
  box8291_8_gram4_run0_eq

private def box8291_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_8_gram4_run0 0 0 0 4 (51143793896550) false).map Grid.toRows)
private def box8291_8_gram4_left : Option (Grid 12) := box8291_8_gram4_leftRows.map Grid.ofRows
private theorem box8291_8_gram4_left_eq : splitChild? row8291Orientation.signs box8291_8_gram4_run0 0 0 0 4 (51143793896550) false = box8291_8_gram4_left := by decide +kernel

private def box8291_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_8_gram4_run0 0 0 0 4 (51143793896550) true).map Grid.toRows)
private def box8291_8_gram4_right : Option (Grid 12) := box8291_8_gram4_rightRows.map Grid.ofRows
private theorem box8291_8_gram4_right_eq : splitChild? row8291Orientation.signs box8291_8_gram4_run0 0 0 0 4 (51143793896550) true = box8291_8_gram4_right := by decide +kernel

private def box8291_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_8_gram4_left.bind (run row8291Orientation.signs 32 0x107370616031764071306130631076a963a87064a36183a063a0a380a740a32076a960a8769883a680a6a064a361a7408740a3206320a0848064804132404310))).map Grid.toRows)
private def box8291_8_gram5_run0 : Option (Grid 12) := box8291_8_gram5_run0Rows.map Grid.ofRows
private theorem box8291_8_gram5_run0_eq : (box8291_8_gram4_left.bind (run row8291Orientation.signs 32 0x107370616031764071306130631076a963a87064a36183a063a0a380a740a32076a960a8769883a680a6a064a361a7408740a3206320a0848064804132404310)) = box8291_8_gram5_run0 := by decide +kernel

private theorem box8291_8_gram5_run : box8291_8_gram4_left.bind (run row8291Orientation.signs 32 0x107370616031764071306130631076a963a87064a36183a063a0a380a740a32076a960a8769883a680a6a064a361a7408740a3206320a0848064804132404310) = box8291_8_gram5_run0 :=
  box8291_8_gram5_run0_eq

def box8291_8_gram5 : Tree 12 := .close 32 0x107370616031764071306130631076a963a87064a36183a063a0a380a740a32076a960a8769883a680a6a064a361a7408740a3206320a0848064804132404310
private theorem box8291_8_gram5_checked : box8291_8_gram5.checkToFrom row8291Orientation.signs (fun _ => false) box8291_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box8291_8_gram5_run (by decide +kernel)

private def box8291_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_8_gram4_right.bind (run row8291Orientation.signs 32 0x765265a1756172517231652151a061703260a16071602160764075403240a1407130613074b863a8a0988096407642a59084608450748064706454a250a2a061769072608740a3408340723061306320631060a8a0988096a2869086829480949084906470439042926163418041324021404310))).map Grid.toRows)
private def box8291_8_gram6_run0 : Option (Grid 12) := box8291_8_gram6_run0Rows.map Grid.ofRows
private theorem box8291_8_gram6_run0_eq : (box8291_8_gram4_right.bind (run row8291Orientation.signs 32 0x765265a1756172517231652151a061703260a16071602160764075403240a1407130613074b863a8a0988096407642a59084608450748064706454a250a2a061769072608740a3408340723061306320631060a8a0988096a2869086829480949084906470439042926163418041324021404310)) = box8291_8_gram6_run0 := by decide +kernel

private def box8291_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_8_gram6_run0.bind (run row8291Orientation.signs 26 0x765265a1756172517231652151a061703260a16071602160764075403240a1407130613074b863a8a0988096407642a590846084))).map Grid.toRows)
private def box8291_8_gram6_run32 : Option (Grid 12) := box8291_8_gram6_run32Rows.map Grid.ofRows
private theorem box8291_8_gram6_run32_eq : (box8291_8_gram6_run0.bind (run row8291Orientation.signs 26 0x765265a1756172517231652151a061703260a16071602160764075403240a1407130613074b863a8a0988096407642a590846084)) = box8291_8_gram6_run32 := by decide +kernel

private theorem box8291_8_gram6_run : box8291_8_gram4_right.bind (run row8291Orientation.signs 58 0x765265a1756172517231652151a061703260a16071602160764075403240a1407130613074b863a8a0988096407642a59084608450748064706454a250a2a061769072608740a3408340723061306320631060a8a0988096a2869086829480949084906470439042926163418041324021404310) = box8291_8_gram6_run32 :=
  run_from_eq row8291Orientation.signs 32 26 0x765265a1756172517231652151a061703260a16071602160764075403240a1407130613074b863a8a0988096407642a59084608450748064706454a250a2a061769072608740a3408340723061306320631060a8a0988096a2869086829480949084906470439042926163418041324021404310 box8291_8_gram6_run0_eq (box8291_8_gram6_run32_eq)

def box8291_8_gram6 : Tree 12 := .close 58 0x765265a1756172517231652151a061703260a16071602160764075403240a1407130613074b863a8a0988096407642a59084608450748064706454a250a2a061769072608740a3408340723061306320631060a8a0988096a2869086829480949084906470439042926163418041324021404310
private theorem box8291_8_gram6_checked : box8291_8_gram6.checkToFrom row8291Orientation.signs (fun _ => false) box8291_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box8291_8_gram6_run (by decide +kernel)

def box8291_8_gram4 : Tree 12 := .split 1 0x8062 0 4 (51143793896550) box8291_8_gram5 box8291_8_gram6
private theorem box8291_8_gram4_checked : box8291_8_gram4.checkToFrom row8291Orientation.signs (fun _ => false) box8291_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box8291_8_gram4_run box8291_8_gram4_left_eq box8291_8_gram4_right_eq box8291_8_gram5_checked box8291_8_gram6_checked

def box8291_8_gram2 : Tree 12 := .split 3 0x904180413240 0 6 (68451477373796) box8291_8_gram3 box8291_8_gram4
private theorem box8291_8_gram2_checked : box8291_8_gram2.checkToFrom row8291Orientation.signs (fun _ => false) box8291_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box8291_8_gram2_run box8291_8_gram2_left_eq box8291_8_gram2_right_eq box8291_8_gram3_checked box8291_8_gram4_checked

private def box8291_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_8_gram1_right.bind (run row8291Orientation.signs 32 0x6521213065a995a865a885b785a43274725454a251a295427542a14251429261879072907540324021408096a28642a595a4829490847243704354a23240431060a88296a28642a582949042926180414031729021404310a28642a5829470439261403121404310a28690a48294926140312140431040314310))).map Grid.toRows)
private def box8291_8_gram7_run0 : Option (Grid 12) := box8291_8_gram7_run0Rows.map Grid.ofRows
private theorem box8291_8_gram7_run0_eq : (box8291_8_gram1_right.bind (run row8291Orientation.signs 32 0x6521213065a995a865a885b785a43274725454a251a295427542a14251429261879072907540324021408096a28642a595a4829490847243704354a23240431060a88296a28642a582949042926180414031729021404310a28642a5829470439261403121404310a28690a48294926140312140431040314310)) = box8291_8_gram7_run0 := by decide +kernel

private def box8291_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_8_gram7_run0.bind (run row8291Orientation.signs 29 0x6521213065a995a865a885b785a43274725454a251a295427542a14251429261879072907540324021408096a28642a595a48294908472437043))).map Grid.toRows)
private def box8291_8_gram7_run32 : Option (Grid 12) := box8291_8_gram7_run32Rows.map Grid.ofRows
private theorem box8291_8_gram7_run32_eq : (box8291_8_gram7_run0.bind (run row8291Orientation.signs 29 0x6521213065a995a865a885b785a43274725454a251a295427542a14251429261879072907540324021408096a28642a595a48294908472437043)) = box8291_8_gram7_run32 := by decide +kernel

private theorem box8291_8_gram7_run : box8291_8_gram1_right.bind (run row8291Orientation.signs 61 0x6521213065a995a865a885b785a43274725454a251a295427542a14251429261879072907540324021408096a28642a595a4829490847243704354a23240431060a88296a28642a582949042926180414031729021404310a28642a5829470439261403121404310a28690a48294926140312140431040314310) = box8291_8_gram7_run32 :=
  run_from_eq row8291Orientation.signs 32 29 0x6521213065a995a865a885b785a43274725454a251a295427542a14251429261879072907540324021408096a28642a595a4829490847243704354a23240431060a88296a28642a582949042926180414031729021404310a28642a5829470439261403121404310a28690a48294926140312140431040314310 box8291_8_gram7_run0_eq (box8291_8_gram7_run32_eq)

def box8291_8_gram7 : Tree 12 := .close 61 0x6521213065a995a865a885b785a43274725454a251a295427542a14251429261879072907540324021408096a28642a595a4829490847243704354a23240431060a88296a28642a582949042926180414031729021404310a28642a5829470439261403121404310a28690a48294926140312140431040314310
private theorem box8291_8_gram7_checked : box8291_8_gram7.checkToFrom row8291Orientation.signs (fun _ => false) box8291_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box8291_8_gram7_run (by decide +kernel)

def box8291_8_gram1 : Tree 12 := .split 0 0x0 0 4 (80056553395009) box8291_8_gram2 box8291_8_gram7
private theorem box8291_8_gram1_checked : box8291_8_gram1.checkToFrom row8291Orientation.signs (fun _ => false) box8291_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box8291_8_gram1_run box8291_8_gram1_left_eq box8291_8_gram1_right_eq box8291_8_gram2_checked box8291_8_gram7_checked

private def box8291_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_8_gram0_right.bind (run row8291Orientation.signs 2 0xa0644061))).map Grid.toRows)
private def box8291_8_gram8_run0 : Option (Grid 12) := box8291_8_gram8_run0Rows.map Grid.ofRows
private theorem box8291_8_gram8_run0_eq : (box8291_8_gram0_right.bind (run row8291Orientation.signs 2 0xa0644061)) = box8291_8_gram8_run0 := by decide +kernel

private theorem box8291_8_gram8_run : box8291_8_gram0_right.bind (run row8291Orientation.signs 2 0xa0644061) = box8291_8_gram8_run0 :=
  box8291_8_gram8_run0_eq

private def box8291_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_8_gram8_run0 0 0 0 4 (76380598977014) false).map Grid.toRows)
private def box8291_8_gram8_left : Option (Grid 12) := box8291_8_gram8_leftRows.map Grid.ofRows
private theorem box8291_8_gram8_left_eq : splitChild? row8291Orientation.signs box8291_8_gram8_run0 0 0 0 4 (76380598977014) false = box8291_8_gram8_left := by decide +kernel

private def box8291_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_8_gram8_run0 0 0 0 4 (76380598977014) true).map Grid.toRows)
private def box8291_8_gram8_right : Option (Grid 12) := box8291_8_gram8_rightRows.map Grid.ofRows
private theorem box8291_8_gram8_right_eq : splitChild? row8291Orientation.signs box8291_8_gram8_run0 0 0 0 4 (76380598977014) true = box8291_8_gram8_right := by decide +kernel

private theorem box8291_8_gram9_run : box8291_8_gram8_left.bind (run row8291Orientation.signs 0 0x0) = box8291_8_gram8_left :=
  run_from_zero row8291Orientation.signs 0 box8291_8_gram8_left

private def box8291_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_8_gram8_left 0 0 0 6 (160892363325204) false).map Grid.toRows)
private def box8291_8_gram9_left : Option (Grid 12) := box8291_8_gram9_leftRows.map Grid.ofRows
private theorem box8291_8_gram9_left_eq : splitChild? row8291Orientation.signs box8291_8_gram8_left 0 0 0 6 (160892363325204) false = box8291_8_gram9_left := by decide +kernel

private def box8291_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_8_gram8_left 0 0 0 6 (160892363325204) true).map Grid.toRows)
private def box8291_8_gram9_right : Option (Grid 12) := box8291_8_gram9_rightRows.map Grid.ofRows
private theorem box8291_8_gram9_right_eq : splitChild? row8291Orientation.signs box8291_8_gram8_left 0 0 0 6 (160892363325204) true = box8291_8_gram9_right := by decide +kernel

private theorem box8291_8_gram10_run : box8291_8_gram9_left.bind (run row8291Orientation.signs 0 0x0) = box8291_8_gram9_left :=
  run_from_zero row8291Orientation.signs 0 box8291_8_gram9_left

private def box8291_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_8_gram9_left 0 0 0 4 (49305816687553) false).map Grid.toRows)
private def box8291_8_gram10_left : Option (Grid 12) := box8291_8_gram10_leftRows.map Grid.ofRows
private theorem box8291_8_gram10_left_eq : splitChild? row8291Orientation.signs box8291_8_gram9_left 0 0 0 4 (49305816687553) false = box8291_8_gram10_left := by decide +kernel

private def box8291_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_8_gram9_left 0 0 0 4 (49305816687553) true).map Grid.toRows)
private def box8291_8_gram10_right : Option (Grid 12) := box8291_8_gram10_rightRows.map Grid.ofRows
private theorem box8291_8_gram10_right_eq : splitChild? row8291Orientation.signs box8291_8_gram9_left 0 0 0 4 (49305816687553) true = box8291_8_gram10_right := by decide +kernel

private def box8291_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_8_gram10_left.bind (run row8291Orientation.signs 5 0x213090a4904132404310))).map Grid.toRows)
private def box8291_8_gram11_run0 : Option (Grid 12) := box8291_8_gram11_run0Rows.map Grid.ofRows
private theorem box8291_8_gram11_run0_eq : (box8291_8_gram10_left.bind (run row8291Orientation.signs 5 0x213090a4904132404310)) = box8291_8_gram11_run0 := by decide +kernel

private theorem box8291_8_gram11_run : box8291_8_gram10_left.bind (run row8291Orientation.signs 5 0x213090a4904132404310) = box8291_8_gram11_run0 :=
  box8291_8_gram11_run0_eq

private def box8291_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_8_gram11_run0 0 0 0 6 (137782141837352) false).map Grid.toRows)
private def box8291_8_gram11_left : Option (Grid 12) := box8291_8_gram11_leftRows.map Grid.ofRows
private theorem box8291_8_gram11_left_eq : splitChild? row8291Orientation.signs box8291_8_gram11_run0 0 0 0 6 (137782141837352) false = box8291_8_gram11_left := by decide +kernel

private def box8291_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_8_gram11_run0 0 0 0 6 (137782141837352) true).map Grid.toRows)
private def box8291_8_gram11_right : Option (Grid 12) := box8291_8_gram11_rightRows.map Grid.ofRows
private theorem box8291_8_gram11_right_eq : splitChild? row8291Orientation.signs box8291_8_gram11_run0 0 0 0 6 (137782141837352) true = box8291_8_gram11_right := by decide +kernel

private def box8291_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_8_gram11_left.bind (run row8291Orientation.signs 8 0xa28654a88296a06492619260a0949064))).map Grid.toRows)
private def box8291_8_gram12_run0 : Option (Grid 12) := box8291_8_gram12_run0Rows.map Grid.ofRows
private theorem box8291_8_gram12_run0_eq : (box8291_8_gram11_left.bind (run row8291Orientation.signs 8 0xa28654a88296a06492619260a0949064)) = box8291_8_gram12_run0 := by decide +kernel

private theorem box8291_8_gram12_run : box8291_8_gram11_left.bind (run row8291Orientation.signs 8 0xa28654a88296a06492619260a0949064) = box8291_8_gram12_run0 :=
  box8291_8_gram12_run0_eq

private def box8291_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_8_gram12_run0 0 0 0 4 (35768425542822) false).map Grid.toRows)
private def box8291_8_gram12_left : Option (Grid 12) := box8291_8_gram12_leftRows.map Grid.ofRows
private theorem box8291_8_gram12_left_eq : splitChild? row8291Orientation.signs box8291_8_gram12_run0 0 0 0 4 (35768425542822) false = box8291_8_gram12_left := by decide +kernel

private def box8291_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_8_gram12_run0 0 0 0 4 (35768425542822) true).map Grid.toRows)
private def box8291_8_gram12_right : Option (Grid 12) := box8291_8_gram12_rightRows.map Grid.ofRows
private theorem box8291_8_gram12_right_eq : splitChild? row8291Orientation.signs box8291_8_gram12_run0 0 0 0 4 (35768425542822) true = box8291_8_gram12_right := by decide +kernel

private def box8291_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_8_gram12_left.bind (run row8291Orientation.signs 32 0xb28782a672a68296a2b572b5b2a5b2737542b342926154a0ba80b480a760b2407230213087a976a9b08780a6a286a076b2a591a482947064b07350a2b342769192617690ba80a740874072403240a1402140723071302130b09880a6709690a4a064b0737043426032404310))).map Grid.toRows)
private def box8291_8_gram13_run0 : Option (Grid 12) := box8291_8_gram13_run0Rows.map Grid.ofRows
private theorem box8291_8_gram13_run0_eq : (box8291_8_gram12_left.bind (run row8291Orientation.signs 32 0xb28782a672a68296a2b572b5b2a5b2737542b342926154a0ba80b480a760b2407230213087a976a9b08780a6a286a076b2a591a482947064b07350a2b342769192617690ba80a740874072403240a1402140723071302130b09880a6709690a4a064b0737043426032404310)) = box8291_8_gram13_run0 := by decide +kernel

private def box8291_8_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_8_gram13_run0.bind (run row8291Orientation.signs 22 0xb28782a672a68296a2b572b5b2a5b2737542b342926154a0ba80b480a760b2407230213087a976a9b08780a6))).map Grid.toRows)
private def box8291_8_gram13_run32 : Option (Grid 12) := box8291_8_gram13_run32Rows.map Grid.ofRows
private theorem box8291_8_gram13_run32_eq : (box8291_8_gram13_run0.bind (run row8291Orientation.signs 22 0xb28782a672a68296a2b572b5b2a5b2737542b342926154a0ba80b480a760b2407230213087a976a9b08780a6)) = box8291_8_gram13_run32 := by decide +kernel

private theorem box8291_8_gram13_run : box8291_8_gram12_left.bind (run row8291Orientation.signs 54 0xb28782a672a68296a2b572b5b2a5b2737542b342926154a0ba80b480a760b2407230213087a976a9b08780a6a286a076b2a591a482947064b07350a2b342769192617690ba80a740874072403240a1402140723071302130b09880a6709690a4a064b0737043426032404310) = box8291_8_gram13_run32 :=
  run_from_eq row8291Orientation.signs 32 22 0xb28782a672a68296a2b572b5b2a5b2737542b342926154a0ba80b480a760b2407230213087a976a9b08780a6a286a076b2a591a482947064b07350a2b342769192617690ba80a740874072403240a1402140723071302130b09880a6709690a4a064b0737043426032404310 box8291_8_gram13_run0_eq (box8291_8_gram13_run32_eq)

def box8291_8_gram13 : Tree 12 := .close 54 0xb28782a672a68296a2b572b5b2a5b2737542b342926154a0ba80b480a760b2407230213087a976a9b08780a6a286a076b2a591a482947064b07350a2b342769192617690ba80a740874072403240a1402140723071302130b09880a6709690a4a064b0737043426032404310
private theorem box8291_8_gram13_checked : box8291_8_gram13.checkToFrom row8291Orientation.signs (fun _ => false) box8291_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box8291_8_gram13_run (by decide +kernel)

private def box8291_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_8_gram12_right.bind (run row8291Orientation.signs 22 0x4075507450a2754254a0749072607540724072307096a28690a482945074704350a29261a041a14021404310))).map Grid.toRows)
private def box8291_8_gram14_run0 : Option (Grid 12) := box8291_8_gram14_run0Rows.map Grid.ofRows
private theorem box8291_8_gram14_run0_eq : (box8291_8_gram12_right.bind (run row8291Orientation.signs 22 0x4075507450a2754254a0749072607540724072307096a28690a482945074704350a29261a041a14021404310)) = box8291_8_gram14_run0 := by decide +kernel

private theorem box8291_8_gram14_run : box8291_8_gram12_right.bind (run row8291Orientation.signs 22 0x4075507450a2754254a0749072607540724072307096a28690a482945074704350a29261a041a14021404310) = box8291_8_gram14_run0 :=
  box8291_8_gram14_run0_eq

def box8291_8_gram14 : Tree 12 := .close 22 0x4075507450a2754254a0749072607540724072307096a28690a482945074704350a29261a041a14021404310
private theorem box8291_8_gram14_checked : box8291_8_gram14.checkToFrom row8291Orientation.signs (fun _ => false) box8291_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box8291_8_gram14_run (by decide +kernel)

def box8291_8_gram12 : Tree 12 := .split 8 0xa28654a88296a06492619260a0949064 0 4 (35768425542822) box8291_8_gram13 box8291_8_gram14
private theorem box8291_8_gram12_checked : box8291_8_gram12.checkToFrom row8291Orientation.signs (fun _ => false) box8291_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box8291_8_gram12_run box8291_8_gram12_left_eq box8291_8_gram12_right_eq box8291_8_gram13_checked box8291_8_gram14_checked

private def box8291_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_8_gram11_right.bind (run row8291Orientation.signs 8 0x806282949261926080a690a4a0649062))).map Grid.toRows)
private def box8291_8_gram15_run0 : Option (Grid 12) := box8291_8_gram15_run0Rows.map Grid.ofRows
private theorem box8291_8_gram15_run0_eq : (box8291_8_gram11_right.bind (run row8291Orientation.signs 8 0x806282949261926080a690a4a0649062)) = box8291_8_gram15_run0 := by decide +kernel

private theorem box8291_8_gram15_run : box8291_8_gram11_right.bind (run row8291Orientation.signs 8 0x806282949261926080a690a4a0649062) = box8291_8_gram15_run0 :=
  box8291_8_gram15_run0_eq

private def box8291_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_8_gram15_run0 0 0 0 4 (35768425542822) false).map Grid.toRows)
private def box8291_8_gram15_left : Option (Grid 12) := box8291_8_gram15_leftRows.map Grid.ofRows
private theorem box8291_8_gram15_left_eq : splitChild? row8291Orientation.signs box8291_8_gram15_run0 0 0 0 4 (35768425542822) false = box8291_8_gram15_left := by decide +kernel

private def box8291_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_8_gram15_run0 0 0 0 4 (35768425542822) true).map Grid.toRows)
private def box8291_8_gram15_right : Option (Grid 12) := box8291_8_gram15_rightRows.map Grid.ofRows
private theorem box8291_8_gram15_right_eq : splitChild? row8291Orientation.signs box8291_8_gram15_run0 0 0 0 4 (35768425542822) true = box8291_8_gram15_right := by decide +kernel

private def box8291_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_8_gram15_left.bind (run row8291Orientation.signs 26 0xa286824042a5a286824042a55320a286824042a5a286b0525042824042a550a2a28682407230a094908480647043806282404310))).map Grid.toRows)
private def box8291_8_gram16_run0 : Option (Grid 12) := box8291_8_gram16_run0Rows.map Grid.ofRows
private theorem box8291_8_gram16_run0_eq : (box8291_8_gram15_left.bind (run row8291Orientation.signs 26 0xa286824042a5a286824042a55320a286824042a5a286b0525042824042a550a2a28682407230a094908480647043806282404310)) = box8291_8_gram16_run0 := by decide +kernel

private theorem box8291_8_gram16_run : box8291_8_gram15_left.bind (run row8291Orientation.signs 26 0xa286824042a5a286824042a55320a286824042a5a286b0525042824042a550a2a28682407230a094908480647043806282404310) = box8291_8_gram16_run0 :=
  box8291_8_gram16_run0_eq

private def box8291_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_8_gram16_run0 0 0 0 6 (149337252581278) false).map Grid.toRows)
private def box8291_8_gram16_left : Option (Grid 12) := box8291_8_gram16_leftRows.map Grid.ofRows
private theorem box8291_8_gram16_left_eq : splitChild? row8291Orientation.signs box8291_8_gram16_run0 0 0 0 6 (149337252581278) false = box8291_8_gram16_left := by decide +kernel

private def box8291_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_8_gram16_run0 0 0 0 6 (149337252581278) true).map Grid.toRows)
private def box8291_8_gram16_right : Option (Grid 12) := box8291_8_gram16_rightRows.map Grid.ofRows
private theorem box8291_8_gram16_right_eq : splitChild? row8291Orientation.signs box8291_8_gram16_run0 0 0 0 6 (149337252581278) true = box8291_8_gram16_right := by decide +kernel

private def box8291_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_8_gram16_left.bind (run row8291Orientation.signs 15 0x652065a850a885b77542504285a054a0874075407240a064806454a250a2))).map Grid.toRows)
private def box8291_8_gram17_run0 : Option (Grid 12) := box8291_8_gram17_run0Rows.map Grid.ofRows
private theorem box8291_8_gram17_run0_eq : (box8291_8_gram16_left.bind (run row8291Orientation.signs 15 0x652065a850a885b77542504285a054a0874075407240a064806454a250a2)) = box8291_8_gram17_run0 := by decide +kernel

private theorem box8291_8_gram17_run : box8291_8_gram16_left.bind (run row8291Orientation.signs 15 0x652065a850a885b77542504285a054a0874075407240a064806454a250a2) = box8291_8_gram17_run0 :=
  box8291_8_gram17_run0_eq

def box8291_8_gram17 : Tree 12 := .close 15 0x652065a850a885b77542504285a054a0874075407240a064806454a250a2
private theorem box8291_8_gram17_checked : box8291_8_gram17.checkToFrom row8291Orientation.signs (fun _ => false) box8291_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box8291_8_gram17_run (by decide +kernel)

private def box8291_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_8_gram16_right.bind (run row8291Orientation.signs 32 0x65a885b785a6653275403240432087a953b742a565a250a2a792b34254a0b4807540b097a28682949084b964b24350a2b052b3426342504254a0b480824072403240a098b09780a68096b2a542a590a4a06490646320))).map Grid.toRows)
private def box8291_8_gram18_run0 : Option (Grid 12) := box8291_8_gram18_run0Rows.map Grid.ofRows
private theorem box8291_8_gram18_run0_eq : (box8291_8_gram16_right.bind (run row8291Orientation.signs 32 0x65a885b785a6653275403240432087a953b742a565a250a2a792b34254a0b4807540b097a28682949084b964b24350a2b052b3426342504254a0b480824072403240a098b09780a68096b2a542a590a4a06490646320)) = box8291_8_gram18_run0 := by decide +kernel

private def box8291_8_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_8_gram18_run0.bind (run row8291Orientation.signs 11 0x65a885b785a6653275403240432087a953b742a565a2))).map Grid.toRows)
private def box8291_8_gram18_run32 : Option (Grid 12) := box8291_8_gram18_run32Rows.map Grid.ofRows
private theorem box8291_8_gram18_run32_eq : (box8291_8_gram18_run0.bind (run row8291Orientation.signs 11 0x65a885b785a6653275403240432087a953b742a565a2)) = box8291_8_gram18_run32 := by decide +kernel

private theorem box8291_8_gram18_run : box8291_8_gram16_right.bind (run row8291Orientation.signs 43 0x65a885b785a6653275403240432087a953b742a565a250a2a792b34254a0b4807540b097a28682949084b964b24350a2b052b3426342504254a0b480824072403240a098b09780a68096b2a542a590a4a06490646320) = box8291_8_gram18_run32 :=
  run_from_eq row8291Orientation.signs 32 11 0x65a885b785a6653275403240432087a953b742a565a250a2a792b34254a0b4807540b097a28682949084b964b24350a2b052b3426342504254a0b480824072403240a098b09780a68096b2a542a590a4a06490646320 box8291_8_gram18_run0_eq (box8291_8_gram18_run32_eq)

def box8291_8_gram18 : Tree 12 := .close 43 0x65a885b785a6653275403240432087a953b742a565a250a2a792b34254a0b4807540b097a28682949084b964b24350a2b052b3426342504254a0b480824072403240a098b09780a68096b2a542a590a4a06490646320
private theorem box8291_8_gram18_checked : box8291_8_gram18.checkToFrom row8291Orientation.signs (fun _ => false) box8291_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box8291_8_gram18_run (by decide +kernel)

def box8291_8_gram16 : Tree 12 := .split 26 0xa286824042a5a286824042a55320a286824042a5a286b0525042824042a550a2a28682407230a094908480647043806282404310 0 6 (149337252581278) box8291_8_gram17 box8291_8_gram18
private theorem box8291_8_gram16_checked : box8291_8_gram16.checkToFrom row8291Orientation.signs (fun _ => false) box8291_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box8291_8_gram16_run box8291_8_gram16_left_eq box8291_8_gram16_right_eq box8291_8_gram17_checked box8291_8_gram18_checked

private def box8291_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_8_gram15_right.bind (run row8291Orientation.signs 22 0x652065a850a885b7754087a9507454a250a2a792806272407230a2868294a094a06470439042926121404310))).map Grid.toRows)
private def box8291_8_gram19_run0 : Option (Grid 12) := box8291_8_gram19_run0Rows.map Grid.ofRows
private theorem box8291_8_gram19_run0_eq : (box8291_8_gram15_right.bind (run row8291Orientation.signs 22 0x652065a850a885b7754087a9507454a250a2a792806272407230a2868294a094a06470439042926121404310)) = box8291_8_gram19_run0 := by decide +kernel

private theorem box8291_8_gram19_run : box8291_8_gram15_right.bind (run row8291Orientation.signs 22 0x652065a850a885b7754087a9507454a250a2a792806272407230a2868294a094a06470439042926121404310) = box8291_8_gram19_run0 :=
  box8291_8_gram19_run0_eq

def box8291_8_gram19 : Tree 12 := .close 22 0x652065a850a885b7754087a9507454a250a2a792806272407230a2868294a094a06470439042926121404310
private theorem box8291_8_gram19_checked : box8291_8_gram19.checkToFrom row8291Orientation.signs (fun _ => false) box8291_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box8291_8_gram19_run (by decide +kernel)

def box8291_8_gram15 : Tree 12 := .split 8 0x806282949261926080a690a4a0649062 0 4 (35768425542822) box8291_8_gram16 box8291_8_gram19
private theorem box8291_8_gram15_checked : box8291_8_gram15.checkToFrom row8291Orientation.signs (fun _ => false) box8291_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box8291_8_gram15_run box8291_8_gram15_left_eq box8291_8_gram15_right_eq box8291_8_gram16_checked box8291_8_gram19_checked

def box8291_8_gram11 : Tree 12 := .split 5 0x213090a4904132404310 0 6 (137782141837352) box8291_8_gram12 box8291_8_gram15
private theorem box8291_8_gram11_checked : box8291_8_gram11.checkToFrom row8291Orientation.signs (fun _ => false) box8291_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box8291_8_gram11_run box8291_8_gram11_left_eq box8291_8_gram11_right_eq box8291_8_gram12_checked box8291_8_gram15_checked

private def box8291_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_8_gram10_right.bind (run row8291Orientation.signs 32 0x50a4a094905454a25062a0525432324095a865a885b753b7b38783a6a28642a595a490a482946374507454a2b3426342754087a976a9a397b4878296a286b2a542a582945074b24354a250a2a792b34293429261724032402140532087a97698a28642a5a792724072308296a286829470439261634021404310))).map Grid.toRows)
private def box8291_8_gram20_run0 : Option (Grid 12) := box8291_8_gram20_run0Rows.map Grid.ofRows
private theorem box8291_8_gram20_run0_eq : (box8291_8_gram10_right.bind (run row8291Orientation.signs 32 0x50a4a094905454a25062a0525432324095a865a885b753b7b38783a6a28642a595a490a482946374507454a2b3426342754087a976a9a397b4878296a286b2a542a582945074b24354a250a2a792b34293429261724032402140532087a97698a28642a5a792724072308296a286829470439261634021404310)) = box8291_8_gram20_run0 := by decide +kernel

private def box8291_8_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_8_gram20_run0.bind (run row8291Orientation.signs 29 0x50a4a094905454a25062a0525432324095a865a885b753b7b38783a6a28642a595a490a482946374507454a2b3426342754087a976a9a397b487))).map Grid.toRows)
private def box8291_8_gram20_run32 : Option (Grid 12) := box8291_8_gram20_run32Rows.map Grid.ofRows
private theorem box8291_8_gram20_run32_eq : (box8291_8_gram20_run0.bind (run row8291Orientation.signs 29 0x50a4a094905454a25062a0525432324095a865a885b753b7b38783a6a28642a595a490a482946374507454a2b3426342754087a976a9a397b487)) = box8291_8_gram20_run32 := by decide +kernel

private theorem box8291_8_gram20_run : box8291_8_gram10_right.bind (run row8291Orientation.signs 61 0x50a4a094905454a25062a0525432324095a865a885b753b7b38783a6a28642a595a490a482946374507454a2b3426342754087a976a9a397b4878296a286b2a542a582945074b24354a250a2a792b34293429261724032402140532087a97698a28642a5a792724072308296a286829470439261634021404310) = box8291_8_gram20_run32 :=
  run_from_eq row8291Orientation.signs 32 29 0x50a4a094905454a25062a0525432324095a865a885b753b7b38783a6a28642a595a490a482946374507454a2b3426342754087a976a9a397b4878296a286b2a542a582945074b24354a250a2a792b34293429261724032402140532087a97698a28642a5a792724072308296a286829470439261634021404310 box8291_8_gram20_run0_eq (box8291_8_gram20_run32_eq)

def box8291_8_gram20 : Tree 12 := .close 61 0x50a4a094905454a25062a0525432324095a865a885b753b7b38783a6a28642a595a490a482946374507454a2b3426342754087a976a9a397b4878296a286b2a542a582945074b24354a250a2a792b34293429261724032402140532087a97698a28642a5a792724072308296a286829470439261634021404310
private theorem box8291_8_gram20_checked : box8291_8_gram20.checkToFrom row8291Orientation.signs (fun _ => false) box8291_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box8291_8_gram20_run (by decide +kernel)

def box8291_8_gram10 : Tree 12 := .split 0 0x0 0 4 (49305816687553) box8291_8_gram11 box8291_8_gram20
private theorem box8291_8_gram10_checked : box8291_8_gram10.checkToFrom row8291Orientation.signs (fun _ => false) box8291_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box8291_8_gram10_run box8291_8_gram10_left_eq box8291_8_gram10_right_eq box8291_8_gram11_checked box8291_8_gram20_checked

private def box8291_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_8_gram9_right.bind (run row8291Orientation.signs 32 0x70545473704354a243724062754253425042743254a0534072403240723054204320431053b7a28642a550a482647054704354a250a24062b342a042432175402130a286b2a542a5826454a250a2406232404310a098a28642a5829440628290a28642a58294809490626042a286928642a58290a286928680949062829092869084906282a09260a240a09880a6409690a48094a0649062))).map Grid.toRows)
private def box8291_8_gram21_run0 : Option (Grid 12) := box8291_8_gram21_run0Rows.map Grid.ofRows
private theorem box8291_8_gram21_run0_eq : (box8291_8_gram9_right.bind (run row8291Orientation.signs 32 0x70545473704354a243724062754253425042743254a0534072403240723054204320431053b7a28642a550a482647054704354a250a24062b342a042432175402130a286b2a542a5826454a250a2406232404310a098a28642a5829440628290a28642a58294809490626042a286928642a58290a286928680949062829092869084906282a09260a240a09880a6409690a48094a0649062)) = box8291_8_gram21_run0 := by decide +kernel

private def box8291_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_8_gram21_run0.bind (run row8291Orientation.signs 32 0x70545473704354a243724062754253425042743254a0534072403240723054204320431053b7a28642a550a482647054704354a250a24062b342a042432175402130a286b2a542a5826454a250a2406232404310a098a286))).map Grid.toRows)
private def box8291_8_gram21_run32 : Option (Grid 12) := box8291_8_gram21_run32Rows.map Grid.ofRows
private theorem box8291_8_gram21_run32_eq : (box8291_8_gram21_run0.bind (run row8291Orientation.signs 32 0x70545473704354a243724062754253425042743254a0534072403240723054204320431053b7a28642a550a482647054704354a250a24062b342a042432175402130a286b2a542a5826454a250a2406232404310a098a286)) = box8291_8_gram21_run32 := by decide +kernel

private def box8291_8_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_8_gram21_run32.bind (run row8291Orientation.signs 12 0x70545473704354a243724062754253425042743254a05340))).map Grid.toRows)
private def box8291_8_gram21_run64 : Option (Grid 12) := box8291_8_gram21_run64Rows.map Grid.ofRows
private theorem box8291_8_gram21_run64_eq : (box8291_8_gram21_run32.bind (run row8291Orientation.signs 12 0x70545473704354a243724062754253425042743254a05340)) = box8291_8_gram21_run64 := by decide +kernel

private theorem box8291_8_gram21_run : box8291_8_gram9_right.bind (run row8291Orientation.signs 76 0x70545473704354a243724062754253425042743254a0534072403240723054204320431053b7a28642a550a482647054704354a250a24062b342a042432175402130a286b2a542a5826454a250a2406232404310a098a28642a5829440628290a28642a58294809490626042a286928642a58290a286928680949062829092869084906282a09260a240a09880a6409690a48094a0649062) = box8291_8_gram21_run64 :=
  run_from_eq row8291Orientation.signs 32 44 0x70545473704354a243724062754253425042743254a0534072403240723054204320431053b7a28642a550a482647054704354a250a24062b342a042432175402130a286b2a542a5826454a250a2406232404310a098a28642a5829440628290a28642a58294809490626042a286928642a58290a286928680949062829092869084906282a09260a240a09880a6409690a48094a0649062 box8291_8_gram21_run0_eq (run_from_eq row8291Orientation.signs 32 12 0x70545473704354a243724062754253425042743254a0534072403240723054204320431053b7a28642a550a482647054704354a250a24062b342a042432175402130a286b2a542a5826454a250a2406232404310a098a286 box8291_8_gram21_run32_eq (box8291_8_gram21_run64_eq))

def box8291_8_gram21 : Tree 12 := .close 76 0x70545473704354a243724062754253425042743254a0534072403240723054204320431053b7a28642a550a482647054704354a250a24062b342a042432175402130a286b2a542a5826454a250a2406232404310a098a28642a5829440628290a28642a58294809490626042a286928642a58290a286928680949062829092869084906282a09260a240a09880a6409690a48094a0649062
private theorem box8291_8_gram21_checked : box8291_8_gram21.checkToFrom row8291Orientation.signs (fun _ => false) box8291_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box8291_8_gram21_run (by decide +kernel)

def box8291_8_gram9 : Tree 12 := .split 0 0x0 0 6 (160892363325204) box8291_8_gram10 box8291_8_gram21
private theorem box8291_8_gram9_checked : box8291_8_gram9.checkToFrom row8291Orientation.signs (fun _ => false) box8291_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box8291_8_gram9_run box8291_8_gram9_left_eq box8291_8_gram9_right_eq box8291_8_gram10_checked box8291_8_gram21_checked

private def box8291_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_8_gram8_right.bind (run row8291Orientation.signs 32 0x542054a995a850a885b7a0868594507454a250a2806295427542604287908296a28672b5b2a542a595a48294b2437243704354a280626042926172907540324021404310b487b38783a6a28642a58294507487908296a28642a58294908454a250a28062604292618041403121404310a28642a58294704392614031634021404310a2868294926140312140a310431090626042a04140314310))).map Grid.toRows)
private def box8291_8_gram22_run0 : Option (Grid 12) := box8291_8_gram22_run0Rows.map Grid.ofRows
private theorem box8291_8_gram22_run0_eq : (box8291_8_gram8_right.bind (run row8291Orientation.signs 32 0x542054a995a850a885b7a0868594507454a250a2806295427542604287908296a28672b5b2a542a595a48294b2437243704354a280626042926172907540324021404310b487b38783a6a28642a58294507487908296a28642a58294908454a250a28062604292618041403121404310a28642a58294704392614031634021404310a2868294926140312140a310431090626042a04140314310)) = box8291_8_gram22_run0 := by decide +kernel

private def box8291_8_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_8_gram22_run0.bind (run row8291Orientation.signs 32 0x542054a995a850a885b7a0868594507454a250a2806295427542604287908296a28672b5b2a542a595a48294b2437243704354a280626042926172907540324021404310b487b38783a6a28642a58294507487908296a28642a5))).map Grid.toRows)
private def box8291_8_gram22_run32 : Option (Grid 12) := box8291_8_gram22_run32Rows.map Grid.ofRows
private theorem box8291_8_gram22_run32_eq : (box8291_8_gram22_run0.bind (run row8291Orientation.signs 32 0x542054a995a850a885b7a0868594507454a250a2806295427542604287908296a28672b5b2a542a595a48294b2437243704354a280626042926172907540324021404310b487b38783a6a28642a58294507487908296a28642a5)) = box8291_8_gram22_run32 := by decide +kernel

private def box8291_8_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_8_gram22_run32.bind (run row8291Orientation.signs 13 0x542054a995a850a885b7a0868594507454a250a2806295427542))).map Grid.toRows)
private def box8291_8_gram22_run64 : Option (Grid 12) := box8291_8_gram22_run64Rows.map Grid.ofRows
private theorem box8291_8_gram22_run64_eq : (box8291_8_gram22_run32.bind (run row8291Orientation.signs 13 0x542054a995a850a885b7a0868594507454a250a2806295427542)) = box8291_8_gram22_run64 := by decide +kernel

private theorem box8291_8_gram22_run : box8291_8_gram8_right.bind (run row8291Orientation.signs 77 0x542054a995a850a885b7a0868594507454a250a2806295427542604287908296a28672b5b2a542a595a48294b2437243704354a280626042926172907540324021404310b487b38783a6a28642a58294507487908296a28642a58294908454a250a28062604292618041403121404310a28642a58294704392614031634021404310a2868294926140312140a310431090626042a04140314310) = box8291_8_gram22_run64 :=
  run_from_eq row8291Orientation.signs 32 45 0x542054a995a850a885b7a0868594507454a250a2806295427542604287908296a28672b5b2a542a595a48294b2437243704354a280626042926172907540324021404310b487b38783a6a28642a58294507487908296a28642a58294908454a250a28062604292618041403121404310a28642a58294704392614031634021404310a2868294926140312140a310431090626042a04140314310 box8291_8_gram22_run0_eq (run_from_eq row8291Orientation.signs 32 13 0x542054a995a850a885b7a0868594507454a250a2806295427542604287908296a28672b5b2a542a595a48294b2437243704354a280626042926172907540324021404310b487b38783a6a28642a58294507487908296a28642a5 box8291_8_gram22_run32_eq (box8291_8_gram22_run64_eq))

def box8291_8_gram22 : Tree 12 := .close 77 0x542054a995a850a885b7a0868594507454a250a2806295427542604287908296a28672b5b2a542a595a48294b2437243704354a280626042926172907540324021404310b487b38783a6a28642a58294507487908296a28642a58294908454a250a28062604292618041403121404310a28642a58294704392614031634021404310a2868294926140312140a310431090626042a04140314310
private theorem box8291_8_gram22_checked : box8291_8_gram22.checkToFrom row8291Orientation.signs (fun _ => false) box8291_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box8291_8_gram22_run (by decide +kernel)

def box8291_8_gram8 : Tree 12 := .split 2 0xa0644061 0 4 (76380598977014) box8291_8_gram9 box8291_8_gram22
private theorem box8291_8_gram8_checked : box8291_8_gram8.checkToFrom row8291Orientation.signs (fun _ => false) box8291_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box8291_8_gram8_run box8291_8_gram8_left_eq box8291_8_gram8_right_eq box8291_8_gram9_checked box8291_8_gram22_checked

def box8291_8_gram0 : Tree 12 := .split 17 0x32107031b964714343714021214087a9b4a892a682a6a28651a4a864b2548341a041 0 6 (114671920349500) box8291_8_gram1 box8291_8_gram8
private theorem box8291_8_gram0_checked : box8291_8_gram0.checkToFrom row8291Orientation.signs (fun _ => false) box8291_8_start = true :=
  Tree.checkToFrom_split_eq box8291_8_gram0_run box8291_8_gram0_left_eq box8291_8_gram0_right_eq box8291_8_gram1_checked box8291_8_gram8_checked

def box8291_8 : CoherenceTree 12 := .box box8291_8_gram0

theorem box8291_8_checked : box8291_8.withAngles row8291Pattern row8291Orientation.signs row8291Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8291Pattern) (s := row8291Orientation.signs) (cuts := row8291Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box8291_8_gram0)
    box8291_8_start_eq box8291_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
