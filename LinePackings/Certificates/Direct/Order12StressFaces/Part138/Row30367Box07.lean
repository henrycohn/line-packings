module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30367Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30367Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30367 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30367_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30367Pattern row30367Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box30367_7_start : Option (Grid 12) := box30367_7_startRows.map Grid.ofRows
private theorem box30367_7_start_eq : (some (angleStart row30367Pattern row30367Cuts (206373934487043, 206743370393976))) = box30367_7_start := by decide +kernel

private def box30367_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_7_start.bind (run row30367Orientation.signs 32 0x4081816074b995b796a774a665a2a6826082b4818160824075a995b7608240818120821075a953a895b792a581a582b5a1b5b2a585ba21ba75a995b7ba97a3864386408663846084a342))).map Grid.toRows)
private def box30367_7_gram0_run0 : Option (Grid 12) := box30367_7_gram0_run0Rows.map Grid.ofRows
private theorem box30367_7_gram0_run0_eq : (box30367_7_start.bind (run row30367Orientation.signs 32 0x4081816074b995b796a774a665a2a6826082b4818160824075a995b7608240818120821075a953a895b792a581a582b5a1b5b2a585ba21ba75a995b7ba97a3864386408663846084a342)) = box30367_7_gram0_run0 := by decide +kernel

private def box30367_7_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_7_gram0_run0.bind (run row30367Orientation.signs 5 0x4081816074b995b796a7))).map Grid.toRows)
private def box30367_7_gram0_run32 : Option (Grid 12) := box30367_7_gram0_run32Rows.map Grid.ofRows
private theorem box30367_7_gram0_run32_eq : (box30367_7_gram0_run0.bind (run row30367Orientation.signs 5 0x4081816074b995b796a7)) = box30367_7_gram0_run32 := by decide +kernel

private theorem box30367_7_gram0_run : box30367_7_start.bind (run row30367Orientation.signs 37 0x4081816074b995b796a774a665a2a6826082b4818160824075a995b7608240818120821075a953a895b792a581a582b5a1b5b2a585ba21ba75a995b7ba97a3864386408663846084a342) = box30367_7_gram0_run32 :=
  run_from_eq row30367Orientation.signs 32 5 0x4081816074b995b796a774a665a2a6826082b4818160824075a995b7608240818120821075a953a895b792a581a582b5a1b5b2a585ba21ba75a995b7ba97a3864386408663846084a342 box30367_7_gram0_run0_eq (box30367_7_gram0_run32_eq)

private def box30367_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_7_gram0_run32 0 0 5 6 (112245169881035) false).map Grid.toRows)
private def box30367_7_gram0_left : Option (Grid 12) := box30367_7_gram0_leftRows.map Grid.ofRows
private theorem box30367_7_gram0_left_eq : splitChild? row30367Orientation.signs box30367_7_gram0_run32 0 0 5 6 (112245169881035) false = box30367_7_gram0_left := by decide +kernel

private def box30367_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_7_gram0_run32 0 0 5 6 (112245169881035) true).map Grid.toRows)
private def box30367_7_gram0_right : Option (Grid 12) := box30367_7_gram0_rightRows.map Grid.ofRows
private theorem box30367_7_gram0_right_eq : splitChild? row30367Orientation.signs box30367_7_gram0_run32 0 0 5 6 (112245169881035) true = box30367_7_gram0_right := by decide +kernel

private def box30367_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_7_gram0_left.bind (run row30367Orientation.signs 11 0x5492816092ba96a792b6538696b5b265a68260828240))).map Grid.toRows)
private def box30367_7_gram1_run0 : Option (Grid 12) := box30367_7_gram1_run0Rows.map Grid.ofRows
private theorem box30367_7_gram1_run0_eq : (box30367_7_gram0_left.bind (run row30367Orientation.signs 11 0x5492816092ba96a792b6538696b5b265a68260828240)) = box30367_7_gram1_run0 := by decide +kernel

private theorem box30367_7_gram1_run : box30367_7_gram0_left.bind (run row30367Orientation.signs 11 0x5492816092ba96a792b6538696b5b265a68260828240) = box30367_7_gram1_run0 :=
  box30367_7_gram1_run0_eq

private def box30367_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_7_gram1_run0 0 0 4 5 (97154810979457) false).map Grid.toRows)
private def box30367_7_gram1_left : Option (Grid 12) := box30367_7_gram1_leftRows.map Grid.ofRows
private theorem box30367_7_gram1_left_eq : splitChild? row30367Orientation.signs box30367_7_gram1_run0 0 0 4 5 (97154810979457) false = box30367_7_gram1_left := by decide +kernel

private def box30367_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_7_gram1_run0 0 0 4 5 (97154810979457) true).map Grid.toRows)
private def box30367_7_gram1_right : Option (Grid 12) := box30367_7_gram1_rightRows.map Grid.ofRows
private theorem box30367_7_gram1_right_eq : splitChild? row30367Orientation.signs box30367_7_gram1_run0 0 0 4 5 (97154810979457) true = box30367_7_gram1_right := by decide +kernel

private def box30367_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_7_gram1_left.bind (run row30367Orientation.signs 3 0xb37553845084))).map Grid.toRows)
private def box30367_7_gram2_run0 : Option (Grid 12) := box30367_7_gram2_run0Rows.map Grid.ofRows
private theorem box30367_7_gram2_run0_eq : (box30367_7_gram1_left.bind (run row30367Orientation.signs 3 0xb37553845084)) = box30367_7_gram2_run0 := by decide +kernel

private theorem box30367_7_gram2_run : box30367_7_gram1_left.bind (run row30367Orientation.signs 3 0xb37553845084) = box30367_7_gram2_run0 :=
  box30367_7_gram2_run0_eq

private def box30367_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_7_gram2_run0 0 0 5 6 (71387459200292) false).map Grid.toRows)
private def box30367_7_gram2_left : Option (Grid 12) := box30367_7_gram2_leftRows.map Grid.ofRows
private theorem box30367_7_gram2_left_eq : splitChild? row30367Orientation.signs box30367_7_gram2_run0 0 0 5 6 (71387459200292) false = box30367_7_gram2_left := by decide +kernel

private def box30367_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_7_gram2_run0 0 0 5 6 (71387459200292) true).map Grid.toRows)
private def box30367_7_gram2_right : Option (Grid 12) := box30367_7_gram2_rightRows.map Grid.ofRows
private theorem box30367_7_gram2_right_eq : splitChild? row30367Orientation.signs box30367_7_gram2_run0 0 0 5 6 (71387459200292) true = box30367_7_gram2_right := by decide +kernel

private def box30367_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_7_gram2_left.bind (run row30367Orientation.signs 32 0x843143b081b031b0b180b46043b9816561a43184a15465b2a682b052b481b381b081408181b031603120a697328696b582b5b2658165b0655062b05260525061))).map Grid.toRows)
private def box30367_7_gram3_run0 : Option (Grid 12) := box30367_7_gram3_run0Rows.map Grid.ofRows
private theorem box30367_7_gram3_run0_eq : (box30367_7_gram2_left.bind (run row30367Orientation.signs 32 0x843143b081b031b0b180b46043b9816561a43184a15465b2a682b052b481b381b081408181b031603120a697328696b582b5b2658165b0655062b05260525061)) = box30367_7_gram3_run0 := by decide +kernel

private theorem box30367_7_gram3_run : box30367_7_gram2_left.bind (run row30367Orientation.signs 32 0x843143b081b031b0b180b46043b9816561a43184a15465b2a682b052b481b381b081408181b031603120a697328696b582b5b2658165b0655062b05260525061) = box30367_7_gram3_run0 :=
  box30367_7_gram3_run0_eq

def box30367_7_gram3 : Tree 12 := .close 32 0x843143b081b031b0b180b46043b9816561a43184a15465b2a682b052b481b381b081408181b031603120a697328696b582b5b2658165b0655062b05260525061
private theorem box30367_7_gram3_checked : box30367_7_gram3.checkToFrom row30367Orientation.signs (fun _ => false) box30367_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box30367_7_gram3_run (by decide +kernel)

private def box30367_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_7_gram2_right.bind (run row30367Orientation.signs 1 0x7165))).map Grid.toRows)
private def box30367_7_gram4_run0 : Option (Grid 12) := box30367_7_gram4_run0Rows.map Grid.ofRows
private theorem box30367_7_gram4_run0_eq : (box30367_7_gram2_right.bind (run row30367Orientation.signs 1 0x7165)) = box30367_7_gram4_run0 := by decide +kernel

private theorem box30367_7_gram4_run : box30367_7_gram2_right.bind (run row30367Orientation.signs 1 0x7165) = box30367_7_gram4_run0 :=
  box30367_7_gram4_run0_eq

private def box30367_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_7_gram4_run0 0 0 4 5 (61345513171734) false).map Grid.toRows)
private def box30367_7_gram4_left : Option (Grid 12) := box30367_7_gram4_leftRows.map Grid.ofRows
private theorem box30367_7_gram4_left_eq : splitChild? row30367Orientation.signs box30367_7_gram4_run0 0 0 4 5 (61345513171734) false = box30367_7_gram4_left := by decide +kernel

private def box30367_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_7_gram4_run0 0 0 4 5 (61345513171734) true).map Grid.toRows)
private def box30367_7_gram4_right : Option (Grid 12) := box30367_7_gram4_rightRows.map Grid.ofRows
private theorem box30367_7_gram4_right_eq : splitChild? row30367Orientation.signs box30367_7_gram4_run0 0 0 4 5 (61345513171734) true = box30367_7_gram4_right := by decide +kernel

private def box30367_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_7_gram4_left.bind (run row30367Orientation.signs 1 0xa154))).map Grid.toRows)
private def box30367_7_gram5_run0 : Option (Grid 12) := box30367_7_gram5_run0Rows.map Grid.ofRows
private theorem box30367_7_gram5_run0_eq : (box30367_7_gram4_left.bind (run row30367Orientation.signs 1 0xa154)) = box30367_7_gram5_run0 := by decide +kernel

private theorem box30367_7_gram5_run : box30367_7_gram4_left.bind (run row30367Orientation.signs 1 0xa154) = box30367_7_gram5_run0 :=
  box30367_7_gram5_run0_eq

def box30367_7_gram5 : Tree 12 := .close 1 0xa154
private theorem box30367_7_gram5_checked : box30367_7_gram5.checkToFrom row30367Orientation.signs (fun _ => false) box30367_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box30367_7_gram5_run (by decide +kernel)

private def box30367_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_7_gram4_right.bind (run row30367Orientation.signs 13 0x85baa3957295917571a45384ba97978398657465986487549254))).map Grid.toRows)
private def box30367_7_gram6_run0 : Option (Grid 12) := box30367_7_gram6_run0Rows.map Grid.ofRows
private theorem box30367_7_gram6_run0_eq : (box30367_7_gram4_right.bind (run row30367Orientation.signs 13 0x85baa3957295917571a45384ba97978398657465986487549254)) = box30367_7_gram6_run0 := by decide +kernel

private theorem box30367_7_gram6_run : box30367_7_gram4_right.bind (run row30367Orientation.signs 13 0x85baa3957295917571a45384ba97978398657465986487549254) = box30367_7_gram6_run0 :=
  box30367_7_gram6_run0_eq

private def box30367_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_7_gram6_run0 0 0 5 6 (91816314540663) false).map Grid.toRows)
private def box30367_7_gram6_left : Option (Grid 12) := box30367_7_gram6_leftRows.map Grid.ofRows
private theorem box30367_7_gram6_left_eq : splitChild? row30367Orientation.signs box30367_7_gram6_run0 0 0 5 6 (91816314540663) false = box30367_7_gram6_left := by decide +kernel

private def box30367_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_7_gram6_run0 0 0 5 6 (91816314540663) true).map Grid.toRows)
private def box30367_7_gram6_right : Option (Grid 12) := box30367_7_gram6_rightRows.map Grid.ofRows
private theorem box30367_7_gram6_right_eq : splitChild? row30367Orientation.signs box30367_7_gram6_run0 0 0 5 6 (91816314540663) true = box30367_7_gram6_right := by decide +kernel

private def box30367_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_7_gram6_left.bind (run row30367Orientation.signs 32 0x53b8b3a8b385a3858593a38253626352b38131603240312053a8328698b5a3753184a3826082408253626052504240813240812082105386427682b581a5986572652165328440812180))).map Grid.toRows)
private def box30367_7_gram7_run0 : Option (Grid 12) := box30367_7_gram7_run0Rows.map Grid.ofRows
private theorem box30367_7_gram7_run0_eq : (box30367_7_gram6_left.bind (run row30367Orientation.signs 32 0x53b8b3a8b385a3858593a38253626352b38131603240312053a8328698b5a3753184a3826082408253626052504240813240812082105386427682b581a5986572652165328440812180)) = box30367_7_gram7_run0 := by decide +kernel

private def box30367_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_7_gram7_run0.bind (run row30367Orientation.signs 5 0x53b8b3a8b385a3858593))).map Grid.toRows)
private def box30367_7_gram7_run32 : Option (Grid 12) := box30367_7_gram7_run32Rows.map Grid.ofRows
private theorem box30367_7_gram7_run32_eq : (box30367_7_gram7_run0.bind (run row30367Orientation.signs 5 0x53b8b3a8b385a3858593)) = box30367_7_gram7_run32 := by decide +kernel

private theorem box30367_7_gram7_run : box30367_7_gram6_left.bind (run row30367Orientation.signs 37 0x53b8b3a8b385a3858593a38253626352b38131603240312053a8328698b5a3753184a3826082408253626052504240813240812082105386427682b581a5986572652165328440812180) = box30367_7_gram7_run32 :=
  run_from_eq row30367Orientation.signs 32 5 0x53b8b3a8b385a3858593a38253626352b38131603240312053a8328698b5a3753184a3826082408253626052504240813240812082105386427682b581a5986572652165328440812180 box30367_7_gram7_run0_eq (box30367_7_gram7_run32_eq)

def box30367_7_gram7 : Tree 12 := .close 37 0x53b8b3a8b385a3858593a38253626352b38131603240312053a8328698b5a3753184a3826082408253626052504240813240812082105386427682b581a5986572652165328440812180
private theorem box30367_7_gram7_checked : box30367_7_gram7.checkToFrom row30367Orientation.signs (fun _ => false) box30367_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box30367_7_gram7_run (by decide +kernel)

private def box30367_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_7_gram6_right.bind (run row30367Orientation.signs 11 0x842121808120427682b57465b2657265216561949654))).map Grid.toRows)
private def box30367_7_gram8_run0 : Option (Grid 12) := box30367_7_gram8_run0Rows.map Grid.ofRows
private theorem box30367_7_gram8_run0_eq : (box30367_7_gram6_right.bind (run row30367Orientation.signs 11 0x842121808120427682b57465b2657265216561949654)) = box30367_7_gram8_run0 := by decide +kernel

private theorem box30367_7_gram8_run : box30367_7_gram6_right.bind (run row30367Orientation.signs 11 0x842121808120427682b57465b2657265216561949654) = box30367_7_gram8_run0 :=
  box30367_7_gram8_run0_eq

def box30367_7_gram8 : Tree 12 := .close 11 0x842121808120427682b57465b2657265216561949654
private theorem box30367_7_gram8_checked : box30367_7_gram8.checkToFrom row30367Orientation.signs (fun _ => false) box30367_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box30367_7_gram8_run (by decide +kernel)

def box30367_7_gram6 : Tree 12 := .split 13 0x85baa3957295917571a45384ba97978398657465986487549254 5 6 (91816314540663) box30367_7_gram7 box30367_7_gram8
private theorem box30367_7_gram6_checked : box30367_7_gram6.checkToFrom row30367Orientation.signs (fun _ => false) box30367_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box30367_7_gram6_run box30367_7_gram6_left_eq box30367_7_gram6_right_eq box30367_7_gram7_checked box30367_7_gram8_checked

def box30367_7_gram4 : Tree 12 := .split 1 0x7165 4 5 (61345513171734) box30367_7_gram5 box30367_7_gram6
private theorem box30367_7_gram4_checked : box30367_7_gram4.checkToFrom row30367Orientation.signs (fun _ => false) box30367_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box30367_7_gram4_run box30367_7_gram4_left_eq box30367_7_gram4_right_eq box30367_7_gram5_checked box30367_7_gram6_checked

def box30367_7_gram2 : Tree 12 := .split 3 0xb37553845084 5 6 (71387459200292) box30367_7_gram3 box30367_7_gram4
private theorem box30367_7_gram2_checked : box30367_7_gram2.checkToFrom row30367Orientation.signs (fun _ => false) box30367_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box30367_7_gram2_run box30367_7_gram2_left_eq box30367_7_gram2_right_eq box30367_7_gram3_checked box30367_7_gram4_checked

private def box30367_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_7_gram1_right.bind (run row30367Orientation.signs 32 0x81a5a15454926082824092b6965440818160549260828240312096a792b681a59654a1545492a6824081218081608240324096a792b681a59654a1545492a68260824081824092b681a59654a1545492408192b681a59654a154549292b69654549292b69654549232a992b696549254))).map Grid.toRows)
private def box30367_7_gram9_run0 : Option (Grid 12) := box30367_7_gram9_run0Rows.map Grid.ofRows
private theorem box30367_7_gram9_run0_eq : (box30367_7_gram1_right.bind (run row30367Orientation.signs 32 0x81a5a15454926082824092b6965440818160549260828240312096a792b681a59654a1545492a6824081218081608240324096a792b681a59654a1545492a68260824081824092b681a59654a1545492408192b681a59654a154549292b69654549292b69654549232a992b696549254)) = box30367_7_gram9_run0 := by decide +kernel

private def box30367_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_7_gram9_run0.bind (run row30367Orientation.signs 24 0x81a5a15454926082824092b6965440818160549260828240312096a792b681a59654a1545492a6824081218081608240))).map Grid.toRows)
private def box30367_7_gram9_run32 : Option (Grid 12) := box30367_7_gram9_run32Rows.map Grid.ofRows
private theorem box30367_7_gram9_run32_eq : (box30367_7_gram9_run0.bind (run row30367Orientation.signs 24 0x81a5a15454926082824092b6965440818160549260828240312096a792b681a59654a1545492a6824081218081608240)) = box30367_7_gram9_run32 := by decide +kernel

private theorem box30367_7_gram9_run : box30367_7_gram1_right.bind (run row30367Orientation.signs 56 0x81a5a15454926082824092b6965440818160549260828240312096a792b681a59654a1545492a6824081218081608240324096a792b681a59654a1545492a68260824081824092b681a59654a1545492408192b681a59654a154549292b69654549292b69654549232a992b696549254) = box30367_7_gram9_run32 :=
  run_from_eq row30367Orientation.signs 32 24 0x81a5a15454926082824092b6965440818160549260828240312096a792b681a59654a1545492a6824081218081608240324096a792b681a59654a1545492a68260824081824092b681a59654a1545492408192b681a59654a154549292b69654549292b69654549232a992b696549254 box30367_7_gram9_run0_eq (box30367_7_gram9_run32_eq)

private def box30367_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_7_gram9_run32 0 0 5 6 (68890692622523) false).map Grid.toRows)
private def box30367_7_gram9_left : Option (Grid 12) := box30367_7_gram9_leftRows.map Grid.ofRows
private theorem box30367_7_gram9_left_eq : splitChild? row30367Orientation.signs box30367_7_gram9_run32 0 0 5 6 (68890692622523) false = box30367_7_gram9_left := by decide +kernel

private def box30367_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_7_gram9_run32 0 0 5 6 (68890692622523) true).map Grid.toRows)
private def box30367_7_gram9_right : Option (Grid 12) := box30367_7_gram9_rightRows.map Grid.ofRows
private theorem box30367_7_gram9_right_eq : splitChild? row30367Orientation.signs box30367_7_gram9_run32 0 0 5 6 (68890692622523) true = box30367_7_gram9_right := by decide +kernel

private def box30367_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_7_gram9_left.bind (run row30367Orientation.signs 11 0x90849853534131605386318698653184605250618160))).map Grid.toRows)
private def box30367_7_gram10_run0 : Option (Grid 12) := box30367_7_gram10_run0Rows.map Grid.ofRows
private theorem box30367_7_gram10_run0_eq : (box30367_7_gram9_left.bind (run row30367Orientation.signs 11 0x90849853534131605386318698653184605250618160)) = box30367_7_gram10_run0 := by decide +kernel

private theorem box30367_7_gram10_run : box30367_7_gram9_left.bind (run row30367Orientation.signs 11 0x90849853534131605386318698653184605250618160) = box30367_7_gram10_run0 :=
  box30367_7_gram10_run0_eq

def box30367_7_gram10 : Tree 12 := .close 11 0x90849853534131605386318698653184605250618160
private theorem box30367_7_gram10_checked : box30367_7_gram10.checkToFrom row30367Orientation.signs (fun _ => false) box30367_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box30367_7_gram10_run (by decide +kernel)

private def box30367_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_7_gram9_right.bind (run row30367Orientation.signs 32 0xa395a3855384a964a65496548593958398a284a254924392a382a94298325341316082403240a69792b65386427674a56395729574653165318496545463975353626081408181603240))).map Grid.toRows)
private def box30367_7_gram11_run0 : Option (Grid 12) := box30367_7_gram11_run0Rows.map Grid.ofRows
private theorem box30367_7_gram11_run0_eq : (box30367_7_gram9_right.bind (run row30367Orientation.signs 32 0xa395a3855384a964a65496548593958398a284a254924392a382a94298325341316082403240a69792b65386427674a56395729574653165318496545463975353626081408181603240)) = box30367_7_gram11_run0 := by decide +kernel

private def box30367_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_7_gram11_run0.bind (run row30367Orientation.signs 5 0xa395a3855384a964a654))).map Grid.toRows)
private def box30367_7_gram11_run32 : Option (Grid 12) := box30367_7_gram11_run32Rows.map Grid.ofRows
private theorem box30367_7_gram11_run32_eq : (box30367_7_gram11_run0.bind (run row30367Orientation.signs 5 0xa395a3855384a964a654)) = box30367_7_gram11_run32 := by decide +kernel

private theorem box30367_7_gram11_run : box30367_7_gram9_right.bind (run row30367Orientation.signs 37 0xa395a3855384a964a65496548593958398a284a254924392a382a94298325341316082403240a69792b65386427674a56395729574653165318496545463975353626081408181603240) = box30367_7_gram11_run32 :=
  run_from_eq row30367Orientation.signs 32 5 0xa395a3855384a964a65496548593958398a284a254924392a382a94298325341316082403240a69792b65386427674a56395729574653165318496545463975353626081408181603240 box30367_7_gram11_run0_eq (box30367_7_gram11_run32_eq)

def box30367_7_gram11 : Tree 12 := .close 37 0xa395a3855384a964a65496548593958398a284a254924392a382a94298325341316082403240a69792b65386427674a56395729574653165318496545463975353626081408181603240
private theorem box30367_7_gram11_checked : box30367_7_gram11.checkToFrom row30367Orientation.signs (fun _ => false) box30367_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box30367_7_gram11_run (by decide +kernel)

def box30367_7_gram9 : Tree 12 := .split 56 0x81a5a15454926082824092b6965440818160549260828240312096a792b681a59654a1545492a6824081218081608240324096a792b681a59654a1545492a68260824081824092b681a59654a1545492408192b681a59654a154549292b69654549292b69654549232a992b696549254 5 6 (68890692622523) box30367_7_gram10 box30367_7_gram11
private theorem box30367_7_gram9_checked : box30367_7_gram9.checkToFrom row30367Orientation.signs (fun _ => false) box30367_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box30367_7_gram9_run box30367_7_gram9_left_eq box30367_7_gram9_right_eq box30367_7_gram10_checked box30367_7_gram11_checked

def box30367_7_gram1 : Tree 12 := .split 11 0x5492816092ba96a792b6538696b5b265a68260828240 4 5 (97154810979457) box30367_7_gram2 box30367_7_gram9
private theorem box30367_7_gram1_checked : box30367_7_gram1.checkToFrom row30367Orientation.signs (fun _ => false) box30367_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box30367_7_gram1_run box30367_7_gram1_left_eq box30367_7_gram1_right_eq box30367_7_gram2_checked box30367_7_gram9_checked

private def box30367_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_7_gram0_right.bind (run row30367Orientation.signs 29 0x8741873184313160812074b9218682b56175b26571a4318481436052b4816571504181603160824071baa1b731b754767465716571a460525061))).map Grid.toRows)
private def box30367_7_gram12_run0 : Option (Grid 12) := box30367_7_gram12_run0Rows.map Grid.ofRows
private theorem box30367_7_gram12_run0_eq : (box30367_7_gram0_right.bind (run row30367Orientation.signs 29 0x8741873184313160812074b9218682b56175b26571a4318481436052b4816571504181603160824071baa1b731b754767465716571a460525061)) = box30367_7_gram12_run0 := by decide +kernel

private theorem box30367_7_gram12_run : box30367_7_gram0_right.bind (run row30367Orientation.signs 29 0x8741873184313160812074b9218682b56175b26571a4318481436052b4816571504181603160824071baa1b731b754767465716571a460525061) = box30367_7_gram12_run0 :=
  box30367_7_gram12_run0_eq

def box30367_7_gram12 : Tree 12 := .close 29 0x8741873184313160812074b9218682b56175b26571a4318481436052b4816571504181603160824071baa1b731b754767465716571a460525061
private theorem box30367_7_gram12_checked : box30367_7_gram12.checkToFrom row30367Orientation.signs (fun _ => false) box30367_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box30367_7_gram12_run (by decide +kernel)

def box30367_7_gram0 : Tree 12 := .split 37 0x4081816074b995b796a774a665a2a6826082b4818160824075a995b7608240818120821075a953a895b792a581a582b5a1b5b2a585ba21ba75a995b7ba97a3864386408663846084a342 5 6 (112245169881035) box30367_7_gram1 box30367_7_gram12
private theorem box30367_7_gram0_checked : box30367_7_gram0.checkToFrom row30367Orientation.signs (fun _ => false) box30367_7_start = true :=
  Tree.checkToFrom_split_eq box30367_7_gram0_run box30367_7_gram0_left_eq box30367_7_gram0_right_eq box30367_7_gram1_checked box30367_7_gram12_checked

def box30367_7 : CoherenceTree 12 := .box box30367_7_gram0

theorem box30367_7_checked : box30367_7.withAngles row30367Pattern row30367Orientation.signs row30367Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30367Pattern) (s := row30367Orientation.signs) (cuts := row30367Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box30367_7_gram0)
    box30367_7_start_eq box30367_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
