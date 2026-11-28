module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27086 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27086_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27086Pattern row27086Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box27086_10_start : Option (Grid 12) := box27086_10_startRows.map Grid.ofRows
private theorem box27086_10_start_eq : (some (angleStart row27086Pattern row27086Cuts (207482242207841, 207851678114774))) = box27086_10_start := by decide +kernel

private def box27086_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_10_start.bind (run row27086Orientation.signs 13 0xa2533210215064baa986a0b4a573a043b0526052904150212150))).map Grid.toRows)
private def box27086_10_gram0_run0 : Option (Grid 12) := box27086_10_gram0_run0Rows.map Grid.ofRows
private theorem box27086_10_gram0_run0_eq : (box27086_10_start.bind (run row27086Orientation.signs 13 0xa2533210215064baa986a0b4a573a043b0526052904150212150)) = box27086_10_gram0_run0 := by decide +kernel

private theorem box27086_10_gram0_run : box27086_10_start.bind (run row27086Orientation.signs 13 0xa2533210215064baa986a0b4a573a043b0526052904150212150) = box27086_10_gram0_run0 :=
  box27086_10_gram0_run0_eq

private def box27086_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_10_gram0_run0 0 0 0 6 (119709687726510) false).map Grid.toRows)
private def box27086_10_gram0_left : Option (Grid 12) := box27086_10_gram0_leftRows.map Grid.ofRows
private theorem box27086_10_gram0_left_eq : splitChild? row27086Orientation.signs box27086_10_gram0_run0 0 0 0 6 (119709687726510) false = box27086_10_gram0_left := by decide +kernel

private def box27086_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_10_gram0_run0 0 0 0 6 (119709687726510) true).map Grid.toRows)
private def box27086_10_gram0_right : Option (Grid 12) := box27086_10_gram0_rightRows.map Grid.ofRows
private theorem box27086_10_gram0_right_eq : splitChild? row27086Orientation.signs box27086_10_gram0_run0 0 0 0 6 (119709687726510) true = box27086_10_gram0_right := by decide +kernel

private def box27086_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_10_gram0_left.bind (run row27086Orientation.signs 2 0xa0629062))).map Grid.toRows)
private def box27086_10_gram1_run0 : Option (Grid 12) := box27086_10_gram1_run0Rows.map Grid.ofRows
private theorem box27086_10_gram1_run0_eq : (box27086_10_gram0_left.bind (run row27086Orientation.signs 2 0xa0629062)) = box27086_10_gram1_run0 := by decide +kernel

private theorem box27086_10_gram1_run : box27086_10_gram0_left.bind (run row27086Orientation.signs 2 0xa0629062) = box27086_10_gram1_run0 :=
  box27086_10_gram1_run0_eq

private def box27086_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_10_gram1_run0 0 0 4 6 (-130641247215583) false).map Grid.toRows)
private def box27086_10_gram1_left : Option (Grid 12) := box27086_10_gram1_leftRows.map Grid.ofRows
private theorem box27086_10_gram1_left_eq : splitChild? row27086Orientation.signs box27086_10_gram1_run0 0 0 4 6 (-130641247215583) false = box27086_10_gram1_left := by decide +kernel

private def box27086_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_10_gram1_run0 0 0 4 6 (-130641247215583) true).map Grid.toRows)
private def box27086_10_gram1_right : Option (Grid 12) := box27086_10_gram1_rightRows.map Grid.ofRows
private theorem box27086_10_gram1_right_eq : splitChild? row27086Orientation.signs box27086_10_gram1_run0 0 0 4 6 (-130641247215583) true = box27086_10_gram1_right := by decide +kernel

private def box27086_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_10_gram1_left.bind (run row27086Orientation.signs 7 0x60a4a064a06264a060a4a06260a4))).map Grid.toRows)
private def box27086_10_gram2_run0 : Option (Grid 12) := box27086_10_gram2_run0Rows.map Grid.ofRows
private theorem box27086_10_gram2_run0_eq : (box27086_10_gram1_left.bind (run row27086Orientation.signs 7 0x60a4a064a06264a060a4a06260a4)) = box27086_10_gram2_run0 := by decide +kernel

private theorem box27086_10_gram2_run : box27086_10_gram1_left.bind (run row27086Orientation.signs 7 0x60a4a064a06264a060a4a06260a4) = box27086_10_gram2_run0 :=
  box27086_10_gram2_run0_eq

def box27086_10_gram2 : Tree 12 := .close 7 0x60a4a064a06264a060a4a06260a4
private theorem box27086_10_gram2_checked : box27086_10_gram2.checkToFrom row27086Orientation.signs (fun _ => false) box27086_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box27086_10_gram2_run (by decide +kernel)

private def box27086_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_10_gram1_right.bind (run row27086Orientation.signs 13 0x94624291423142a06490a2902190a940914042a690a690a4a964))).map Grid.toRows)
private def box27086_10_gram3_run0 : Option (Grid 12) := box27086_10_gram3_run0Rows.map Grid.ofRows
private theorem box27086_10_gram3_run0_eq : (box27086_10_gram1_right.bind (run row27086Orientation.signs 13 0x94624291423142a06490a2902190a940914042a690a690a4a964)) = box27086_10_gram3_run0 := by decide +kernel

private theorem box27086_10_gram3_run : box27086_10_gram1_right.bind (run row27086Orientation.signs 13 0x94624291423142a06490a2902190a940914042a690a690a4a964) = box27086_10_gram3_run0 :=
  box27086_10_gram3_run0_eq

def box27086_10_gram3 : Tree 12 := .close 13 0x94624291423142a06490a2902190a940914042a690a690a4a964
private theorem box27086_10_gram3_checked : box27086_10_gram3.checkToFrom row27086Orientation.signs (fun _ => false) box27086_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box27086_10_gram3_run (by decide +kernel)

def box27086_10_gram1 : Tree 12 := .split 2 0xa0629062 4 6 (-130641247215583) box27086_10_gram2 box27086_10_gram3
private theorem box27086_10_gram1_checked : box27086_10_gram1.checkToFrom row27086Orientation.signs (fun _ => false) box27086_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27086_10_gram1_run box27086_10_gram1_left_eq box27086_10_gram1_right_eq box27086_10_gram2_checked box27086_10_gram3_checked

private theorem box27086_10_gram4_run : box27086_10_gram0_right.bind (run row27086Orientation.signs 0 0x0) = box27086_10_gram0_right :=
  run_from_zero row27086Orientation.signs 0 box27086_10_gram0_right

private def box27086_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_10_gram0_right 0 0 4 6 (-130641247215583) false).map Grid.toRows)
private def box27086_10_gram4_left : Option (Grid 12) := box27086_10_gram4_leftRows.map Grid.ofRows
private theorem box27086_10_gram4_left_eq : splitChild? row27086Orientation.signs box27086_10_gram0_right 0 0 4 6 (-130641247215583) false = box27086_10_gram4_left := by decide +kernel

private def box27086_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_10_gram0_right 0 0 4 6 (-130641247215583) true).map Grid.toRows)
private def box27086_10_gram4_right : Option (Grid 12) := box27086_10_gram4_rightRows.map Grid.ofRows
private theorem box27086_10_gram4_right_eq : splitChild? row27086Orientation.signs box27086_10_gram0_right 0 0 4 6 (-130641247215583) true = box27086_10_gram4_right := by decide +kernel

private def box27086_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_10_gram4_left.bind (run row27086Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box27086_10_gram5_run0 : Option (Grid 12) := box27086_10_gram5_run0Rows.map Grid.ofRows
private theorem box27086_10_gram5_run0_eq : (box27086_10_gram4_left.bind (run row27086Orientation.signs 1 0x42a6)) = box27086_10_gram5_run0 := by decide +kernel

private theorem box27086_10_gram5_run : box27086_10_gram4_left.bind (run row27086Orientation.signs 1 0x42a6) = box27086_10_gram5_run0 :=
  box27086_10_gram5_run0_eq

private def box27086_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_10_gram5_run0 0 0 0 6 (163780682920642) false).map Grid.toRows)
private def box27086_10_gram5_left : Option (Grid 12) := box27086_10_gram5_leftRows.map Grid.ofRows
private theorem box27086_10_gram5_left_eq : splitChild? row27086Orientation.signs box27086_10_gram5_run0 0 0 0 6 (163780682920642) false = box27086_10_gram5_left := by decide +kernel

private def box27086_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_10_gram5_run0 0 0 0 6 (163780682920642) true).map Grid.toRows)
private def box27086_10_gram5_right : Option (Grid 12) := box27086_10_gram5_rightRows.map Grid.ofRows
private theorem box27086_10_gram5_right_eq : splitChild? row27086Orientation.signs box27086_10_gram5_run0 0 0 0 6 (163780682920642) true = box27086_10_gram5_right := by decide +kernel

private def box27086_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_10_gram5_left.bind (run row27086Orientation.signs 15 0x31203240423042a632944231932164a03210a2902190a94090b6b0a4a062))).map Grid.toRows)
private def box27086_10_gram6_run0 : Option (Grid 12) := box27086_10_gram6_run0Rows.map Grid.ofRows
private theorem box27086_10_gram6_run0_eq : (box27086_10_gram5_left.bind (run row27086Orientation.signs 15 0x31203240423042a632944231932164a03210a2902190a94090b6b0a4a062)) = box27086_10_gram6_run0 := by decide +kernel

private theorem box27086_10_gram6_run : box27086_10_gram5_left.bind (run row27086Orientation.signs 15 0x31203240423042a632944231932164a03210a2902190a94090b6b0a4a062) = box27086_10_gram6_run0 :=
  box27086_10_gram6_run0_eq

def box27086_10_gram6 : Tree 12 := .close 15 0x31203240423042a632944231932164a03210a2902190a94090b6b0a4a062
private theorem box27086_10_gram6_checked : box27086_10_gram6.checkToFrom row27086Orientation.signs (fun _ => false) box27086_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box27086_10_gram6_run (by decide +kernel)

private def box27086_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_10_gram5_right.bind (run row27086Orientation.signs 4 0x4231216061406120))).map Grid.toRows)
private def box27086_10_gram7_run0 : Option (Grid 12) := box27086_10_gram7_run0Rows.map Grid.ofRows
private theorem box27086_10_gram7_run0_eq : (box27086_10_gram5_right.bind (run row27086Orientation.signs 4 0x4231216061406120)) = box27086_10_gram7_run0 := by decide +kernel

private theorem box27086_10_gram7_run : box27086_10_gram5_right.bind (run row27086Orientation.signs 4 0x4231216061406120) = box27086_10_gram7_run0 :=
  box27086_10_gram7_run0_eq

private def box27086_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_10_gram7_run0 0 0 4 6 (-169246462665179) false).map Grid.toRows)
private def box27086_10_gram7_left : Option (Grid 12) := box27086_10_gram7_leftRows.map Grid.ofRows
private theorem box27086_10_gram7_left_eq : splitChild? row27086Orientation.signs box27086_10_gram7_run0 0 0 4 6 (-169246462665179) false = box27086_10_gram7_left := by decide +kernel

private def box27086_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_10_gram7_run0 0 0 4 6 (-169246462665179) true).map Grid.toRows)
private def box27086_10_gram7_right : Option (Grid 12) := box27086_10_gram7_rightRows.map Grid.ofRows
private theorem box27086_10_gram7_right_eq : splitChild? row27086Orientation.signs box27086_10_gram7_run0 0 0 4 6 (-169246462665179) true = box27086_10_gram7_right := by decide +kernel

private def box27086_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_10_gram7_left.bind (run row27086Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27086_10_gram8_run0 : Option (Grid 12) := box27086_10_gram8_run0Rows.map Grid.ofRows
private theorem box27086_10_gram8_run0_eq : (box27086_10_gram7_left.bind (run row27086Orientation.signs 1 0x6041)) = box27086_10_gram8_run0 := by decide +kernel

private theorem box27086_10_gram8_run : box27086_10_gram7_left.bind (run row27086Orientation.signs 1 0x6041) = box27086_10_gram8_run0 :=
  box27086_10_gram8_run0_eq

def box27086_10_gram8 : Tree 12 := .close 1 0x6041
private theorem box27086_10_gram8_checked : box27086_10_gram8.checkToFrom row27086Orientation.signs (fun _ => false) box27086_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box27086_10_gram8_run (by decide +kernel)

private def box27086_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_10_gram7_right.bind (run row27086Orientation.signs 7 0x32404230321032414231214042a6))).map Grid.toRows)
private def box27086_10_gram9_run0 : Option (Grid 12) := box27086_10_gram9_run0Rows.map Grid.ofRows
private theorem box27086_10_gram9_run0_eq : (box27086_10_gram7_right.bind (run row27086Orientation.signs 7 0x32404230321032414231214042a6)) = box27086_10_gram9_run0 := by decide +kernel

private theorem box27086_10_gram9_run : box27086_10_gram7_right.bind (run row27086Orientation.signs 7 0x32404230321032414231214042a6) = box27086_10_gram9_run0 :=
  box27086_10_gram9_run0_eq

def box27086_10_gram9 : Tree 12 := .close 7 0x32404230321032414231214042a6
private theorem box27086_10_gram9_checked : box27086_10_gram9.checkToFrom row27086Orientation.signs (fun _ => false) box27086_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box27086_10_gram9_run (by decide +kernel)

def box27086_10_gram7 : Tree 12 := .split 4 0x4231216061406120 4 6 (-169246462665179) box27086_10_gram8 box27086_10_gram9
private theorem box27086_10_gram7_checked : box27086_10_gram7.checkToFrom row27086Orientation.signs (fun _ => false) box27086_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box27086_10_gram7_run box27086_10_gram7_left_eq box27086_10_gram7_right_eq box27086_10_gram8_checked box27086_10_gram9_checked

def box27086_10_gram5 : Tree 12 := .split 1 0x42a6 0 6 (163780682920642) box27086_10_gram6 box27086_10_gram7
private theorem box27086_10_gram5_checked : box27086_10_gram5.checkToFrom row27086Orientation.signs (fun _ => false) box27086_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box27086_10_gram5_run box27086_10_gram5_left_eq box27086_10_gram5_right_eq box27086_10_gram6_checked box27086_10_gram7_checked

private def box27086_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_10_gram4_right.bind (run row27086Orientation.signs 5 0x429764ba97a8ba96a964))).map Grid.toRows)
private def box27086_10_gram10_run0 : Option (Grid 12) := box27086_10_gram10_run0Rows.map Grid.ofRows
private theorem box27086_10_gram10_run0_eq : (box27086_10_gram4_right.bind (run row27086Orientation.signs 5 0x429764ba97a8ba96a964)) = box27086_10_gram10_run0 := by decide +kernel

private theorem box27086_10_gram10_run : box27086_10_gram4_right.bind (run row27086Orientation.signs 5 0x429764ba97a8ba96a964) = box27086_10_gram10_run0 :=
  box27086_10_gram10_run0_eq

private def box27086_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_10_gram10_run0 0 0 0 6 (163780682920642) false).map Grid.toRows)
private def box27086_10_gram10_left : Option (Grid 12) := box27086_10_gram10_leftRows.map Grid.ofRows
private theorem box27086_10_gram10_left_eq : splitChild? row27086Orientation.signs box27086_10_gram10_run0 0 0 0 6 (163780682920642) false = box27086_10_gram10_left := by decide +kernel

private def box27086_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_10_gram10_run0 0 0 0 6 (163780682920642) true).map Grid.toRows)
private def box27086_10_gram10_right : Option (Grid 12) := box27086_10_gram10_rightRows.map Grid.ofRows
private theorem box27086_10_gram10_right_eq : splitChild? row27086Orientation.signs box27086_10_gram10_run0 0 0 0 6 (163780682920642) true = box27086_10_gram10_right := by decide +kernel

private def box27086_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_10_gram10_left.bind (run row27086Orientation.signs 7 0xa94090b6b096a096b0a490a4a062))).map Grid.toRows)
private def box27086_10_gram11_run0 : Option (Grid 12) := box27086_10_gram11_run0Rows.map Grid.ofRows
private theorem box27086_10_gram11_run0_eq : (box27086_10_gram10_left.bind (run row27086Orientation.signs 7 0xa94090b6b096a096b0a490a4a062)) = box27086_10_gram11_run0 := by decide +kernel

private theorem box27086_10_gram11_run : box27086_10_gram10_left.bind (run row27086Orientation.signs 7 0xa94090b6b096a096b0a490a4a062) = box27086_10_gram11_run0 :=
  box27086_10_gram11_run0_eq

def box27086_10_gram11 : Tree 12 := .close 7 0xa94090b6b096a096b0a490a4a062
private theorem box27086_10_gram11_checked : box27086_10_gram11.checkToFrom row27086Orientation.signs (fun _ => false) box27086_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box27086_10_gram11_run (by decide +kernel)

private theorem box27086_10_gram12_run : box27086_10_gram10_right.bind (run row27086Orientation.signs 0 0x0) = box27086_10_gram10_right :=
  run_from_zero row27086Orientation.signs 0 box27086_10_gram10_right

private def box27086_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_10_gram10_right 0 0 4 6 (-92544171390625) false).map Grid.toRows)
private def box27086_10_gram12_left : Option (Grid 12) := box27086_10_gram12_leftRows.map Grid.ofRows
private theorem box27086_10_gram12_left_eq : splitChild? row27086Orientation.signs box27086_10_gram10_right 0 0 4 6 (-92544171390625) false = box27086_10_gram12_left := by decide +kernel

private def box27086_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_10_gram10_right 0 0 4 6 (-92544171390625) true).map Grid.toRows)
private def box27086_10_gram12_right : Option (Grid 12) := box27086_10_gram12_rightRows.map Grid.ofRows
private theorem box27086_10_gram12_right_eq : splitChild? row27086Orientation.signs box27086_10_gram10_right 0 0 4 6 (-92544171390625) true = box27086_10_gram12_right := by decide +kernel

private def box27086_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_10_gram12_left.bind (run row27086Orientation.signs 16 0x423132402130321042a6a29432944231214032104297214097a893a842a6a964))).map Grid.toRows)
private def box27086_10_gram13_run0 : Option (Grid 12) := box27086_10_gram13_run0Rows.map Grid.ofRows
private theorem box27086_10_gram13_run0_eq : (box27086_10_gram12_left.bind (run row27086Orientation.signs 16 0x423132402130321042a6a29432944231214032104297214097a893a842a6a964)) = box27086_10_gram13_run0 := by decide +kernel

private theorem box27086_10_gram13_run : box27086_10_gram12_left.bind (run row27086Orientation.signs 16 0x423132402130321042a6a29432944231214032104297214097a893a842a6a964) = box27086_10_gram13_run0 :=
  box27086_10_gram13_run0_eq

def box27086_10_gram13 : Tree 12 := .close 16 0x423132402130321042a6a29432944231214032104297214097a893a842a6a964
private theorem box27086_10_gram13_checked : box27086_10_gram13.checkToFrom row27086Orientation.signs (fun _ => false) box27086_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box27086_10_gram13_run (by decide +kernel)

private def box27086_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_10_gram12_right.bind (run row27086Orientation.signs 9 0xa094a9649043a06264a893a8a2978496a964))).map Grid.toRows)
private def box27086_10_gram14_run0 : Option (Grid 12) := box27086_10_gram14_run0Rows.map Grid.ofRows
private theorem box27086_10_gram14_run0_eq : (box27086_10_gram12_right.bind (run row27086Orientation.signs 9 0xa094a9649043a06264a893a8a2978496a964)) = box27086_10_gram14_run0 := by decide +kernel

private theorem box27086_10_gram14_run : box27086_10_gram12_right.bind (run row27086Orientation.signs 9 0xa094a9649043a06264a893a8a2978496a964) = box27086_10_gram14_run0 :=
  box27086_10_gram14_run0_eq

def box27086_10_gram14 : Tree 12 := .close 9 0xa094a9649043a06264a893a8a2978496a964
private theorem box27086_10_gram14_checked : box27086_10_gram14.checkToFrom row27086Orientation.signs (fun _ => false) box27086_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box27086_10_gram14_run (by decide +kernel)

def box27086_10_gram12 : Tree 12 := .split 0 0x0 4 6 (-92544171390625) box27086_10_gram13 box27086_10_gram14
private theorem box27086_10_gram12_checked : box27086_10_gram12.checkToFrom row27086Orientation.signs (fun _ => false) box27086_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box27086_10_gram12_run box27086_10_gram12_left_eq box27086_10_gram12_right_eq box27086_10_gram13_checked box27086_10_gram14_checked

def box27086_10_gram10 : Tree 12 := .split 5 0x429764ba97a8ba96a964 0 6 (163780682920642) box27086_10_gram11 box27086_10_gram12
private theorem box27086_10_gram10_checked : box27086_10_gram10.checkToFrom row27086Orientation.signs (fun _ => false) box27086_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box27086_10_gram10_run box27086_10_gram10_left_eq box27086_10_gram10_right_eq box27086_10_gram11_checked box27086_10_gram12_checked

def box27086_10_gram4 : Tree 12 := .split 0 0x0 4 6 (-130641247215583) box27086_10_gram5 box27086_10_gram10
private theorem box27086_10_gram4_checked : box27086_10_gram4.checkToFrom row27086Orientation.signs (fun _ => false) box27086_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27086_10_gram4_run box27086_10_gram4_left_eq box27086_10_gram4_right_eq box27086_10_gram5_checked box27086_10_gram10_checked

def box27086_10_gram0 : Tree 12 := .split 13 0xa2533210215064baa986a0b4a573a043b0526052904150212150 0 6 (119709687726510) box27086_10_gram1 box27086_10_gram4
private theorem box27086_10_gram0_checked : box27086_10_gram0.checkToFrom row27086Orientation.signs (fun _ => false) box27086_10_start = true :=
  Tree.checkToFrom_split_eq box27086_10_gram0_run box27086_10_gram0_left_eq box27086_10_gram0_right_eq box27086_10_gram1_checked box27086_10_gram4_checked

def box27086_10 : CoherenceTree 12 := .box box27086_10_gram0

theorem box27086_10_checked : box27086_10.withAngles row27086Pattern row27086Orientation.signs row27086Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27086Pattern) (s := row27086Orientation.signs) (cuts := row27086Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27086_10_gram0)
    box27086_10_start_eq box27086_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
