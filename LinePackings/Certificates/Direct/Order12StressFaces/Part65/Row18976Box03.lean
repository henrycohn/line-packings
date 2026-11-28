module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18976 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18976_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18976Pattern row18976Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box18976_3_start : Option (Grid 12) := box18976_3_startRows.map Grid.ofRows
private theorem box18976_3_start_eq : (some (angleStart row18976Pattern row18976Cuts (204896190859312, 205265626766245))) = box18976_3_start := by decide +kernel

private def box18976_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_3_start.bind (run row18976Orientation.signs 10 0x6152653232102153213032106153215321303210))).map Grid.toRows)
private def box18976_3_gram0_run0 : Option (Grid 12) := box18976_3_gram0_run0Rows.map Grid.ofRows
private theorem box18976_3_gram0_run0_eq : (box18976_3_start.bind (run row18976Orientation.signs 10 0x6152653232102153213032106153215321303210)) = box18976_3_gram0_run0 := by decide +kernel

private theorem box18976_3_gram0_run : box18976_3_start.bind (run row18976Orientation.signs 10 0x6152653232102153213032106153215321303210) = box18976_3_gram0_run0 :=
  box18976_3_gram0_run0_eq

private def box18976_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_3_gram0_run0 0 0 4 5 (113378073571005) false).map Grid.toRows)
private def box18976_3_gram0_left : Option (Grid 12) := box18976_3_gram0_leftRows.map Grid.ofRows
private theorem box18976_3_gram0_left_eq : splitChild? row18976Orientation.signs box18976_3_gram0_run0 0 0 4 5 (113378073571005) false = box18976_3_gram0_left := by decide +kernel

private def box18976_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_3_gram0_run0 0 0 4 5 (113378073571005) true).map Grid.toRows)
private def box18976_3_gram0_right : Option (Grid 12) := box18976_3_gram0_rightRows.map Grid.ofRows
private theorem box18976_3_gram0_right_eq : splitChild? row18976Orientation.signs box18976_3_gram0_run0 0 0 4 5 (113378073571005) true = box18976_3_gram0_right := by decide +kernel

private def box18976_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_3_gram0_left.bind (run row18976Orientation.signs 24 0x436564316184816365326132643132102130321043656184816321536532613221303210215321303210645321532130))).map Grid.toRows)
private def box18976_3_gram1_run0 : Option (Grid 12) := box18976_3_gram1_run0Rows.map Grid.ofRows
private theorem box18976_3_gram1_run0_eq : (box18976_3_gram0_left.bind (run row18976Orientation.signs 24 0x436564316184816365326132643132102130321043656184816321536532613221303210215321303210645321532130)) = box18976_3_gram1_run0 := by decide +kernel

private theorem box18976_3_gram1_run : box18976_3_gram0_left.bind (run row18976Orientation.signs 24 0x436564316184816365326132643132102130321043656184816321536532613221303210215321303210645321532130) = box18976_3_gram1_run0 :=
  box18976_3_gram1_run0_eq

private def box18976_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_3_gram1_run0 0 0 3 4 (149764345814038) false).map Grid.toRows)
private def box18976_3_gram1_left : Option (Grid 12) := box18976_3_gram1_leftRows.map Grid.ofRows
private theorem box18976_3_gram1_left_eq : splitChild? row18976Orientation.signs box18976_3_gram1_run0 0 0 3 4 (149764345814038) false = box18976_3_gram1_left := by decide +kernel

private def box18976_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_3_gram1_run0 0 0 3 4 (149764345814038) true).map Grid.toRows)
private def box18976_3_gram1_right : Option (Grid 12) := box18976_3_gram1_rightRows.map Grid.ofRows
private theorem box18976_3_gram1_right_eq : splitChild? row18976Orientation.signs box18976_3_gram1_run0 0 0 3 4 (149764345814038) true = box18976_3_gram1_right := by decide +kernel

private def box18976_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_3_gram1_left.bind (run row18976Orientation.signs 32 0x54325341324142314321426021303210436560845364635454634263216364536543653260325341403132104286436582656184635485635463645321538143653253415431))).map Grid.toRows)
private def box18976_3_gram2_run0 : Option (Grid 12) := box18976_3_gram2_run0Rows.map Grid.ofRows
private theorem box18976_3_gram2_run0_eq : (box18976_3_gram1_left.bind (run row18976Orientation.signs 32 0x54325341324142314321426021303210436560845364635454634263216364536543653260325341403132104286436582656184635485635463645321538143653253415431)) = box18976_3_gram2_run0 := by decide +kernel

private def box18976_3_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_3_gram2_run0.bind (run row18976Orientation.signs 3 0x543253413241))).map Grid.toRows)
private def box18976_3_gram2_run32 : Option (Grid 12) := box18976_3_gram2_run32Rows.map Grid.ofRows
private theorem box18976_3_gram2_run32_eq : (box18976_3_gram2_run0.bind (run row18976Orientation.signs 3 0x543253413241)) = box18976_3_gram2_run32 := by decide +kernel

private theorem box18976_3_gram2_run : box18976_3_gram1_left.bind (run row18976Orientation.signs 35 0x54325341324142314321426021303210436560845364635454634263216364536543653260325341403132104286436582656184635485635463645321538143653253415431) = box18976_3_gram2_run32 :=
  run_from_eq row18976Orientation.signs 32 3 0x54325341324142314321426021303210436560845364635454634263216364536543653260325341403132104286436582656184635485635463645321538143653253415431 box18976_3_gram2_run0_eq (box18976_3_gram2_run32_eq)

def box18976_3_gram2 : Tree 12 := .close 35 0x54325341324142314321426021303210436560845364635454634263216364536543653260325341403132104286436582656184635485635463645321538143653253415431
private theorem box18976_3_gram2_checked : box18976_3_gram2.checkToFrom row18976Orientation.signs (fun _ => false) box18976_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box18976_3_gram2_run (by decide +kernel)

private def box18976_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_3_gram1_right.bind (run row18976Orientation.signs 26 0x81648163814361324361643163212130321061848163216361322130321061848163216361322130321061842163643161848143))).map Grid.toRows)
private def box18976_3_gram3_run0 : Option (Grid 12) := box18976_3_gram3_run0Rows.map Grid.ofRows
private theorem box18976_3_gram3_run0_eq : (box18976_3_gram1_right.bind (run row18976Orientation.signs 26 0x81648163814361324361643163212130321061848163216361322130321061848163216361322130321061842163643161848143)) = box18976_3_gram3_run0 := by decide +kernel

private theorem box18976_3_gram3_run : box18976_3_gram1_right.bind (run row18976Orientation.signs 26 0x81648163814361324361643163212130321061848163216361322130321061848163216361322130321061842163643161848143) = box18976_3_gram3_run0 :=
  box18976_3_gram3_run0_eq

def box18976_3_gram3 : Tree 12 := .close 26 0x81648163814361324361643163212130321061848163216361322130321061848163216361322130321061842163643161848143
private theorem box18976_3_gram3_checked : box18976_3_gram3.checkToFrom row18976Orientation.signs (fun _ => false) box18976_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box18976_3_gram3_run (by decide +kernel)

def box18976_3_gram1 : Tree 12 := .split 24 0x436564316184816365326132643132102130321043656184816321536532613221303210215321303210645321532130 3 4 (149764345814038) box18976_3_gram2 box18976_3_gram3
private theorem box18976_3_gram1_checked : box18976_3_gram1.checkToFrom row18976Orientation.signs (fun _ => false) box18976_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box18976_3_gram1_run box18976_3_gram1_left_eq box18976_3_gram1_right_eq box18976_3_gram2_checked box18976_3_gram3_checked

private def box18976_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_3_gram0_right.bind (run row18976Orientation.signs 18 0xb05261326032ba21502121303210b25442532153a1524231213032104385215321304210))).map Grid.toRows)
private def box18976_3_gram4_run0 : Option (Grid 12) := box18976_3_gram4_run0Rows.map Grid.ofRows
private theorem box18976_3_gram4_run0_eq : (box18976_3_gram0_right.bind (run row18976Orientation.signs 18 0xb05261326032ba21502121303210b25442532153a1524231213032104385215321304210)) = box18976_3_gram4_run0 := by decide +kernel

private theorem box18976_3_gram4_run : box18976_3_gram0_right.bind (run row18976Orientation.signs 18 0xb05261326032ba21502121303210b25442532153a1524231213032104385215321304210) = box18976_3_gram4_run0 :=
  box18976_3_gram4_run0_eq

private def box18976_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_3_gram4_run0 0 0 3 4 (134137315727048) false).map Grid.toRows)
private def box18976_3_gram4_left : Option (Grid 12) := box18976_3_gram4_leftRows.map Grid.ofRows
private theorem box18976_3_gram4_left_eq : splitChild? row18976Orientation.signs box18976_3_gram4_run0 0 0 3 4 (134137315727048) false = box18976_3_gram4_left := by decide +kernel

private def box18976_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_3_gram4_run0 0 0 3 4 (134137315727048) true).map Grid.toRows)
private def box18976_3_gram4_right : Option (Grid 12) := box18976_3_gram4_rightRows.map Grid.ofRows
private theorem box18976_3_gram4_right_eq : splitChild? row18976Orientation.signs box18976_3_gram4_run0 0 0 3 4 (134137315727048) true = box18976_3_gram4_right := by decide +kernel

private def box18976_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_3_gram4_left.bind (run row18976Orientation.signs 1 0x8143))).map Grid.toRows)
private def box18976_3_gram5_run0 : Option (Grid 12) := box18976_3_gram5_run0Rows.map Grid.ofRows
private theorem box18976_3_gram5_run0_eq : (box18976_3_gram4_left.bind (run row18976Orientation.signs 1 0x8143)) = box18976_3_gram5_run0 := by decide +kernel

private theorem box18976_3_gram5_run : box18976_3_gram4_left.bind (run row18976Orientation.signs 1 0x8143) = box18976_3_gram5_run0 :=
  box18976_3_gram5_run0_eq

private def box18976_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_3_gram5_run0 0 0 4 5 (155302218511552) false).map Grid.toRows)
private def box18976_3_gram5_left : Option (Grid 12) := box18976_3_gram5_leftRows.map Grid.ofRows
private theorem box18976_3_gram5_left_eq : splitChild? row18976Orientation.signs box18976_3_gram5_run0 0 0 4 5 (155302218511552) false = box18976_3_gram5_left := by decide +kernel

private def box18976_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_3_gram5_run0 0 0 4 5 (155302218511552) true).map Grid.toRows)
private def box18976_3_gram5_right : Option (Grid 12) := box18976_3_gram5_rightRows.map Grid.ofRows
private theorem box18976_3_gram5_right_eq : splitChild? row18976Orientation.signs box18976_3_gram5_run0 0 0 4 5 (155302218511552) true = box18976_3_gram5_right := by decide +kernel

private def box18976_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_3_gram5_left.bind (run row18976Orientation.signs 3 0x618464534051))).map Grid.toRows)
private def box18976_3_gram6_run0 : Option (Grid 12) := box18976_3_gram6_run0Rows.map Grid.ofRows
private theorem box18976_3_gram6_run0_eq : (box18976_3_gram5_left.bind (run row18976Orientation.signs 3 0x618464534051)) = box18976_3_gram6_run0 := by decide +kernel

private theorem box18976_3_gram6_run : box18976_3_gram5_left.bind (run row18976Orientation.signs 3 0x618464534051) = box18976_3_gram6_run0 :=
  box18976_3_gram6_run0_eq

private def box18976_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_3_gram6_run0 0 0 3 4 (98573160207450) false).map Grid.toRows)
private def box18976_3_gram6_left : Option (Grid 12) := box18976_3_gram6_leftRows.map Grid.ofRows
private theorem box18976_3_gram6_left_eq : splitChild? row18976Orientation.signs box18976_3_gram6_run0 0 0 3 4 (98573160207450) false = box18976_3_gram6_left := by decide +kernel

private def box18976_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_3_gram6_run0 0 0 3 4 (98573160207450) true).map Grid.toRows)
private def box18976_3_gram6_right : Option (Grid 12) := box18976_3_gram6_rightRows.map Grid.ofRows
private theorem box18976_3_gram6_right_eq : splitChild? row18976Orientation.signs box18976_3_gram6_run0 0 0 3 4 (98573160207450) true = box18976_3_gram6_right := by decide +kernel

private def box18976_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_3_gram6_left.bind (run row18976Orientation.signs 30 0x63a9a3b7ba42b342a3429342a63242b19361b2403240213063203210a3b792a6438521b460844263a65364534253b0436532b341934153414031b340))).map Grid.toRows)
private def box18976_3_gram7_run0 : Option (Grid 12) := box18976_3_gram7_run0Rows.map Grid.ofRows
private theorem box18976_3_gram7_run0_eq : (box18976_3_gram6_left.bind (run row18976Orientation.signs 30 0x63a9a3b7ba42b342a3429342a63242b19361b2403240213063203210a3b792a6438521b460844263a65364534253b0436532b341934153414031b340)) = box18976_3_gram7_run0 := by decide +kernel

private theorem box18976_3_gram7_run : box18976_3_gram6_left.bind (run row18976Orientation.signs 30 0x63a9a3b7ba42b342a3429342a63242b19361b2403240213063203210a3b792a6438521b460844263a65364534253b0436532b341934153414031b340) = box18976_3_gram7_run0 :=
  box18976_3_gram7_run0_eq

def box18976_3_gram7 : Tree 12 := .close 30 0x63a9a3b7ba42b342a3429342a63242b19361b2403240213063203210a3b792a6438521b460844263a65364534253b0436532b341934153414031b340
private theorem box18976_3_gram7_checked : box18976_3_gram7.checkToFrom row18976Orientation.signs (fun _ => false) box18976_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box18976_3_gram7_run (by decide +kernel)

private def box18976_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_3_gram6_right.bind (run row18976Orientation.signs 16 0x6432423163214321426021303210618460844263425321538143534164314031))).map Grid.toRows)
private def box18976_3_gram8_run0 : Option (Grid 12) := box18976_3_gram8_run0Rows.map Grid.ofRows
private theorem box18976_3_gram8_run0_eq : (box18976_3_gram6_right.bind (run row18976Orientation.signs 16 0x6432423163214321426021303210618460844263425321538143534164314031)) = box18976_3_gram8_run0 := by decide +kernel

private theorem box18976_3_gram8_run : box18976_3_gram6_right.bind (run row18976Orientation.signs 16 0x6432423163214321426021303210618460844263425321538143534164314031) = box18976_3_gram8_run0 :=
  box18976_3_gram8_run0_eq

def box18976_3_gram8 : Tree 12 := .close 16 0x6432423163214321426021303210618460844263425321538143534164314031
private theorem box18976_3_gram8_checked : box18976_3_gram8.checkToFrom row18976Orientation.signs (fun _ => false) box18976_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box18976_3_gram8_run (by decide +kernel)

def box18976_3_gram6 : Tree 12 := .split 3 0x618464534051 3 4 (98573160207450) box18976_3_gram7 box18976_3_gram8
private theorem box18976_3_gram6_checked : box18976_3_gram6.checkToFrom row18976Orientation.signs (fun _ => false) box18976_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box18976_3_gram6_run box18976_3_gram6_left_eq box18976_3_gram6_right_eq box18976_3_gram7_checked box18976_3_gram8_checked

private def box18976_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_3_gram5_right.bind (run row18976Orientation.signs 11 0x543232515341423121303210438521b4b25454834253))).map Grid.toRows)
private def box18976_3_gram9_run0 : Option (Grid 12) := box18976_3_gram9_run0Rows.map Grid.ofRows
private theorem box18976_3_gram9_run0_eq : (box18976_3_gram5_right.bind (run row18976Orientation.signs 11 0x543232515341423121303210438521b4b25454834253)) = box18976_3_gram9_run0 := by decide +kernel

private theorem box18976_3_gram9_run : box18976_3_gram5_right.bind (run row18976Orientation.signs 11 0x543232515341423121303210438521b4b25454834253) = box18976_3_gram9_run0 :=
  box18976_3_gram9_run0_eq

def box18976_3_gram9 : Tree 12 := .close 11 0x543232515341423121303210438521b4b25454834253
private theorem box18976_3_gram9_checked : box18976_3_gram9.checkToFrom row18976Orientation.signs (fun _ => false) box18976_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box18976_3_gram9_run (by decide +kernel)

def box18976_3_gram5 : Tree 12 := .split 1 0x8143 4 5 (155302218511552) box18976_3_gram6 box18976_3_gram9
private theorem box18976_3_gram5_checked : box18976_3_gram5.checkToFrom row18976Orientation.signs (fun _ => false) box18976_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box18976_3_gram5_run box18976_3_gram5_left_eq box18976_3_gram5_right_eq box18976_3_gram6_checked box18976_3_gram9_checked

private def box18976_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_3_gram4_right.bind (run row18976Orientation.signs 19 0x64a9a452a632643264314231213043103210a3b742532153b35240515341b254543242314031))).map Grid.toRows)
private def box18976_3_gram10_run0 : Option (Grid 12) := box18976_3_gram10_run0Rows.map Grid.ofRows
private theorem box18976_3_gram10_run0_eq : (box18976_3_gram4_right.bind (run row18976Orientation.signs 19 0x64a9a452a632643264314231213043103210a3b742532153b35240515341b254543242314031)) = box18976_3_gram10_run0 := by decide +kernel

private theorem box18976_3_gram10_run : box18976_3_gram4_right.bind (run row18976Orientation.signs 19 0x64a9a452a632643264314231213043103210a3b742532153b35240515341b254543242314031) = box18976_3_gram10_run0 :=
  box18976_3_gram10_run0_eq

def box18976_3_gram10 : Tree 12 := .close 19 0x64a9a452a632643264314231213043103210a3b742532153b35240515341b254543242314031
private theorem box18976_3_gram10_checked : box18976_3_gram10.checkToFrom row18976Orientation.signs (fun _ => false) box18976_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box18976_3_gram10_run (by decide +kernel)

def box18976_3_gram4 : Tree 12 := .split 18 0xb05261326032ba21502121303210b25442532153a1524231213032104385215321304210 3 4 (134137315727048) box18976_3_gram5 box18976_3_gram10
private theorem box18976_3_gram4_checked : box18976_3_gram4.checkToFrom row18976Orientation.signs (fun _ => false) box18976_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box18976_3_gram4_run box18976_3_gram4_left_eq box18976_3_gram4_right_eq box18976_3_gram5_checked box18976_3_gram10_checked

def box18976_3_gram0 : Tree 12 := .split 10 0x6152653232102153213032106153215321303210 4 5 (113378073571005) box18976_3_gram1 box18976_3_gram4
private theorem box18976_3_gram0_checked : box18976_3_gram0.checkToFrom row18976Orientation.signs (fun _ => false) box18976_3_start = true :=
  Tree.checkToFrom_split_eq box18976_3_gram0_run box18976_3_gram0_left_eq box18976_3_gram0_right_eq box18976_3_gram1_checked box18976_3_gram4_checked

def box18976_3 : CoherenceTree 12 := .box box18976_3_gram0

theorem box18976_3_checked : box18976_3.withAngles row18976Pattern row18976Orientation.signs row18976Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18976Pattern) (s := row18976Orientation.signs) (cuts := row18976Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box18976_3_gram0)
    box18976_3_start_eq box18976_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
