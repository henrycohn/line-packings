module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 25292 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box25292_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row25292Pattern row25292Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box25292_8_start : Option (Grid 12) := box25292_8_startRows.map Grid.ofRows
private theorem box25292_8_start_eq : (some (angleStart row25292Pattern row25292Cuts (206743370393976, 207112806300908))) = box25292_8_start := by decide +kernel

private def box25292_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_8_start.bind (run row25292Orientation.signs 14 0x32712130321092744280807398539053904382713271876175312160))).map Grid.toRows)
private def box25292_8_gram0_run0 : Option (Grid 12) := box25292_8_gram0_run0Rows.map Grid.ofRows
private theorem box25292_8_gram0_run0_eq : (box25292_8_start.bind (run row25292Orientation.signs 14 0x32712130321092744280807398539053904382713271876175312160)) = box25292_8_gram0_run0 := by decide +kernel

private theorem box25292_8_gram0_run : box25292_8_start.bind (run row25292Orientation.signs 14 0x32712130321092744280807398539053904382713271876175312160) = box25292_8_gram0_run0 :=
  box25292_8_gram0_run0_eq

private def box25292_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_8_gram0_run0 0 0 0 9 (-54895408164173) false).map Grid.toRows)
private def box25292_8_gram0_left : Option (Grid 12) := box25292_8_gram0_leftRows.map Grid.ofRows
private theorem box25292_8_gram0_left_eq : splitChild? row25292Orientation.signs box25292_8_gram0_run0 0 0 0 9 (-54895408164173) false = box25292_8_gram0_left := by decide +kernel

private def box25292_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_8_gram0_run0 0 0 0 9 (-54895408164173) true).map Grid.toRows)
private def box25292_8_gram0_right : Option (Grid 12) := box25292_8_gram0_rightRows.map Grid.ofRows
private theorem box25292_8_gram0_right_eq : splitChild? row25292Orientation.signs box25292_8_gram0_run0 0 0 0 9 (-54895408164173) true = box25292_8_gram0_right := by decide +kernel

private def box25292_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_8_gram0_left.bind (run row25292Orientation.signs 17 0x82612130321060743271762121303210986460823271923196409240914021303210))).map Grid.toRows)
private def box25292_8_gram1_run0 : Option (Grid 12) := box25292_8_gram1_run0Rows.map Grid.ofRows
private theorem box25292_8_gram1_run0_eq : (box25292_8_gram0_left.bind (run row25292Orientation.signs 17 0x82612130321060743271762121303210986460823271923196409240914021303210)) = box25292_8_gram1_run0 := by decide +kernel

private theorem box25292_8_gram1_run : box25292_8_gram0_left.bind (run row25292Orientation.signs 17 0x82612130321060743271762121303210986460823271923196409240914021303210) = box25292_8_gram1_run0 :=
  box25292_8_gram1_run0_eq

private def box25292_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_8_gram1_run0 0 0 0 9 (-97511229675764) false).map Grid.toRows)
private def box25292_8_gram1_left : Option (Grid 12) := box25292_8_gram1_leftRows.map Grid.ofRows
private theorem box25292_8_gram1_left_eq : splitChild? row25292Orientation.signs box25292_8_gram1_run0 0 0 0 9 (-97511229675764) false = box25292_8_gram1_left := by decide +kernel

private def box25292_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_8_gram1_run0 0 0 0 9 (-97511229675764) true).map Grid.toRows)
private def box25292_8_gram1_right : Option (Grid 12) := box25292_8_gram1_rightRows.map Grid.ofRows
private theorem box25292_8_gram1_right_eq : splitChild? row25292Orientation.signs box25292_8_gram1_run0 0 0 0 9 (-97511229675764) true = box25292_8_gram1_right := by decide +kernel

private def box25292_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_8_gram1_left.bind (run row25292Orientation.signs 10 0x9730972070929062928198619761964091409830))).map Grid.toRows)
private def box25292_8_gram2_run0 : Option (Grid 12) := box25292_8_gram2_run0Rows.map Grid.ofRows
private theorem box25292_8_gram2_run0_eq : (box25292_8_gram1_left.bind (run row25292Orientation.signs 10 0x9730972070929062928198619761964091409830)) = box25292_8_gram2_run0 := by decide +kernel

private theorem box25292_8_gram2_run : box25292_8_gram1_left.bind (run row25292Orientation.signs 10 0x9730972070929062928198619761964091409830) = box25292_8_gram2_run0 :=
  box25292_8_gram2_run0_eq

def box25292_8_gram2 : Tree 12 := .close 10 0x9730972070929062928198619761964091409830
private theorem box25292_8_gram2_checked : box25292_8_gram2.checkToFrom row25292Orientation.signs (fun _ => false) box25292_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box25292_8_gram2_run (by decide +kernel)

private def box25292_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_8_gram1_right.bind (run row25292Orientation.signs 2 0x42809280))).map Grid.toRows)
private def box25292_8_gram3_run0 : Option (Grid 12) := box25292_8_gram3_run0Rows.map Grid.ofRows
private theorem box25292_8_gram3_run0_eq : (box25292_8_gram1_right.bind (run row25292Orientation.signs 2 0x42809280)) = box25292_8_gram3_run0 := by decide +kernel

private theorem box25292_8_gram3_run : box25292_8_gram1_right.bind (run row25292Orientation.signs 2 0x42809280) = box25292_8_gram3_run0 :=
  box25292_8_gram3_run0_eq

private def box25292_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_8_gram3_run0 0 0 2 4 (-90801419567377) false).map Grid.toRows)
private def box25292_8_gram3_left : Option (Grid 12) := box25292_8_gram3_leftRows.map Grid.ofRows
private theorem box25292_8_gram3_left_eq : splitChild? row25292Orientation.signs box25292_8_gram3_run0 0 0 2 4 (-90801419567377) false = box25292_8_gram3_left := by decide +kernel

private def box25292_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_8_gram3_run0 0 0 2 4 (-90801419567377) true).map Grid.toRows)
private def box25292_8_gram3_right : Option (Grid 12) := box25292_8_gram3_rightRows.map Grid.ofRows
private theorem box25292_8_gram3_right_eq : splitChild? row25292Orientation.signs box25292_8_gram3_run0 0 0 2 4 (-90801419567377) true = box25292_8_gram3_right := by decide +kernel

private theorem box25292_8_gram4_run : box25292_8_gram3_left.bind (run row25292Orientation.signs 0 0x0) = box25292_8_gram3_left :=
  run_from_zero row25292Orientation.signs 0 box25292_8_gram3_left

private def box25292_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_8_gram3_left 0 0 0 9 (-76203318919969) false).map Grid.toRows)
private def box25292_8_gram4_left : Option (Grid 12) := box25292_8_gram4_leftRows.map Grid.ofRows
private theorem box25292_8_gram4_left_eq : splitChild? row25292Orientation.signs box25292_8_gram3_left 0 0 0 9 (-76203318919969) false = box25292_8_gram4_left := by decide +kernel

private def box25292_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_8_gram3_left 0 0 0 9 (-76203318919969) true).map Grid.toRows)
private def box25292_8_gram4_right : Option (Grid 12) := box25292_8_gram4_rightRows.map Grid.ofRows
private theorem box25292_8_gram4_right_eq : splitChild? row25292Orientation.signs box25292_8_gram3_left 0 0 0 9 (-76203318919969) true = box25292_8_gram4_right := by decide +kernel

private def box25292_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_8_gram4_left.bind (run row25292Orientation.signs 8 0x93209231329092809340914098309130))).map Grid.toRows)
private def box25292_8_gram5_run0 : Option (Grid 12) := box25292_8_gram5_run0Rows.map Grid.ofRows
private theorem box25292_8_gram5_run0_eq : (box25292_8_gram4_left.bind (run row25292Orientation.signs 8 0x93209231329092809340914098309130)) = box25292_8_gram5_run0 := by decide +kernel

private theorem box25292_8_gram5_run : box25292_8_gram4_left.bind (run row25292Orientation.signs 8 0x93209231329092809340914098309130) = box25292_8_gram5_run0 :=
  box25292_8_gram5_run0_eq

def box25292_8_gram5 : Tree 12 := .close 8 0x93209231329092809340914098309130
private theorem box25292_8_gram5_checked : box25292_8_gram5.checkToFrom row25292Orientation.signs (fun _ => false) box25292_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box25292_8_gram5_run (by decide +kernel)

private def box25292_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_8_gram4_right.bind (run row25292Orientation.signs 8 0x74b99720978370323290984093409230))).map Grid.toRows)
private def box25292_8_gram6_run0 : Option (Grid 12) := box25292_8_gram6_run0Rows.map Grid.ofRows
private theorem box25292_8_gram6_run0_eq : (box25292_8_gram4_right.bind (run row25292Orientation.signs 8 0x74b99720978370323290984093409230)) = box25292_8_gram6_run0 := by decide +kernel

private theorem box25292_8_gram6_run : box25292_8_gram4_right.bind (run row25292Orientation.signs 8 0x74b99720978370323290984093409230) = box25292_8_gram6_run0 :=
  box25292_8_gram6_run0_eq

def box25292_8_gram6 : Tree 12 := .close 8 0x74b99720978370323290984093409230
private theorem box25292_8_gram6_checked : box25292_8_gram6.checkToFrom row25292Orientation.signs (fun _ => false) box25292_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box25292_8_gram6_run (by decide +kernel)

def box25292_8_gram4 : Tree 12 := .split 0 0x0 0 9 (-76203318919969) box25292_8_gram5 box25292_8_gram6
private theorem box25292_8_gram4_checked : box25292_8_gram4.checkToFrom row25292Orientation.signs (fun _ => false) box25292_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box25292_8_gram4_run box25292_8_gram4_left_eq box25292_8_gram4_right_eq box25292_8_gram5_checked box25292_8_gram6_checked

private def box25292_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_8_gram3_right.bind (run row25292Orientation.signs 2 0x82408420))).map Grid.toRows)
private def box25292_8_gram7_run0 : Option (Grid 12) := box25292_8_gram7_run0Rows.map Grid.ofRows
private theorem box25292_8_gram7_run0_eq : (box25292_8_gram3_right.bind (run row25292Orientation.signs 2 0x82408420)) = box25292_8_gram7_run0 := by decide +kernel

private theorem box25292_8_gram7_run : box25292_8_gram3_right.bind (run row25292Orientation.signs 2 0x82408420) = box25292_8_gram7_run0 :=
  box25292_8_gram7_run0_eq

def box25292_8_gram7 : Tree 12 := .close 2 0x82408420
private theorem box25292_8_gram7_checked : box25292_8_gram7.checkToFrom row25292Orientation.signs (fun _ => false) box25292_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box25292_8_gram7_run (by decide +kernel)

def box25292_8_gram3 : Tree 12 := .split 2 0x42809280 2 4 (-90801419567377) box25292_8_gram4 box25292_8_gram7
private theorem box25292_8_gram3_checked : box25292_8_gram3.checkToFrom row25292Orientation.signs (fun _ => false) box25292_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box25292_8_gram3_run box25292_8_gram3_left_eq box25292_8_gram3_right_eq box25292_8_gram4_checked box25292_8_gram7_checked

def box25292_8_gram1 : Tree 12 := .split 17 0x82612130321060743271762121303210986460823271923196409240914021303210 0 9 (-97511229675764) box25292_8_gram2 box25292_8_gram3
private theorem box25292_8_gram1_checked : box25292_8_gram1.checkToFrom row25292Orientation.signs (fun _ => false) box25292_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box25292_8_gram1_run box25292_8_gram1_left_eq box25292_8_gram1_right_eq box25292_8_gram2_checked box25292_8_gram3_checked

private def box25292_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_8_gram0_right.bind (run row25292Orientation.signs 15 0xb072b2748261928042802130321092813271826190419180984021303210))).map Grid.toRows)
private def box25292_8_gram8_run0 : Option (Grid 12) := box25292_8_gram8_run0Rows.map Grid.ofRows
private theorem box25292_8_gram8_run0_eq : (box25292_8_gram0_right.bind (run row25292Orientation.signs 15 0xb072b2748261928042802130321092813271826190419180984021303210)) = box25292_8_gram8_run0 := by decide +kernel

private theorem box25292_8_gram8_run : box25292_8_gram0_right.bind (run row25292Orientation.signs 15 0xb072b2748261928042802130321092813271826190419180984021303210) = box25292_8_gram8_run0 :=
  box25292_8_gram8_run0_eq

private def box25292_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_8_gram8_run0 0 0 0 9 (-12694949314344) false).map Grid.toRows)
private def box25292_8_gram8_left : Option (Grid 12) := box25292_8_gram8_leftRows.map Grid.ofRows
private theorem box25292_8_gram8_left_eq : splitChild? row25292Orientation.signs box25292_8_gram8_run0 0 0 0 9 (-12694949314344) false = box25292_8_gram8_left := by decide +kernel

private def box25292_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_8_gram8_run0 0 0 0 9 (-12694949314344) true).map Grid.toRows)
private def box25292_8_gram8_right : Option (Grid 12) := box25292_8_gram8_rightRows.map Grid.ofRows
private theorem box25292_8_gram8_right_eq : splitChild? row25292Orientation.signs box25292_8_gram8_run0 0 0 0 9 (-12694949314344) true = box25292_8_gram8_right := by decide +kernel

private theorem box25292_8_gram9_run : box25292_8_gram8_left.bind (run row25292Orientation.signs 0 0x0) = box25292_8_gram8_left :=
  run_from_zero row25292Orientation.signs 0 box25292_8_gram8_left

private def box25292_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_8_gram8_left 0 0 2 4 (-89993029388100) false).map Grid.toRows)
private def box25292_8_gram9_left : Option (Grid 12) := box25292_8_gram9_leftRows.map Grid.ofRows
private theorem box25292_8_gram9_left_eq : splitChild? row25292Orientation.signs box25292_8_gram8_left 0 0 2 4 (-89993029388100) false = box25292_8_gram9_left := by decide +kernel

private def box25292_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_8_gram8_left 0 0 2 4 (-89993029388100) true).map Grid.toRows)
private def box25292_8_gram9_right : Option (Grid 12) := box25292_8_gram9_rightRows.map Grid.ofRows
private theorem box25292_8_gram9_right_eq : splitChild? row25292Orientation.signs box25292_8_gram8_left 0 0 2 4 (-89993029388100) true = box25292_8_gram9_right := by decide +kernel

private def box25292_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_8_gram9_left.bind (run row25292Orientation.signs 6 0x6074b07276212130b2743240))).map Grid.toRows)
private def box25292_8_gram10_run0 : Option (Grid 12) := box25292_8_gram10_run0Rows.map Grid.ofRows
private theorem box25292_8_gram10_run0_eq : (box25292_8_gram9_left.bind (run row25292Orientation.signs 6 0x6074b07276212130b2743240)) = box25292_8_gram10_run0 := by decide +kernel

private theorem box25292_8_gram10_run : box25292_8_gram9_left.bind (run row25292Orientation.signs 6 0x6074b07276212130b2743240) = box25292_8_gram10_run0 :=
  box25292_8_gram10_run0_eq

private def box25292_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_8_gram10_run0 0 0 0 9 (-33795178739259) false).map Grid.toRows)
private def box25292_8_gram10_left : Option (Grid 12) := box25292_8_gram10_leftRows.map Grid.ofRows
private theorem box25292_8_gram10_left_eq : splitChild? row25292Orientation.signs box25292_8_gram10_run0 0 0 0 9 (-33795178739259) false = box25292_8_gram10_left := by decide +kernel

private def box25292_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_8_gram10_run0 0 0 0 9 (-33795178739259) true).map Grid.toRows)
private def box25292_8_gram10_right : Option (Grid 12) := box25292_8_gram10_rightRows.map Grid.ofRows
private theorem box25292_8_gram10_right_eq : splitChild? row25292Orientation.signs box25292_8_gram10_run0 0 0 0 9 (-33795178739259) true = box25292_8_gram10_right := by decide +kernel

private def box25292_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_8_gram10_left.bind (run row25292Orientation.signs 32 0xb451b541b490b176b694b194b674b074b0547621b490b49761949764974176219640214074b9427661946074704360828261974176219640214074b94276619460746082703282619741762154903290928021809840964060747483807387618261504176216194b0935491964093409140))).map Grid.toRows)
private def box25292_8_gram11_run0 : Option (Grid 12) := box25292_8_gram11_run0Rows.map Grid.ofRows
private theorem box25292_8_gram11_run0_eq : (box25292_8_gram10_left.bind (run row25292Orientation.signs 32 0xb451b541b490b176b694b194b674b074b0547621b490b49761949764974176219640214074b9427661946074704360828261974176219640214074b94276619460746082703282619741762154903290928021809840964060747483807387618261504176216194b0935491964093409140)) = box25292_8_gram11_run0 := by decide +kernel

private def box25292_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_8_gram11_run0.bind (run row25292Orientation.signs 25 0xb451b541b490b176b694b194b674b074b0547621b490b49761949764974176219640214074b9427661946074704360828261))).map Grid.toRows)
private def box25292_8_gram11_run32 : Option (Grid 12) := box25292_8_gram11_run32Rows.map Grid.ofRows
private theorem box25292_8_gram11_run32_eq : (box25292_8_gram11_run0.bind (run row25292Orientation.signs 25 0xb451b541b490b176b694b194b674b074b0547621b490b49761949764974176219640214074b9427661946074704360828261)) = box25292_8_gram11_run32 := by decide +kernel

private theorem box25292_8_gram11_run : box25292_8_gram10_left.bind (run row25292Orientation.signs 57 0xb451b541b490b176b694b194b674b074b0547621b490b49761949764974176219640214074b9427661946074704360828261974176219640214074b94276619460746082703282619741762154903290928021809840964060747483807387618261504176216194b0935491964093409140) = box25292_8_gram11_run32 :=
  run_from_eq row25292Orientation.signs 32 25 0xb451b541b490b176b694b194b674b074b0547621b490b49761949764974176219640214074b9427661946074704360828261974176219640214074b94276619460746082703282619741762154903290928021809840964060747483807387618261504176216194b0935491964093409140 box25292_8_gram11_run0_eq (box25292_8_gram11_run32_eq)

def box25292_8_gram11 : Tree 12 := .close 57 0xb451b541b490b176b694b194b674b074b0547621b490b49761949764974176219640214074b9427661946074704360828261974176219640214074b94276619460746082703282619741762154903290928021809840964060747483807387618261504176216194b0935491964093409140
private theorem box25292_8_gram11_checked : box25292_8_gram11.checkToFrom row25292Orientation.signs (fun _ => false) box25292_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box25292_8_gram11_run (by decide +kernel)

private def box25292_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_8_gram10_right.bind (run row25292Orientation.signs 14 0x826150415490521042766074509374835341b0935491934091409230))).map Grid.toRows)
private def box25292_8_gram12_run0 : Option (Grid 12) := box25292_8_gram12_run0Rows.map Grid.ofRows
private theorem box25292_8_gram12_run0_eq : (box25292_8_gram10_right.bind (run row25292Orientation.signs 14 0x826150415490521042766074509374835341b0935491934091409230)) = box25292_8_gram12_run0 := by decide +kernel

private theorem box25292_8_gram12_run : box25292_8_gram10_right.bind (run row25292Orientation.signs 14 0x826150415490521042766074509374835341b0935491934091409230) = box25292_8_gram12_run0 :=
  box25292_8_gram12_run0_eq

private def box25292_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_8_gram12_run0 0 0 2 4 (-109651615469162) false).map Grid.toRows)
private def box25292_8_gram12_left : Option (Grid 12) := box25292_8_gram12_leftRows.map Grid.ofRows
private theorem box25292_8_gram12_left_eq : splitChild? row25292Orientation.signs box25292_8_gram12_run0 0 0 2 4 (-109651615469162) false = box25292_8_gram12_left := by decide +kernel

private def box25292_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_8_gram12_run0 0 0 2 4 (-109651615469162) true).map Grid.toRows)
private def box25292_8_gram12_right : Option (Grid 12) := box25292_8_gram12_rightRows.map Grid.ofRows
private theorem box25292_8_gram12_right_eq : splitChild? row25292Orientation.signs box25292_8_gram12_run0 0 0 2 4 (-109651615469162) true = box25292_8_gram12_right := by decide +kernel

private def box25292_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_8_gram12_left.bind (run row25292Orientation.signs 22 0xb074b0545471b49075b974b997b4b074b054b542b49097404276b2745274b472b07274627642704275417421))).map Grid.toRows)
private def box25292_8_gram13_run0 : Option (Grid 12) := box25292_8_gram13_run0Rows.map Grid.ofRows
private theorem box25292_8_gram13_run0_eq : (box25292_8_gram12_left.bind (run row25292Orientation.signs 22 0xb074b0545471b49075b974b997b4b074b054b542b49097404276b2745274b472b07274627642704275417421)) = box25292_8_gram13_run0 := by decide +kernel

private theorem box25292_8_gram13_run : box25292_8_gram12_left.bind (run row25292Orientation.signs 22 0xb074b0545471b49075b974b997b4b074b054b542b49097404276b2745274b472b07274627642704275417421) = box25292_8_gram13_run0 :=
  box25292_8_gram13_run0_eq

def box25292_8_gram13 : Tree 12 := .close 22 0xb074b0545471b49075b974b997b4b074b054b542b49097404276b2745274b472b07274627642704275417421
private theorem box25292_8_gram13_checked : box25292_8_gram13.checkToFrom row25292Orientation.signs (fun _ => false) box25292_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box25292_8_gram13_run (by decide +kernel)

private def box25292_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_8_gram12_right.bind (run row25292Orientation.signs 30 0xb176b195b694b6746174714371327621b4909640b5402130321074b9b497619497837483b07296426042983270328721984092408240324021408420))).map Grid.toRows)
private def box25292_8_gram14_run0 : Option (Grid 12) := box25292_8_gram14_run0Rows.map Grid.ofRows
private theorem box25292_8_gram14_run0_eq : (box25292_8_gram12_right.bind (run row25292Orientation.signs 30 0xb176b195b694b6746174714371327621b4909640b5402130321074b9b497619497837483b07296426042983270328721984092408240324021408420)) = box25292_8_gram14_run0 := by decide +kernel

private theorem box25292_8_gram14_run : box25292_8_gram12_right.bind (run row25292Orientation.signs 30 0xb176b195b694b6746174714371327621b4909640b5402130321074b9b497619497837483b07296426042983270328721984092408240324021408420) = box25292_8_gram14_run0 :=
  box25292_8_gram14_run0_eq

def box25292_8_gram14 : Tree 12 := .close 30 0xb176b195b694b6746174714371327621b4909640b5402130321074b9b497619497837483b07296426042983270328721984092408240324021408420
private theorem box25292_8_gram14_checked : box25292_8_gram14.checkToFrom row25292Orientation.signs (fun _ => false) box25292_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box25292_8_gram14_run (by decide +kernel)

def box25292_8_gram12 : Tree 12 := .split 14 0x826150415490521042766074509374835341b0935491934091409230 2 4 (-109651615469162) box25292_8_gram13 box25292_8_gram14
private theorem box25292_8_gram12_checked : box25292_8_gram12.checkToFrom row25292Orientation.signs (fun _ => false) box25292_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box25292_8_gram12_run box25292_8_gram12_left_eq box25292_8_gram12_right_eq box25292_8_gram13_checked box25292_8_gram14_checked

def box25292_8_gram10 : Tree 12 := .split 6 0x6074b07276212130b2743240 0 9 (-33795178739259) box25292_8_gram11 box25292_8_gram12
private theorem box25292_8_gram10_checked : box25292_8_gram10.checkToFrom row25292Orientation.signs (fun _ => false) box25292_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box25292_8_gram10_run box25292_8_gram10_left_eq box25292_8_gram10_right_eq box25292_8_gram11_checked box25292_8_gram12_checked

private def box25292_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_8_gram9_right.bind (run row25292Orientation.signs 2 0x82408420))).map Grid.toRows)
private def box25292_8_gram15_run0 : Option (Grid 12) := box25292_8_gram15_run0Rows.map Grid.ofRows
private theorem box25292_8_gram15_run0_eq : (box25292_8_gram9_right.bind (run row25292Orientation.signs 2 0x82408420)) = box25292_8_gram15_run0 := by decide +kernel

private theorem box25292_8_gram15_run : box25292_8_gram9_right.bind (run row25292Orientation.signs 2 0x82408420) = box25292_8_gram15_run0 :=
  box25292_8_gram15_run0_eq

def box25292_8_gram15 : Tree 12 := .close 2 0x82408420
private theorem box25292_8_gram15_checked : box25292_8_gram15.checkToFrom row25292Orientation.signs (fun _ => false) box25292_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box25292_8_gram15_run (by decide +kernel)

def box25292_8_gram9 : Tree 12 := .split 0 0x0 2 4 (-89993029388100) box25292_8_gram10 box25292_8_gram15
private theorem box25292_8_gram9_checked : box25292_8_gram9.checkToFrom row25292Orientation.signs (fun _ => false) box25292_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box25292_8_gram9_run box25292_8_gram9_left_eq box25292_8_gram9_right_eq box25292_8_gram10_checked box25292_8_gram15_checked

private def box25292_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_8_gram8_right.bind (run row25292Orientation.signs 5 0x504154935491b1909140))).map Grid.toRows)
private def box25292_8_gram16_run0 : Option (Grid 12) := box25292_8_gram16_run0Rows.map Grid.ofRows
private theorem box25292_8_gram16_run0_eq : (box25292_8_gram8_right.bind (run row25292Orientation.signs 5 0x504154935491b1909140)) = box25292_8_gram16_run0 := by decide +kernel

private theorem box25292_8_gram16_run : box25292_8_gram8_right.bind (run row25292Orientation.signs 5 0x504154935491b1909140) = box25292_8_gram16_run0 :=
  box25292_8_gram16_run0_eq

private def box25292_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_8_gram16_run0 0 0 2 4 (-89993029388100) false).map Grid.toRows)
private def box25292_8_gram16_left : Option (Grid 12) := box25292_8_gram16_leftRows.map Grid.ofRows
private theorem box25292_8_gram16_left_eq : splitChild? row25292Orientation.signs box25292_8_gram16_run0 0 0 2 4 (-89993029388100) false = box25292_8_gram16_left := by decide +kernel

private def box25292_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_8_gram16_run0 0 0 2 4 (-89993029388100) true).map Grid.toRows)
private def box25292_8_gram16_right : Option (Grid 12) := box25292_8_gram16_rightRows.map Grid.ofRows
private theorem box25292_8_gram16_right_eq : splitChild? row25292Orientation.signs box25292_8_gram16_run0 0 0 2 4 (-89993029388100) true = box25292_8_gram16_right := by decide +kernel

private def box25292_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_8_gram16_left.bind (run row25292Orientation.signs 7 0xb172b072826176212130b2743240))).map Grid.toRows)
private def box25292_8_gram17_run0 : Option (Grid 12) := box25292_8_gram17_run0Rows.map Grid.ofRows
private theorem box25292_8_gram17_run0_eq : (box25292_8_gram16_left.bind (run row25292Orientation.signs 7 0xb172b072826176212130b2743240)) = box25292_8_gram17_run0 := by decide +kernel

private theorem box25292_8_gram17_run : box25292_8_gram16_left.bind (run row25292Orientation.signs 7 0xb172b072826176212130b2743240) = box25292_8_gram17_run0 :=
  box25292_8_gram17_run0_eq

private def box25292_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_8_gram17_run0 0 0 0 9 (8405280110570) false).map Grid.toRows)
private def box25292_8_gram17_left : Option (Grid 12) := box25292_8_gram17_leftRows.map Grid.ofRows
private theorem box25292_8_gram17_left_eq : splitChild? row25292Orientation.signs box25292_8_gram17_run0 0 0 0 9 (8405280110570) false = box25292_8_gram17_left := by decide +kernel

private def box25292_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_8_gram17_run0 0 0 0 9 (8405280110570) true).map Grid.toRows)
private def box25292_8_gram17_right : Option (Grid 12) := box25292_8_gram17_rightRows.map Grid.ofRows
private theorem box25292_8_gram17_right_eq : splitChild? row25292Orientation.signs box25292_8_gram17_run0 0 0 0 9 (8405280110570) true = box25292_8_gram17_right := by decide +kernel

private def box25292_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_8_gram17_left.bind (run row25292Orientation.signs 12 0x504154905210509353415490973092305093549193409140))).map Grid.toRows)
private def box25292_8_gram18_run0 : Option (Grid 12) := box25292_8_gram18_run0Rows.map Grid.ofRows
private theorem box25292_8_gram18_run0_eq : (box25292_8_gram17_left.bind (run row25292Orientation.signs 12 0x504154905210509353415490973092305093549193409140)) = box25292_8_gram18_run0 := by decide +kernel

private theorem box25292_8_gram18_run : box25292_8_gram17_left.bind (run row25292Orientation.signs 12 0x504154905210509353415490973092305093549193409140) = box25292_8_gram18_run0 :=
  box25292_8_gram18_run0_eq

private def box25292_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_8_gram18_run0 0 0 2 4 (-109797548934476) false).map Grid.toRows)
private def box25292_8_gram18_left : Option (Grid 12) := box25292_8_gram18_leftRows.map Grid.ofRows
private theorem box25292_8_gram18_left_eq : splitChild? row25292Orientation.signs box25292_8_gram18_run0 0 0 2 4 (-109797548934476) false = box25292_8_gram18_left := by decide +kernel

private def box25292_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_8_gram18_run0 0 0 2 4 (-109797548934476) true).map Grid.toRows)
private def box25292_8_gram18_right : Option (Grid 12) := box25292_8_gram18_rightRows.map Grid.ofRows
private theorem box25292_8_gram18_right_eq : splitChild? row25292Orientation.signs box25292_8_gram18_run0 0 0 2 4 (-109797548934476) true = box25292_8_gram18_right := by decide +kernel

private def box25292_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_8_gram18_left.bind (run row25292Orientation.signs 17 0x917597b475b4b590b490b540b074b0547541b490b497b07274627142704297417421))).map Grid.toRows)
private def box25292_8_gram19_run0 : Option (Grid 12) := box25292_8_gram19_run0Rows.map Grid.ofRows
private theorem box25292_8_gram19_run0_eq : (box25292_8_gram18_left.bind (run row25292Orientation.signs 17 0x917597b475b4b590b490b540b074b0547541b490b497b07274627142704297417421)) = box25292_8_gram19_run0 := by decide +kernel

private theorem box25292_8_gram19_run : box25292_8_gram18_left.bind (run row25292Orientation.signs 17 0x917597b475b4b590b490b540b074b0547541b490b497b07274627142704297417421) = box25292_8_gram19_run0 :=
  box25292_8_gram19_run0_eq

def box25292_8_gram19 : Tree 12 := .close 17 0x917597b475b4b590b490b540b074b0547541b490b497b07274627142704297417421
private theorem box25292_8_gram19_checked : box25292_8_gram19.checkToFrom row25292Orientation.signs (fun _ => false) box25292_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box25292_8_gram19_run (by decide +kernel)

private def box25292_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_8_gram18_right.bind (run row25292Orientation.signs 32 0xb176b1956194b674b5427132b6a1a681b4909640524021303210b1a5a185b6946174748385436082b172b0729642813270328721762185218421529092408240324021408420))).map Grid.toRows)
private def box25292_8_gram20_run0 : Option (Grid 12) := box25292_8_gram20_run0Rows.map Grid.ofRows
private theorem box25292_8_gram20_run0_eq : (box25292_8_gram18_right.bind (run row25292Orientation.signs 32 0xb176b1956194b674b5427132b6a1a681b4909640524021303210b1a5a185b6946174748385436082b172b0729642813270328721762185218421529092408240324021408420)) = box25292_8_gram20_run0 := by decide +kernel

private def box25292_8_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_8_gram20_run0.bind (run row25292Orientation.signs 3 0xb176b1956194))).map Grid.toRows)
private def box25292_8_gram20_run32 : Option (Grid 12) := box25292_8_gram20_run32Rows.map Grid.ofRows
private theorem box25292_8_gram20_run32_eq : (box25292_8_gram20_run0.bind (run row25292Orientation.signs 3 0xb176b1956194)) = box25292_8_gram20_run32 := by decide +kernel

private theorem box25292_8_gram20_run : box25292_8_gram18_right.bind (run row25292Orientation.signs 35 0xb176b1956194b674b5427132b6a1a681b4909640524021303210b1a5a185b6946174748385436082b172b0729642813270328721762185218421529092408240324021408420) = box25292_8_gram20_run32 :=
  run_from_eq row25292Orientation.signs 32 3 0xb176b1956194b674b5427132b6a1a681b4909640524021303210b1a5a185b6946174748385436082b172b0729642813270328721762185218421529092408240324021408420 box25292_8_gram20_run0_eq (box25292_8_gram20_run32_eq)

def box25292_8_gram20 : Tree 12 := .close 35 0xb176b1956194b674b5427132b6a1a681b4909640524021303210b1a5a185b6946174748385436082b172b0729642813270328721762185218421529092408240324021408420
private theorem box25292_8_gram20_checked : box25292_8_gram20.checkToFrom row25292Orientation.signs (fun _ => false) box25292_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box25292_8_gram20_run (by decide +kernel)

def box25292_8_gram18 : Tree 12 := .split 12 0x504154905210509353415490973092305093549193409140 2 4 (-109797548934476) box25292_8_gram19 box25292_8_gram20
private theorem box25292_8_gram18_checked : box25292_8_gram18.checkToFrom row25292Orientation.signs (fun _ => false) box25292_8_gram17_left = true :=
  Tree.checkToFrom_split_eq box25292_8_gram18_run box25292_8_gram18_left_eq box25292_8_gram18_right_eq box25292_8_gram19_checked box25292_8_gram20_checked

private def box25292_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_8_gram17_right.bind (run row25292Orientation.signs 32 0xa1b7a195b172a7b1b2a1a781a281a761a951a980b1a8a195a095a681a9515041a980a280a185549385a1a0818510a18550938543a05153415041b89085105493b09350935491984093409140))).map Grid.toRows)
private def box25292_8_gram21_run0 : Option (Grid 12) := box25292_8_gram21_run0Rows.map Grid.ofRows
private theorem box25292_8_gram21_run0_eq : (box25292_8_gram17_right.bind (run row25292Orientation.signs 32 0xa1b7a195b172a7b1b2a1a781a281a761a951a980b1a8a195a095a681a9515041a980a280a185549385a1a0818510a18550938543a05153415041b89085105493b09350935491984093409140)) = box25292_8_gram21_run0 := by decide +kernel

private def box25292_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_8_gram21_run0.bind (run row25292Orientation.signs 6 0xa1b7a195b172a7b1b2a1a781))).map Grid.toRows)
private def box25292_8_gram21_run32 : Option (Grid 12) := box25292_8_gram21_run32Rows.map Grid.ofRows
private theorem box25292_8_gram21_run32_eq : (box25292_8_gram21_run0.bind (run row25292Orientation.signs 6 0xa1b7a195b172a7b1b2a1a781)) = box25292_8_gram21_run32 := by decide +kernel

private theorem box25292_8_gram21_run : box25292_8_gram17_right.bind (run row25292Orientation.signs 38 0xa1b7a195b172a7b1b2a1a781a281a761a951a980b1a8a195a095a681a9515041a980a280a185549385a1a0818510a18550938543a05153415041b89085105493b09350935491984093409140) = box25292_8_gram21_run32 :=
  run_from_eq row25292Orientation.signs 32 6 0xa1b7a195b172a7b1b2a1a781a281a761a951a980b1a8a195a095a681a9515041a980a280a185549385a1a0818510a18550938543a05153415041b89085105493b09350935491984093409140 box25292_8_gram21_run0_eq (box25292_8_gram21_run32_eq)

def box25292_8_gram21 : Tree 12 := .close 38 0xa1b7a195b172a7b1b2a1a781a281a761a951a980b1a8a195a095a681a9515041a980a280a185549385a1a0818510a18550938543a05153415041b89085105493b09350935491984093409140
private theorem box25292_8_gram21_checked : box25292_8_gram21.checkToFrom row25292Orientation.signs (fun _ => false) box25292_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box25292_8_gram21_run (by decide +kernel)

def box25292_8_gram17 : Tree 12 := .split 7 0xb172b072826176212130b2743240 0 9 (8405280110570) box25292_8_gram18 box25292_8_gram21
private theorem box25292_8_gram17_checked : box25292_8_gram17.checkToFrom row25292Orientation.signs (fun _ => false) box25292_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box25292_8_gram17_run box25292_8_gram17_left_eq box25292_8_gram17_right_eq box25292_8_gram18_checked box25292_8_gram21_checked

private def box25292_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_8_gram16_right.bind (run row25292Orientation.signs 2 0x82408420))).map Grid.toRows)
private def box25292_8_gram22_run0 : Option (Grid 12) := box25292_8_gram22_run0Rows.map Grid.ofRows
private theorem box25292_8_gram22_run0_eq : (box25292_8_gram16_right.bind (run row25292Orientation.signs 2 0x82408420)) = box25292_8_gram22_run0 := by decide +kernel

private theorem box25292_8_gram22_run : box25292_8_gram16_right.bind (run row25292Orientation.signs 2 0x82408420) = box25292_8_gram22_run0 :=
  box25292_8_gram22_run0_eq

def box25292_8_gram22 : Tree 12 := .close 2 0x82408420
private theorem box25292_8_gram22_checked : box25292_8_gram22.checkToFrom row25292Orientation.signs (fun _ => false) box25292_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box25292_8_gram22_run (by decide +kernel)

def box25292_8_gram16 : Tree 12 := .split 5 0x504154935491b1909140 2 4 (-89993029388100) box25292_8_gram17 box25292_8_gram22
private theorem box25292_8_gram16_checked : box25292_8_gram16.checkToFrom row25292Orientation.signs (fun _ => false) box25292_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box25292_8_gram16_run box25292_8_gram16_left_eq box25292_8_gram16_right_eq box25292_8_gram17_checked box25292_8_gram22_checked

def box25292_8_gram8 : Tree 12 := .split 15 0xb072b2748261928042802130321092813271826190419180984021303210 0 9 (-12694949314344) box25292_8_gram9 box25292_8_gram16
private theorem box25292_8_gram8_checked : box25292_8_gram8.checkToFrom row25292Orientation.signs (fun _ => false) box25292_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box25292_8_gram8_run box25292_8_gram8_left_eq box25292_8_gram8_right_eq box25292_8_gram9_checked box25292_8_gram16_checked

def box25292_8_gram0 : Tree 12 := .split 14 0x32712130321092744280807398539053904382713271876175312160 0 9 (-54895408164173) box25292_8_gram1 box25292_8_gram8
private theorem box25292_8_gram0_checked : box25292_8_gram0.checkToFrom row25292Orientation.signs (fun _ => false) box25292_8_start = true :=
  Tree.checkToFrom_split_eq box25292_8_gram0_run box25292_8_gram0_left_eq box25292_8_gram0_right_eq box25292_8_gram1_checked box25292_8_gram8_checked

def box25292_8 : CoherenceTree 12 := .box box25292_8_gram0

theorem box25292_8_checked : box25292_8.withAngles row25292Pattern row25292Orientation.signs row25292Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row25292Pattern) (s := row25292Orientation.signs) (cuts := row25292Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box25292_8_gram0)
    box25292_8_start_eq box25292_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
