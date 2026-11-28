module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27512Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27512Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27512 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27512_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27512Pattern row27512Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box27512_10_start : Option (Grid 12) := box27512_10_startRows.map Grid.ofRows
private theorem box27512_10_start_eq : (some (angleStart row27512Pattern row27512Cuts (207482242207841, 207851678114774))) = box27512_10_start := by decide +kernel

private def box27512_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_10_start.bind (run row27512Orientation.signs 2 0xb18686b1))).map Grid.toRows)
private def box27512_10_gram0_run0 : Option (Grid 12) := box27512_10_gram0_run0Rows.map Grid.ofRows
private theorem box27512_10_gram0_run0_eq : (box27512_10_start.bind (run row27512Orientation.signs 2 0xb18686b1)) = box27512_10_gram0_run0 := by decide +kernel

private theorem box27512_10_gram0_run : box27512_10_start.bind (run row27512Orientation.signs 2 0xb18686b1) = box27512_10_gram0_run0 :=
  box27512_10_gram0_run0_eq

private def box27512_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_10_gram0_run0 0 0 3 11 (-116128698489512) false).map Grid.toRows)
private def box27512_10_gram0_left : Option (Grid 12) := box27512_10_gram0_leftRows.map Grid.ofRows
private theorem box27512_10_gram0_left_eq : splitChild? row27512Orientation.signs box27512_10_gram0_run0 0 0 3 11 (-116128698489512) false = box27512_10_gram0_left := by decide +kernel

private def box27512_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_10_gram0_run0 0 0 3 11 (-116128698489512) true).map Grid.toRows)
private def box27512_10_gram0_right : Option (Grid 12) := box27512_10_gram0_rightRows.map Grid.ofRows
private theorem box27512_10_gram0_right_eq : splitChild? row27512Orientation.signs box27512_10_gram0_run0 0 0 3 11 (-116128698489512) true = box27512_10_gram0_right := by decide +kernel

private def box27512_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_10_gram0_left.bind (run row27512Orientation.signs 2 0x43b963b1))).map Grid.toRows)
private def box27512_10_gram1_run0 : Option (Grid 12) := box27512_10_gram1_run0Rows.map Grid.ofRows
private theorem box27512_10_gram1_run0_eq : (box27512_10_gram0_left.bind (run row27512Orientation.signs 2 0x43b963b1)) = box27512_10_gram1_run0 := by decide +kernel

private theorem box27512_10_gram1_run : box27512_10_gram0_left.bind (run row27512Orientation.signs 2 0x43b963b1) = box27512_10_gram1_run0 :=
  box27512_10_gram1_run0_eq

private def box27512_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_10_gram1_run0 0 0 3 11 (-161990188302143) false).map Grid.toRows)
private def box27512_10_gram1_left : Option (Grid 12) := box27512_10_gram1_leftRows.map Grid.ofRows
private theorem box27512_10_gram1_left_eq : splitChild? row27512Orientation.signs box27512_10_gram1_run0 0 0 3 11 (-161990188302143) false = box27512_10_gram1_left := by decide +kernel

private def box27512_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_10_gram1_run0 0 0 3 11 (-161990188302143) true).map Grid.toRows)
private def box27512_10_gram1_right : Option (Grid 12) := box27512_10_gram1_rightRows.map Grid.ofRows
private theorem box27512_10_gram1_right_eq : splitChild? row27512Orientation.signs box27512_10_gram1_run0 0 0 3 11 (-161990188302143) true = box27512_10_gram1_right := by decide +kernel

private def box27512_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_10_gram1_left.bind (run row27512Orientation.signs 7 0x31b8819696b498b391b3b49343b1))).map Grid.toRows)
private def box27512_10_gram2_run0 : Option (Grid 12) := box27512_10_gram2_run0Rows.map Grid.ofRows
private theorem box27512_10_gram2_run0_eq : (box27512_10_gram1_left.bind (run row27512Orientation.signs 7 0x31b8819696b498b391b3b49343b1)) = box27512_10_gram2_run0 := by decide +kernel

private theorem box27512_10_gram2_run : box27512_10_gram1_left.bind (run row27512Orientation.signs 7 0x31b8819696b498b391b3b49343b1) = box27512_10_gram2_run0 :=
  box27512_10_gram2_run0_eq

def box27512_10_gram2 : Tree 12 := .close 7 0x31b8819696b498b391b3b49343b1
private theorem box27512_10_gram2_checked : box27512_10_gram2.checkToFrom row27512Orientation.signs (fun _ => false) box27512_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box27512_10_gram2_run (by decide +kernel)

private def box27512_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_10_gram1_right.bind (run row27512Orientation.signs 19 0x6031602121b0b260612063b9b361b261b061b031603163b961b3b163b36163b9968363b998b3))).map Grid.toRows)
private def box27512_10_gram3_run0 : Option (Grid 12) := box27512_10_gram3_run0Rows.map Grid.ofRows
private theorem box27512_10_gram3_run0_eq : (box27512_10_gram1_right.bind (run row27512Orientation.signs 19 0x6031602121b0b260612063b9b361b261b061b031603163b961b3b163b36163b9968363b998b3)) = box27512_10_gram3_run0 := by decide +kernel

private theorem box27512_10_gram3_run : box27512_10_gram1_right.bind (run row27512Orientation.signs 19 0x6031602121b0b260612063b9b361b261b061b031603163b961b3b163b36163b9968363b998b3) = box27512_10_gram3_run0 :=
  box27512_10_gram3_run0_eq

def box27512_10_gram3 : Tree 12 := .close 19 0x6031602121b0b260612063b9b361b261b061b031603163b961b3b163b36163b9968363b998b3
private theorem box27512_10_gram3_checked : box27512_10_gram3.checkToFrom row27512Orientation.signs (fun _ => false) box27512_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box27512_10_gram3_run (by decide +kernel)

def box27512_10_gram1 : Tree 12 := .split 2 0x43b963b1 3 11 (-161990188302143) box27512_10_gram2 box27512_10_gram3
private theorem box27512_10_gram1_checked : box27512_10_gram1.checkToFrom row27512Orientation.signs (fun _ => false) box27512_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27512_10_gram1_run box27512_10_gram1_left_eq box27512_10_gram1_right_eq box27512_10_gram2_checked box27512_10_gram3_checked

private def box27512_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_10_gram0_right.bind (run row27512Orientation.signs 2 0x63b898b3))).map Grid.toRows)
private def box27512_10_gram4_run0 : Option (Grid 12) := box27512_10_gram4_run0Rows.map Grid.ofRows
private theorem box27512_10_gram4_run0_eq : (box27512_10_gram0_right.bind (run row27512Orientation.signs 2 0x63b898b3)) = box27512_10_gram4_run0 := by decide +kernel

private theorem box27512_10_gram4_run : box27512_10_gram0_right.bind (run row27512Orientation.signs 2 0x63b898b3) = box27512_10_gram4_run0 :=
  box27512_10_gram4_run0_eq

private def box27512_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_10_gram4_run0 0 0 3 11 (-70267208676881) false).map Grid.toRows)
private def box27512_10_gram4_left : Option (Grid 12) := box27512_10_gram4_leftRows.map Grid.ofRows
private theorem box27512_10_gram4_left_eq : splitChild? row27512Orientation.signs box27512_10_gram4_run0 0 0 3 11 (-70267208676881) false = box27512_10_gram4_left := by decide +kernel

private def box27512_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_10_gram4_run0 0 0 3 11 (-70267208676881) true).map Grid.toRows)
private def box27512_10_gram4_right : Option (Grid 12) := box27512_10_gram4_rightRows.map Grid.ofRows
private theorem box27512_10_gram4_right_eq : splitChild? row27512Orientation.signs box27512_10_gram4_run0 0 0 3 11 (-70267208676881) true = box27512_10_gram4_right := by decide +kernel

private def box27512_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_10_gram4_left.bind (run row27512Orientation.signs 5 0xb061216063b9968363b1))).map Grid.toRows)
private def box27512_10_gram5_run0 : Option (Grid 12) := box27512_10_gram5_run0Rows.map Grid.ofRows
private theorem box27512_10_gram5_run0_eq : (box27512_10_gram4_left.bind (run row27512Orientation.signs 5 0xb061216063b9968363b1)) = box27512_10_gram5_run0 := by decide +kernel

private theorem box27512_10_gram5_run : box27512_10_gram4_left.bind (run row27512Orientation.signs 5 0xb061216063b9968363b1) = box27512_10_gram5_run0 :=
  box27512_10_gram5_run0_eq

private def box27512_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_10_gram5_run0 0 0 1 11 (56949764030573) false).map Grid.toRows)
private def box27512_10_gram5_left : Option (Grid 12) := box27512_10_gram5_leftRows.map Grid.ofRows
private theorem box27512_10_gram5_left_eq : splitChild? row27512Orientation.signs box27512_10_gram5_run0 0 0 1 11 (56949764030573) false = box27512_10_gram5_left := by decide +kernel

private def box27512_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_10_gram5_run0 0 0 1 11 (56949764030573) true).map Grid.toRows)
private def box27512_10_gram5_right : Option (Grid 12) := box27512_10_gram5_rightRows.map Grid.ofRows
private theorem box27512_10_gram5_right_eq : splitChild? row27512Orientation.signs box27512_10_gram5_run0 0 0 1 11 (56949764030573) true = box27512_10_gram5_right := by decide +kernel

private def box27512_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_10_gram5_left.bind (run row27512Orientation.signs 2 0x91b863b1))).map Grid.toRows)
private def box27512_10_gram6_run0 : Option (Grid 12) := box27512_10_gram6_run0Rows.map Grid.ofRows
private theorem box27512_10_gram6_run0_eq : (box27512_10_gram5_left.bind (run row27512Orientation.signs 2 0x91b863b1)) = box27512_10_gram6_run0 := by decide +kernel

private theorem box27512_10_gram6_run : box27512_10_gram5_left.bind (run row27512Orientation.signs 2 0x91b863b1) = box27512_10_gram6_run0 :=
  box27512_10_gram6_run0_eq

private def box27512_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_10_gram6_run0 0 0 3 11 (-93197953583197) false).map Grid.toRows)
private def box27512_10_gram6_left : Option (Grid 12) := box27512_10_gram6_leftRows.map Grid.ofRows
private theorem box27512_10_gram6_left_eq : splitChild? row27512Orientation.signs box27512_10_gram6_run0 0 0 3 11 (-93197953583197) false = box27512_10_gram6_left := by decide +kernel

private def box27512_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_10_gram6_run0 0 0 3 11 (-93197953583197) true).map Grid.toRows)
private def box27512_10_gram6_right : Option (Grid 12) := box27512_10_gram6_rightRows.map Grid.ofRows
private theorem box27512_10_gram6_right_eq : splitChild? row27512Orientation.signs box27512_10_gram6_run0 0 0 3 11 (-93197953583197) true = box27512_10_gram6_right := by decide +kernel

private def box27512_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_10_gram6_left.bind (run row27512Orientation.signs 14 0x43b9b46143616120603161206031619491b3b16363b9918698b363b1))).map Grid.toRows)
private def box27512_10_gram7_run0 : Option (Grid 12) := box27512_10_gram7_run0Rows.map Grid.ofRows
private theorem box27512_10_gram7_run0_eq : (box27512_10_gram6_left.bind (run row27512Orientation.signs 14 0x43b9b46143616120603161206031619491b3b16363b9918698b363b1)) = box27512_10_gram7_run0 := by decide +kernel

private theorem box27512_10_gram7_run : box27512_10_gram6_left.bind (run row27512Orientation.signs 14 0x43b9b46143616120603161206031619491b3b16363b9918698b363b1) = box27512_10_gram7_run0 :=
  box27512_10_gram7_run0_eq

def box27512_10_gram7 : Tree 12 := .close 14 0x43b9b46143616120603161206031619491b3b16363b9918698b363b1
private theorem box27512_10_gram7_checked : box27512_10_gram7.checkToFrom row27512Orientation.signs (fun _ => false) box27512_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box27512_10_gram7_run (by decide +kernel)

private def box27512_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_10_gram6_right.bind (run row27512Orientation.signs 26 0x63203210216332616031632160212130321032b6b2612130321032b6b26121606194609491b396836031b21063b991b898b3b031))).map Grid.toRows)
private def box27512_10_gram8_run0 : Option (Grid 12) := box27512_10_gram8_run0Rows.map Grid.ofRows
private theorem box27512_10_gram8_run0_eq : (box27512_10_gram6_right.bind (run row27512Orientation.signs 26 0x63203210216332616031632160212130321032b6b2612130321032b6b26121606194609491b396836031b21063b991b898b3b031)) = box27512_10_gram8_run0 := by decide +kernel

private theorem box27512_10_gram8_run : box27512_10_gram6_right.bind (run row27512Orientation.signs 26 0x63203210216332616031632160212130321032b6b2612130321032b6b26121606194609491b396836031b21063b991b898b3b031) = box27512_10_gram8_run0 :=
  box27512_10_gram8_run0_eq

def box27512_10_gram8 : Tree 12 := .close 26 0x63203210216332616031632160212130321032b6b2612130321032b6b26121606194609491b396836031b21063b991b898b3b031
private theorem box27512_10_gram8_checked : box27512_10_gram8.checkToFrom row27512Orientation.signs (fun _ => false) box27512_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box27512_10_gram8_run (by decide +kernel)

def box27512_10_gram6 : Tree 12 := .split 2 0x91b863b1 3 11 (-93197953583197) box27512_10_gram7 box27512_10_gram8
private theorem box27512_10_gram6_checked : box27512_10_gram6.checkToFrom row27512Orientation.signs (fun _ => false) box27512_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box27512_10_gram6_run box27512_10_gram6_left_eq box27512_10_gram6_right_eq box27512_10_gram7_checked box27512_10_gram8_checked

private def box27512_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_10_gram5_right.bind (run row27512Orientation.signs 13 0x6120603161206031612063b9b361603163b961b8816363b1b361))).map Grid.toRows)
private def box27512_10_gram9_run0 : Option (Grid 12) := box27512_10_gram9_run0Rows.map Grid.ofRows
private theorem box27512_10_gram9_run0_eq : (box27512_10_gram5_right.bind (run row27512Orientation.signs 13 0x6120603161206031612063b9b361603163b961b8816363b1b361)) = box27512_10_gram9_run0 := by decide +kernel

private theorem box27512_10_gram9_run : box27512_10_gram5_right.bind (run row27512Orientation.signs 13 0x6120603161206031612063b9b361603163b961b8816363b1b361) = box27512_10_gram9_run0 :=
  box27512_10_gram9_run0_eq

def box27512_10_gram9 : Tree 12 := .close 13 0x6120603161206031612063b9b361603163b961b8816363b1b361
private theorem box27512_10_gram9_checked : box27512_10_gram9.checkToFrom row27512Orientation.signs (fun _ => false) box27512_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box27512_10_gram9_run (by decide +kernel)

def box27512_10_gram5 : Tree 12 := .split 5 0xb061216063b9968363b1 1 11 (56949764030573) box27512_10_gram6 box27512_10_gram9
private theorem box27512_10_gram5_checked : box27512_10_gram5.checkToFrom row27512Orientation.signs (fun _ => false) box27512_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box27512_10_gram5_run box27512_10_gram5_left_eq box27512_10_gram5_right_eq box27512_10_gram6_checked box27512_10_gram9_checked

private def box27512_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_10_gram4_right.bind (run row27512Orientation.signs 32 0x63212130321032b621b3b263b16363b132b1b26121606120b2103210b031603160212160b398619498b391b3b16363b191b8b398609498b396b3b16363b1b39898b3968363b163b8b39898b3b093))).map Grid.toRows)
private def box27512_10_gram10_run0 : Option (Grid 12) := box27512_10_gram10_run0Rows.map Grid.ofRows
private theorem box27512_10_gram10_run0_eq : (box27512_10_gram4_right.bind (run row27512Orientation.signs 32 0x63212130321032b621b3b263b16363b132b1b26121606120b2103210b031603160212160b398619498b391b3b16363b191b8b398609498b396b3b16363b1b39898b3968363b163b8b39898b3b093)) = box27512_10_gram10_run0 := by decide +kernel

private def box27512_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_10_gram10_run0.bind (run row27512Orientation.signs 7 0x63212130321032b621b3b263b163))).map Grid.toRows)
private def box27512_10_gram10_run32 : Option (Grid 12) := box27512_10_gram10_run32Rows.map Grid.ofRows
private theorem box27512_10_gram10_run32_eq : (box27512_10_gram10_run0.bind (run row27512Orientation.signs 7 0x63212130321032b621b3b263b163)) = box27512_10_gram10_run32 := by decide +kernel

private theorem box27512_10_gram10_run : box27512_10_gram4_right.bind (run row27512Orientation.signs 39 0x63212130321032b621b3b263b16363b132b1b26121606120b2103210b031603160212160b398619498b391b3b16363b191b8b398609498b396b3b16363b1b39898b3968363b163b8b39898b3b093) = box27512_10_gram10_run32 :=
  run_from_eq row27512Orientation.signs 32 7 0x63212130321032b621b3b263b16363b132b1b26121606120b2103210b031603160212160b398619498b391b3b16363b191b8b398609498b396b3b16363b1b39898b3968363b163b8b39898b3b093 box27512_10_gram10_run0_eq (box27512_10_gram10_run32_eq)

def box27512_10_gram10 : Tree 12 := .close 39 0x63212130321032b621b3b263b16363b132b1b26121606120b2103210b031603160212160b398619498b391b3b16363b191b8b398609498b396b3b16363b1b39898b3968363b163b8b39898b3b093
private theorem box27512_10_gram10_checked : box27512_10_gram10.checkToFrom row27512Orientation.signs (fun _ => false) box27512_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box27512_10_gram10_run (by decide +kernel)

def box27512_10_gram4 : Tree 12 := .split 2 0x63b898b3 3 11 (-70267208676881) box27512_10_gram5 box27512_10_gram10
private theorem box27512_10_gram4_checked : box27512_10_gram4.checkToFrom row27512Orientation.signs (fun _ => false) box27512_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27512_10_gram4_run box27512_10_gram4_left_eq box27512_10_gram4_right_eq box27512_10_gram5_checked box27512_10_gram10_checked

def box27512_10_gram0 : Tree 12 := .split 2 0xb18686b1 3 11 (-116128698489512) box27512_10_gram1 box27512_10_gram4
private theorem box27512_10_gram0_checked : box27512_10_gram0.checkToFrom row27512Orientation.signs (fun _ => false) box27512_10_start = true :=
  Tree.checkToFrom_split_eq box27512_10_gram0_run box27512_10_gram0_left_eq box27512_10_gram0_right_eq box27512_10_gram1_checked box27512_10_gram4_checked

def box27512_10 : CoherenceTree 12 := .box box27512_10_gram0

theorem box27512_10_checked : box27512_10.withAngles row27512Pattern row27512Orientation.signs row27512Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27512Pattern) (s := row27512Orientation.signs) (cuts := row27512Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27512_10_gram0)
    box27512_10_start_eq box27512_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
