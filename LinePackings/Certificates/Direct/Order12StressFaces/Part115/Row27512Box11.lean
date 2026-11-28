module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27512Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27512Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27512 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27512_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27512Pattern row27512Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box27512_11_start : Option (Grid 12) := box27512_11_startRows.map Grid.ofRows
private theorem box27512_11_start_eq : (some (angleStart row27512Pattern row27512Cuts (207851678114774, 208221114021707))) = box27512_11_start := by decide +kernel

private def box27512_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_11_start.bind (run row27512Orientation.signs 4 0xb18696b186b19140))).map Grid.toRows)
private def box27512_11_gram0_run0 : Option (Grid 12) := box27512_11_gram0_run0Rows.map Grid.ofRows
private theorem box27512_11_gram0_run0_eq : (box27512_11_start.bind (run row27512Orientation.signs 4 0xb18696b186b19140)) = box27512_11_gram0_run0 := by decide +kernel

private theorem box27512_11_gram0_run : box27512_11_start.bind (run row27512Orientation.signs 4 0xb18696b186b19140) = box27512_11_gram0_run0 :=
  box27512_11_gram0_run0_eq

private def box27512_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_11_gram0_run0 0 0 3 11 (-116858542213403) false).map Grid.toRows)
private def box27512_11_gram0_left : Option (Grid 12) := box27512_11_gram0_leftRows.map Grid.ofRows
private theorem box27512_11_gram0_left_eq : splitChild? row27512Orientation.signs box27512_11_gram0_run0 0 0 3 11 (-116858542213403) false = box27512_11_gram0_left := by decide +kernel

private def box27512_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_11_gram0_run0 0 0 3 11 (-116858542213403) true).map Grid.toRows)
private def box27512_11_gram0_right : Option (Grid 12) := box27512_11_gram0_rightRows.map Grid.ofRows
private theorem box27512_11_gram0_right_eq : splitChild? row27512Orientation.signs box27512_11_gram0_run0 0 0 3 11 (-116858542213403) true = box27512_11_gram0_right := by decide +kernel

private def box27512_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_11_gram0_left.bind (run row27512Orientation.signs 2 0x43b963b1))).map Grid.toRows)
private def box27512_11_gram1_run0 : Option (Grid 12) := box27512_11_gram1_run0Rows.map Grid.ofRows
private theorem box27512_11_gram1_run0_eq : (box27512_11_gram0_left.bind (run row27512Orientation.signs 2 0x43b963b1)) = box27512_11_gram1_run0 := by decide +kernel

private theorem box27512_11_gram1_run : box27512_11_gram0_left.bind (run row27512Orientation.signs 2 0x43b963b1) = box27512_11_gram1_run0 :=
  box27512_11_gram1_run0_eq

private def box27512_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_11_gram1_run0 0 0 3 11 (-162539828117555) false).map Grid.toRows)
private def box27512_11_gram1_left : Option (Grid 12) := box27512_11_gram1_leftRows.map Grid.ofRows
private theorem box27512_11_gram1_left_eq : splitChild? row27512Orientation.signs box27512_11_gram1_run0 0 0 3 11 (-162539828117555) false = box27512_11_gram1_left := by decide +kernel

private def box27512_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_11_gram1_run0 0 0 3 11 (-162539828117555) true).map Grid.toRows)
private def box27512_11_gram1_right : Option (Grid 12) := box27512_11_gram1_rightRows.map Grid.ofRows
private theorem box27512_11_gram1_right_eq : splitChild? row27512Orientation.signs box27512_11_gram1_run0 0 0 3 11 (-162539828117555) true = box27512_11_gram1_right := by decide +kernel

private def box27512_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_11_gram1_left.bind (run row27512Orientation.signs 3 0x639463b143b1))).map Grid.toRows)
private def box27512_11_gram2_run0 : Option (Grid 12) := box27512_11_gram2_run0Rows.map Grid.ofRows
private theorem box27512_11_gram2_run0_eq : (box27512_11_gram1_left.bind (run row27512Orientation.signs 3 0x639463b143b1)) = box27512_11_gram2_run0 := by decide +kernel

private theorem box27512_11_gram2_run : box27512_11_gram1_left.bind (run row27512Orientation.signs 3 0x639463b143b1) = box27512_11_gram2_run0 :=
  box27512_11_gram2_run0_eq

def box27512_11_gram2 : Tree 12 := .close 3 0x639463b143b1
private theorem box27512_11_gram2_checked : box27512_11_gram2.checkToFrom row27512Orientation.signs (fun _ => false) box27512_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box27512_11_gram2_run (by decide +kernel)

private def box27512_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_11_gram1_right.bind (run row27512Orientation.signs 13 0xb963b361963163b991b361b3b163b36163b99186968363b998b3))).map Grid.toRows)
private def box27512_11_gram3_run0 : Option (Grid 12) := box27512_11_gram3_run0Rows.map Grid.ofRows
private theorem box27512_11_gram3_run0_eq : (box27512_11_gram1_right.bind (run row27512Orientation.signs 13 0xb963b361963163b991b361b3b163b36163b99186968363b998b3)) = box27512_11_gram3_run0 := by decide +kernel

private theorem box27512_11_gram3_run : box27512_11_gram1_right.bind (run row27512Orientation.signs 13 0xb963b361963163b991b361b3b163b36163b99186968363b998b3) = box27512_11_gram3_run0 :=
  box27512_11_gram3_run0_eq

def box27512_11_gram3 : Tree 12 := .close 13 0xb963b361963163b991b361b3b163b36163b99186968363b998b3
private theorem box27512_11_gram3_checked : box27512_11_gram3.checkToFrom row27512Orientation.signs (fun _ => false) box27512_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box27512_11_gram3_run (by decide +kernel)

def box27512_11_gram1 : Tree 12 := .split 2 0x43b963b1 3 11 (-162539828117555) box27512_11_gram2 box27512_11_gram3
private theorem box27512_11_gram1_checked : box27512_11_gram1.checkToFrom row27512Orientation.signs (fun _ => false) box27512_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27512_11_gram1_run box27512_11_gram1_left_eq box27512_11_gram1_right_eq box27512_11_gram2_checked box27512_11_gram3_checked

private def box27512_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_11_gram0_right.bind (run row27512Orientation.signs 2 0x63b898b3))).map Grid.toRows)
private def box27512_11_gram4_run0 : Option (Grid 12) := box27512_11_gram4_run0Rows.map Grid.ofRows
private theorem box27512_11_gram4_run0_eq : (box27512_11_gram0_right.bind (run row27512Orientation.signs 2 0x63b898b3)) = box27512_11_gram4_run0 := by decide +kernel

private theorem box27512_11_gram4_run : box27512_11_gram0_right.bind (run row27512Orientation.signs 2 0x63b898b3) = box27512_11_gram4_run0 :=
  box27512_11_gram4_run0_eq

private def box27512_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_11_gram4_run0 0 0 3 11 (-71177256309251) false).map Grid.toRows)
private def box27512_11_gram4_left : Option (Grid 12) := box27512_11_gram4_leftRows.map Grid.ofRows
private theorem box27512_11_gram4_left_eq : splitChild? row27512Orientation.signs box27512_11_gram4_run0 0 0 3 11 (-71177256309251) false = box27512_11_gram4_left := by decide +kernel

private def box27512_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_11_gram4_run0 0 0 3 11 (-71177256309251) true).map Grid.toRows)
private def box27512_11_gram4_right : Option (Grid 12) := box27512_11_gram4_rightRows.map Grid.ofRows
private theorem box27512_11_gram4_right_eq : splitChild? row27512Orientation.signs box27512_11_gram4_run0 0 0 3 11 (-71177256309251) true = box27512_11_gram4_right := by decide +kernel

private def box27512_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_11_gram4_left.bind (run row27512Orientation.signs 4 0xb06163b9968363b1))).map Grid.toRows)
private def box27512_11_gram5_run0 : Option (Grid 12) := box27512_11_gram5_run0Rows.map Grid.ofRows
private theorem box27512_11_gram5_run0_eq : (box27512_11_gram4_left.bind (run row27512Orientation.signs 4 0xb06163b9968363b1)) = box27512_11_gram5_run0 := by decide +kernel

private theorem box27512_11_gram5_run : box27512_11_gram4_left.bind (run row27512Orientation.signs 4 0xb06163b9968363b1) = box27512_11_gram5_run0 :=
  box27512_11_gram5_run0_eq

private def box27512_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_11_gram5_run0 0 0 1 11 (56771201168349) false).map Grid.toRows)
private def box27512_11_gram5_left : Option (Grid 12) := box27512_11_gram5_leftRows.map Grid.ofRows
private theorem box27512_11_gram5_left_eq : splitChild? row27512Orientation.signs box27512_11_gram5_run0 0 0 1 11 (56771201168349) false = box27512_11_gram5_left := by decide +kernel

private def box27512_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_11_gram5_run0 0 0 1 11 (56771201168349) true).map Grid.toRows)
private def box27512_11_gram5_right : Option (Grid 12) := box27512_11_gram5_rightRows.map Grid.ofRows
private theorem box27512_11_gram5_right_eq : splitChild? row27512Orientation.signs box27512_11_gram5_run0 0 0 1 11 (56771201168349) true = box27512_11_gram5_right := by decide +kernel

private def box27512_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_11_gram5_left.bind (run row27512Orientation.signs 2 0x216063b1))).map Grid.toRows)
private def box27512_11_gram6_run0 : Option (Grid 12) := box27512_11_gram6_run0Rows.map Grid.ofRows
private theorem box27512_11_gram6_run0_eq : (box27512_11_gram5_left.bind (run row27512Orientation.signs 2 0x216063b1)) = box27512_11_gram6_run0 := by decide +kernel

private theorem box27512_11_gram6_run : box27512_11_gram5_left.bind (run row27512Orientation.signs 2 0x216063b1) = box27512_11_gram6_run0 :=
  box27512_11_gram6_run0_eq

private def box27512_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_11_gram6_run0 0 0 3 11 (-94017899261327) false).map Grid.toRows)
private def box27512_11_gram6_left : Option (Grid 12) := box27512_11_gram6_leftRows.map Grid.ofRows
private theorem box27512_11_gram6_left_eq : splitChild? row27512Orientation.signs box27512_11_gram6_run0 0 0 3 11 (-94017899261327) false = box27512_11_gram6_left := by decide +kernel

private def box27512_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_11_gram6_run0 0 0 3 11 (-94017899261327) true).map Grid.toRows)
private def box27512_11_gram6_right : Option (Grid 12) := box27512_11_gram6_rightRows.map Grid.ofRows
private theorem box27512_11_gram6_right_eq : splitChild? row27512Orientation.signs box27512_11_gram6_run0 0 0 3 11 (-94017899261327) true = box27512_11_gram6_right := by decide +kernel

private def box27512_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_11_gram6_left.bind (run row27512Orientation.signs 14 0x43b9b46143616120603161206031619491b3b16363b9918698b363b1))).map Grid.toRows)
private def box27512_11_gram7_run0 : Option (Grid 12) := box27512_11_gram7_run0Rows.map Grid.ofRows
private theorem box27512_11_gram7_run0_eq : (box27512_11_gram6_left.bind (run row27512Orientation.signs 14 0x43b9b46143616120603161206031619491b3b16363b9918698b363b1)) = box27512_11_gram7_run0 := by decide +kernel

private theorem box27512_11_gram7_run : box27512_11_gram6_left.bind (run row27512Orientation.signs 14 0x43b9b46143616120603161206031619491b3b16363b9918698b363b1) = box27512_11_gram7_run0 :=
  box27512_11_gram7_run0_eq

def box27512_11_gram7 : Tree 12 := .close 14 0x43b9b46143616120603161206031619491b3b16363b9918698b363b1
private theorem box27512_11_gram7_checked : box27512_11_gram7.checkToFrom row27512Orientation.signs (fun _ => false) box27512_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box27512_11_gram7_run (by decide +kernel)

private def box27512_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_11_gram6_right.bind (run row27512Orientation.signs 24 0x60323261632160212130321032612130321032b6b2612130321032b6b2612160619491b36031b21063b991b898b3b031))).map Grid.toRows)
private def box27512_11_gram8_run0 : Option (Grid 12) := box27512_11_gram8_run0Rows.map Grid.ofRows
private theorem box27512_11_gram8_run0_eq : (box27512_11_gram6_right.bind (run row27512Orientation.signs 24 0x60323261632160212130321032612130321032b6b2612130321032b6b2612160619491b36031b21063b991b898b3b031)) = box27512_11_gram8_run0 := by decide +kernel

private theorem box27512_11_gram8_run : box27512_11_gram6_right.bind (run row27512Orientation.signs 24 0x60323261632160212130321032612130321032b6b2612130321032b6b2612160619491b36031b21063b991b898b3b031) = box27512_11_gram8_run0 :=
  box27512_11_gram8_run0_eq

def box27512_11_gram8 : Tree 12 := .close 24 0x60323261632160212130321032612130321032b6b2612130321032b6b2612160619491b36031b21063b991b898b3b031
private theorem box27512_11_gram8_checked : box27512_11_gram8.checkToFrom row27512Orientation.signs (fun _ => false) box27512_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box27512_11_gram8_run (by decide +kernel)

def box27512_11_gram6 : Tree 12 := .split 2 0x216063b1 3 11 (-94017899261327) box27512_11_gram7 box27512_11_gram8
private theorem box27512_11_gram6_checked : box27512_11_gram6.checkToFrom row27512Orientation.signs (fun _ => false) box27512_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box27512_11_gram6_run box27512_11_gram6_left_eq box27512_11_gram6_right_eq box27512_11_gram7_checked box27512_11_gram8_checked

private def box27512_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_11_gram5_right.bind (run row27512Orientation.signs 21 0x3120326121306120321032b6b361b26160312160612063b9b186b361603163b961b8816386b163b1b361))).map Grid.toRows)
private def box27512_11_gram9_run0 : Option (Grid 12) := box27512_11_gram9_run0Rows.map Grid.ofRows
private theorem box27512_11_gram9_run0_eq : (box27512_11_gram5_right.bind (run row27512Orientation.signs 21 0x3120326121306120321032b6b361b26160312160612063b9b186b361603163b961b8816386b163b1b361)) = box27512_11_gram9_run0 := by decide +kernel

private theorem box27512_11_gram9_run : box27512_11_gram5_right.bind (run row27512Orientation.signs 21 0x3120326121306120321032b6b361b26160312160612063b9b186b361603163b961b8816386b163b1b361) = box27512_11_gram9_run0 :=
  box27512_11_gram9_run0_eq

def box27512_11_gram9 : Tree 12 := .close 21 0x3120326121306120321032b6b361b26160312160612063b9b186b361603163b961b8816386b163b1b361
private theorem box27512_11_gram9_checked : box27512_11_gram9.checkToFrom row27512Orientation.signs (fun _ => false) box27512_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box27512_11_gram9_run (by decide +kernel)

def box27512_11_gram5 : Tree 12 := .split 4 0xb06163b9968363b1 1 11 (56771201168349) box27512_11_gram6 box27512_11_gram9
private theorem box27512_11_gram5_checked : box27512_11_gram5.checkToFrom row27512Orientation.signs (fun _ => false) box27512_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box27512_11_gram5_run box27512_11_gram5_left_eq box27512_11_gram5_right_eq box27512_11_gram6_checked box27512_11_gram9_checked

private def box27512_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_11_gram4_right.bind (run row27512Orientation.signs 32 0x63212130321021b3b263b2613261213032b6619491b3b16363b1b261b2103210b398619498b396b391b3b16363b1b031216091b8b398609498b3b16363b1b39898b3968363b163b8b39898b3b093))).map Grid.toRows)
private def box27512_11_gram10_run0 : Option (Grid 12) := box27512_11_gram10_run0Rows.map Grid.ofRows
private theorem box27512_11_gram10_run0_eq : (box27512_11_gram4_right.bind (run row27512Orientation.signs 32 0x63212130321021b3b263b2613261213032b6619491b3b16363b1b261b2103210b398619498b396b391b3b16363b1b031216091b8b398609498b3b16363b1b39898b3968363b163b8b39898b3b093)) = box27512_11_gram10_run0 := by decide +kernel

private def box27512_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_11_gram10_run0.bind (run row27512Orientation.signs 7 0x63212130321021b3b263b2613261))).map Grid.toRows)
private def box27512_11_gram10_run32 : Option (Grid 12) := box27512_11_gram10_run32Rows.map Grid.ofRows
private theorem box27512_11_gram10_run32_eq : (box27512_11_gram10_run0.bind (run row27512Orientation.signs 7 0x63212130321021b3b263b2613261)) = box27512_11_gram10_run32 := by decide +kernel

private theorem box27512_11_gram10_run : box27512_11_gram4_right.bind (run row27512Orientation.signs 39 0x63212130321021b3b263b2613261213032b6619491b3b16363b1b261b2103210b398619498b396b391b3b16363b1b031216091b8b398609498b3b16363b1b39898b3968363b163b8b39898b3b093) = box27512_11_gram10_run32 :=
  run_from_eq row27512Orientation.signs 32 7 0x63212130321021b3b263b2613261213032b6619491b3b16363b1b261b2103210b398619498b396b391b3b16363b1b031216091b8b398609498b3b16363b1b39898b3968363b163b8b39898b3b093 box27512_11_gram10_run0_eq (box27512_11_gram10_run32_eq)

def box27512_11_gram10 : Tree 12 := .close 39 0x63212130321021b3b263b2613261213032b6619491b3b16363b1b261b2103210b398619498b396b391b3b16363b1b031216091b8b398609498b3b16363b1b39898b3968363b163b8b39898b3b093
private theorem box27512_11_gram10_checked : box27512_11_gram10.checkToFrom row27512Orientation.signs (fun _ => false) box27512_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box27512_11_gram10_run (by decide +kernel)

def box27512_11_gram4 : Tree 12 := .split 2 0x63b898b3 3 11 (-71177256309251) box27512_11_gram5 box27512_11_gram10
private theorem box27512_11_gram4_checked : box27512_11_gram4.checkToFrom row27512Orientation.signs (fun _ => false) box27512_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27512_11_gram4_run box27512_11_gram4_left_eq box27512_11_gram4_right_eq box27512_11_gram5_checked box27512_11_gram10_checked

def box27512_11_gram0 : Tree 12 := .split 4 0xb18696b186b19140 3 11 (-116858542213403) box27512_11_gram1 box27512_11_gram4
private theorem box27512_11_gram0_checked : box27512_11_gram0.checkToFrom row27512Orientation.signs (fun _ => false) box27512_11_start = true :=
  Tree.checkToFrom_split_eq box27512_11_gram0_run box27512_11_gram0_left_eq box27512_11_gram0_right_eq box27512_11_gram1_checked box27512_11_gram4_checked

def box27512_11 : CoherenceTree 12 := .box box27512_11_gram0

theorem box27512_11_checked : box27512_11.withAngles row27512Pattern row27512Orientation.signs row27512Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27512Pattern) (s := row27512Orientation.signs) (cuts := row27512Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27512_11_gram0)
    box27512_11_start_eq box27512_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
