module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27512Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27512Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27512 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27512_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27512Pattern row27512Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27512_12_start : Option (Grid 12) := box27512_12_startRows.map Grid.ofRows
private theorem box27512_12_start_eq : (some (angleStart row27512Pattern row27512Cuts (208221114021707, 208590549928640))) = box27512_12_start := by decide +kernel

private def box27512_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_12_start.bind (run row27512Orientation.signs 3 0xb18696b186b1))).map Grid.toRows)
private def box27512_12_gram0_run0 : Option (Grid 12) := box27512_12_gram0_run0Rows.map Grid.ofRows
private theorem box27512_12_gram0_run0_eq : (box27512_12_start.bind (run row27512Orientation.signs 3 0xb18696b186b1)) = box27512_12_gram0_run0 := by decide +kernel

private theorem box27512_12_gram0_run : box27512_12_start.bind (run row27512Orientation.signs 3 0xb18696b186b1) = box27512_12_gram0_run0 :=
  box27512_12_gram0_run0_eq

private def box27512_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_12_gram0_run0 0 0 3 11 (-117589355706549) false).map Grid.toRows)
private def box27512_12_gram0_left : Option (Grid 12) := box27512_12_gram0_leftRows.map Grid.ofRows
private theorem box27512_12_gram0_left_eq : splitChild? row27512Orientation.signs box27512_12_gram0_run0 0 0 3 11 (-117589355706549) false = box27512_12_gram0_left := by decide +kernel

private def box27512_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_12_gram0_run0 0 0 3 11 (-117589355706549) true).map Grid.toRows)
private def box27512_12_gram0_right : Option (Grid 12) := box27512_12_gram0_rightRows.map Grid.ofRows
private theorem box27512_12_gram0_right_eq : splitChild? row27512Orientation.signs box27512_12_gram0_run0 0 0 3 11 (-117589355706549) true = box27512_12_gram0_right := by decide +kernel

private def box27512_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_12_gram0_left.bind (run row27512Orientation.signs 3 0x43b963b143b1))).map Grid.toRows)
private def box27512_12_gram1_run0 : Option (Grid 12) := box27512_12_gram1_run0Rows.map Grid.ofRows
private theorem box27512_12_gram1_run0_eq : (box27512_12_gram0_left.bind (run row27512Orientation.signs 3 0x43b963b143b1)) = box27512_12_gram1_run0 := by decide +kernel

private theorem box27512_12_gram1_run : box27512_12_gram0_left.bind (run row27512Orientation.signs 3 0x43b963b143b1) = box27512_12_gram1_run0 :=
  box27512_12_gram1_run0_eq

private def box27512_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_12_gram1_run0 0 0 3 11 (-163089952817595) false).map Grid.toRows)
private def box27512_12_gram1_left : Option (Grid 12) := box27512_12_gram1_leftRows.map Grid.ofRows
private theorem box27512_12_gram1_left_eq : splitChild? row27512Orientation.signs box27512_12_gram1_run0 0 0 3 11 (-163089952817595) false = box27512_12_gram1_left := by decide +kernel

private def box27512_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_12_gram1_run0 0 0 3 11 (-163089952817595) true).map Grid.toRows)
private def box27512_12_gram1_right : Option (Grid 12) := box27512_12_gram1_rightRows.map Grid.ofRows
private theorem box27512_12_gram1_right_eq : splitChild? row27512Orientation.signs box27512_12_gram1_run0 0 0 3 11 (-163089952817595) true = box27512_12_gram1_right := by decide +kernel

private def box27512_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_12_gram1_left.bind (run row27512Orientation.signs 3 0x639463b143b1))).map Grid.toRows)
private def box27512_12_gram2_run0 : Option (Grid 12) := box27512_12_gram2_run0Rows.map Grid.ofRows
private theorem box27512_12_gram2_run0_eq : (box27512_12_gram1_left.bind (run row27512Orientation.signs 3 0x639463b143b1)) = box27512_12_gram2_run0 := by decide +kernel

private theorem box27512_12_gram2_run : box27512_12_gram1_left.bind (run row27512Orientation.signs 3 0x639463b143b1) = box27512_12_gram2_run0 :=
  box27512_12_gram2_run0_eq

def box27512_12_gram2 : Tree 12 := .close 3 0x639463b143b1
private theorem box27512_12_gram2_checked : box27512_12_gram2.checkToFrom row27512Orientation.signs (fun _ => false) box27512_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box27512_12_gram2_run (by decide +kernel)

private def box27512_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_12_gram1_right.bind (run row27512Orientation.signs 17 0x93b898b6b39698b396b386b39863b36163b961b39683b163b36163b996b498b3b493))).map Grid.toRows)
private def box27512_12_gram3_run0 : Option (Grid 12) := box27512_12_gram3_run0Rows.map Grid.ofRows
private theorem box27512_12_gram3_run0_eq : (box27512_12_gram1_right.bind (run row27512Orientation.signs 17 0x93b898b6b39698b396b386b39863b36163b961b39683b163b36163b996b498b3b493)) = box27512_12_gram3_run0 := by decide +kernel

private theorem box27512_12_gram3_run : box27512_12_gram1_right.bind (run row27512Orientation.signs 17 0x93b898b6b39698b396b386b39863b36163b961b39683b163b36163b996b498b3b493) = box27512_12_gram3_run0 :=
  box27512_12_gram3_run0_eq

def box27512_12_gram3 : Tree 12 := .close 17 0x93b898b6b39698b396b386b39863b36163b961b39683b163b36163b996b498b3b493
private theorem box27512_12_gram3_checked : box27512_12_gram3.checkToFrom row27512Orientation.signs (fun _ => false) box27512_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box27512_12_gram3_run (by decide +kernel)

def box27512_12_gram1 : Tree 12 := .split 3 0x43b963b143b1 3 11 (-163089952817595) box27512_12_gram2 box27512_12_gram3
private theorem box27512_12_gram1_checked : box27512_12_gram1.checkToFrom row27512Orientation.signs (fun _ => false) box27512_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27512_12_gram1_run box27512_12_gram1_left_eq box27512_12_gram1_right_eq box27512_12_gram2_checked box27512_12_gram3_checked

private def box27512_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_12_gram0_right.bind (run row27512Orientation.signs 2 0x63b898b3))).map Grid.toRows)
private def box27512_12_gram4_run0 : Option (Grid 12) := box27512_12_gram4_run0Rows.map Grid.ofRows
private theorem box27512_12_gram4_run0_eq : (box27512_12_gram0_right.bind (run row27512Orientation.signs 2 0x63b898b3)) = box27512_12_gram4_run0 := by decide +kernel

private theorem box27512_12_gram4_run : box27512_12_gram0_right.bind (run row27512Orientation.signs 2 0x63b898b3) = box27512_12_gram4_run0 :=
  box27512_12_gram4_run0_eq

private def box27512_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_12_gram4_run0 0 0 3 11 (-72088758595504) false).map Grid.toRows)
private def box27512_12_gram4_left : Option (Grid 12) := box27512_12_gram4_leftRows.map Grid.ofRows
private theorem box27512_12_gram4_left_eq : splitChild? row27512Orientation.signs box27512_12_gram4_run0 0 0 3 11 (-72088758595504) false = box27512_12_gram4_left := by decide +kernel

private def box27512_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_12_gram4_run0 0 0 3 11 (-72088758595504) true).map Grid.toRows)
private def box27512_12_gram4_right : Option (Grid 12) := box27512_12_gram4_rightRows.map Grid.ofRows
private theorem box27512_12_gram4_right_eq : splitChild? row27512Orientation.signs box27512_12_gram4_run0 0 0 3 11 (-72088758595504) true = box27512_12_gram4_right := by decide +kernel

private def box27512_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_12_gram4_left.bind (run row27512Orientation.signs 5 0xb06163b998b3968363b1))).map Grid.toRows)
private def box27512_12_gram5_run0 : Option (Grid 12) := box27512_12_gram5_run0Rows.map Grid.ofRows
private theorem box27512_12_gram5_run0_eq : (box27512_12_gram4_left.bind (run row27512Orientation.signs 5 0xb06163b998b3968363b1)) = box27512_12_gram5_run0 := by decide +kernel

private theorem box27512_12_gram5_run : box27512_12_gram4_left.bind (run row27512Orientation.signs 5 0xb06163b998b3968363b1) = box27512_12_gram5_run0 :=
  box27512_12_gram5_run0_eq

private def box27512_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_12_gram5_run0 0 0 1 11 (56594020794651) false).map Grid.toRows)
private def box27512_12_gram5_left : Option (Grid 12) := box27512_12_gram5_leftRows.map Grid.ofRows
private theorem box27512_12_gram5_left_eq : splitChild? row27512Orientation.signs box27512_12_gram5_run0 0 0 1 11 (56594020794651) false = box27512_12_gram5_left := by decide +kernel

private def box27512_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_12_gram5_run0 0 0 1 11 (56594020794651) true).map Grid.toRows)
private def box27512_12_gram5_right : Option (Grid 12) := box27512_12_gram5_rightRows.map Grid.ofRows
private theorem box27512_12_gram5_right_eq : splitChild? row27512Orientation.signs box27512_12_gram5_run0 0 0 1 11 (56594020794651) true = box27512_12_gram5_right := by decide +kernel

private def box27512_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_12_gram5_left.bind (run row27512Orientation.signs 3 0x2160968363b1))).map Grid.toRows)
private def box27512_12_gram6_run0 : Option (Grid 12) := box27512_12_gram6_run0Rows.map Grid.ofRows
private theorem box27512_12_gram6_run0_eq : (box27512_12_gram5_left.bind (run row27512Orientation.signs 3 0x2160968363b1)) = box27512_12_gram6_run0 := by decide +kernel

private theorem box27512_12_gram6_run : box27512_12_gram5_left.bind (run row27512Orientation.signs 3 0x2160968363b1) = box27512_12_gram6_run0 :=
  box27512_12_gram6_run0_eq

private def box27512_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_12_gram6_run0 0 0 3 11 (-94839057151027) false).map Grid.toRows)
private def box27512_12_gram6_left : Option (Grid 12) := box27512_12_gram6_leftRows.map Grid.ofRows
private theorem box27512_12_gram6_left_eq : splitChild? row27512Orientation.signs box27512_12_gram6_run0 0 0 3 11 (-94839057151027) false = box27512_12_gram6_left := by decide +kernel

private def box27512_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_12_gram6_run0 0 0 3 11 (-94839057151027) true).map Grid.toRows)
private def box27512_12_gram6_right : Option (Grid 12) := box27512_12_gram6_rightRows.map Grid.ofRows
private theorem box27512_12_gram6_right_eq : splitChild? row27512Orientation.signs box27512_12_gram6_run0 0 0 3 11 (-94839057151027) true = box27512_12_gram6_right := by decide +kernel

private def box27512_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_12_gram6_left.bind (run row27512Orientation.signs 19 0xb394b493b4614361612043b9b461603161206031619491b3b16363b9918698b39683816363b1))).map Grid.toRows)
private def box27512_12_gram7_run0 : Option (Grid 12) := box27512_12_gram7_run0Rows.map Grid.ofRows
private theorem box27512_12_gram7_run0_eq : (box27512_12_gram6_left.bind (run row27512Orientation.signs 19 0xb394b493b4614361612043b9b461603161206031619491b3b16363b9918698b39683816363b1)) = box27512_12_gram7_run0 := by decide +kernel

private theorem box27512_12_gram7_run : box27512_12_gram6_left.bind (run row27512Orientation.signs 19 0xb394b493b4614361612043b9b461603161206031619491b3b16363b9918698b39683816363b1) = box27512_12_gram7_run0 :=
  box27512_12_gram7_run0_eq

def box27512_12_gram7 : Tree 12 := .close 19 0xb394b493b4614361612043b9b461603161206031619491b3b16363b9918698b39683816363b1
private theorem box27512_12_gram7_checked : box27512_12_gram7.checkToFrom row27512Orientation.signs (fun _ => false) box27512_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box27512_12_gram7_run (by decide +kernel)

private def box27512_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_12_gram6_right.bind (run row27512Orientation.signs 27 0x632132102163326163212130321032b6b261213032b6b2612130321032b6b2612160619491b36031b21063b991b8609498b396b3b031))).map Grid.toRows)
private def box27512_12_gram8_run0 : Option (Grid 12) := box27512_12_gram8_run0Rows.map Grid.ofRows
private theorem box27512_12_gram8_run0_eq : (box27512_12_gram6_right.bind (run row27512Orientation.signs 27 0x632132102163326163212130321032b6b261213032b6b2612130321032b6b2612160619491b36031b21063b991b8609498b396b3b031)) = box27512_12_gram8_run0 := by decide +kernel

private theorem box27512_12_gram8_run : box27512_12_gram6_right.bind (run row27512Orientation.signs 27 0x632132102163326163212130321032b6b261213032b6b2612130321032b6b2612160619491b36031b21063b991b8609498b396b3b031) = box27512_12_gram8_run0 :=
  box27512_12_gram8_run0_eq

def box27512_12_gram8 : Tree 12 := .close 27 0x632132102163326163212130321032b6b261213032b6b2612130321032b6b2612160619491b36031b21063b991b8609498b396b3b031
private theorem box27512_12_gram8_checked : box27512_12_gram8.checkToFrom row27512Orientation.signs (fun _ => false) box27512_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box27512_12_gram8_run (by decide +kernel)

def box27512_12_gram6 : Tree 12 := .split 3 0x2160968363b1 3 11 (-94839057151027) box27512_12_gram7 box27512_12_gram8
private theorem box27512_12_gram6_checked : box27512_12_gram6.checkToFrom row27512Orientation.signs (fun _ => false) box27512_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box27512_12_gram6_run box27512_12_gram6_left_eq box27512_12_gram6_right_eq box27512_12_gram7_checked box27512_12_gram8_checked

private def box27512_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_12_gram5_right.bind (run row27512Orientation.signs 20 0x3120326121306120321063b932b6b361b261603121606120603163b961b8b186816386b163b1b361))).map Grid.toRows)
private def box27512_12_gram9_run0 : Option (Grid 12) := box27512_12_gram9_run0Rows.map Grid.ofRows
private theorem box27512_12_gram9_run0_eq : (box27512_12_gram5_right.bind (run row27512Orientation.signs 20 0x3120326121306120321063b932b6b361b261603121606120603163b961b8b186816386b163b1b361)) = box27512_12_gram9_run0 := by decide +kernel

private theorem box27512_12_gram9_run : box27512_12_gram5_right.bind (run row27512Orientation.signs 20 0x3120326121306120321063b932b6b361b261603121606120603163b961b8b186816386b163b1b361) = box27512_12_gram9_run0 :=
  box27512_12_gram9_run0_eq

def box27512_12_gram9 : Tree 12 := .close 20 0x3120326121306120321063b932b6b361b261603121606120603163b961b8b186816386b163b1b361
private theorem box27512_12_gram9_checked : box27512_12_gram9.checkToFrom row27512Orientation.signs (fun _ => false) box27512_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box27512_12_gram9_run (by decide +kernel)

def box27512_12_gram5 : Tree 12 := .split 5 0xb06163b998b3968363b1 1 11 (56594020794651) box27512_12_gram6 box27512_12_gram9
private theorem box27512_12_gram5_checked : box27512_12_gram5.checkToFrom row27512Orientation.signs (fun _ => false) box27512_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box27512_12_gram5_run box27512_12_gram5_left_eq box27512_12_gram5_right_eq box27512_12_gram6_checked box27512_12_gram9_checked

private def box27512_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_12_gram4_right.bind (run row27512Orientation.signs 11 0x98b3b39898b3b39898b3b39898b3b39898b3b39898b3))).map Grid.toRows)
private def box27512_12_gram10_run0 : Option (Grid 12) := box27512_12_gram10_run0Rows.map Grid.ofRows
private theorem box27512_12_gram10_run0_eq : (box27512_12_gram4_right.bind (run row27512Orientation.signs 11 0x98b3b39898b3b39898b3b39898b3b39898b3b39898b3)) = box27512_12_gram10_run0 := by decide +kernel

private theorem box27512_12_gram10_run : box27512_12_gram4_right.bind (run row27512Orientation.signs 11 0x98b3b39898b3b39898b3b39898b3b39898b3b39898b3) = box27512_12_gram10_run0 :=
  box27512_12_gram10_run0_eq

def box27512_12_gram10 : Tree 12 := .close 11 0x98b3b39898b3b39898b3b39898b3b39898b3b39898b3
private theorem box27512_12_gram10_checked : box27512_12_gram10.checkToFrom row27512Orientation.signs (fun _ => false) box27512_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box27512_12_gram10_run (by decide +kernel)

def box27512_12_gram4 : Tree 12 := .split 2 0x63b898b3 3 11 (-72088758595504) box27512_12_gram5 box27512_12_gram10
private theorem box27512_12_gram4_checked : box27512_12_gram4.checkToFrom row27512Orientation.signs (fun _ => false) box27512_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27512_12_gram4_run box27512_12_gram4_left_eq box27512_12_gram4_right_eq box27512_12_gram5_checked box27512_12_gram10_checked

def box27512_12_gram0 : Tree 12 := .split 3 0xb18696b186b1 3 11 (-117589355706549) box27512_12_gram1 box27512_12_gram4
private theorem box27512_12_gram0_checked : box27512_12_gram0.checkToFrom row27512Orientation.signs (fun _ => false) box27512_12_start = true :=
  Tree.checkToFrom_split_eq box27512_12_gram0_run box27512_12_gram0_left_eq box27512_12_gram0_right_eq box27512_12_gram1_checked box27512_12_gram4_checked

def box27512_12 : CoherenceTree 12 := .box box27512_12_gram0

theorem box27512_12_checked : box27512_12.withAngles row27512Pattern row27512Orientation.signs row27512Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27512Pattern) (s := row27512Orientation.signs) (cuts := row27512Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27512_12_gram0)
    box27512_12_start_eq box27512_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
