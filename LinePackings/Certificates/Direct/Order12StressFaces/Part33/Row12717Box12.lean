module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12717 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12717_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12717Pattern row12717Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box12717_12_start : Option (Grid 12) := box12717_12_startRows.map Grid.ofRows
private theorem box12717_12_start_eq : (some (angleStart row12717Pattern row12717Cuts (208221114021707, 208590549928640))) = box12717_12_start := by decide +kernel

private def box12717_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_12_start.bind (run row12717Orientation.signs 32 0xa954a0545073954375a17081a1945194b384b4938193509891a7879575a4a194b38481439043403174a97498539891a7a194938491a7a954a943984387439543914390817498539843989084a3548493819398438743954391438143403153984398938498439543903161a743955394))).map Grid.toRows)
private def box12717_12_gram0_run0 : Option (Grid 12) := box12717_12_gram0_run0Rows.map Grid.ofRows
private theorem box12717_12_gram0_run0_eq : (box12717_12_start.bind (run row12717Orientation.signs 32 0xa954a0545073954375a17081a1945194b384b4938193509891a7879575a4a194b38481439043403174a97498539891a7a194938491a7a954a943984387439543914390817498539843989084a3548493819398438743954391438143403153984398938498439543903161a743955394)) = box12717_12_gram0_run0 := by decide +kernel

private def box12717_12_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_12_gram0_run0.bind (run row12717Orientation.signs 24 0xa954a0545073954375a17081a1945194b384b4938193509891a7879575a4a194b38481439043403174a97498539891a7))).map Grid.toRows)
private def box12717_12_gram0_run32 : Option (Grid 12) := box12717_12_gram0_run32Rows.map Grid.ofRows
private theorem box12717_12_gram0_run32_eq : (box12717_12_gram0_run0.bind (run row12717Orientation.signs 24 0xa954a0545073954375a17081a1945194b384b4938193509891a7879575a4a194b38481439043403174a97498539891a7)) = box12717_12_gram0_run32 := by decide +kernel

private theorem box12717_12_gram0_run : box12717_12_start.bind (run row12717Orientation.signs 56 0xa954a0545073954375a17081a1945194b384b4938193509891a7879575a4a194b38481439043403174a97498539891a7a194938491a7a954a943984387439543914390817498539843989084a3548493819398438743954391438143403153984398938498439543903161a743955394) = box12717_12_gram0_run32 :=
  run_from_eq row12717Orientation.signs 32 24 0xa954a0545073954375a17081a1945194b384b4938193509891a7879575a4a194b38481439043403174a97498539891a7a194938491a7a954a943984387439543914390817498539843989084a3548493819398438743954391438143403153984398938498439543903161a743955394 box12717_12_gram0_run0_eq (box12717_12_gram0_run32_eq)

private def box12717_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_12_gram0_run32 0 0 3 10 (-145618627669271) false).map Grid.toRows)
private def box12717_12_gram0_left : Option (Grid 12) := box12717_12_gram0_leftRows.map Grid.ofRows
private theorem box12717_12_gram0_left_eq : splitChild? row12717Orientation.signs box12717_12_gram0_run32 0 0 3 10 (-145618627669271) false = box12717_12_gram0_left := by decide +kernel

private def box12717_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_12_gram0_run32 0 0 3 10 (-145618627669271) true).map Grid.toRows)
private def box12717_12_gram0_right : Option (Grid 12) := box12717_12_gram0_rightRows.map Grid.ofRows
private theorem box12717_12_gram0_right_eq : splitChild? row12717Orientation.signs box12717_12_gram0_run32 0 0 3 10 (-145618627669271) true = box12717_12_gram0_right := by decide +kernel

private def box12717_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_12_gram0_left.bind (run row12717Orientation.signs 18 0x879575a1a1945194819391a7a19491a7a19491a7a19491a7a19491a7a19491a7a19491a7))).map Grid.toRows)
private def box12717_12_gram1_run0 : Option (Grid 12) := box12717_12_gram1_run0Rows.map Grid.ofRows
private theorem box12717_12_gram1_run0_eq : (box12717_12_gram0_left.bind (run row12717Orientation.signs 18 0x879575a1a1945194819391a7a19491a7a19491a7a19491a7a19491a7a19491a7a19491a7)) = box12717_12_gram1_run0 := by decide +kernel

private theorem box12717_12_gram1_run : box12717_12_gram0_left.bind (run row12717Orientation.signs 18 0x879575a1a1945194819391a7a19491a7a19491a7a19491a7a19491a7a19491a7a19491a7) = box12717_12_gram1_run0 :=
  box12717_12_gram1_run0_eq

private def box12717_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_12_gram1_run0 0 0 3 10 (-175019251990309) false).map Grid.toRows)
private def box12717_12_gram1_left : Option (Grid 12) := box12717_12_gram1_leftRows.map Grid.ofRows
private theorem box12717_12_gram1_left_eq : splitChild? row12717Orientation.signs box12717_12_gram1_run0 0 0 3 10 (-175019251990309) false = box12717_12_gram1_left := by decide +kernel

private def box12717_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_12_gram1_run0 0 0 3 10 (-175019251990309) true).map Grid.toRows)
private def box12717_12_gram1_right : Option (Grid 12) := box12717_12_gram1_rightRows.map Grid.ofRows
private theorem box12717_12_gram1_right_eq : splitChild? row12717Orientation.signs box12717_12_gram1_run0 0 0 3 10 (-175019251990309) true = box12717_12_gram1_right := by decide +kernel

private def box12717_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_12_gram1_left.bind (run row12717Orientation.signs 1 0xa031))).map Grid.toRows)
private def box12717_12_gram2_run0 : Option (Grid 12) := box12717_12_gram2_run0Rows.map Grid.ofRows
private theorem box12717_12_gram2_run0_eq : (box12717_12_gram1_left.bind (run row12717Orientation.signs 1 0xa031)) = box12717_12_gram2_run0 := by decide +kernel

private theorem box12717_12_gram2_run : box12717_12_gram1_left.bind (run row12717Orientation.signs 1 0xa031) = box12717_12_gram2_run0 :=
  box12717_12_gram2_run0_eq

def box12717_12_gram2 : Tree 12 := .close 1 0xa031
private theorem box12717_12_gram2_checked : box12717_12_gram2.checkToFrom row12717Orientation.signs (fun _ => false) box12717_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box12717_12_gram2_run (by decide +kernel)

private def box12717_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_12_gram1_right.bind (run row12717Orientation.signs 20 0x643064b963a760a296a163a160a1a67161a06120b4987183a07360a2708121a087a3a07370818731))).map Grid.toRows)
private def box12717_12_gram3_run0 : Option (Grid 12) := box12717_12_gram3_run0Rows.map Grid.ofRows
private theorem box12717_12_gram3_run0_eq : (box12717_12_gram1_right.bind (run row12717Orientation.signs 20 0x643064b963a760a296a163a160a1a67161a06120b4987183a07360a2708121a087a3a07370818731)) = box12717_12_gram3_run0 := by decide +kernel

private theorem box12717_12_gram3_run : box12717_12_gram1_right.bind (run row12717Orientation.signs 20 0x643064b963a760a296a163a160a1a67161a06120b4987183a07360a2708121a087a3a07370818731) = box12717_12_gram3_run0 :=
  box12717_12_gram3_run0_eq

def box12717_12_gram3 : Tree 12 := .close 20 0x643064b963a760a296a163a160a1a67161a06120b4987183a07360a2708121a087a3a07370818731
private theorem box12717_12_gram3_checked : box12717_12_gram3.checkToFrom row12717Orientation.signs (fun _ => false) box12717_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box12717_12_gram3_run (by decide +kernel)

def box12717_12_gram1 : Tree 12 := .split 18 0x879575a1a1945194819391a7a19491a7a19491a7a19491a7a19491a7a19491a7a19491a7 3 10 (-175019251990309) box12717_12_gram2 box12717_12_gram3
private theorem box12717_12_gram1_checked : box12717_12_gram1.checkToFrom row12717Orientation.signs (fun _ => false) box12717_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box12717_12_gram1_run box12717_12_gram1_left_eq box12717_12_gram1_right_eq box12717_12_gram2_checked box12717_12_gram3_checked

private def box12717_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_12_gram0_right.bind (run row12717Orientation.signs 28 0xa1945194a073708191a78795a194819375a191a7a19491a7a194519464ba91a7a395ba94a1949143b49893a791a7a395a19496b363a791a7))).map Grid.toRows)
private def box12717_12_gram4_run0 : Option (Grid 12) := box12717_12_gram4_run0Rows.map Grid.ofRows
private theorem box12717_12_gram4_run0_eq : (box12717_12_gram0_right.bind (run row12717Orientation.signs 28 0xa1945194a073708191a78795a194819375a191a7a19491a7a194519464ba91a7a395ba94a1949143b49893a791a7a395a19496b363a791a7)) = box12717_12_gram4_run0 := by decide +kernel

private theorem box12717_12_gram4_run : box12717_12_gram0_right.bind (run row12717Orientation.signs 28 0xa1945194a073708191a78795a194819375a191a7a19491a7a194519464ba91a7a395ba94a1949143b49893a791a7a395a19496b363a791a7) = box12717_12_gram4_run0 :=
  box12717_12_gram4_run0_eq

private def box12717_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_12_gram4_run0 0 0 3 10 (-116533872342699) false).map Grid.toRows)
private def box12717_12_gram4_left : Option (Grid 12) := box12717_12_gram4_leftRows.map Grid.ofRows
private theorem box12717_12_gram4_left_eq : splitChild? row12717Orientation.signs box12717_12_gram4_run0 0 0 3 10 (-116533872342699) false = box12717_12_gram4_left := by decide +kernel

private def box12717_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_12_gram4_run0 0 0 3 10 (-116533872342699) true).map Grid.toRows)
private def box12717_12_gram4_right : Option (Grid 12) := box12717_12_gram4_rightRows.map Grid.ofRows
private theorem box12717_12_gram4_right_eq : splitChild? row12717Orientation.signs box12717_12_gram4_run0 0 0 3 10 (-116533872342699) true = box12717_12_gram4_right := by decide +kernel

private def box12717_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_12_gram4_left.bind (run row12717Orientation.signs 21 0x604363a26032643161a0634061306320321064b921a6a194914360a2615221a093a76597a073607375a1))).map Grid.toRows)
private def box12717_12_gram5_run0 : Option (Grid 12) := box12717_12_gram5_run0Rows.map Grid.ofRows
private theorem box12717_12_gram5_run0_eq : (box12717_12_gram4_left.bind (run row12717Orientation.signs 21 0x604363a26032643161a0634061306320321064b921a6a194914360a2615221a093a76597a073607375a1)) = box12717_12_gram5_run0 := by decide +kernel

private theorem box12717_12_gram5_run : box12717_12_gram4_left.bind (run row12717Orientation.signs 21 0x604363a26032643161a0634061306320321064b921a6a194914360a2615221a093a76597a073607375a1) = box12717_12_gram5_run0 :=
  box12717_12_gram5_run0_eq

def box12717_12_gram5 : Tree 12 := .close 21 0x604363a26032643161a0634061306320321064b921a6a194914360a2615221a093a76597a073607375a1
private theorem box12717_12_gram5_checked : box12717_12_gram5.checkToFrom row12717Orientation.signs (fun _ => false) box12717_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box12717_12_gram5_run (by decide +kernel)

private def box12717_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_12_gram4_right.bind (run row12717Orientation.signs 2 0x10a3a031))).map Grid.toRows)
private def box12717_12_gram6_run0 : Option (Grid 12) := box12717_12_gram6_run0Rows.map Grid.ofRows
private theorem box12717_12_gram6_run0_eq : (box12717_12_gram4_right.bind (run row12717Orientation.signs 2 0x10a3a031)) = box12717_12_gram6_run0 := by decide +kernel

private theorem box12717_12_gram6_run : box12717_12_gram4_right.bind (run row12717Orientation.signs 2 0x10a3a031) = box12717_12_gram6_run0 :=
  box12717_12_gram6_run0_eq

def box12717_12_gram6 : Tree 12 := .close 2 0x10a3a031
private theorem box12717_12_gram6_checked : box12717_12_gram6.checkToFrom row12717Orientation.signs (fun _ => false) box12717_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box12717_12_gram6_run (by decide +kernel)

def box12717_12_gram4 : Tree 12 := .split 28 0xa1945194a073708191a78795a194819375a191a7a19491a7a194519464ba91a7a395ba94a1949143b49893a791a7a395a19496b363a791a7 3 10 (-116533872342699) box12717_12_gram5 box12717_12_gram6
private theorem box12717_12_gram4_checked : box12717_12_gram4.checkToFrom row12717Orientation.signs (fun _ => false) box12717_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box12717_12_gram4_run box12717_12_gram4_left_eq box12717_12_gram4_right_eq box12717_12_gram5_checked box12717_12_gram6_checked

def box12717_12_gram0 : Tree 12 := .split 56 0xa954a0545073954375a17081a1945194b384b4938193509891a7879575a4a194b38481439043403174a97498539891a7a194938491a7a954a943984387439543914390817498539843989084a3548493819398438743954391438143403153984398938498439543903161a743955394 3 10 (-145618627669271) box12717_12_gram1 box12717_12_gram4
private theorem box12717_12_gram0_checked : box12717_12_gram0.checkToFrom row12717Orientation.signs (fun _ => false) box12717_12_start = true :=
  Tree.checkToFrom_split_eq box12717_12_gram0_run box12717_12_gram0_left_eq box12717_12_gram0_right_eq box12717_12_gram1_checked box12717_12_gram4_checked

def box12717_12 : CoherenceTree 12 := .box box12717_12_gram0

theorem box12717_12_checked : box12717_12.withAngles row12717Pattern row12717Orientation.signs row12717Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12717Pattern) (s := row12717Orientation.signs) (cuts := row12717Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box12717_12_gram0)
    box12717_12_start_eq box12717_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
