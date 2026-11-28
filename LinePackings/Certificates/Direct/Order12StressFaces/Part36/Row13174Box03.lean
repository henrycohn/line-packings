module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13174Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13174Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13174 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13174_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13174Pattern row13174Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box13174_3_start : Option (Grid 12) := box13174_3_startRows.map Grid.ofRows
private theorem box13174_3_start_eq : (some (angleStart row13174Pattern row13174Cuts (206743370393976, 207112806300908))) = box13174_3_start := by decide +kernel

private def box13174_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_3_start.bind (run row13174Orientation.signs 32 0x54baa296a5b492712130321054bab296a5b42130321054ba2197a5b492712130321054ba2197a5b42130321054ba42a6a296a5b4619492712130321054ba86b9a9b8a5b8a3b82197b3859174517363722130))).map Grid.toRows)
private def box13174_3_gram0_run0 : Option (Grid 12) := box13174_3_gram0_run0Rows.map Grid.ofRows
private theorem box13174_3_gram0_run0_eq : (box13174_3_start.bind (run row13174Orientation.signs 32 0x54baa296a5b492712130321054bab296a5b42130321054ba2197a5b492712130321054ba2197a5b42130321054ba42a6a296a5b4619492712130321054ba86b9a9b8a5b8a3b82197b3859174517363722130)) = box13174_3_gram0_run0 := by decide +kernel

private def box13174_3_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_3_gram0_run0.bind (run row13174Orientation.signs 9 0x54baa296a5b492712130321054bab296a5b4))).map Grid.toRows)
private def box13174_3_gram0_run32 : Option (Grid 12) := box13174_3_gram0_run32Rows.map Grid.ofRows
private theorem box13174_3_gram0_run32_eq : (box13174_3_gram0_run0.bind (run row13174Orientation.signs 9 0x54baa296a5b492712130321054bab296a5b4)) = box13174_3_gram0_run32 := by decide +kernel

private theorem box13174_3_gram0_run : box13174_3_start.bind (run row13174Orientation.signs 41 0x54baa296a5b492712130321054bab296a5b42130321054ba2197a5b492712130321054ba2197a5b42130321054ba42a6a296a5b4619492712130321054ba86b9a9b8a5b8a3b82197b3859174517363722130) = box13174_3_gram0_run32 :=
  run_from_eq row13174Orientation.signs 32 9 0x54baa296a5b492712130321054bab296a5b42130321054ba2197a5b492712130321054ba2197a5b42130321054ba42a6a296a5b4619492712130321054ba86b9a9b8a5b8a3b82197b3859174517363722130 box13174_3_gram0_run0_eq (box13174_3_gram0_run32_eq)

private def box13174_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_3_gram0_run32 0 0 5 10 (117989694985427) false).map Grid.toRows)
private def box13174_3_gram0_left : Option (Grid 12) := box13174_3_gram0_leftRows.map Grid.ofRows
private theorem box13174_3_gram0_left_eq : splitChild? row13174Orientation.signs box13174_3_gram0_run32 0 0 5 10 (117989694985427) false = box13174_3_gram0_left := by decide +kernel

private def box13174_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_3_gram0_run32 0 0 5 10 (117989694985427) true).map Grid.toRows)
private def box13174_3_gram0_right : Option (Grid 12) := box13174_3_gram0_rightRows.map Grid.ofRows
private theorem box13174_3_gram0_right_eq : splitChild? row13174Orientation.signs box13174_3_gram0_run32 0 0 5 10 (117989694985427) true = box13174_3_gram0_right := by decide +kernel

private def box13174_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_3_gram0_left.bind (run row13174Orientation.signs 5 0x4031437543a154baa375))).map Grid.toRows)
private def box13174_3_gram1_run0 : Option (Grid 12) := box13174_3_gram1_run0Rows.map Grid.ofRows
private theorem box13174_3_gram1_run0_eq : (box13174_3_gram0_left.bind (run row13174Orientation.signs 5 0x4031437543a154baa375)) = box13174_3_gram1_run0 := by decide +kernel

private theorem box13174_3_gram1_run : box13174_3_gram0_left.bind (run row13174Orientation.signs 5 0x4031437543a154baa375) = box13174_3_gram1_run0 :=
  box13174_3_gram1_run0_eq

private def box13174_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_3_gram1_run0 0 0 5 10 (82382350954640) false).map Grid.toRows)
private def box13174_3_gram1_left : Option (Grid 12) := box13174_3_gram1_leftRows.map Grid.ofRows
private theorem box13174_3_gram1_left_eq : splitChild? row13174Orientation.signs box13174_3_gram1_run0 0 0 5 10 (82382350954640) false = box13174_3_gram1_left := by decide +kernel

private def box13174_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_3_gram1_run0 0 0 5 10 (82382350954640) true).map Grid.toRows)
private def box13174_3_gram1_right : Option (Grid 12) := box13174_3_gram1_rightRows.map Grid.ofRows
private theorem box13174_3_gram1_right_eq : splitChild? row13174Orientation.signs box13174_3_gram1_run0 0 0 5 10 (82382350954640) true = box13174_3_gram1_right := by decide +kernel

private def box13174_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_3_gram1_left.bind (run row13174Orientation.signs 10 0xa352a2513241213051a74297a3b532b5b3a5a375))).map Grid.toRows)
private def box13174_3_gram2_run0 : Option (Grid 12) := box13174_3_gram2_run0Rows.map Grid.ofRows
private theorem box13174_3_gram2_run0_eq : (box13174_3_gram1_left.bind (run row13174Orientation.signs 10 0xa352a2513241213051a74297a3b532b5b3a5a375)) = box13174_3_gram2_run0 := by decide +kernel

private theorem box13174_3_gram2_run : box13174_3_gram1_left.bind (run row13174Orientation.signs 10 0xa352a2513241213051a74297a3b532b5b3a5a375) = box13174_3_gram2_run0 :=
  box13174_3_gram2_run0_eq

def box13174_3_gram2 : Tree 12 := .close 10 0xa352a2513241213051a74297a3b532b5b3a5a375
private theorem box13174_3_gram2_checked : box13174_3_gram2.checkToFrom row13174Orientation.signs (fun _ => false) box13174_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box13174_3_gram2_run (by decide +kernel)

private def box13174_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_3_gram1_right.bind (run row13174Orientation.signs 32 0x92a6a28592748253425332404310429792a692748273a2534253403132404310429772b5b253425340313240431042b542714031213043103210a9b842972197b296b875b375437591744031431074ba54bab6a8b7a5a875a37540314310))).map Grid.toRows)
private def box13174_3_gram3_run0 : Option (Grid 12) := box13174_3_gram3_run0Rows.map Grid.ofRows
private theorem box13174_3_gram3_run0_eq : (box13174_3_gram1_right.bind (run row13174Orientation.signs 32 0x92a6a28592748253425332404310429792a692748273a2534253403132404310429772b5b253425340313240431042b542714031213043103210a9b842972197b296b875b375437591744031431074ba54bab6a8b7a5a875a37540314310)) = box13174_3_gram3_run0 := by decide +kernel

private def box13174_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_3_gram3_run0.bind (run row13174Orientation.signs 15 0x92a6a28592748253425332404310429792a692748273a253425340313240))).map Grid.toRows)
private def box13174_3_gram3_run32 : Option (Grid 12) := box13174_3_gram3_run32Rows.map Grid.ofRows
private theorem box13174_3_gram3_run32_eq : (box13174_3_gram3_run0.bind (run row13174Orientation.signs 15 0x92a6a28592748253425332404310429792a692748273a253425340313240)) = box13174_3_gram3_run32 := by decide +kernel

private theorem box13174_3_gram3_run : box13174_3_gram1_right.bind (run row13174Orientation.signs 47 0x92a6a28592748253425332404310429792a692748273a2534253403132404310429772b5b253425340313240431042b542714031213043103210a9b842972197b296b875b375437591744031431074ba54bab6a8b7a5a875a37540314310) = box13174_3_gram3_run32 :=
  run_from_eq row13174Orientation.signs 32 15 0x92a6a28592748253425332404310429792a692748273a2534253403132404310429772b5b253425340313240431042b542714031213043103210a9b842972197b296b875b375437591744031431074ba54bab6a8b7a5a875a37540314310 box13174_3_gram3_run0_eq (box13174_3_gram3_run32_eq)

def box13174_3_gram3 : Tree 12 := .close 47 0x92a6a28592748253425332404310429792a692748273a2534253403132404310429772b5b253425340313240431042b542714031213043103210a9b842972197b296b875b375437591744031431074ba54bab6a8b7a5a875a37540314310
private theorem box13174_3_gram3_checked : box13174_3_gram3.checkToFrom row13174Orientation.signs (fun _ => false) box13174_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box13174_3_gram3_run (by decide +kernel)

def box13174_3_gram1 : Tree 12 := .split 5 0x4031437543a154baa375 5 10 (82382350954640) box13174_3_gram2 box13174_3_gram3
private theorem box13174_3_gram1_checked : box13174_3_gram1.checkToFrom row13174Orientation.signs (fun _ => false) box13174_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box13174_3_gram1_run box13174_3_gram1_left_eq box13174_3_gram1_right_eq box13174_3_gram2_checked box13174_3_gram3_checked

private def box13174_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_3_gram0_right.bind (run row13174Orientation.signs 23 0xa36232a1a231632121306120321063b860b8b6a8b3a861a8b8a5a875a375a5b481a321a3815354ba51a7a375a5b4))).map Grid.toRows)
private def box13174_3_gram4_run0 : Option (Grid 12) := box13174_3_gram4_run0Rows.map Grid.ofRows
private theorem box13174_3_gram4_run0_eq : (box13174_3_gram0_right.bind (run row13174Orientation.signs 23 0xa36232a1a231632121306120321063b860b8b6a8b3a861a8b8a5a875a375a5b481a321a3815354ba51a7a375a5b4)) = box13174_3_gram4_run0 := by decide +kernel

private theorem box13174_3_gram4_run : box13174_3_gram0_right.bind (run row13174Orientation.signs 23 0xa36232a1a231632121306120321063b860b8b6a8b3a861a8b8a5a875a375a5b481a321a3815354ba51a7a375a5b4) = box13174_3_gram4_run0 :=
  box13174_3_gram4_run0_eq

def box13174_3_gram4 : Tree 12 := .close 23 0xa36232a1a231632121306120321063b860b8b6a8b3a861a8b8a5a875a375a5b481a321a3815354ba51a7a375a5b4
private theorem box13174_3_gram4_checked : box13174_3_gram4.checkToFrom row13174Orientation.signs (fun _ => false) box13174_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box13174_3_gram4_run (by decide +kernel)

def box13174_3_gram0 : Tree 12 := .split 41 0x54baa296a5b492712130321054bab296a5b42130321054ba2197a5b492712130321054ba2197a5b42130321054ba42a6a296a5b4619492712130321054ba86b9a9b8a5b8a3b82197b3859174517363722130 5 10 (117989694985427) box13174_3_gram1 box13174_3_gram4
private theorem box13174_3_gram0_checked : box13174_3_gram0.checkToFrom row13174Orientation.signs (fun _ => false) box13174_3_start = true :=
  Tree.checkToFrom_split_eq box13174_3_gram0_run box13174_3_gram0_left_eq box13174_3_gram0_right_eq box13174_3_gram1_checked box13174_3_gram4_checked

def box13174_3 : CoherenceTree 12 := .box box13174_3_gram0

theorem box13174_3_checked : box13174_3.withAngles row13174Pattern row13174Orientation.signs row13174Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13174Pattern) (s := row13174Orientation.signs) (cuts := row13174Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box13174_3_gram0)
    box13174_3_start_eq box13174_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
