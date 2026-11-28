module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13174Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13174Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13174 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13174_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13174Pattern row13174Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box13174_5_start : Option (Grid 12) := box13174_5_startRows.map Grid.ofRows
private theorem box13174_5_start_eq : (some (angleStart row13174Pattern row13174Cuts (207482242207841, 207851678114774))) = box13174_5_start := by decide +kernel

private def box13174_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_5_start.bind (run row13174Orientation.signs 16 0x54bab29642b592712130b296927132702130a5b842a7b3859174517370533270))).map Grid.toRows)
private def box13174_5_gram0_run0 : Option (Grid 12) := box13174_5_gram0_run0Rows.map Grid.ofRows
private theorem box13174_5_gram0_run0_eq : (box13174_5_start.bind (run row13174Orientation.signs 16 0x54bab29642b592712130b296927132702130a5b842a7b3859174517370533270)) = box13174_5_gram0_run0 := by decide +kernel

private theorem box13174_5_gram0_run : box13174_5_start.bind (run row13174Orientation.signs 16 0x54bab29642b592712130b296927132702130a5b842a7b3859174517370533270) = box13174_5_gram0_run0 :=
  box13174_5_gram0_run0_eq

private def box13174_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_5_gram0_run0 0 0 5 10 (120248541554908) false).map Grid.toRows)
private def box13174_5_gram0_left : Option (Grid 12) := box13174_5_gram0_leftRows.map Grid.ofRows
private theorem box13174_5_gram0_left_eq : splitChild? row13174Orientation.signs box13174_5_gram0_run0 0 0 5 10 (120248541554908) false = box13174_5_gram0_left := by decide +kernel

private def box13174_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_5_gram0_run0 0 0 5 10 (120248541554908) true).map Grid.toRows)
private def box13174_5_gram0_right : Option (Grid 12) := box13174_5_gram0_rightRows.map Grid.ofRows
private theorem box13174_5_gram0_right_eq : splitChild? row13174Orientation.signs box13174_5_gram0_run0 0 0 5 10 (120248541554908) true = box13174_5_gram0_right := by decide +kernel

private def box13174_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_5_gram0_left.bind (run row13174Orientation.signs 2 0x437554ba))).map Grid.toRows)
private def box13174_5_gram1_run0 : Option (Grid 12) := box13174_5_gram1_run0Rows.map Grid.ofRows
private theorem box13174_5_gram1_run0_eq : (box13174_5_gram0_left.bind (run row13174Orientation.signs 2 0x437554ba)) = box13174_5_gram1_run0 := by decide +kernel

private theorem box13174_5_gram1_run : box13174_5_gram0_left.bind (run row13174Orientation.signs 2 0x437554ba) = box13174_5_gram1_run0 :=
  box13174_5_gram1_run0_eq

private def box13174_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_5_gram1_run0 0 0 5 10 (84275902846145) false).map Grid.toRows)
private def box13174_5_gram1_left : Option (Grid 12) := box13174_5_gram1_leftRows.map Grid.ofRows
private theorem box13174_5_gram1_left_eq : splitChild? row13174Orientation.signs box13174_5_gram1_run0 0 0 5 10 (84275902846145) false = box13174_5_gram1_left := by decide +kernel

private def box13174_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_5_gram1_run0 0 0 5 10 (84275902846145) true).map Grid.toRows)
private def box13174_5_gram1_right : Option (Grid 12) := box13174_5_gram1_rightRows.map Grid.ofRows
private theorem box13174_5_gram1_right_eq : splitChild? row13174Orientation.signs box13174_5_gram1_run0 0 0 5 10 (84275902846145) true = box13174_5_gram1_right := by decide +kernel

private def box13174_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_5_gram1_left.bind (run row13174Orientation.signs 32 0x3210328772b582a521a5a5745174b2533240213074ba4297b296a29632b5b7a543a5b3754375b9a4a974927142714031213074baa9b8a5b854a7a8b532b5b8a5b7a5b3a543a5a375))).map Grid.toRows)
private def box13174_5_gram2_run0 : Option (Grid 12) := box13174_5_gram2_run0Rows.map Grid.ofRows
private theorem box13174_5_gram2_run0_eq : (box13174_5_gram1_left.bind (run row13174Orientation.signs 32 0x3210328772b582a521a5a5745174b2533240213074ba4297b296a29632b5b7a543a5b3754375b9a4a974927142714031213074baa9b8a5b854a7a8b532b5b8a5b7a5b3a543a5a375)) = box13174_5_gram2_run0 := by decide +kernel

private def box13174_5_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_5_gram2_run0.bind (run row13174Orientation.signs 4 0x3210328772b582a5))).map Grid.toRows)
private def box13174_5_gram2_run32 : Option (Grid 12) := box13174_5_gram2_run32Rows.map Grid.ofRows
private theorem box13174_5_gram2_run32_eq : (box13174_5_gram2_run0.bind (run row13174Orientation.signs 4 0x3210328772b582a5)) = box13174_5_gram2_run32 := by decide +kernel

private theorem box13174_5_gram2_run : box13174_5_gram1_left.bind (run row13174Orientation.signs 36 0x3210328772b582a521a5a5745174b2533240213074ba4297b296a29632b5b7a543a5b3754375b9a4a974927142714031213074baa9b8a5b854a7a8b532b5b8a5b7a5b3a543a5a375) = box13174_5_gram2_run32 :=
  run_from_eq row13174Orientation.signs 32 4 0x3210328772b582a521a5a5745174b2533240213074ba4297b296a29632b5b7a543a5b3754375b9a4a974927142714031213074baa9b8a5b854a7a8b532b5b8a5b7a5b3a543a5a375 box13174_5_gram2_run0_eq (box13174_5_gram2_run32_eq)

def box13174_5_gram2 : Tree 12 := .close 36 0x3210328772b582a521a5a5745174b2533240213074ba4297b296a29632b5b7a543a5b3754375b9a4a974927142714031213074baa9b8a5b854a7a8b532b5b8a5b7a5b3a543a5a375
private theorem box13174_5_gram2_checked : box13174_5_gram2.checkToFrom row13174Orientation.signs (fun _ => false) box13174_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box13174_5_gram2_run (by decide +kernel)

private def box13174_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_5_gram1_right.bind (run row13174Orientation.signs 32 0x4297a296425392713240213042533240425340313240425332404310429772b5b25342534031324043104297b29692714271b341403121304310403132404310429742714031431040314310b1a881534031a9b8b8754375517474ba54bab7a5a875a375))).map Grid.toRows)
private def box13174_5_gram3_run0 : Option (Grid 12) := box13174_5_gram3_run0Rows.map Grid.ofRows
private theorem box13174_5_gram3_run0_eq : (box13174_5_gram1_right.bind (run row13174Orientation.signs 32 0x4297a296425392713240213042533240425340313240425332404310429772b5b25342534031324043104297b29692714271b341403121304310403132404310429742714031431040314310b1a881534031a9b8b8754375517474ba54bab7a5a875a375)) = box13174_5_gram3_run0 := by decide +kernel

private def box13174_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_5_gram3_run0.bind (run row13174Orientation.signs 18 0x4297a296425392713240213042533240425340313240425332404310429772b5b2534253))).map Grid.toRows)
private def box13174_5_gram3_run32 : Option (Grid 12) := box13174_5_gram3_run32Rows.map Grid.ofRows
private theorem box13174_5_gram3_run32_eq : (box13174_5_gram3_run0.bind (run row13174Orientation.signs 18 0x4297a296425392713240213042533240425340313240425332404310429772b5b2534253)) = box13174_5_gram3_run32 := by decide +kernel

private theorem box13174_5_gram3_run : box13174_5_gram1_right.bind (run row13174Orientation.signs 50 0x4297a296425392713240213042533240425340313240425332404310429772b5b25342534031324043104297b29692714271b341403121304310403132404310429742714031431040314310b1a881534031a9b8b8754375517474ba54bab7a5a875a375) = box13174_5_gram3_run32 :=
  run_from_eq row13174Orientation.signs 32 18 0x4297a296425392713240213042533240425340313240425332404310429772b5b25342534031324043104297b29692714271b341403121304310403132404310429742714031431040314310b1a881534031a9b8b8754375517474ba54bab7a5a875a375 box13174_5_gram3_run0_eq (box13174_5_gram3_run32_eq)

private def box13174_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_5_gram3_run32 0 0 5 10 (102262222200526) false).map Grid.toRows)
private def box13174_5_gram3_left : Option (Grid 12) := box13174_5_gram3_leftRows.map Grid.ofRows
private theorem box13174_5_gram3_left_eq : splitChild? row13174Orientation.signs box13174_5_gram3_run32 0 0 5 10 (102262222200526) false = box13174_5_gram3_left := by decide +kernel

private def box13174_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_5_gram3_run32 0 0 5 10 (102262222200526) true).map Grid.toRows)
private def box13174_5_gram3_right : Option (Grid 12) := box13174_5_gram3_rightRows.map Grid.ofRows
private theorem box13174_5_gram3_right_eq : splitChild? row13174Orientation.signs box13174_5_gram3_run32 0 0 5 10 (102262222200526) true = box13174_5_gram3_right := by decide +kernel

private def box13174_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_5_gram3_left.bind (run row13174Orientation.signs 23 0x105351425042403143213240213054ba42972197328792a672b5b7a543a582a5a375b253a2538253b34132404310))).map Grid.toRows)
private def box13174_5_gram4_run0 : Option (Grid 12) := box13174_5_gram4_run0Rows.map Grid.ofRows
private theorem box13174_5_gram4_run0_eq : (box13174_5_gram3_left.bind (run row13174Orientation.signs 23 0x105351425042403143213240213054ba42972197328792a672b5b7a543a582a5a375b253a2538253b34132404310)) = box13174_5_gram4_run0 := by decide +kernel

private theorem box13174_5_gram4_run : box13174_5_gram3_left.bind (run row13174Orientation.signs 23 0x105351425042403143213240213054ba42972197328792a672b5b7a543a582a5a375b253a2538253b34132404310) = box13174_5_gram4_run0 :=
  box13174_5_gram4_run0_eq

def box13174_5_gram4 : Tree 12 := .close 23 0x105351425042403143213240213054ba42972197328792a672b5b7a543a582a5a375b253a2538253b34132404310
private theorem box13174_5_gram4_checked : box13174_5_gram4.checkToFrom row13174Orientation.signs (fun _ => false) box13174_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box13174_5_gram4_run (by decide +kernel)

private def box13174_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_5_gram3_right.bind (run row13174Orientation.signs 19 0x312032a72197a29672b5b7a5a985a875a375a5b4a974957492749174427174ba54bab7a5b253))).map Grid.toRows)
private def box13174_5_gram5_run0 : Option (Grid 12) := box13174_5_gram5_run0Rows.map Grid.ofRows
private theorem box13174_5_gram5_run0_eq : (box13174_5_gram3_right.bind (run row13174Orientation.signs 19 0x312032a72197a29672b5b7a5a985a875a375a5b4a974957492749174427174ba54bab7a5b253)) = box13174_5_gram5_run0 := by decide +kernel

private theorem box13174_5_gram5_run : box13174_5_gram3_right.bind (run row13174Orientation.signs 19 0x312032a72197a29672b5b7a5a985a875a375a5b4a974957492749174427174ba54bab7a5b253) = box13174_5_gram5_run0 :=
  box13174_5_gram5_run0_eq

def box13174_5_gram5 : Tree 12 := .close 19 0x312032a72197a29672b5b7a5a985a875a375a5b4a974957492749174427174ba54bab7a5b253
private theorem box13174_5_gram5_checked : box13174_5_gram5.checkToFrom row13174Orientation.signs (fun _ => false) box13174_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box13174_5_gram5_run (by decide +kernel)

def box13174_5_gram3 : Tree 12 := .split 50 0x4297a296425392713240213042533240425340313240425332404310429772b5b25342534031324043104297b29692714271b341403121304310403132404310429742714031431040314310b1a881534031a9b8b8754375517474ba54bab7a5a875a375 5 10 (102262222200526) box13174_5_gram4 box13174_5_gram5
private theorem box13174_5_gram3_checked : box13174_5_gram3.checkToFrom row13174Orientation.signs (fun _ => false) box13174_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box13174_5_gram3_run box13174_5_gram3_left_eq box13174_5_gram3_right_eq box13174_5_gram4_checked box13174_5_gram5_checked

def box13174_5_gram1 : Tree 12 := .split 2 0x437554ba 5 10 (84275902846145) box13174_5_gram2 box13174_5_gram3
private theorem box13174_5_gram1_checked : box13174_5_gram1.checkToFrom row13174Orientation.signs (fun _ => false) box13174_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box13174_5_gram1_run box13174_5_gram1_left_eq box13174_5_gram1_right_eq box13174_5_gram2_checked box13174_5_gram3_checked

private def box13174_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_5_gram0_right.bind (run row13174Orientation.signs 5 0xa5b454baa5b454baa5b4))).map Grid.toRows)
private def box13174_5_gram6_run0 : Option (Grid 12) := box13174_5_gram6_run0Rows.map Grid.ofRows
private theorem box13174_5_gram6_run0_eq : (box13174_5_gram0_right.bind (run row13174Orientation.signs 5 0xa5b454baa5b454baa5b4)) = box13174_5_gram6_run0 := by decide +kernel

private theorem box13174_5_gram6_run : box13174_5_gram0_right.bind (run row13174Orientation.signs 5 0xa5b454baa5b454baa5b4) = box13174_5_gram6_run0 :=
  box13174_5_gram6_run0_eq

def box13174_5_gram6 : Tree 12 := .close 5 0xa5b454baa5b454baa5b4
private theorem box13174_5_gram6_checked : box13174_5_gram6.checkToFrom row13174Orientation.signs (fun _ => false) box13174_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box13174_5_gram6_run (by decide +kernel)

def box13174_5_gram0 : Tree 12 := .split 16 0x54bab29642b592712130b296927132702130a5b842a7b3859174517370533270 5 10 (120248541554908) box13174_5_gram1 box13174_5_gram6
private theorem box13174_5_gram0_checked : box13174_5_gram0.checkToFrom row13174Orientation.signs (fun _ => false) box13174_5_start = true :=
  Tree.checkToFrom_split_eq box13174_5_gram0_run box13174_5_gram0_left_eq box13174_5_gram0_right_eq box13174_5_gram1_checked box13174_5_gram6_checked

def box13174_5 : CoherenceTree 12 := .box box13174_5_gram0

theorem box13174_5_checked : box13174_5.withAngles row13174Pattern row13174Orientation.signs row13174Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13174Pattern) (s := row13174Orientation.signs) (cuts := row13174Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box13174_5_gram0)
    box13174_5_start_eq box13174_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
