module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part73.Row20212Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part73.Row20212Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 20212 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box20212_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row20212Pattern row20212Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box20212_9_start : Option (Grid 12) := box20212_9_startRows.map Grid.ofRows
private theorem box20212_9_start_eq : (some (angleStart row20212Pattern row20212Cuts (207482242207841, 207851678114774))) = box20212_9_start := by decide +kernel

private def box20212_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_9_start.bind (run row20212Orientation.signs 32 0x324092534253405193414321502132402140213040514321502132402130425392436592605240514321502132402130425343213240213032104321213032109385214021303210))).map Grid.toRows)
private def box20212_9_gram0_run0 : Option (Grid 12) := box20212_9_gram0_run0Rows.map Grid.ofRows
private theorem box20212_9_gram0_run0_eq : (box20212_9_start.bind (run row20212Orientation.signs 32 0x324092534253405193414321502132402140213040514321502132402130425392436592605240514321502132402130425343213240213032104321213032109385214021303210)) = box20212_9_gram0_run0 := by decide +kernel

private def box20212_9_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_9_gram0_run0.bind (run row20212Orientation.signs 4 0x3240925342534051))).map Grid.toRows)
private def box20212_9_gram0_run32 : Option (Grid 12) := box20212_9_gram0_run32Rows.map Grid.ofRows
private theorem box20212_9_gram0_run32_eq : (box20212_9_gram0_run0.bind (run row20212Orientation.signs 4 0x3240925342534051)) = box20212_9_gram0_run32 := by decide +kernel

private theorem box20212_9_gram0_run : box20212_9_start.bind (run row20212Orientation.signs 36 0x324092534253405193414321502132402140213040514321502132402130425392436592605240514321502132402130425343213240213032104321213032109385214021303210) = box20212_9_gram0_run32 :=
  run_from_eq row20212Orientation.signs 32 4 0x324092534253405193414321502132402140213040514321502132402130425392436592605240514321502132402130425343213240213032104321213032109385214021303210 box20212_9_gram0_run0_eq (box20212_9_gram0_run32_eq)

private def box20212_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_9_gram0_run32 0 0 5 6 (82375520499044) false).map Grid.toRows)
private def box20212_9_gram0_left : Option (Grid 12) := box20212_9_gram0_leftRows.map Grid.ofRows
private theorem box20212_9_gram0_left_eq : splitChild? row20212Orientation.signs box20212_9_gram0_run32 0 0 5 6 (82375520499044) false = box20212_9_gram0_left := by decide +kernel

private def box20212_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_9_gram0_run32 0 0 5 6 (82375520499044) true).map Grid.toRows)
private def box20212_9_gram0_right : Option (Grid 12) := box20212_9_gram0_rightRows.map Grid.ofRows
private theorem box20212_9_gram0_right_eq : splitChild? row20212Orientation.signs box20212_9_gram0_run32 0 0 5 6 (82375520499044) true = box20212_9_gram0_right := by decide +kernel

private def box20212_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_9_gram0_left.bind (run row20212Orientation.signs 11 0x84539341432150212130324042534051432150212130))).map Grid.toRows)
private def box20212_9_gram1_run0 : Option (Grid 12) := box20212_9_gram1_run0Rows.map Grid.ofRows
private theorem box20212_9_gram1_run0_eq : (box20212_9_gram0_left.bind (run row20212Orientation.signs 11 0x84539341432150212130324042534051432150212130)) = box20212_9_gram1_run0 := by decide +kernel

private theorem box20212_9_gram1_run : box20212_9_gram0_left.bind (run row20212Orientation.signs 11 0x84539341432150212130324042534051432150212130) = box20212_9_gram1_run0 :=
  box20212_9_gram1_run0_eq

private def box20212_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_9_gram1_run0 0 0 5 6 (53390619681647) false).map Grid.toRows)
private def box20212_9_gram1_left : Option (Grid 12) := box20212_9_gram1_leftRows.map Grid.ofRows
private theorem box20212_9_gram1_left_eq : splitChild? row20212Orientation.signs box20212_9_gram1_run0 0 0 5 6 (53390619681647) false = box20212_9_gram1_left := by decide +kernel

private def box20212_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_9_gram1_run0 0 0 5 6 (53390619681647) true).map Grid.toRows)
private def box20212_9_gram1_right : Option (Grid 12) := box20212_9_gram1_rightRows.map Grid.ofRows
private theorem box20212_9_gram1_right_eq : splitChild? row20212Orientation.signs box20212_9_gram1_run0 0 0 5 6 (53390619681647) true = box20212_9_gram1_right := by decide +kernel

private def box20212_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_9_gram1_left.bind (run row20212Orientation.signs 4 0x9143934292656452))).map Grid.toRows)
private def box20212_9_gram2_run0 : Option (Grid 12) := box20212_9_gram2_run0Rows.map Grid.ofRows
private theorem box20212_9_gram2_run0_eq : (box20212_9_gram1_left.bind (run row20212Orientation.signs 4 0x9143934292656452)) = box20212_9_gram2_run0 := by decide +kernel

private theorem box20212_9_gram2_run : box20212_9_gram1_left.bind (run row20212Orientation.signs 4 0x9143934292656452) = box20212_9_gram2_run0 :=
  box20212_9_gram2_run0_eq

private def box20212_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_9_gram2_run0 0 0 1 2 (80309217309488) false).map Grid.toRows)
private def box20212_9_gram2_left : Option (Grid 12) := box20212_9_gram2_leftRows.map Grid.ofRows
private theorem box20212_9_gram2_left_eq : splitChild? row20212Orientation.signs box20212_9_gram2_run0 0 0 1 2 (80309217309488) false = box20212_9_gram2_left := by decide +kernel

private def box20212_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_9_gram2_run0 0 0 1 2 (80309217309488) true).map Grid.toRows)
private def box20212_9_gram2_right : Option (Grid 12) := box20212_9_gram2_rightRows.map Grid.ofRows
private theorem box20212_9_gram2_right_eq : splitChild? row20212Orientation.signs box20212_9_gram2_run0 0 0 1 2 (80309217309488) true = box20212_9_gram2_right := by decide +kernel

private def box20212_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_9_gram2_left.bind (run row20212Orientation.signs 19 0x9164915495626152653264326132924163206395639493544253605291329341532143215021))).map Grid.toRows)
private def box20212_9_gram3_run0 : Option (Grid 12) := box20212_9_gram3_run0Rows.map Grid.ofRows
private theorem box20212_9_gram3_run0_eq : (box20212_9_gram2_left.bind (run row20212Orientation.signs 19 0x9164915495626152653264326132924163206395639493544253605291329341532143215021)) = box20212_9_gram3_run0 := by decide +kernel

private theorem box20212_9_gram3_run : box20212_9_gram2_left.bind (run row20212Orientation.signs 19 0x9164915495626152653264326132924163206395639493544253605291329341532143215021) = box20212_9_gram3_run0 :=
  box20212_9_gram3_run0_eq

def box20212_9_gram3 : Tree 12 := .close 19 0x9164915495626152653264326132924163206395639493544253605291329341532143215021
private theorem box20212_9_gram3_checked : box20212_9_gram3.checkToFrom row20212Orientation.signs (fun _ => false) box20212_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box20212_9_gram3_run (by decide +kernel)

private def box20212_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_9_gram2_right.bind (run row20212Orientation.signs 12 0x425391439342532143212130425392413240405143215021))).map Grid.toRows)
private def box20212_9_gram4_run0 : Option (Grid 12) := box20212_9_gram4_run0Rows.map Grid.ofRows
private theorem box20212_9_gram4_run0_eq : (box20212_9_gram2_right.bind (run row20212Orientation.signs 12 0x425391439342532143212130425392413240405143215021)) = box20212_9_gram4_run0 := by decide +kernel

private theorem box20212_9_gram4_run : box20212_9_gram2_right.bind (run row20212Orientation.signs 12 0x425391439342532143212130425392413240405143215021) = box20212_9_gram4_run0 :=
  box20212_9_gram4_run0_eq

private def box20212_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_9_gram4_run0 0 0 5 6 (38898169272948) false).map Grid.toRows)
private def box20212_9_gram4_left : Option (Grid 12) := box20212_9_gram4_leftRows.map Grid.ofRows
private theorem box20212_9_gram4_left_eq : splitChild? row20212Orientation.signs box20212_9_gram4_run0 0 0 5 6 (38898169272948) false = box20212_9_gram4_left := by decide +kernel

private def box20212_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_9_gram4_run0 0 0 5 6 (38898169272948) true).map Grid.toRows)
private def box20212_9_gram4_right : Option (Grid 12) := box20212_9_gram4_rightRows.map Grid.ofRows
private theorem box20212_9_gram4_right_eq : splitChild? row20212Orientation.signs box20212_9_gram4_run0 0 0 5 6 (38898169272948) true = box20212_9_gram4_right := by decide +kernel

private def box20212_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_9_gram4_left.bind (run row20212Orientation.signs 32 0x61946451619464326395938484908043906264516021849061948043906264516051849093656194906291429042643260326321a29663959265635261526052a942934192415021))).map Grid.toRows)
private def box20212_9_gram5_run0 : Option (Grid 12) := box20212_9_gram5_run0Rows.map Grid.ofRows
private theorem box20212_9_gram5_run0_eq : (box20212_9_gram4_left.bind (run row20212Orientation.signs 32 0x61946451619464326395938484908043906264516021849061948043906264516051849093656194906291429042643260326321a29663959265635261526052a942934192415021)) = box20212_9_gram5_run0 := by decide +kernel

private def box20212_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_9_gram5_run0.bind (run row20212Orientation.signs 4 0x6194645161946432))).map Grid.toRows)
private def box20212_9_gram5_run32 : Option (Grid 12) := box20212_9_gram5_run32Rows.map Grid.ofRows
private theorem box20212_9_gram5_run32_eq : (box20212_9_gram5_run0.bind (run row20212Orientation.signs 4 0x6194645161946432)) = box20212_9_gram5_run32 := by decide +kernel

private theorem box20212_9_gram5_run : box20212_9_gram4_left.bind (run row20212Orientation.signs 36 0x61946451619464326395938484908043906264516021849061948043906264516051849093656194906291429042643260326321a29663959265635261526052a942934192415021) = box20212_9_gram5_run32 :=
  run_from_eq row20212Orientation.signs 32 4 0x61946451619464326395938484908043906264516021849061948043906264516051849093656194906291429042643260326321a29663959265635261526052a942934192415021 box20212_9_gram5_run0_eq (box20212_9_gram5_run32_eq)

private def box20212_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_9_gram5_run32 0 0 1 2 (92579712193824) false).map Grid.toRows)
private def box20212_9_gram5_left : Option (Grid 12) := box20212_9_gram5_leftRows.map Grid.ofRows
private theorem box20212_9_gram5_left_eq : splitChild? row20212Orientation.signs box20212_9_gram5_run32 0 0 1 2 (92579712193824) false = box20212_9_gram5_left := by decide +kernel

private def box20212_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_9_gram5_run32 0 0 1 2 (92579712193824) true).map Grid.toRows)
private def box20212_9_gram5_right : Option (Grid 12) := box20212_9_gram5_rightRows.map Grid.ofRows
private theorem box20212_9_gram5_right_eq : splitChild? row20212Orientation.signs box20212_9_gram5_run32 0 0 1 2 (92579712193824) true = box20212_9_gram5_right := by decide +kernel

private def box20212_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_9_gram5_left.bind (run row20212Orientation.signs 11 0x20616021619461526052643242516321432150213210))).map Grid.toRows)
private def box20212_9_gram6_run0 : Option (Grid 12) := box20212_9_gram6_run0Rows.map Grid.ofRows
private theorem box20212_9_gram6_run0_eq : (box20212_9_gram5_left.bind (run row20212Orientation.signs 11 0x20616021619461526052643242516321432150213210)) = box20212_9_gram6_run0 := by decide +kernel

private theorem box20212_9_gram6_run : box20212_9_gram5_left.bind (run row20212Orientation.signs 11 0x20616021619461526052643242516321432150213210) = box20212_9_gram6_run0 :=
  box20212_9_gram6_run0_eq

def box20212_9_gram6 : Tree 12 := .close 11 0x20616021619461526052643242516321432150213210
private theorem box20212_9_gram6_checked : box20212_9_gram6.checkToFrom row20212Orientation.signs (fun _ => false) box20212_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box20212_9_gram6_run (by decide +kernel)

private def box20212_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_9_gram5_right.bind (run row20212Orientation.signs 30 0x76b5b69575636532b6a176a163215321b980b6806194609490548643804390626152b05260526432b2a1ba71a2614251405192415021213063203210))).map Grid.toRows)
private def box20212_9_gram7_run0 : Option (Grid 12) := box20212_9_gram7_run0Rows.map Grid.ofRows
private theorem box20212_9_gram7_run0_eq : (box20212_9_gram5_right.bind (run row20212Orientation.signs 30 0x76b5b69575636532b6a176a163215321b980b6806194609490548643804390626152b05260526432b2a1ba71a2614251405192415021213063203210)) = box20212_9_gram7_run0 := by decide +kernel

private theorem box20212_9_gram7_run : box20212_9_gram5_right.bind (run row20212Orientation.signs 30 0x76b5b69575636532b6a176a163215321b980b6806194609490548643804390626152b05260526432b2a1ba71a2614251405192415021213063203210) = box20212_9_gram7_run0 :=
  box20212_9_gram7_run0_eq

def box20212_9_gram7 : Tree 12 := .close 30 0x76b5b69575636532b6a176a163215321b980b6806194609490548643804390626152b05260526432b2a1ba71a2614251405192415021213063203210
private theorem box20212_9_gram7_checked : box20212_9_gram7.checkToFrom row20212Orientation.signs (fun _ => false) box20212_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box20212_9_gram7_run (by decide +kernel)

def box20212_9_gram5 : Tree 12 := .split 36 0x61946451619464326395938484908043906264516021849061948043906264516051849093656194906291429042643260326321a29663959265635261526052a942934192415021 1 2 (92579712193824) box20212_9_gram6 box20212_9_gram7
private theorem box20212_9_gram5_checked : box20212_9_gram5.checkToFrom row20212Orientation.signs (fun _ => false) box20212_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box20212_9_gram5_run box20212_9_gram5_left_eq box20212_9_gram5_right_eq box20212_9_gram6_checked box20212_9_gram7_checked

private def box20212_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_9_gram4_right.bind (run row20212Orientation.signs 4 0x9154956291429241))).map Grid.toRows)
private def box20212_9_gram8_run0 : Option (Grid 12) := box20212_9_gram8_run0Rows.map Grid.ofRows
private theorem box20212_9_gram8_run0_eq : (box20212_9_gram4_right.bind (run row20212Orientation.signs 4 0x9154956291429241)) = box20212_9_gram8_run0 := by decide +kernel

private theorem box20212_9_gram8_run : box20212_9_gram4_right.bind (run row20212Orientation.signs 4 0x9154956291429241) = box20212_9_gram8_run0 :=
  box20212_9_gram8_run0_eq

def box20212_9_gram8 : Tree 12 := .close 4 0x9154956291429241
private theorem box20212_9_gram8_checked : box20212_9_gram8.checkToFrom row20212Orientation.signs (fun _ => false) box20212_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box20212_9_gram8_run (by decide +kernel)

def box20212_9_gram4 : Tree 12 := .split 12 0x425391439342532143212130425392413240405143215021 5 6 (38898169272948) box20212_9_gram5 box20212_9_gram8
private theorem box20212_9_gram4_checked : box20212_9_gram4.checkToFrom row20212Orientation.signs (fun _ => false) box20212_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box20212_9_gram4_run box20212_9_gram4_left_eq box20212_9_gram4_right_eq box20212_9_gram5_checked box20212_9_gram8_checked

def box20212_9_gram2 : Tree 12 := .split 4 0x9143934292656452 1 2 (80309217309488) box20212_9_gram3 box20212_9_gram4
private theorem box20212_9_gram2_checked : box20212_9_gram2.checkToFrom row20212Orientation.signs (fun _ => false) box20212_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box20212_9_gram2_run box20212_9_gram2_left_eq box20212_9_gram2_right_eq box20212_9_gram3_checked box20212_9_gram4_checked

private def box20212_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_9_gram1_right.bind (run row20212Orientation.signs 14 0x93629341924143216398219491436352934286406320926564526052))).map Grid.toRows)
private def box20212_9_gram9_run0 : Option (Grid 12) := box20212_9_gram9_run0Rows.map Grid.ofRows
private theorem box20212_9_gram9_run0_eq : (box20212_9_gram1_right.bind (run row20212Orientation.signs 14 0x93629341924143216398219491436352934286406320926564526052)) = box20212_9_gram9_run0 := by decide +kernel

private theorem box20212_9_gram9_run : box20212_9_gram1_right.bind (run row20212Orientation.signs 14 0x93629341924143216398219491436352934286406320926564526052) = box20212_9_gram9_run0 :=
  box20212_9_gram9_run0_eq

def box20212_9_gram9 : Tree 12 := .close 14 0x93629341924143216398219491436352934286406320926564526052
private theorem box20212_9_gram9_checked : box20212_9_gram9.checkToFrom row20212Orientation.signs (fun _ => false) box20212_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box20212_9_gram9_run (by decide +kernel)

def box20212_9_gram1 : Tree 12 := .split 11 0x84539341432150212130324042534051432150212130 5 6 (53390619681647) box20212_9_gram2 box20212_9_gram9
private theorem box20212_9_gram1_checked : box20212_9_gram1.checkToFrom row20212Orientation.signs (fun _ => false) box20212_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box20212_9_gram1_run box20212_9_gram1_left_eq box20212_9_gram1_right_eq box20212_9_gram2_checked box20212_9_gram9_checked

private def box20212_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_9_gram0_right.bind (run row20212Orientation.signs 12 0x6194915464a3617364539143956293626352432121306320))).map Grid.toRows)
private def box20212_9_gram10_run0 : Option (Grid 12) := box20212_9_gram10_run0Rows.map Grid.ofRows
private theorem box20212_9_gram10_run0_eq : (box20212_9_gram0_right.bind (run row20212Orientation.signs 12 0x6194915464a3617364539143956293626352432121306320)) = box20212_9_gram10_run0 := by decide +kernel

private theorem box20212_9_gram10_run : box20212_9_gram0_right.bind (run row20212Orientation.signs 12 0x6194915464a3617364539143956293626352432121306320) = box20212_9_gram10_run0 :=
  box20212_9_gram10_run0_eq

def box20212_9_gram10 : Tree 12 := .close 12 0x6194915464a3617364539143956293626352432121306320
private theorem box20212_9_gram10_checked : box20212_9_gram10.checkToFrom row20212Orientation.signs (fun _ => false) box20212_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box20212_9_gram10_run (by decide +kernel)

def box20212_9_gram0 : Tree 12 := .split 36 0x324092534253405193414321502132402140213040514321502132402130425392436592605240514321502132402130425343213240213032104321213032109385214021303210 5 6 (82375520499044) box20212_9_gram1 box20212_9_gram10
private theorem box20212_9_gram0_checked : box20212_9_gram0.checkToFrom row20212Orientation.signs (fun _ => false) box20212_9_start = true :=
  Tree.checkToFrom_split_eq box20212_9_gram0_run box20212_9_gram0_left_eq box20212_9_gram0_right_eq box20212_9_gram1_checked box20212_9_gram10_checked

def box20212_9 : CoherenceTree 12 := .box box20212_9_gram0

theorem box20212_9_checked : box20212_9.withAngles row20212Pattern row20212Orientation.signs row20212Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20212Pattern) (s := row20212Orientation.signs) (cuts := row20212Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box20212_9_gram0)
    box20212_9_start_eq box20212_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
