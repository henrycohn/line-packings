module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27477 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27477_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27477Pattern row27477Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box27477_3_start : Option (Grid 12) := box27477_3_startRows.map Grid.ofRows
private theorem box27477_3_start_eq : (some (angleStart row27477Pattern row27477Cuts (204896190859312, 205265626766245))) = box27477_3_start := by decide +kernel

private theorem box27477_3_gram0_run : box27477_3_start.bind (run row27477Orientation.signs 0 0x0) = box27477_3_start :=
  run_from_zero row27477Orientation.signs 0 box27477_3_start

private def box27477_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_3_start 0 0 1 7 (-113378073571005) false).map Grid.toRows)
private def box27477_3_gram0_left : Option (Grid 12) := box27477_3_gram0_leftRows.map Grid.ofRows
private theorem box27477_3_gram0_left_eq : splitChild? row27477Orientation.signs box27477_3_start 0 0 1 7 (-113378073571005) false = box27477_3_gram0_left := by decide +kernel

private def box27477_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_3_start 0 0 1 7 (-113378073571005) true).map Grid.toRows)
private def box27477_3_gram0_right : Option (Grid 12) := box27477_3_gram0_rightRows.map Grid.ofRows
private theorem box27477_3_gram0_right_eq : splitChild? row27477Orientation.signs box27477_3_start 0 0 1 7 (-113378073571005) true = box27477_3_gram0_right := by decide +kernel

private def box27477_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_3_gram0_left.bind (run row27477Orientation.signs 2 0x70417621))).map Grid.toRows)
private def box27477_3_gram1_run0 : Option (Grid 12) := box27477_3_gram1_run0Rows.map Grid.ofRows
private theorem box27477_3_gram1_run0_eq : (box27477_3_gram0_left.bind (run row27477Orientation.signs 2 0x70417621)) = box27477_3_gram1_run0 := by decide +kernel

private theorem box27477_3_gram1_run : box27477_3_gram0_left.bind (run row27477Orientation.signs 2 0x70417621) = box27477_3_gram1_run0 :=
  box27477_3_gram1_run0_eq

private def box27477_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_3_gram1_run0 0 0 0 7 (80191860035637) false).map Grid.toRows)
private def box27477_3_gram1_left : Option (Grid 12) := box27477_3_gram1_leftRows.map Grid.ofRows
private theorem box27477_3_gram1_left_eq : splitChild? row27477Orientation.signs box27477_3_gram1_run0 0 0 0 7 (80191860035637) false = box27477_3_gram1_left := by decide +kernel

private def box27477_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_3_gram1_run0 0 0 0 7 (80191860035637) true).map Grid.toRows)
private def box27477_3_gram1_right : Option (Grid 12) := box27477_3_gram1_rightRows.map Grid.ofRows
private theorem box27477_3_gram1_right_eq : splitChild? row27477Orientation.signs box27477_3_gram1_run0 0 0 0 7 (80191860035637) true = box27477_3_gram1_right := by decide +kernel

private def box27477_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_3_gram1_left.bind (run row27477Orientation.signs 4 0x3210213032707130))).map Grid.toRows)
private def box27477_3_gram2_run0 : Option (Grid 12) := box27477_3_gram2_run0Rows.map Grid.ofRows
private theorem box27477_3_gram2_run0_eq : (box27477_3_gram1_left.bind (run row27477Orientation.signs 4 0x3210213032707130)) = box27477_3_gram2_run0 := by decide +kernel

private theorem box27477_3_gram2_run : box27477_3_gram1_left.bind (run row27477Orientation.signs 4 0x3210213032707130) = box27477_3_gram2_run0 :=
  box27477_3_gram2_run0_eq

private def box27477_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_3_gram2_run0 0 0 1 7 (-147328866501935) false).map Grid.toRows)
private def box27477_3_gram2_left : Option (Grid 12) := box27477_3_gram2_leftRows.map Grid.ofRows
private theorem box27477_3_gram2_left_eq : splitChild? row27477Orientation.signs box27477_3_gram2_run0 0 0 1 7 (-147328866501935) false = box27477_3_gram2_left := by decide +kernel

private def box27477_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_3_gram2_run0 0 0 1 7 (-147328866501935) true).map Grid.toRows)
private def box27477_3_gram2_right : Option (Grid 12) := box27477_3_gram2_rightRows.map Grid.ofRows
private theorem box27477_3_gram2_right_eq : splitChild? row27477Orientation.signs box27477_3_gram2_run0 0 0 1 7 (-147328866501935) true = box27477_3_gram2_right := by decide +kernel

private def box27477_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_3_gram2_left.bind (run row27477Orientation.signs 32 0x916391629132963192316321213032106394617492649173765342814361425196317321632153212130321061749173217376536372547143718271327176217310))).map Grid.toRows)
private def box27477_3_gram3_run0 : Option (Grid 12) := box27477_3_gram3_run0Rows.map Grid.ofRows
private theorem box27477_3_gram3_run0_eq : (box27477_3_gram2_left.bind (run row27477Orientation.signs 32 0x916391629132963192316321213032106394617492649173765342814361425196317321632153212130321061749173217376536372547143718271327176217310)) = box27477_3_gram3_run0 := by decide +kernel

private def box27477_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_3_gram3_run0.bind (run row27477Orientation.signs 1 0x9163))).map Grid.toRows)
private def box27477_3_gram3_run32 : Option (Grid 12) := box27477_3_gram3_run32Rows.map Grid.ofRows
private theorem box27477_3_gram3_run32_eq : (box27477_3_gram3_run0.bind (run row27477Orientation.signs 1 0x9163)) = box27477_3_gram3_run32 := by decide +kernel

private theorem box27477_3_gram3_run : box27477_3_gram2_left.bind (run row27477Orientation.signs 33 0x916391629132963192316321213032106394617492649173765342814361425196317321632153212130321061749173217376536372547143718271327176217310) = box27477_3_gram3_run32 :=
  run_from_eq row27477Orientation.signs 32 1 0x916391629132963192316321213032106394617492649173765342814361425196317321632153212130321061749173217376536372547143718271327176217310 box27477_3_gram3_run0_eq (box27477_3_gram3_run32_eq)

def box27477_3_gram3 : Tree 12 := .close 33 0x916391629132963192316321213032106394617492649173765342814361425196317321632153212130321061749173217376536372547143718271327176217310
private theorem box27477_3_gram3_checked : box27477_3_gram3.checkToFrom row27477Orientation.signs (fun _ => false) box27477_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box27477_3_gram3_run (by decide +kernel)

private def box27477_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_3_gram2_right.bind (run row27477Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27477_3_gram4_run0 : Option (Grid 12) := box27477_3_gram4_run0Rows.map Grid.ofRows
private theorem box27477_3_gram4_run0_eq : (box27477_3_gram2_right.bind (run row27477Orientation.signs 1 0x9174)) = box27477_3_gram4_run0 := by decide +kernel

private theorem box27477_3_gram4_run : box27477_3_gram2_right.bind (run row27477Orientation.signs 1 0x9174) = box27477_3_gram4_run0 :=
  box27477_3_gram4_run0_eq

private def box27477_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_3_gram4_run0 0 0 0 7 (48510062596139) false).map Grid.toRows)
private def box27477_3_gram4_left : Option (Grid 12) := box27477_3_gram4_leftRows.map Grid.ofRows
private theorem box27477_3_gram4_left_eq : splitChild? row27477Orientation.signs box27477_3_gram4_run0 0 0 0 7 (48510062596139) false = box27477_3_gram4_left := by decide +kernel

private def box27477_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_3_gram4_run0 0 0 0 7 (48510062596139) true).map Grid.toRows)
private def box27477_3_gram4_right : Option (Grid 12) := box27477_3_gram4_rightRows.map Grid.ofRows
private theorem box27477_3_gram4_right_eq : splitChild? row27477Orientation.signs box27477_3_gram4_run0 0 0 0 7 (48510062596139) true = box27477_3_gram4_right := by decide +kernel

private def box27477_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_3_gram4_left.bind (run row27477Orientation.signs 32 0x91636192916291326132632196702130321063976394926476939273907342714251705142317621632160219670547043707350974021303210527390735073923176215321602150212130732032102130637292703270917097407320))).map Grid.toRows)
private def box27477_3_gram5_run0 : Option (Grid 12) := box27477_3_gram5_run0Rows.map Grid.ofRows
private theorem box27477_3_gram5_run0_eq : (box27477_3_gram4_left.bind (run row27477Orientation.signs 32 0x91636192916291326132632196702130321063976394926476939273907342714251705142317621632160219670547043707350974021303210527390735073923176215321602150212130732032102130637292703270917097407320)) = box27477_3_gram5_run0 := by decide +kernel

private def box27477_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_3_gram5_run0.bind (run row27477Orientation.signs 15 0x916361929162913261326321967021303210639763949264769392739073))).map Grid.toRows)
private def box27477_3_gram5_run32 : Option (Grid 12) := box27477_3_gram5_run32Rows.map Grid.ofRows
private theorem box27477_3_gram5_run32_eq : (box27477_3_gram5_run0.bind (run row27477Orientation.signs 15 0x916361929162913261326321967021303210639763949264769392739073)) = box27477_3_gram5_run32 := by decide +kernel

private theorem box27477_3_gram5_run : box27477_3_gram4_left.bind (run row27477Orientation.signs 47 0x91636192916291326132632196702130321063976394926476939273907342714251705142317621632160219670547043707350974021303210527390735073923176215321602150212130732032102130637292703270917097407320) = box27477_3_gram5_run32 :=
  run_from_eq row27477Orientation.signs 32 15 0x91636192916291326132632196702130321063976394926476939273907342714251705142317621632160219670547043707350974021303210527390735073923176215321602150212130732032102130637292703270917097407320 box27477_3_gram5_run0_eq (box27477_3_gram5_run32_eq)

def box27477_3_gram5 : Tree 12 := .close 47 0x91636192916291326132632196702130321063976394926476939273907342714251705142317621632160219670547043707350974021303210527390735073923176215321602150212130732032102130637292703270917097407320
private theorem box27477_3_gram5_checked : box27477_3_gram5.checkToFrom row27477Orientation.signs (fun _ => false) box27477_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box27477_3_gram5_run (by decide +kernel)

private def box27477_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_3_gram4_right.bind (run row27477Orientation.signs 17 0x96709764502196702130762032106072764060949670213076206094967060723270))).map Grid.toRows)
private def box27477_3_gram6_run0 : Option (Grid 12) := box27477_3_gram6_run0Rows.map Grid.ofRows
private theorem box27477_3_gram6_run0_eq : (box27477_3_gram4_right.bind (run row27477Orientation.signs 17 0x96709764502196702130762032106072764060949670213076206094967060723270)) = box27477_3_gram6_run0 := by decide +kernel

private theorem box27477_3_gram6_run : box27477_3_gram4_right.bind (run row27477Orientation.signs 17 0x96709764502196702130762032106072764060949670213076206094967060723270) = box27477_3_gram6_run0 :=
  box27477_3_gram6_run0_eq

private def box27477_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_3_gram6_run0 0 0 1 7 (-130353470036470) false).map Grid.toRows)
private def box27477_3_gram6_left : Option (Grid 12) := box27477_3_gram6_leftRows.map Grid.ofRows
private theorem box27477_3_gram6_left_eq : splitChild? row27477Orientation.signs box27477_3_gram6_run0 0 0 1 7 (-130353470036470) false = box27477_3_gram6_left := by decide +kernel

private def box27477_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_3_gram6_run0 0 0 1 7 (-130353470036470) true).map Grid.toRows)
private def box27477_3_gram6_right : Option (Grid 12) := box27477_3_gram6_rightRows.map Grid.ofRows
private theorem box27477_3_gram6_right_eq : splitChild? row27477Orientation.signs box27477_3_gram6_run0 0 0 1 7 (-130353470036470) true = box27477_3_gram6_right := by decide +kernel

private def box27477_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_3_gram6_left.bind (run row27477Orientation.signs 32 0x97609730762073107096907660949073607270624031769096704350762060949764907340514031502196704350213097645073607254714371327176217310))).map Grid.toRows)
private def box27477_3_gram7_run0 : Option (Grid 12) := box27477_3_gram7_run0Rows.map Grid.ofRows
private theorem box27477_3_gram7_run0_eq : (box27477_3_gram6_left.bind (run row27477Orientation.signs 32 0x97609730762073107096907660949073607270624031769096704350762060949764907340514031502196704350213097645073607254714371327176217310)) = box27477_3_gram7_run0 := by decide +kernel

private theorem box27477_3_gram7_run : box27477_3_gram6_left.bind (run row27477Orientation.signs 32 0x97609730762073107096907660949073607270624031769096704350762060949764907340514031502196704350213097645073607254714371327176217310) = box27477_3_gram7_run0 :=
  box27477_3_gram7_run0_eq

def box27477_3_gram7 : Tree 12 := .close 32 0x97609730762073107096907660949073607270624031769096704350762060949764907340514031502196704350213097645073607254714371327176217310
private theorem box27477_3_gram7_checked : box27477_3_gram7.checkToFrom row27477Orientation.signs (fun _ => false) box27477_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box27477_3_gram7_run (by decide +kernel)

private def box27477_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_3_gram6_right.bind (run row27477Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27477_3_gram8_run0 : Option (Grid 12) := box27477_3_gram8_run0Rows.map Grid.ofRows
private theorem box27477_3_gram8_run0_eq : (box27477_3_gram6_right.bind (run row27477Orientation.signs 1 0x5471)) = box27477_3_gram8_run0 := by decide +kernel

private theorem box27477_3_gram8_run : box27477_3_gram6_right.bind (run row27477Orientation.signs 1 0x5471) = box27477_3_gram8_run0 :=
  box27477_3_gram8_run0_eq

private def box27477_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_3_gram8_run0 0 0 0 7 (64350961315888) false).map Grid.toRows)
private def box27477_3_gram8_left : Option (Grid 12) := box27477_3_gram8_leftRows.map Grid.ofRows
private theorem box27477_3_gram8_left_eq : splitChild? row27477Orientation.signs box27477_3_gram8_run0 0 0 0 7 (64350961315888) false = box27477_3_gram8_left := by decide +kernel

private def box27477_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_3_gram8_run0 0 0 0 7 (64350961315888) true).map Grid.toRows)
private def box27477_3_gram8_right : Option (Grid 12) := box27477_3_gram8_rightRows.map Grid.ofRows
private theorem box27477_3_gram8_right_eq : splitChild? row27477Orientation.signs box27477_3_gram8_run0 0 0 0 7 (64350961315888) true = box27477_3_gram8_right := by decide +kernel

private def box27477_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_3_gram8_left.bind (run row27477Orientation.signs 24 0x953050939072953295419270531032109176926450714251502196704270213076204276609461745074407132707620))).map Grid.toRows)
private def box27477_3_gram9_run0 : Option (Grid 12) := box27477_3_gram9_run0Rows.map Grid.ofRows
private theorem box27477_3_gram9_run0_eq : (box27477_3_gram8_left.bind (run row27477Orientation.signs 24 0x953050939072953295419270531032109176926450714251502196704270213076204276609461745074407132707620)) = box27477_3_gram9_run0 := by decide +kernel

private theorem box27477_3_gram9_run : box27477_3_gram8_left.bind (run row27477Orientation.signs 24 0x953050939072953295419270531032109176926450714251502196704270213076204276609461745074407132707620) = box27477_3_gram9_run0 :=
  box27477_3_gram9_run0_eq

def box27477_3_gram9 : Tree 12 := .close 24 0x953050939072953295419270531032109176926450714251502196704270213076204276609461745074407132707620
private theorem box27477_3_gram9_checked : box27477_3_gram9.checkToFrom row27477Orientation.signs (fun _ => false) box27477_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box27477_3_gram9_run (by decide +kernel)

private def box27477_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_3_gram8_right.bind (run row27477Orientation.signs 4 0x7096607276407620))).map Grid.toRows)
private def box27477_3_gram10_run0 : Option (Grid 12) := box27477_3_gram10_run0Rows.map Grid.ofRows
private theorem box27477_3_gram10_run0_eq : (box27477_3_gram8_right.bind (run row27477Orientation.signs 4 0x7096607276407620)) = box27477_3_gram10_run0 := by decide +kernel

private theorem box27477_3_gram10_run : box27477_3_gram8_right.bind (run row27477Orientation.signs 4 0x7096607276407620) = box27477_3_gram10_run0 :=
  box27477_3_gram10_run0_eq

def box27477_3_gram10 : Tree 12 := .close 4 0x7096607276407620
private theorem box27477_3_gram10_checked : box27477_3_gram10.checkToFrom row27477Orientation.signs (fun _ => false) box27477_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box27477_3_gram10_run (by decide +kernel)

def box27477_3_gram8 : Tree 12 := .split 1 0x5471 0 7 (64350961315888) box27477_3_gram9 box27477_3_gram10
private theorem box27477_3_gram8_checked : box27477_3_gram8.checkToFrom row27477Orientation.signs (fun _ => false) box27477_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box27477_3_gram8_run box27477_3_gram8_left_eq box27477_3_gram8_right_eq box27477_3_gram9_checked box27477_3_gram10_checked

def box27477_3_gram6 : Tree 12 := .split 17 0x96709764502196702130762032106072764060949670213076206094967060723270 1 7 (-130353470036470) box27477_3_gram7 box27477_3_gram8
private theorem box27477_3_gram6_checked : box27477_3_gram6.checkToFrom row27477Orientation.signs (fun _ => false) box27477_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box27477_3_gram6_run box27477_3_gram6_left_eq box27477_3_gram6_right_eq box27477_3_gram7_checked box27477_3_gram8_checked

def box27477_3_gram4 : Tree 12 := .split 1 0x9174 0 7 (48510062596139) box27477_3_gram5 box27477_3_gram6
private theorem box27477_3_gram4_checked : box27477_3_gram4.checkToFrom row27477Orientation.signs (fun _ => false) box27477_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box27477_3_gram4_run box27477_3_gram4_left_eq box27477_3_gram4_right_eq box27477_3_gram5_checked box27477_3_gram6_checked

def box27477_3_gram2 : Tree 12 := .split 4 0x3210213032707130 1 7 (-147328866501935) box27477_3_gram3 box27477_3_gram4
private theorem box27477_3_gram2_checked : box27477_3_gram2.checkToFrom row27477Orientation.signs (fun _ => false) box27477_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box27477_3_gram2_run box27477_3_gram2_left_eq box27477_3_gram2_right_eq box27477_3_gram3_checked box27477_3_gram4_checked

private def box27477_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_3_gram1_right.bind (run row27477Orientation.signs 5 0x90646072769096706072))).map Grid.toRows)
private def box27477_3_gram11_run0 : Option (Grid 12) := box27477_3_gram11_run0Rows.map Grid.ofRows
private theorem box27477_3_gram11_run0_eq : (box27477_3_gram1_right.bind (run row27477Orientation.signs 5 0x90646072769096706072)) = box27477_3_gram11_run0 := by decide +kernel

private theorem box27477_3_gram11_run : box27477_3_gram1_right.bind (run row27477Orientation.signs 5 0x90646072769096706072) = box27477_3_gram11_run0 :=
  box27477_3_gram11_run0_eq

def box27477_3_gram11 : Tree 12 := .close 5 0x90646072769096706072
private theorem box27477_3_gram11_checked : box27477_3_gram11.checkToFrom row27477Orientation.signs (fun _ => false) box27477_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box27477_3_gram11_run (by decide +kernel)

def box27477_3_gram1 : Tree 12 := .split 2 0x70417621 0 7 (80191860035637) box27477_3_gram2 box27477_3_gram11
private theorem box27477_3_gram1_checked : box27477_3_gram1.checkToFrom row27477Orientation.signs (fun _ => false) box27477_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27477_3_gram1_run box27477_3_gram1_left_eq box27477_3_gram1_right_eq box27477_3_gram2_checked box27477_3_gram11_checked

private def box27477_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_3_gram0_right.bind (run row27477Orientation.signs 3 0x609496717651))).map Grid.toRows)
private def box27477_3_gram12_run0 : Option (Grid 12) := box27477_3_gram12_run0Rows.map Grid.ofRows
private theorem box27477_3_gram12_run0_eq : (box27477_3_gram0_right.bind (run row27477Orientation.signs 3 0x609496717651)) = box27477_3_gram12_run0 := by decide +kernel

private theorem box27477_3_gram12_run : box27477_3_gram0_right.bind (run row27477Orientation.signs 3 0x609496717651) = box27477_3_gram12_run0 :=
  box27477_3_gram12_run0_eq

private def box27477_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_3_gram12_run0 0 0 0 7 (77976348782828) false).map Grid.toRows)
private def box27477_3_gram12_left : Option (Grid 12) := box27477_3_gram12_leftRows.map Grid.ofRows
private theorem box27477_3_gram12_left_eq : splitChild? row27477Orientation.signs box27477_3_gram12_run0 0 0 0 7 (77976348782828) false = box27477_3_gram12_left := by decide +kernel

private def box27477_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_3_gram12_run0 0 0 0 7 (77976348782828) true).map Grid.toRows)
private def box27477_3_gram12_right : Option (Grid 12) := box27477_3_gram12_rightRows.map Grid.ofRows
private theorem box27477_3_gram12_right_eq : splitChild? row27477Orientation.signs box27477_3_gram12_run0 0 0 0 7 (77976348782828) true = box27477_3_gram12_right := by decide +kernel

private theorem box27477_3_gram13_run : box27477_3_gram12_left.bind (run row27477Orientation.signs 0 0x0) = box27477_3_gram12_left :=
  run_from_zero row27477Orientation.signs 0 box27477_3_gram12_left

private def box27477_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_3_gram12_left 0 0 1 7 (-67434296973385) false).map Grid.toRows)
private def box27477_3_gram13_left : Option (Grid 12) := box27477_3_gram13_leftRows.map Grid.ofRows
private theorem box27477_3_gram13_left_eq : splitChild? row27477Orientation.signs box27477_3_gram12_left 0 0 1 7 (-67434296973385) false = box27477_3_gram13_left := by decide +kernel

private def box27477_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_3_gram12_left 0 0 1 7 (-67434296973385) true).map Grid.toRows)
private def box27477_3_gram13_right : Option (Grid 12) := box27477_3_gram13_rightRows.map Grid.ofRows
private theorem box27477_3_gram13_right_eq : splitChild? row27477Orientation.signs box27477_3_gram12_left 0 0 1 7 (-67434296973385) true = box27477_3_gram13_right := by decide +kernel

private theorem box27477_3_gram14_run : box27477_3_gram13_left.bind (run row27477Orientation.signs 0 0x0) = box27477_3_gram13_left :=
  run_from_zero row27477Orientation.signs 0 box27477_3_gram13_left

private def box27477_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_3_gram13_left 0 0 0 7 (47402306969735) false).map Grid.toRows)
private def box27477_3_gram14_left : Option (Grid 12) := box27477_3_gram14_leftRows.map Grid.ofRows
private theorem box27477_3_gram14_left_eq : splitChild? row27477Orientation.signs box27477_3_gram13_left 0 0 0 7 (47402306969735) false = box27477_3_gram14_left := by decide +kernel

private def box27477_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_3_gram13_left 0 0 0 7 (47402306969735) true).map Grid.toRows)
private def box27477_3_gram14_right : Option (Grid 12) := box27477_3_gram14_rightRows.map Grid.ofRows
private theorem box27477_3_gram14_right_eq : splitChild? row27477Orientation.signs box27477_3_gram13_left 0 0 0 7 (47402306969735) true = box27477_3_gram14_right := by decide +kernel

private def box27477_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_3_gram14_left.bind (run row27477Orientation.signs 3 0x312032707310))).map Grid.toRows)
private def box27477_3_gram15_run0 : Option (Grid 12) := box27477_3_gram15_run0Rows.map Grid.ofRows
private theorem box27477_3_gram15_run0_eq : (box27477_3_gram14_left.bind (run row27477Orientation.signs 3 0x312032707310)) = box27477_3_gram15_run0 := by decide +kernel

private theorem box27477_3_gram15_run : box27477_3_gram14_left.bind (run row27477Orientation.signs 3 0x312032707310) = box27477_3_gram15_run0 :=
  box27477_3_gram15_run0_eq

def box27477_3_gram15 : Tree 12 := .close 3 0x312032707310
private theorem box27477_3_gram15_checked : box27477_3_gram15.checkToFrom row27477Orientation.signs (fun _ => false) box27477_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box27477_3_gram15_run (by decide +kernel)

private def box27477_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_3_gram14_right.bind (run row27477Orientation.signs 9 0x213032106021213032102130321032707310))).map Grid.toRows)
private def box27477_3_gram16_run0 : Option (Grid 12) := box27477_3_gram16_run0Rows.map Grid.ofRows
private theorem box27477_3_gram16_run0_eq : (box27477_3_gram14_right.bind (run row27477Orientation.signs 9 0x213032106021213032102130321032707310)) = box27477_3_gram16_run0 := by decide +kernel

private theorem box27477_3_gram16_run : box27477_3_gram14_right.bind (run row27477Orientation.signs 9 0x213032106021213032102130321032707310) = box27477_3_gram16_run0 :=
  box27477_3_gram16_run0_eq

private def box27477_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_3_gram16_run0 0 0 1 7 (-90406185272195) false).map Grid.toRows)
private def box27477_3_gram16_left : Option (Grid 12) := box27477_3_gram16_leftRows.map Grid.ofRows
private theorem box27477_3_gram16_left_eq : splitChild? row27477Orientation.signs box27477_3_gram16_run0 0 0 1 7 (-90406185272195) false = box27477_3_gram16_left := by decide +kernel

private def box27477_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_3_gram16_run0 0 0 1 7 (-90406185272195) true).map Grid.toRows)
private def box27477_3_gram16_right : Option (Grid 12) := box27477_3_gram16_rightRows.map Grid.ofRows
private theorem box27477_3_gram16_right_eq : splitChild? row27477Orientation.signs box27477_3_gram16_run0 0 0 1 7 (-90406185272195) true = box27477_3_gram16_right := by decide +kernel

private def box27477_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_3_gram16_left.bind (run row27477Orientation.signs 12 0x602161747620602163946174764076206094547140719670))).map Grid.toRows)
private def box27477_3_gram17_run0 : Option (Grid 12) := box27477_3_gram17_run0Rows.map Grid.ofRows
private theorem box27477_3_gram17_run0_eq : (box27477_3_gram16_left.bind (run row27477Orientation.signs 12 0x602161747620602163946174764076206094547140719670)) = box27477_3_gram17_run0 := by decide +kernel

private theorem box27477_3_gram17_run : box27477_3_gram16_left.bind (run row27477Orientation.signs 12 0x602161747620602163946174764076206094547140719670) = box27477_3_gram17_run0 :=
  box27477_3_gram17_run0_eq

private def box27477_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_3_gram17_run0 0 0 0 7 (62689327876281) false).map Grid.toRows)
private def box27477_3_gram17_left : Option (Grid 12) := box27477_3_gram17_leftRows.map Grid.ofRows
private theorem box27477_3_gram17_left_eq : splitChild? row27477Orientation.signs box27477_3_gram17_run0 0 0 0 7 (62689327876281) false = box27477_3_gram17_left := by decide +kernel

private def box27477_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_3_gram17_run0 0 0 0 7 (62689327876281) true).map Grid.toRows)
private def box27477_3_gram17_right : Option (Grid 12) := box27477_3_gram17_rightRows.map Grid.ofRows
private theorem box27477_3_gram17_right_eq : splitChild? row27477Orientation.signs box27477_3_gram17_run0 0 0 0 7 (62689327876281) true = box27477_3_gram17_right := by decide +kernel

private def box27477_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_3_gram17_left.bind (run row27477Orientation.signs 32 0x5093956396539053659263729062953252715071954192316521532160215021967097407640713021307620732061203210639763946094617450749764926491644371427140714361425163216021967063704270327091702170762073207310))).map Grid.toRows)
private def box27477_3_gram18_run0 : Option (Grid 12) := box27477_3_gram18_run0Rows.map Grid.ofRows
private theorem box27477_3_gram18_run0_eq : (box27477_3_gram17_left.bind (run row27477Orientation.signs 32 0x5093956396539053659263729062953252715071954192316521532160215021967097407640713021307620732061203210639763946094617450749764926491644371427140714361425163216021967063704270327091702170762073207310)) = box27477_3_gram18_run0 := by decide +kernel

private def box27477_3_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_3_gram18_run0.bind (run row27477Orientation.signs 17 0x50939563965390536592637290629532527150719541923165215321602150219670))).map Grid.toRows)
private def box27477_3_gram18_run32 : Option (Grid 12) := box27477_3_gram18_run32Rows.map Grid.ofRows
private theorem box27477_3_gram18_run32_eq : (box27477_3_gram18_run0.bind (run row27477Orientation.signs 17 0x50939563965390536592637290629532527150719541923165215321602150219670)) = box27477_3_gram18_run32 := by decide +kernel

private theorem box27477_3_gram18_run : box27477_3_gram17_left.bind (run row27477Orientation.signs 49 0x5093956396539053659263729062953252715071954192316521532160215021967097407640713021307620732061203210639763946094617450749764926491644371427140714361425163216021967063704270327091702170762073207310) = box27477_3_gram18_run32 :=
  run_from_eq row27477Orientation.signs 32 17 0x5093956396539053659263729062953252715071954192316521532160215021967097407640713021307620732061203210639763946094617450749764926491644371427140714361425163216021967063704270327091702170762073207310 box27477_3_gram18_run0_eq (box27477_3_gram18_run32_eq)

def box27477_3_gram18 : Tree 12 := .close 49 0x5093956396539053659263729062953252715071954192316521532160215021967097407640713021307620732061203210639763946094617450749764926491644371427140714361425163216021967063704270327091702170762073207310
private theorem box27477_3_gram18_checked : box27477_3_gram18.checkToFrom row27477Orientation.signs (fun _ => false) box27477_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box27477_3_gram18_run (by decide +kernel)

private def box27477_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_3_gram17_right.bind (run row27477Orientation.signs 5 0x70966072967076407620))).map Grid.toRows)
private def box27477_3_gram19_run0 : Option (Grid 12) := box27477_3_gram19_run0Rows.map Grid.ofRows
private theorem box27477_3_gram19_run0_eq : (box27477_3_gram17_right.bind (run row27477Orientation.signs 5 0x70966072967076407620)) = box27477_3_gram19_run0 := by decide +kernel

private theorem box27477_3_gram19_run : box27477_3_gram17_right.bind (run row27477Orientation.signs 5 0x70966072967076407620) = box27477_3_gram19_run0 :=
  box27477_3_gram19_run0_eq

def box27477_3_gram19 : Tree 12 := .close 5 0x70966072967076407620
private theorem box27477_3_gram19_checked : box27477_3_gram19.checkToFrom row27477Orientation.signs (fun _ => false) box27477_3_gram17_right = true :=
  Tree.checkToFrom_close_eq box27477_3_gram19_run (by decide +kernel)

def box27477_3_gram17 : Tree 12 := .split 12 0x602161747620602163946174764076206094547140719670 0 7 (62689327876281) box27477_3_gram18 box27477_3_gram19
private theorem box27477_3_gram17_checked : box27477_3_gram17.checkToFrom row27477Orientation.signs (fun _ => false) box27477_3_gram16_left = true :=
  Tree.checkToFrom_split_eq box27477_3_gram17_run box27477_3_gram17_left_eq box27477_3_gram17_right_eq box27477_3_gram18_checked box27477_3_gram19_checked

private def box27477_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_3_gram16_right.bind (run row27477Orientation.signs 20 0x90769764706276417621602196702130612032106094617460724071764176219670327021707310))).map Grid.toRows)
private def box27477_3_gram20_run0 : Option (Grid 12) := box27477_3_gram20_run0Rows.map Grid.ofRows
private theorem box27477_3_gram20_run0_eq : (box27477_3_gram16_right.bind (run row27477Orientation.signs 20 0x90769764706276417621602196702130612032106094617460724071764176219670327021707310)) = box27477_3_gram20_run0 := by decide +kernel

private theorem box27477_3_gram20_run : box27477_3_gram16_right.bind (run row27477Orientation.signs 20 0x90769764706276417621602196702130612032106094617460724071764176219670327021707310) = box27477_3_gram20_run0 :=
  box27477_3_gram20_run0_eq

def box27477_3_gram20 : Tree 12 := .close 20 0x90769764706276417621602196702130612032106094617460724071764176219670327021707310
private theorem box27477_3_gram20_checked : box27477_3_gram20.checkToFrom row27477Orientation.signs (fun _ => false) box27477_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box27477_3_gram20_run (by decide +kernel)

def box27477_3_gram16 : Tree 12 := .split 9 0x213032106021213032102130321032707310 1 7 (-90406185272195) box27477_3_gram17 box27477_3_gram20
private theorem box27477_3_gram16_checked : box27477_3_gram16.checkToFrom row27477Orientation.signs (fun _ => false) box27477_3_gram14_right = true :=
  Tree.checkToFrom_split_eq box27477_3_gram16_run box27477_3_gram16_left_eq box27477_3_gram16_right_eq box27477_3_gram17_checked box27477_3_gram20_checked

def box27477_3_gram14 : Tree 12 := .split 0 0x0 0 7 (47402306969735) box27477_3_gram15 box27477_3_gram16
private theorem box27477_3_gram14_checked : box27477_3_gram14.checkToFrom row27477Orientation.signs (fun _ => false) box27477_3_gram13_left = true :=
  Tree.checkToFrom_split_eq box27477_3_gram14_run box27477_3_gram14_left_eq box27477_3_gram14_right_eq box27477_3_gram15_checked box27477_3_gram16_checked

private def box27477_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_3_gram13_right.bind (run row27477Orientation.signs 2 0x60545471))).map Grid.toRows)
private def box27477_3_gram21_run0 : Option (Grid 12) := box27477_3_gram21_run0Rows.map Grid.ofRows
private theorem box27477_3_gram21_run0_eq : (box27477_3_gram13_right.bind (run row27477Orientation.signs 2 0x60545471)) = box27477_3_gram21_run0 := by decide +kernel

private theorem box27477_3_gram21_run : box27477_3_gram13_right.bind (run row27477Orientation.signs 2 0x60545471) = box27477_3_gram21_run0 :=
  box27477_3_gram21_run0_eq

def box27477_3_gram21 : Tree 12 := .close 2 0x60545471
private theorem box27477_3_gram21_checked : box27477_3_gram21.checkToFrom row27477Orientation.signs (fun _ => false) box27477_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box27477_3_gram21_run (by decide +kernel)

def box27477_3_gram13 : Tree 12 := .split 0 0x0 1 7 (-67434296973385) box27477_3_gram14 box27477_3_gram21
private theorem box27477_3_gram13_checked : box27477_3_gram13.checkToFrom row27477Orientation.signs (fun _ => false) box27477_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box27477_3_gram13_run box27477_3_gram13_left_eq box27477_3_gram13_right_eq box27477_3_gram14_checked box27477_3_gram21_checked

private def box27477_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_3_gram12_right.bind (run row27477Orientation.signs 5 0x97607620607270627640))).map Grid.toRows)
private def box27477_3_gram22_run0 : Option (Grid 12) := box27477_3_gram22_run0Rows.map Grid.ofRows
private theorem box27477_3_gram22_run0_eq : (box27477_3_gram12_right.bind (run row27477Orientation.signs 5 0x97607620607270627640)) = box27477_3_gram22_run0 := by decide +kernel

private theorem box27477_3_gram22_run : box27477_3_gram12_right.bind (run row27477Orientation.signs 5 0x97607620607270627640) = box27477_3_gram22_run0 :=
  box27477_3_gram22_run0_eq

def box27477_3_gram22 : Tree 12 := .close 5 0x97607620607270627640
private theorem box27477_3_gram22_checked : box27477_3_gram22.checkToFrom row27477Orientation.signs (fun _ => false) box27477_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box27477_3_gram22_run (by decide +kernel)

def box27477_3_gram12 : Tree 12 := .split 3 0x609496717651 0 7 (77976348782828) box27477_3_gram13 box27477_3_gram22
private theorem box27477_3_gram12_checked : box27477_3_gram12.checkToFrom row27477Orientation.signs (fun _ => false) box27477_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27477_3_gram12_run box27477_3_gram12_left_eq box27477_3_gram12_right_eq box27477_3_gram13_checked box27477_3_gram22_checked

def box27477_3_gram0 : Tree 12 := .split 0 0x0 1 7 (-113378073571005) box27477_3_gram1 box27477_3_gram12
private theorem box27477_3_gram0_checked : box27477_3_gram0.checkToFrom row27477Orientation.signs (fun _ => false) box27477_3_start = true :=
  Tree.checkToFrom_split_eq box27477_3_gram0_run box27477_3_gram0_left_eq box27477_3_gram0_right_eq box27477_3_gram1_checked box27477_3_gram12_checked

def box27477_3 : CoherenceTree 12 := .box box27477_3_gram0

theorem box27477_3_checked : box27477_3.withAngles row27477Pattern row27477Orientation.signs row27477Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27477Pattern) (s := row27477Orientation.signs) (cuts := row27477Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27477_3_gram0)
    box27477_3_start_eq box27477_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
