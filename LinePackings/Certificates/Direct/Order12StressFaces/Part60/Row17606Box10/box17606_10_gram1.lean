module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box10.Bounds

/-! # Gram checks for row 17606 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17606_10_gram1_run : box17606_10_gram0_left.bind (run row17606Orientation.signs 0 0x0) = box17606_10_gram0_left :=
  run_from_zero row17606Orientation.signs 0 box17606_10_gram0_left

private def box17606_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram0_left 0 0 1 5 (118224929257558) false).map Grid.toRows)
private def box17606_10_gram1_left : Option (Grid 12) := box17606_10_gram1_leftRows.map Grid.ofRows
private theorem box17606_10_gram1_left_eq : splitChild? row17606Orientation.signs box17606_10_gram0_left 0 0 1 5 (118224929257558) false = box17606_10_gram1_left := by decide +kernel

private def box17606_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram0_left 0 0 1 5 (118224929257558) true).map Grid.toRows)
private def box17606_10_gram1_right : Option (Grid 12) := box17606_10_gram1_rightRows.map Grid.ofRows
private theorem box17606_10_gram1_right_eq : splitChild? row17606Orientation.signs box17606_10_gram0_left 0 0 1 5 (118224929257558) true = box17606_10_gram1_right := by decide +kernel

private theorem box17606_10_gram2_run : box17606_10_gram1_left.bind (run row17606Orientation.signs 0 0x0) = box17606_10_gram1_left :=
  run_from_zero row17606Orientation.signs 0 box17606_10_gram1_left

private def box17606_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram1_left 0 0 0 5 (73411554828950) false).map Grid.toRows)
private def box17606_10_gram2_left : Option (Grid 12) := box17606_10_gram2_leftRows.map Grid.ofRows
private theorem box17606_10_gram2_left_eq : splitChild? row17606Orientation.signs box17606_10_gram1_left 0 0 0 5 (73411554828950) false = box17606_10_gram2_left := by decide +kernel

private def box17606_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram1_left 0 0 0 5 (73411554828950) true).map Grid.toRows)
private def box17606_10_gram2_right : Option (Grid 12) := box17606_10_gram2_rightRows.map Grid.ofRows
private theorem box17606_10_gram2_right_eq : splitChild? row17606Orientation.signs box17606_10_gram1_left 0 0 0 5 (73411554828950) true = box17606_10_gram2_right := by decide +kernel

private def box17606_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram2_left.bind (run row17606Orientation.signs 15 0x21305120321040312130321043b5b321213032102130321082b121505310))).map Grid.toRows)
private def box17606_10_gram3_run0 : Option (Grid 12) := box17606_10_gram3_run0Rows.map Grid.ofRows
private theorem box17606_10_gram3_run0_eq : (box17606_10_gram2_left.bind (run row17606Orientation.signs 15 0x21305120321040312130321043b5b321213032102130321082b121505310)) = box17606_10_gram3_run0 := by decide +kernel

private theorem box17606_10_gram3_run : box17606_10_gram2_left.bind (run row17606Orientation.signs 15 0x21305120321040312130321043b5b321213032102130321082b121505310) = box17606_10_gram3_run0 :=
  box17606_10_gram3_run0_eq

private def box17606_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram3_run0 0 0 1 5 (68251370180985) false).map Grid.toRows)
private def box17606_10_gram3_left : Option (Grid 12) := box17606_10_gram3_leftRows.map Grid.ofRows
private theorem box17606_10_gram3_left_eq : splitChild? row17606Orientation.signs box17606_10_gram3_run0 0 0 1 5 (68251370180985) false = box17606_10_gram3_left := by decide +kernel

private def box17606_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram3_run0 0 0 1 5 (68251370180985) true).map Grid.toRows)
private def box17606_10_gram3_right : Option (Grid 12) := box17606_10_gram3_rightRows.map Grid.ofRows
private theorem box17606_10_gram3_right_eq : splitChild? row17606Orientation.signs box17606_10_gram3_run0 0 0 1 5 (68251370180985) true = box17606_10_gram3_right := by decide +kernel

private def box17606_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram3_left.bind (run row17606Orientation.signs 8 0x52105096956292659583985385b15310))).map Grid.toRows)
private def box17606_10_gram4_run0 : Option (Grid 12) := box17606_10_gram4_run0Rows.map Grid.ofRows
private theorem box17606_10_gram4_run0_eq : (box17606_10_gram3_left.bind (run row17606Orientation.signs 8 0x52105096956292659583985385b15310)) = box17606_10_gram4_run0 := by decide +kernel

private theorem box17606_10_gram4_run : box17606_10_gram3_left.bind (run row17606Orientation.signs 8 0x52105096956292659583985385b15310) = box17606_10_gram4_run0 :=
  box17606_10_gram4_run0_eq

def box17606_10_gram4 : Tree 12 := .close 8 0x52105096956292659583985385b15310
private theorem box17606_10_gram4_checked : box17606_10_gram4.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box17606_10_gram4_run (by decide +kernel)

private def box17606_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram3_right.bind (run row17606Orientation.signs 16 0x85939583985385b1532195609540213053203210b15440518521502194602150))).map Grid.toRows)
private def box17606_10_gram5_run0 : Option (Grid 12) := box17606_10_gram5_run0Rows.map Grid.ofRows
private theorem box17606_10_gram5_run0_eq : (box17606_10_gram3_right.bind (run row17606Orientation.signs 16 0x85939583985385b1532195609540213053203210b15440518521502194602150)) = box17606_10_gram5_run0 := by decide +kernel

private theorem box17606_10_gram5_run : box17606_10_gram3_right.bind (run row17606Orientation.signs 16 0x85939583985385b1532195609540213053203210b15440518521502194602150) = box17606_10_gram5_run0 :=
  box17606_10_gram5_run0_eq

def box17606_10_gram5 : Tree 12 := .close 16 0x85939583985385b1532195609540213053203210b15440518521502194602150
private theorem box17606_10_gram5_checked : box17606_10_gram5.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box17606_10_gram5_run (by decide +kernel)

def box17606_10_gram3 : Tree 12 := .split 15 0x21305120321040312130321043b5b321213032102130321082b121505310 1 5 (68251370180985) box17606_10_gram4 box17606_10_gram5
private theorem box17606_10_gram3_checked : box17606_10_gram3.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box17606_10_gram3_run box17606_10_gram3_left_eq box17606_10_gram3_right_eq box17606_10_gram4_checked box17606_10_gram5_checked

private def box17606_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram2_right.bind (run row17606Orientation.signs 4 0x4031605282b12150))).map Grid.toRows)
private def box17606_10_gram6_run0 : Option (Grid 12) := box17606_10_gram6_run0Rows.map Grid.ofRows
private theorem box17606_10_gram6_run0_eq : (box17606_10_gram2_right.bind (run row17606Orientation.signs 4 0x4031605282b12150)) = box17606_10_gram6_run0 := by decide +kernel

private theorem box17606_10_gram6_run : box17606_10_gram2_right.bind (run row17606Orientation.signs 4 0x4031605282b12150) = box17606_10_gram6_run0 :=
  box17606_10_gram6_run0_eq

private def box17606_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram6_run0 0 0 1 5 (73411554828950) false).map Grid.toRows)
private def box17606_10_gram6_left : Option (Grid 12) := box17606_10_gram6_leftRows.map Grid.ofRows
private theorem box17606_10_gram6_left_eq : splitChild? row17606Orientation.signs box17606_10_gram6_run0 0 0 1 5 (73411554828950) false = box17606_10_gram6_left := by decide +kernel

private def box17606_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram6_run0 0 0 1 5 (73411554828950) true).map Grid.toRows)
private def box17606_10_gram6_right : Option (Grid 12) := box17606_10_gram6_rightRows.map Grid.ofRows
private theorem box17606_10_gram6_right_eq : splitChild? row17606Orientation.signs box17606_10_gram6_run0 0 0 1 5 (73411554828950) true = box17606_10_gram6_right := by decide +kernel

private def box17606_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram6_left.bind (run row17606Orientation.signs 13 0x98539851534153909560954040319460431085b1405185212150))).map Grid.toRows)
private def box17606_10_gram7_run0 : Option (Grid 12) := box17606_10_gram7_run0Rows.map Grid.ofRows
private theorem box17606_10_gram7_run0_eq : (box17606_10_gram6_left.bind (run row17606Orientation.signs 13 0x98539851534153909560954040319460431085b1405185212150)) = box17606_10_gram7_run0 := by decide +kernel

private theorem box17606_10_gram7_run : box17606_10_gram6_left.bind (run row17606Orientation.signs 13 0x98539851534153909560954040319460431085b1405185212150) = box17606_10_gram7_run0 :=
  box17606_10_gram7_run0_eq

def box17606_10_gram7 : Tree 12 := .close 13 0x98539851534153909560954040319460431085b1405185212150
private theorem box17606_10_gram7_checked : box17606_10_gram7.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box17606_10_gram7_run (by decide +kernel)

private def box17606_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram6_right.bind (run row17606Orientation.signs 14 0x85b1857282b1213032102130321095a4946021303210b15440512150))).map Grid.toRows)
private def box17606_10_gram8_run0 : Option (Grid 12) := box17606_10_gram8_run0Rows.map Grid.ofRows
private theorem box17606_10_gram8_run0_eq : (box17606_10_gram6_right.bind (run row17606Orientation.signs 14 0x85b1857282b1213032102130321095a4946021303210b15440512150)) = box17606_10_gram8_run0 := by decide +kernel

private theorem box17606_10_gram8_run : box17606_10_gram6_right.bind (run row17606Orientation.signs 14 0x85b1857282b1213032102130321095a4946021303210b15440512150) = box17606_10_gram8_run0 :=
  box17606_10_gram8_run0_eq

private def box17606_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram8_run0 0 0 0 5 (95818242043254) false).map Grid.toRows)
private def box17606_10_gram8_left : Option (Grid 12) := box17606_10_gram8_leftRows.map Grid.ofRows
private theorem box17606_10_gram8_left_eq : splitChild? row17606Orientation.signs box17606_10_gram8_run0 0 0 0 5 (95818242043254) false = box17606_10_gram8_left := by decide +kernel

private def box17606_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram8_run0 0 0 0 5 (95818242043254) true).map Grid.toRows)
private def box17606_10_gram8_right : Option (Grid 12) := box17606_10_gram8_rightRows.map Grid.ofRows
private theorem box17606_10_gram8_right_eq : splitChild? row17606Orientation.signs box17606_10_gram8_run0 0 0 0 5 (95818242043254) true = box17606_10_gram8_right := by decide +kernel

private def box17606_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram8_left.bind (run row17606Orientation.signs 4 0x9065958395605310))).map Grid.toRows)
private def box17606_10_gram9_run0 : Option (Grid 12) := box17606_10_gram9_run0Rows.map Grid.ofRows
private theorem box17606_10_gram9_run0_eq : (box17606_10_gram8_left.bind (run row17606Orientation.signs 4 0x9065958395605310)) = box17606_10_gram9_run0 := by decide +kernel

private theorem box17606_10_gram9_run : box17606_10_gram8_left.bind (run row17606Orientation.signs 4 0x9065958395605310) = box17606_10_gram9_run0 :=
  box17606_10_gram9_run0_eq

def box17606_10_gram9 : Tree 12 := .close 4 0x9065958395605310
private theorem box17606_10_gram9_checked : box17606_10_gram9.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box17606_10_gram9_run (by decide +kernel)

private def box17606_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram8_right.bind (run row17606Orientation.signs 5 0x98539851956060525310))).map Grid.toRows)
private def box17606_10_gram10_run0 : Option (Grid 12) := box17606_10_gram10_run0Rows.map Grid.ofRows
private theorem box17606_10_gram10_run0_eq : (box17606_10_gram8_right.bind (run row17606Orientation.signs 5 0x98539851956060525310)) = box17606_10_gram10_run0 := by decide +kernel

private theorem box17606_10_gram10_run : box17606_10_gram8_right.bind (run row17606Orientation.signs 5 0x98539851956060525310) = box17606_10_gram10_run0 :=
  box17606_10_gram10_run0_eq

def box17606_10_gram10 : Tree 12 := .close 5 0x98539851956060525310
private theorem box17606_10_gram10_checked : box17606_10_gram10.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box17606_10_gram10_run (by decide +kernel)

def box17606_10_gram8 : Tree 12 := .split 14 0x85b1857282b1213032102130321095a4946021303210b15440512150 0 5 (95818242043254) box17606_10_gram9 box17606_10_gram10
private theorem box17606_10_gram8_checked : box17606_10_gram8.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box17606_10_gram8_run box17606_10_gram8_left_eq box17606_10_gram8_right_eq box17606_10_gram9_checked box17606_10_gram10_checked

def box17606_10_gram6 : Tree 12 := .split 4 0x4031605282b12150 1 5 (73411554828950) box17606_10_gram7 box17606_10_gram8
private theorem box17606_10_gram6_checked : box17606_10_gram6.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box17606_10_gram6_run box17606_10_gram6_left_eq box17606_10_gram6_right_eq box17606_10_gram7_checked box17606_10_gram8_checked

def box17606_10_gram2 : Tree 12 := .split 0 0x0 0 5 (73411554828950) box17606_10_gram3 box17606_10_gram6
private theorem box17606_10_gram2_checked : box17606_10_gram2.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box17606_10_gram2_run box17606_10_gram2_left_eq box17606_10_gram2_right_eq box17606_10_gram3_checked box17606_10_gram6_checked

private def box17606_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram1_right.bind (run row17606Orientation.signs 32 0x21502130321050212150213051203210b154b0544251405150212150213051203210502121502130512032105021215021305120321050212150213051203210502121502130512032105021213051203210213032102150))).map Grid.toRows)
private def box17606_10_gram11_run0 : Option (Grid 12) := box17606_10_gram11_run0Rows.map Grid.ofRows
private theorem box17606_10_gram11_run0_eq : (box17606_10_gram1_right.bind (run row17606Orientation.signs 32 0x21502130321050212150213051203210b154b0544251405150212150213051203210502121502130512032105021215021305120321050212150213051203210502121502130512032105021213051203210213032102150)) = box17606_10_gram11_run0 := by decide +kernel

private def box17606_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram11_run0.bind (run row17606Orientation.signs 12 0x21502130321050212150213051203210b154b05442514051))).map Grid.toRows)
private def box17606_10_gram11_run32 : Option (Grid 12) := box17606_10_gram11_run32Rows.map Grid.ofRows
private theorem box17606_10_gram11_run32_eq : (box17606_10_gram11_run0.bind (run row17606Orientation.signs 12 0x21502130321050212150213051203210b154b05442514051)) = box17606_10_gram11_run32 := by decide +kernel

private theorem box17606_10_gram11_run : box17606_10_gram1_right.bind (run row17606Orientation.signs 44 0x21502130321050212150213051203210b154b0544251405150212150213051203210502121502130512032105021215021305120321050212150213051203210502121502130512032105021213051203210213032102150) = box17606_10_gram11_run32 :=
  run_from_eq row17606Orientation.signs 32 12 0x21502130321050212150213051203210b154b0544251405150212150213051203210502121502130512032105021215021305120321050212150213051203210502121502130512032105021213051203210213032102150 box17606_10_gram11_run0_eq (box17606_10_gram11_run32_eq)

private def box17606_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram11_run32 0 0 0 5 (81740519966323) false).map Grid.toRows)
private def box17606_10_gram11_left : Option (Grid 12) := box17606_10_gram11_leftRows.map Grid.ofRows
private theorem box17606_10_gram11_left_eq : splitChild? row17606Orientation.signs box17606_10_gram11_run32 0 0 0 5 (81740519966323) false = box17606_10_gram11_left := by decide +kernel

private def box17606_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram11_run32 0 0 0 5 (81740519966323) true).map Grid.toRows)
private def box17606_10_gram11_right : Option (Grid 12) := box17606_10_gram11_rightRows.map Grid.ofRows
private theorem box17606_10_gram11_right_eq : splitChild? row17606Orientation.signs box17606_10_gram11_run32 0 0 0 5 (81740519966323) true = box17606_10_gram11_right := by decide +kernel

private def box17606_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram11_left.bind (run row17606Orientation.signs 16 0xb08380727052b34282b1b2514251b051b3214321502142502150213051203210))).map Grid.toRows)
private def box17606_10_gram12_run0 : Option (Grid 12) := box17606_10_gram12_run0Rows.map Grid.ofRows
private theorem box17606_10_gram12_run0_eq : (box17606_10_gram11_left.bind (run row17606Orientation.signs 16 0xb08380727052b34282b1b2514251b051b3214321502142502150213051203210)) = box17606_10_gram12_run0 := by decide +kernel

private theorem box17606_10_gram12_run : box17606_10_gram11_left.bind (run row17606Orientation.signs 16 0xb08380727052b34282b1b2514251b051b3214321502142502150213051203210) = box17606_10_gram12_run0 :=
  box17606_10_gram12_run0_eq

def box17606_10_gram12 : Tree 12 := .close 16 0xb08380727052b34282b1b2514251b051b3214321502142502150213051203210
private theorem box17606_10_gram12_checked : box17606_10_gram12.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box17606_10_gram12_run (by decide +kernel)

private def box17606_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram11_right.bind (run row17606Orientation.signs 21 0x43212130a395b154425382b1425153205120321021303210956095402130321060524051946021505310))).map Grid.toRows)
private def box17606_10_gram13_run0 : Option (Grid 12) := box17606_10_gram13_run0Rows.map Grid.ofRows
private theorem box17606_10_gram13_run0_eq : (box17606_10_gram11_right.bind (run row17606Orientation.signs 21 0x43212130a395b154425382b1425153205120321021303210956095402130321060524051946021505310)) = box17606_10_gram13_run0 := by decide +kernel

private theorem box17606_10_gram13_run : box17606_10_gram11_right.bind (run row17606Orientation.signs 21 0x43212130a395b154425382b1425153205120321021303210956095402130321060524051946021505310) = box17606_10_gram13_run0 :=
  box17606_10_gram13_run0_eq

private def box17606_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram13_run0 0 0 1 5 (142607068777954) false).map Grid.toRows)
private def box17606_10_gram13_left : Option (Grid 12) := box17606_10_gram13_leftRows.map Grid.ofRows
private theorem box17606_10_gram13_left_eq : splitChild? row17606Orientation.signs box17606_10_gram13_run0 0 0 1 5 (142607068777954) false = box17606_10_gram13_left := by decide +kernel

private def box17606_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram13_run0 0 0 1 5 (142607068777954) true).map Grid.toRows)
private def box17606_10_gram13_right : Option (Grid 12) := box17606_10_gram13_rightRows.map Grid.ofRows
private theorem box17606_10_gram13_right_eq : splitChild? row17606Orientation.signs box17606_10_gram13_run0 0 0 1 5 (142607068777954) true = box17606_10_gram13_right := by decide +kernel

private def box17606_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram13_left.bind (run row17606Orientation.signs 10 0x21b882a7a895b1549853a24385b1425185215310))).map Grid.toRows)
private def box17606_10_gram14_run0 : Option (Grid 12) := box17606_10_gram14_run0Rows.map Grid.ofRows
private theorem box17606_10_gram14_run0_eq : (box17606_10_gram13_left.bind (run row17606Orientation.signs 10 0x21b882a7a895b1549853a24385b1425185215310)) = box17606_10_gram14_run0 := by decide +kernel

private theorem box17606_10_gram14_run : box17606_10_gram13_left.bind (run row17606Orientation.signs 10 0x21b882a7a895b1549853a24385b1425185215310) = box17606_10_gram14_run0 :=
  box17606_10_gram14_run0_eq

def box17606_10_gram14 : Tree 12 := .close 10 0x21b882a7a895b1549853a24385b1425185215310
private theorem box17606_10_gram14_checked : box17606_10_gram14.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box17606_10_gram14_run (by decide +kernel)

private def box17606_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram13_right.bind (run row17606Orientation.signs 9 0x21b882a7a8959853a24385b1425185212150))).map Grid.toRows)
private def box17606_10_gram15_run0 : Option (Grid 12) := box17606_10_gram15_run0Rows.map Grid.ofRows
private theorem box17606_10_gram15_run0_eq : (box17606_10_gram13_right.bind (run row17606Orientation.signs 9 0x21b882a7a8959853a24385b1425185212150)) = box17606_10_gram15_run0 := by decide +kernel

private theorem box17606_10_gram15_run : box17606_10_gram13_right.bind (run row17606Orientation.signs 9 0x21b882a7a8959853a24385b1425185212150) = box17606_10_gram15_run0 :=
  box17606_10_gram15_run0_eq

def box17606_10_gram15 : Tree 12 := .close 9 0x21b882a7a8959853a24385b1425185212150
private theorem box17606_10_gram15_checked : box17606_10_gram15.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box17606_10_gram15_run (by decide +kernel)

def box17606_10_gram13 : Tree 12 := .split 21 0x43212130a395b154425382b1425153205120321021303210956095402130321060524051946021505310 1 5 (142607068777954) box17606_10_gram14 box17606_10_gram15
private theorem box17606_10_gram13_checked : box17606_10_gram13.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box17606_10_gram13_run box17606_10_gram13_left_eq box17606_10_gram13_right_eq box17606_10_gram14_checked box17606_10_gram15_checked

def box17606_10_gram11 : Tree 12 := .split 44 0x21502130321050212150213051203210b154b0544251405150212150213051203210502121502130512032105021215021305120321050212150213051203210502121502130512032105021213051203210213032102150 0 5 (81740519966323) box17606_10_gram12 box17606_10_gram13
private theorem box17606_10_gram11_checked : box17606_10_gram11.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box17606_10_gram11_run box17606_10_gram11_left_eq box17606_10_gram11_right_eq box17606_10_gram12_checked box17606_10_gram13_checked

def box17606_10_gram1 : Tree 12 := .split 0 0x0 1 5 (118224929257558) box17606_10_gram2 box17606_10_gram11
theorem box17606_10_gram1_checked : box17606_10_gram1.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box17606_10_gram1_run box17606_10_gram1_left_eq box17606_10_gram1_right_eq box17606_10_gram2_checked box17606_10_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
