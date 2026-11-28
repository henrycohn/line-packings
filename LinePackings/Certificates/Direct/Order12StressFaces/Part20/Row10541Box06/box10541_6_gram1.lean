module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box06.Bounds

/-! # Gram checks for row 10541 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10541_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram0_left.bind (run row10541Orientation.signs 6 0x403143104031438040314380))).map Grid.toRows)
private def box10541_6_gram1_run0 : Option (Grid 12) := box10541_6_gram1_run0Rows.map Grid.ofRows
private theorem box10541_6_gram1_run0_eq : (box10541_6_gram0_left.bind (run row10541Orientation.signs 6 0x403143104031438040314380)) = box10541_6_gram1_run0 := by decide +kernel

private theorem box10541_6_gram1_run : box10541_6_gram0_left.bind (run row10541Orientation.signs 6 0x403143104031438040314380) = box10541_6_gram1_run0 :=
  box10541_6_gram1_run0_eq

private def box10541_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram1_run0 0 0 4 6 (-113219021286511) false).map Grid.toRows)
private def box10541_6_gram1_left : Option (Grid 12) := box10541_6_gram1_leftRows.map Grid.ofRows
private theorem box10541_6_gram1_left_eq : splitChild? row10541Orientation.signs box10541_6_gram1_run0 0 0 4 6 (-113219021286511) false = box10541_6_gram1_left := by decide +kernel

private def box10541_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram1_run0 0 0 4 6 (-113219021286511) true).map Grid.toRows)
private def box10541_6_gram1_right : Option (Grid 12) := box10541_6_gram1_rightRows.map Grid.ofRows
private theorem box10541_6_gram1_right_eq : splitChild? row10541Orientation.signs box10541_6_gram1_run0 0 0 4 6 (-113219021286511) true = box10541_6_gram1_right := by decide +kernel

private theorem box10541_6_gram2_run : box10541_6_gram1_left.bind (run row10541Orientation.signs 0 0x0) = box10541_6_gram1_left :=
  run_from_zero row10541Orientation.signs 0 box10541_6_gram1_left

private def box10541_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram1_left 0 0 3 4 (92782523551194) false).map Grid.toRows)
private def box10541_6_gram2_left : Option (Grid 12) := box10541_6_gram2_leftRows.map Grid.ofRows
private theorem box10541_6_gram2_left_eq : splitChild? row10541Orientation.signs box10541_6_gram1_left 0 0 3 4 (92782523551194) false = box10541_6_gram2_left := by decide +kernel

private def box10541_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram1_left 0 0 3 4 (92782523551194) true).map Grid.toRows)
private def box10541_6_gram2_right : Option (Grid 12) := box10541_6_gram2_rightRows.map Grid.ofRows
private theorem box10541_6_gram2_right_eq : splitChild? row10541Orientation.signs box10541_6_gram1_left 0 0 3 4 (92782523551194) true = box10541_6_gram2_right := by decide +kernel

private def box10541_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram2_left.bind (run row10541Orientation.signs 12 0x438042104031438040314380403143808143934190414031))).map Grid.toRows)
private def box10541_6_gram3_run0 : Option (Grid 12) := box10541_6_gram3_run0Rows.map Grid.ofRows
private theorem box10541_6_gram3_run0_eq : (box10541_6_gram2_left.bind (run row10541Orientation.signs 12 0x438042104031438040314380403143808143934190414031)) = box10541_6_gram3_run0 := by decide +kernel

private theorem box10541_6_gram3_run : box10541_6_gram2_left.bind (run row10541Orientation.signs 12 0x438042104031438040314380403143808143934190414031) = box10541_6_gram3_run0 :=
  box10541_6_gram3_run0_eq

private def box10541_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram3_run0 0 0 3 6 (66641564686244) false).map Grid.toRows)
private def box10541_6_gram3_left : Option (Grid 12) := box10541_6_gram3_leftRows.map Grid.ofRows
private theorem box10541_6_gram3_left_eq : splitChild? row10541Orientation.signs box10541_6_gram3_run0 0 0 3 6 (66641564686244) false = box10541_6_gram3_left := by decide +kernel

private def box10541_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram3_run0 0 0 3 6 (66641564686244) true).map Grid.toRows)
private def box10541_6_gram3_right : Option (Grid 12) := box10541_6_gram3_rightRows.map Grid.ofRows
private theorem box10541_6_gram3_right_eq : splitChild? row10541Orientation.signs box10541_6_gram3_run0 0 0 3 6 (66641564686244) true = box10541_6_gram3_right := by decide +kernel

private def box10541_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram3_left.bind (run row10541Orientation.signs 2 0x61736032))).map Grid.toRows)
private def box10541_6_gram4_run0 : Option (Grid 12) := box10541_6_gram4_run0Rows.map Grid.ofRows
private theorem box10541_6_gram4_run0_eq : (box10541_6_gram3_left.bind (run row10541Orientation.signs 2 0x61736032)) = box10541_6_gram4_run0 := by decide +kernel

private theorem box10541_6_gram4_run : box10541_6_gram3_left.bind (run row10541Orientation.signs 2 0x61736032) = box10541_6_gram4_run0 :=
  box10541_6_gram4_run0_eq

private def box10541_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram4_run0 0 0 4 6 (-159796477886777) false).map Grid.toRows)
private def box10541_6_gram4_left : Option (Grid 12) := box10541_6_gram4_leftRows.map Grid.ofRows
private theorem box10541_6_gram4_left_eq : splitChild? row10541Orientation.signs box10541_6_gram4_run0 0 0 4 6 (-159796477886777) false = box10541_6_gram4_left := by decide +kernel

private def box10541_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram4_run0 0 0 4 6 (-159796477886777) true).map Grid.toRows)
private def box10541_6_gram4_right : Option (Grid 12) := box10541_6_gram4_rightRows.map Grid.ofRows
private theorem box10541_6_gram4_right_eq : splitChild? row10541Orientation.signs box10541_6_gram4_run0 0 0 4 6 (-159796477886777) true = box10541_6_gram4_right := by decide +kernel

private def box10541_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram4_left.bind (run row10541Orientation.signs 4 0x869498a4a964a694))).map Grid.toRows)
private def box10541_6_gram5_run0 : Option (Grid 12) := box10541_6_gram5_run0Rows.map Grid.ofRows
private theorem box10541_6_gram5_run0_eq : (box10541_6_gram4_left.bind (run row10541Orientation.signs 4 0x869498a4a964a694)) = box10541_6_gram5_run0 := by decide +kernel

private theorem box10541_6_gram5_run : box10541_6_gram4_left.bind (run row10541Orientation.signs 4 0x869498a4a964a694) = box10541_6_gram5_run0 :=
  box10541_6_gram5_run0_eq

private def box10541_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram5_run0 0 0 3 6 (43352836386111) false).map Grid.toRows)
private def box10541_6_gram5_left : Option (Grid 12) := box10541_6_gram5_leftRows.map Grid.ofRows
private theorem box10541_6_gram5_left_eq : splitChild? row10541Orientation.signs box10541_6_gram5_run0 0 0 3 6 (43352836386111) false = box10541_6_gram5_left := by decide +kernel

private def box10541_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram5_run0 0 0 3 6 (43352836386111) true).map Grid.toRows)
private def box10541_6_gram5_right : Option (Grid 12) := box10541_6_gram5_rightRows.map Grid.ofRows
private theorem box10541_6_gram5_right_eq : splitChild? row10541Orientation.signs box10541_6_gram5_run0 0 0 3 6 (43352836386111) true = box10541_6_gram5_right := by decide +kernel

private def box10541_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram5_left.bind (run row10541Orientation.signs 25 0x81646183816386418631613061838143604360314031613043969376869497646031743098a4a9646183a673867370636043))).map Grid.toRows)
private def box10541_6_gram6_run0 : Option (Grid 12) := box10541_6_gram6_run0Rows.map Grid.ofRows
private theorem box10541_6_gram6_run0_eq : (box10541_6_gram5_left.bind (run row10541Orientation.signs 25 0x81646183816386418631613061838143604360314031613043969376869497646031743098a4a9646183a673867370636043)) = box10541_6_gram6_run0 := by decide +kernel

private theorem box10541_6_gram6_run : box10541_6_gram5_left.bind (run row10541Orientation.signs 25 0x81646183816386418631613061838143604360314031613043969376869497646031743098a4a9646183a673867370636043) = box10541_6_gram6_run0 :=
  box10541_6_gram6_run0_eq

def box10541_6_gram6 : Tree 12 := .close 25 0x81646183816386418631613061838143604360314031613043969376869497646031743098a4a9646183a673867370636043
private theorem box10541_6_gram6_checked : box10541_6_gram6.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box10541_6_gram6_run (by decide +kernel)

private def box10541_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram5_right.bind (run row10541Orientation.signs 5 0x74306183867370636043))).map Grid.toRows)
private def box10541_6_gram7_run0 : Option (Grid 12) := box10541_6_gram7_run0Rows.map Grid.ofRows
private theorem box10541_6_gram7_run0_eq : (box10541_6_gram5_right.bind (run row10541Orientation.signs 5 0x74306183867370636043)) = box10541_6_gram7_run0 := by decide +kernel

private theorem box10541_6_gram7_run : box10541_6_gram5_right.bind (run row10541Orientation.signs 5 0x74306183867370636043) = box10541_6_gram7_run0 :=
  box10541_6_gram7_run0_eq

private def box10541_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram7_run0 0 0 4 6 (-183085206186910) false).map Grid.toRows)
private def box10541_6_gram7_left : Option (Grid 12) := box10541_6_gram7_leftRows.map Grid.ofRows
private theorem box10541_6_gram7_left_eq : splitChild? row10541Orientation.signs box10541_6_gram7_run0 0 0 4 6 (-183085206186910) false = box10541_6_gram7_left := by decide +kernel

private def box10541_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram7_run0 0 0 4 6 (-183085206186910) true).map Grid.toRows)
private def box10541_6_gram7_right : Option (Grid 12) := box10541_6_gram7_rightRows.map Grid.ofRows
private theorem box10541_6_gram7_right_eq : splitChild? row10541Orientation.signs box10541_6_gram7_run0 0 0 4 6 (-183085206186910) true = box10541_6_gram7_right := by decide +kernel

private def box10541_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram7_left.bind (run row10541Orientation.signs 12 0x8163814361434396937661a48694a194a96497647496a694))).map Grid.toRows)
private def box10541_6_gram8_run0 : Option (Grid 12) := box10541_6_gram8_run0Rows.map Grid.ofRows
private theorem box10541_6_gram8_run0_eq : (box10541_6_gram7_left.bind (run row10541Orientation.signs 12 0x8163814361434396937661a48694a194a96497647496a694)) = box10541_6_gram8_run0 := by decide +kernel

private theorem box10541_6_gram8_run : box10541_6_gram7_left.bind (run row10541Orientation.signs 12 0x8163814361434396937661a48694a194a96497647496a694) = box10541_6_gram8_run0 :=
  box10541_6_gram8_run0_eq

def box10541_6_gram8 : Tree 12 := .close 12 0x8163814361434396937661a48694a194a96497647496a694
private theorem box10541_6_gram8_checked : box10541_6_gram8.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box10541_6_gram8_run (by decide +kernel)

private def box10541_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram7_right.bind (run row10541Orientation.signs 8 0x614363414396937661a4a194a9649764))).map Grid.toRows)
private def box10541_6_gram9_run0 : Option (Grid 12) := box10541_6_gram9_run0Rows.map Grid.ofRows
private theorem box10541_6_gram9_run0_eq : (box10541_6_gram7_right.bind (run row10541Orientation.signs 8 0x614363414396937661a4a194a9649764)) = box10541_6_gram9_run0 := by decide +kernel

private theorem box10541_6_gram9_run : box10541_6_gram7_right.bind (run row10541Orientation.signs 8 0x614363414396937661a4a194a9649764) = box10541_6_gram9_run0 :=
  box10541_6_gram9_run0_eq

def box10541_6_gram9 : Tree 12 := .close 8 0x614363414396937661a4a194a9649764
private theorem box10541_6_gram9_checked : box10541_6_gram9.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box10541_6_gram9_run (by decide +kernel)

def box10541_6_gram7 : Tree 12 := .split 5 0x74306183867370636043 4 6 (-183085206186910) box10541_6_gram8 box10541_6_gram9
private theorem box10541_6_gram7_checked : box10541_6_gram7.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box10541_6_gram7_run box10541_6_gram7_left_eq box10541_6_gram7_right_eq box10541_6_gram8_checked box10541_6_gram9_checked

def box10541_6_gram5 : Tree 12 := .split 4 0x869498a4a964a694 3 6 (43352836386111) box10541_6_gram6 box10541_6_gram7
private theorem box10541_6_gram5_checked : box10541_6_gram5.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box10541_6_gram5_run box10541_6_gram5_left_eq box10541_6_gram5_right_eq box10541_6_gram6_checked box10541_6_gram7_checked

private def box10541_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram4_right.bind (run row10541Orientation.signs 32 0x926393629271213072a872632143823142313240214021304210426332402130421032402130421032102140823021304263324042104263324021304276976472633260743070636043))).map Grid.toRows)
private def box10541_6_gram10_run0 : Option (Grid 12) := box10541_6_gram10_run0Rows.map Grid.ofRows
private theorem box10541_6_gram10_run0_eq : (box10541_6_gram4_right.bind (run row10541Orientation.signs 32 0x926393629271213072a872632143823142313240214021304210426332402130421032402130421032102140823021304263324042104263324021304276976472633260743070636043)) = box10541_6_gram10_run0 := by decide +kernel

private def box10541_6_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram10_run0.bind (run row10541Orientation.signs 5 0x926393629271213072a8))).map Grid.toRows)
private def box10541_6_gram10_run32 : Option (Grid 12) := box10541_6_gram10_run32Rows.map Grid.ofRows
private theorem box10541_6_gram10_run32_eq : (box10541_6_gram10_run0.bind (run row10541Orientation.signs 5 0x926393629271213072a8)) = box10541_6_gram10_run32 := by decide +kernel

private theorem box10541_6_gram10_run : box10541_6_gram4_right.bind (run row10541Orientation.signs 37 0x926393629271213072a872632143823142313240214021304210426332402130421032402130421032102140823021304263324042104263324021304276976472633260743070636043) = box10541_6_gram10_run32 :=
  run_from_eq row10541Orientation.signs 32 5 0x926393629271213072a872632143823142313240214021304210426332402130421032402130421032102140823021304263324042104263324021304276976472633260743070636043 box10541_6_gram10_run0_eq (box10541_6_gram10_run32_eq)

def box10541_6_gram10 : Tree 12 := .close 37 0x926393629271213072a872632143823142313240214021304210426332402130421032402130421032102140823021304263324042104263324021304276976472633260743070636043
private theorem box10541_6_gram10_checked : box10541_6_gram10.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box10541_6_gram10_run (by decide +kernel)

def box10541_6_gram4 : Tree 12 := .split 2 0x61736032 4 6 (-159796477886777) box10541_6_gram5 box10541_6_gram10
private theorem box10541_6_gram4_checked : box10541_6_gram4.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box10541_6_gram4_run box10541_6_gram4_left_eq box10541_6_gram4_right_eq box10541_6_gram5_checked box10541_6_gram10_checked

private theorem box10541_6_gram11_run : box10541_6_gram3_right.bind (run row10541Orientation.signs 0 0x0) = box10541_6_gram3_right :=
  run_from_zero row10541Orientation.signs 0 box10541_6_gram3_right

private def box10541_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram3_right 0 0 4 6 (-159796477886777) false).map Grid.toRows)
private def box10541_6_gram11_left : Option (Grid 12) := box10541_6_gram11_leftRows.map Grid.ofRows
private theorem box10541_6_gram11_left_eq : splitChild? row10541Orientation.signs box10541_6_gram3_right 0 0 4 6 (-159796477886777) false = box10541_6_gram11_left := by decide +kernel

private def box10541_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram3_right 0 0 4 6 (-159796477886777) true).map Grid.toRows)
private def box10541_6_gram11_right : Option (Grid 12) := box10541_6_gram11_rightRows.map Grid.ofRows
private theorem box10541_6_gram11_right_eq : splitChild? row10541Orientation.signs box10541_6_gram3_right 0 0 4 6 (-159796477886777) true = box10541_6_gram11_right := by decide +kernel

private def box10541_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram11_left.bind (run row10541Orientation.signs 2 0x7496a694))).map Grid.toRows)
private def box10541_6_gram12_run0 : Option (Grid 12) := box10541_6_gram12_run0Rows.map Grid.ofRows
private theorem box10541_6_gram12_run0_eq : (box10541_6_gram11_left.bind (run row10541Orientation.signs 2 0x7496a694)) = box10541_6_gram12_run0 := by decide +kernel

private theorem box10541_6_gram12_run : box10541_6_gram11_left.bind (run row10541Orientation.signs 2 0x7496a694) = box10541_6_gram12_run0 :=
  box10541_6_gram12_run0_eq

private def box10541_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram12_run0 0 0 3 6 (89930292986377) false).map Grid.toRows)
private def box10541_6_gram12_left : Option (Grid 12) := box10541_6_gram12_leftRows.map Grid.ofRows
private theorem box10541_6_gram12_left_eq : splitChild? row10541Orientation.signs box10541_6_gram12_run0 0 0 3 6 (89930292986377) false = box10541_6_gram12_left := by decide +kernel

private def box10541_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram12_run0 0 0 3 6 (89930292986377) true).map Grid.toRows)
private def box10541_6_gram12_right : Option (Grid 12) := box10541_6_gram12_rightRows.map Grid.ofRows
private theorem box10541_6_gram12_right_eq : splitChild? row10541Orientation.signs box10541_6_gram12_run0 0 0 3 6 (89930292986377) true = box10541_6_gram12_right := by decide +kernel

private def box10541_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram12_left.bind (run row10541Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box10541_6_gram13_run0 : Option (Grid 12) := box10541_6_gram13_run0Rows.map Grid.ofRows
private theorem box10541_6_gram13_run0_eq : (box10541_6_gram12_left.bind (run row10541Orientation.signs 2 0x86737263)) = box10541_6_gram13_run0 := by decide +kernel

private theorem box10541_6_gram13_run : box10541_6_gram12_left.bind (run row10541Orientation.signs 2 0x86737263) = box10541_6_gram13_run0 :=
  box10541_6_gram13_run0_eq

private def box10541_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram13_run0 0 0 4 6 (-183085206186910) false).map Grid.toRows)
private def box10541_6_gram13_left : Option (Grid 12) := box10541_6_gram13_leftRows.map Grid.ofRows
private theorem box10541_6_gram13_left_eq : splitChild? row10541Orientation.signs box10541_6_gram13_run0 0 0 4 6 (-183085206186910) false = box10541_6_gram13_left := by decide +kernel

private def box10541_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram13_run0 0 0 4 6 (-183085206186910) true).map Grid.toRows)
private def box10541_6_gram13_right : Option (Grid 12) := box10541_6_gram13_rightRows.map Grid.ofRows
private theorem box10541_6_gram13_right_eq : splitChild? row10541Orientation.signs box10541_6_gram13_run0 0 0 4 6 (-183085206186910) true = box10541_6_gram13_right := by decide +kernel

private def box10541_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram13_left.bind (run row10541Orientation.signs 23 0x629392639362923132402130321042962196937661839271976161a48694a194a9649764749698a4a6946194a964))).map Grid.toRows)
private def box10541_6_gram14_run0 : Option (Grid 12) := box10541_6_gram14_run0Rows.map Grid.ofRows
private theorem box10541_6_gram14_run0_eq : (box10541_6_gram13_left.bind (run row10541Orientation.signs 23 0x629392639362923132402130321042962196937661839271976161a48694a194a9649764749698a4a6946194a964)) = box10541_6_gram14_run0 := by decide +kernel

private theorem box10541_6_gram14_run : box10541_6_gram13_left.bind (run row10541Orientation.signs 23 0x629392639362923132402130321042962196937661839271976161a48694a194a9649764749698a4a6946194a964) = box10541_6_gram14_run0 :=
  box10541_6_gram14_run0_eq

def box10541_6_gram14 : Tree 12 := .close 23 0x629392639362923132402130321042962196937661839271976161a48694a194a9649764749698a4a6946194a964
private theorem box10541_6_gram14_checked : box10541_6_gram14.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box10541_6_gram14_run (by decide +kernel)

private def box10541_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram13_right.bind (run row10541Orientation.signs 23 0x1093936290629271976160313240213042966183927186949764726332607430613098a461a4a694a194a9646043))).map Grid.toRows)
private def box10541_6_gram15_run0 : Option (Grid 12) := box10541_6_gram15_run0Rows.map Grid.ofRows
private theorem box10541_6_gram15_run0_eq : (box10541_6_gram13_right.bind (run row10541Orientation.signs 23 0x1093936290629271976160313240213042966183927186949764726332607430613098a461a4a694a194a9646043)) = box10541_6_gram15_run0 := by decide +kernel

private theorem box10541_6_gram15_run : box10541_6_gram13_right.bind (run row10541Orientation.signs 23 0x1093936290629271976160313240213042966183927186949764726332607430613098a461a4a694a194a9646043) = box10541_6_gram15_run0 :=
  box10541_6_gram15_run0_eq

def box10541_6_gram15 : Tree 12 := .close 23 0x1093936290629271976160313240213042966183927186949764726332607430613098a461a4a694a194a9646043
private theorem box10541_6_gram15_checked : box10541_6_gram15.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box10541_6_gram15_run (by decide +kernel)

def box10541_6_gram13 : Tree 12 := .split 2 0x86737263 4 6 (-183085206186910) box10541_6_gram14 box10541_6_gram15
private theorem box10541_6_gram13_checked : box10541_6_gram13.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box10541_6_gram13_run box10541_6_gram13_left_eq box10541_6_gram13_right_eq box10541_6_gram14_checked box10541_6_gram15_checked

private def box10541_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram12_right.bind (run row10541Orientation.signs 2 0x74307263))).map Grid.toRows)
private def box10541_6_gram16_run0 : Option (Grid 12) := box10541_6_gram16_run0Rows.map Grid.ofRows
private theorem box10541_6_gram16_run0_eq : (box10541_6_gram12_right.bind (run row10541Orientation.signs 2 0x74307263)) = box10541_6_gram16_run0 := by decide +kernel

private theorem box10541_6_gram16_run : box10541_6_gram12_right.bind (run row10541Orientation.signs 2 0x74307263) = box10541_6_gram16_run0 :=
  box10541_6_gram16_run0_eq

private def box10541_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram16_run0 0 0 4 6 (-183085206186910) false).map Grid.toRows)
private def box10541_6_gram16_left : Option (Grid 12) := box10541_6_gram16_leftRows.map Grid.ofRows
private theorem box10541_6_gram16_left_eq : splitChild? row10541Orientation.signs box10541_6_gram16_run0 0 0 4 6 (-183085206186910) false = box10541_6_gram16_left := by decide +kernel

private def box10541_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram16_run0 0 0 4 6 (-183085206186910) true).map Grid.toRows)
private def box10541_6_gram16_right : Option (Grid 12) := box10541_6_gram16_rightRows.map Grid.ofRows
private theorem box10541_6_gram16_right_eq : splitChild? row10541Orientation.signs box10541_6_gram16_run0 0 0 4 6 (-183085206186910) true = box10541_6_gram16_right := by decide +kernel

private def box10541_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram16_left.bind (run row10541Orientation.signs 22 0x9130931093629062603292713240213032104296219690849271976198a461a4a194a96497647496a6946194))).map Grid.toRows)
private def box10541_6_gram17_run0 : Option (Grid 12) := box10541_6_gram17_run0Rows.map Grid.ofRows
private theorem box10541_6_gram17_run0_eq : (box10541_6_gram16_left.bind (run row10541Orientation.signs 22 0x9130931093629062603292713240213032104296219690849271976198a461a4a194a96497647496a6946194)) = box10541_6_gram17_run0 := by decide +kernel

private theorem box10541_6_gram17_run : box10541_6_gram16_left.bind (run row10541Orientation.signs 22 0x9130931093629062603292713240213032104296219690849271976198a461a4a194a96497647496a6946194) = box10541_6_gram17_run0 :=
  box10541_6_gram17_run0_eq

def box10541_6_gram17 : Tree 12 := .close 22 0x9130931093629062603292713240213032104296219690849271976198a461a4a194a96497647496a6946194
private theorem box10541_6_gram17_checked : box10541_6_gram17.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box10541_6_gram17_run (by decide +kernel)

private def box10541_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram16_right.bind (run row10541Orientation.signs 15 0x913093109084906292719831213072636043936260323240429692719764))).map Grid.toRows)
private def box10541_6_gram18_run0 : Option (Grid 12) := box10541_6_gram18_run0Rows.map Grid.ofRows
private theorem box10541_6_gram18_run0_eq : (box10541_6_gram16_right.bind (run row10541Orientation.signs 15 0x913093109084906292719831213072636043936260323240429692719764)) = box10541_6_gram18_run0 := by decide +kernel

private theorem box10541_6_gram18_run : box10541_6_gram16_right.bind (run row10541Orientation.signs 15 0x913093109084906292719831213072636043936260323240429692719764) = box10541_6_gram18_run0 :=
  box10541_6_gram18_run0_eq

def box10541_6_gram18 : Tree 12 := .close 15 0x913093109084906292719831213072636043936260323240429692719764
private theorem box10541_6_gram18_checked : box10541_6_gram18.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box10541_6_gram18_run (by decide +kernel)

def box10541_6_gram16 : Tree 12 := .split 2 0x74307263 4 6 (-183085206186910) box10541_6_gram17 box10541_6_gram18
private theorem box10541_6_gram16_checked : box10541_6_gram16.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box10541_6_gram16_run box10541_6_gram16_left_eq box10541_6_gram16_right_eq box10541_6_gram17_checked box10541_6_gram18_checked

def box10541_6_gram12 : Tree 12 := .split 2 0x7496a694 3 6 (89930292986377) box10541_6_gram13 box10541_6_gram16
private theorem box10541_6_gram12_checked : box10541_6_gram12.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram11_left = true :=
  Tree.checkToFrom_split_eq box10541_6_gram12_run box10541_6_gram12_left_eq box10541_6_gram12_right_eq box10541_6_gram13_checked box10541_6_gram16_checked

private theorem box10541_6_gram19_run : box10541_6_gram11_right.bind (run row10541Orientation.signs 0 0x0) = box10541_6_gram11_right :=
  run_from_zero row10541Orientation.signs 0 box10541_6_gram11_right

private def box10541_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram11_right 0 0 3 6 (89930292986377) false).map Grid.toRows)
private def box10541_6_gram19_left : Option (Grid 12) := box10541_6_gram19_leftRows.map Grid.ofRows
private theorem box10541_6_gram19_left_eq : splitChild? row10541Orientation.signs box10541_6_gram11_right 0 0 3 6 (89930292986377) false = box10541_6_gram19_left := by decide +kernel

private def box10541_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram11_right 0 0 3 6 (89930292986377) true).map Grid.toRows)
private def box10541_6_gram19_right : Option (Grid 12) := box10541_6_gram19_rightRows.map Grid.ofRows
private theorem box10541_6_gram19_right_eq : splitChild? row10541Orientation.signs box10541_6_gram11_right 0 0 3 6 (89930292986377) true = box10541_6_gram19_right := by decide +kernel

private def box10541_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram19_left.bind (run row10541Orientation.signs 12 0x649393629231936292712130976472633260743070636043))).map Grid.toRows)
private def box10541_6_gram20_run0 : Option (Grid 12) := box10541_6_gram20_run0Rows.map Grid.ofRows
private theorem box10541_6_gram20_run0_eq : (box10541_6_gram19_left.bind (run row10541Orientation.signs 12 0x649393629231936292712130976472633260743070636043)) = box10541_6_gram20_run0 := by decide +kernel

private theorem box10541_6_gram20_run : box10541_6_gram19_left.bind (run row10541Orientation.signs 12 0x649393629231936292712130976472633260743070636043) = box10541_6_gram20_run0 :=
  box10541_6_gram20_run0_eq

def box10541_6_gram20 : Tree 12 := .close 12 0x649393629231936292712130976472633260743070636043
private theorem box10541_6_gram20_checked : box10541_6_gram20.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box10541_6_gram20_run (by decide +kernel)

private def box10541_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram19_right.bind (run row10541Orientation.signs 26 0x90629231903132402130931090844263936290629831324042104296219693629271213097647263326074306130604360737463))).map Grid.toRows)
private def box10541_6_gram21_run0 : Option (Grid 12) := box10541_6_gram21_run0Rows.map Grid.ofRows
private theorem box10541_6_gram21_run0_eq : (box10541_6_gram19_right.bind (run row10541Orientation.signs 26 0x90629231903132402130931090844263936290629831324042104296219693629271213097647263326074306130604360737463)) = box10541_6_gram21_run0 := by decide +kernel

private theorem box10541_6_gram21_run : box10541_6_gram19_right.bind (run row10541Orientation.signs 26 0x90629231903132402130931090844263936290629831324042104296219693629271213097647263326074306130604360737463) = box10541_6_gram21_run0 :=
  box10541_6_gram21_run0_eq

def box10541_6_gram21 : Tree 12 := .close 26 0x90629231903132402130931090844263936290629831324042104296219693629271213097647263326074306130604360737463
private theorem box10541_6_gram21_checked : box10541_6_gram21.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box10541_6_gram21_run (by decide +kernel)

def box10541_6_gram19 : Tree 12 := .split 0 0x0 3 6 (89930292986377) box10541_6_gram20 box10541_6_gram21
private theorem box10541_6_gram19_checked : box10541_6_gram19.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box10541_6_gram19_run box10541_6_gram19_left_eq box10541_6_gram19_right_eq box10541_6_gram20_checked box10541_6_gram21_checked

def box10541_6_gram11 : Tree 12 := .split 0 0x0 4 6 (-159796477886777) box10541_6_gram12 box10541_6_gram19
private theorem box10541_6_gram11_checked : box10541_6_gram11.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box10541_6_gram11_run box10541_6_gram11_left_eq box10541_6_gram11_right_eq box10541_6_gram12_checked box10541_6_gram19_checked

def box10541_6_gram3 : Tree 12 := .split 12 0x438042104031438040314380403143808143934190414031 3 6 (66641564686244) box10541_6_gram4 box10541_6_gram11
private theorem box10541_6_gram3_checked : box10541_6_gram3.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box10541_6_gram3_run box10541_6_gram3_left_eq box10541_6_gram3_right_eq box10541_6_gram4_checked box10541_6_gram11_checked

private def box10541_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram2_right.bind (run row10541Orientation.signs 13 0x4031431040314310403143104031431040314310403143104031))).map Grid.toRows)
private def box10541_6_gram22_run0 : Option (Grid 12) := box10541_6_gram22_run0Rows.map Grid.ofRows
private theorem box10541_6_gram22_run0_eq : (box10541_6_gram2_right.bind (run row10541Orientation.signs 13 0x4031431040314310403143104031431040314310403143104031)) = box10541_6_gram22_run0 := by decide +kernel

private theorem box10541_6_gram22_run : box10541_6_gram2_right.bind (run row10541Orientation.signs 13 0x4031431040314310403143104031431040314310403143104031) = box10541_6_gram22_run0 :=
  box10541_6_gram22_run0_eq

private def box10541_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram22_run0 0 0 3 6 (66641564686244) false).map Grid.toRows)
private def box10541_6_gram22_left : Option (Grid 12) := box10541_6_gram22_leftRows.map Grid.ofRows
private theorem box10541_6_gram22_left_eq : splitChild? row10541Orientation.signs box10541_6_gram22_run0 0 0 3 6 (66641564686244) false = box10541_6_gram22_left := by decide +kernel

private def box10541_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram22_run0 0 0 3 6 (66641564686244) true).map Grid.toRows)
private def box10541_6_gram22_right : Option (Grid 12) := box10541_6_gram22_rightRows.map Grid.ofRows
private theorem box10541_6_gram22_right_eq : splitChild? row10541Orientation.signs box10541_6_gram22_run0 0 0 3 6 (66641564686244) true = box10541_6_gram22_right := by decide +kernel

private def box10541_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram22_left.bind (run row10541Orientation.signs 5 0x867361738143a0439041))).map Grid.toRows)
private def box10541_6_gram23_run0 : Option (Grid 12) := box10541_6_gram23_run0Rows.map Grid.ofRows
private theorem box10541_6_gram23_run0_eq : (box10541_6_gram22_left.bind (run row10541Orientation.signs 5 0x867361738143a0439041)) = box10541_6_gram23_run0 := by decide +kernel

private theorem box10541_6_gram23_run : box10541_6_gram22_left.bind (run row10541Orientation.signs 5 0x867361738143a0439041) = box10541_6_gram23_run0 :=
  box10541_6_gram23_run0_eq

private def box10541_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram23_run0 0 0 4 6 (-159796477886777) false).map Grid.toRows)
private def box10541_6_gram23_left : Option (Grid 12) := box10541_6_gram23_leftRows.map Grid.ofRows
private theorem box10541_6_gram23_left_eq : splitChild? row10541Orientation.signs box10541_6_gram23_run0 0 0 4 6 (-159796477886777) false = box10541_6_gram23_left := by decide +kernel

private def box10541_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram23_run0 0 0 4 6 (-159796477886777) true).map Grid.toRows)
private def box10541_6_gram23_right : Option (Grid 12) := box10541_6_gram23_rightRows.map Grid.ofRows
private theorem box10541_6_gram23_right_eq : splitChild? row10541Orientation.signs box10541_6_gram23_run0 0 0 4 6 (-159796477886777) true = box10541_6_gram23_right := by decide +kernel

private def box10541_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram23_left.bind (run row10541Orientation.signs 20 0x906292719761603191846184908461839861863161406183604360a88694a04198a4a194a964a694))).map Grid.toRows)
private def box10541_6_gram24_run0 : Option (Grid 12) := box10541_6_gram24_run0Rows.map Grid.ofRows
private theorem box10541_6_gram24_run0_eq : (box10541_6_gram23_left.bind (run row10541Orientation.signs 20 0x906292719761603191846184908461839861863161406183604360a88694a04198a4a194a964a694)) = box10541_6_gram24_run0 := by decide +kernel

private theorem box10541_6_gram24_run : box10541_6_gram23_left.bind (run row10541Orientation.signs 20 0x906292719761603191846184908461839861863161406183604360a88694a04198a4a194a964a694) = box10541_6_gram24_run0 :=
  box10541_6_gram24_run0_eq

def box10541_6_gram24 : Tree 12 := .close 20 0x906292719761603191846184908461839861863161406183604360a88694a04198a4a194a964a694
private theorem box10541_6_gram24_checked : box10541_6_gram24.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box10541_6_gram24_run (by decide +kernel)

private def box10541_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram23_right.bind (run row10541Orientation.signs 10 0x9062603292719761634164317260614070636043))).map Grid.toRows)
private def box10541_6_gram25_run0 : Option (Grid 12) := box10541_6_gram25_run0Rows.map Grid.ofRows
private theorem box10541_6_gram25_run0_eq : (box10541_6_gram23_right.bind (run row10541Orientation.signs 10 0x9062603292719761634164317260614070636043)) = box10541_6_gram25_run0 := by decide +kernel

private theorem box10541_6_gram25_run : box10541_6_gram23_right.bind (run row10541Orientation.signs 10 0x9062603292719761634164317260614070636043) = box10541_6_gram25_run0 :=
  box10541_6_gram25_run0_eq

def box10541_6_gram25 : Tree 12 := .close 10 0x9062603292719761634164317260614070636043
private theorem box10541_6_gram25_checked : box10541_6_gram25.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram23_right = true :=
  Tree.checkToFrom_close_eq box10541_6_gram25_run (by decide +kernel)

def box10541_6_gram23 : Tree 12 := .split 5 0x867361738143a0439041 4 6 (-159796477886777) box10541_6_gram24 box10541_6_gram25
private theorem box10541_6_gram23_checked : box10541_6_gram23.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box10541_6_gram23_run box10541_6_gram23_left_eq box10541_6_gram23_right_eq box10541_6_gram24_checked box10541_6_gram25_checked

private def box10541_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram22_right.bind (run row10541Orientation.signs 11 0x60737083814380439041743043104031431040314310))).map Grid.toRows)
private def box10541_6_gram26_run0 : Option (Grid 12) := box10541_6_gram26_run0Rows.map Grid.ofRows
private theorem box10541_6_gram26_run0_eq : (box10541_6_gram22_right.bind (run row10541Orientation.signs 11 0x60737083814380439041743043104031431040314310)) = box10541_6_gram26_run0 := by decide +kernel

private theorem box10541_6_gram26_run : box10541_6_gram22_right.bind (run row10541Orientation.signs 11 0x60737083814380439041743043104031431040314310) = box10541_6_gram26_run0 :=
  box10541_6_gram26_run0_eq

private def box10541_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram26_run0 0 0 4 6 (-159796477886777) false).map Grid.toRows)
private def box10541_6_gram26_left : Option (Grid 12) := box10541_6_gram26_leftRows.map Grid.ofRows
private theorem box10541_6_gram26_left_eq : splitChild? row10541Orientation.signs box10541_6_gram26_run0 0 0 4 6 (-159796477886777) false = box10541_6_gram26_left := by decide +kernel

private def box10541_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram26_run0 0 0 4 6 (-159796477886777) true).map Grid.toRows)
private def box10541_6_gram26_right : Option (Grid 12) := box10541_6_gram26_rightRows.map Grid.ofRows
private theorem box10541_6_gram26_right_eq : splitChild? row10541Orientation.signs box10541_6_gram26_run0 0 0 4 6 (-159796477886777) true = box10541_6_gram26_right := by decide +kernel

private def box10541_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram26_left.bind (run row10541Orientation.signs 5 0x938498a4a9647496a694))).map Grid.toRows)
private def box10541_6_gram27_run0 : Option (Grid 12) := box10541_6_gram27_run0Rows.map Grid.ofRows
private theorem box10541_6_gram27_run0_eq : (box10541_6_gram26_left.bind (run row10541Orientation.signs 5 0x938498a4a9647496a694)) = box10541_6_gram27_run0 := by decide +kernel

private theorem box10541_6_gram27_run : box10541_6_gram26_left.bind (run row10541Orientation.signs 5 0x938498a4a9647496a694) = box10541_6_gram27_run0 :=
  box10541_6_gram27_run0_eq

private def box10541_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram27_run0 0 0 3 6 (89930292986377) false).map Grid.toRows)
private def box10541_6_gram27_left : Option (Grid 12) := box10541_6_gram27_leftRows.map Grid.ofRows
private theorem box10541_6_gram27_left_eq : splitChild? row10541Orientation.signs box10541_6_gram27_run0 0 0 3 6 (89930292986377) false = box10541_6_gram27_left := by decide +kernel

private def box10541_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram27_run0 0 0 3 6 (89930292986377) true).map Grid.toRows)
private def box10541_6_gram27_right : Option (Grid 12) := box10541_6_gram27_rightRows.map Grid.ofRows
private theorem box10541_6_gram27_right_eq : splitChild? row10541Orientation.signs box10541_6_gram27_run0 0 0 3 6 (89930292986377) true = box10541_6_gram27_right := by decide +kernel

private def box10541_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram27_left.bind (run row10541Orientation.signs 1 0x7263))).map Grid.toRows)
private def box10541_6_gram28_run0 : Option (Grid 12) := box10541_6_gram28_run0Rows.map Grid.ofRows
private theorem box10541_6_gram28_run0_eq : (box10541_6_gram27_left.bind (run row10541Orientation.signs 1 0x7263)) = box10541_6_gram28_run0 := by decide +kernel

private theorem box10541_6_gram28_run : box10541_6_gram27_left.bind (run row10541Orientation.signs 1 0x7263) = box10541_6_gram28_run0 :=
  box10541_6_gram28_run0_eq

private def box10541_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram28_run0 0 0 4 6 (-183085206186910) false).map Grid.toRows)
private def box10541_6_gram28_left : Option (Grid 12) := box10541_6_gram28_leftRows.map Grid.ofRows
private theorem box10541_6_gram28_left_eq : splitChild? row10541Orientation.signs box10541_6_gram28_run0 0 0 4 6 (-183085206186910) false = box10541_6_gram28_left := by decide +kernel

private def box10541_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram28_run0 0 0 4 6 (-183085206186910) true).map Grid.toRows)
private def box10541_6_gram28_right : Option (Grid 12) := box10541_6_gram28_rightRows.map Grid.ofRows
private theorem box10541_6_gram28_right_eq : splitChild? row10541Orientation.signs box10541_6_gram28_run0 0 0 4 6 (-183085206186910) true = box10541_6_gram28_right := by decide +kernel

private def box10541_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram28_left.bind (run row10541Orientation.signs 18 0x90629271976161a460a4a194a0949184908497646183983193a461a48694a194a964a643))).map Grid.toRows)
private def box10541_6_gram29_run0 : Option (Grid 12) := box10541_6_gram29_run0Rows.map Grid.ofRows
private theorem box10541_6_gram29_run0_eq : (box10541_6_gram28_left.bind (run row10541Orientation.signs 18 0x90629271976161a460a4a194a0949184908497646183983193a461a48694a194a964a643)) = box10541_6_gram29_run0 := by decide +kernel

private theorem box10541_6_gram29_run : box10541_6_gram28_left.bind (run row10541Orientation.signs 18 0x90629271976161a460a4a194a0949184908497646183983193a461a48694a194a964a643) = box10541_6_gram29_run0 :=
  box10541_6_gram29_run0_eq

def box10541_6_gram29 : Tree 12 := .close 18 0x90629271976161a460a4a194a0949184908497646183983193a461a48694a194a964a643
private theorem box10541_6_gram29_checked : box10541_6_gram29.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram28_left = true :=
  Tree.checkToFrom_close_eq box10541_6_gram29_run (by decide +kernel)

private def box10541_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram28_right.bind (run row10541Orientation.signs 4 0x9376976493647463))).map Grid.toRows)
private def box10541_6_gram30_run0 : Option (Grid 12) := box10541_6_gram30_run0Rows.map Grid.ofRows
private theorem box10541_6_gram30_run0_eq : (box10541_6_gram28_right.bind (run row10541Orientation.signs 4 0x9376976493647463)) = box10541_6_gram30_run0 := by decide +kernel

private theorem box10541_6_gram30_run : box10541_6_gram28_right.bind (run row10541Orientation.signs 4 0x9376976493647463) = box10541_6_gram30_run0 :=
  box10541_6_gram30_run0_eq

def box10541_6_gram30 : Tree 12 := .close 4 0x9376976493647463
private theorem box10541_6_gram30_checked : box10541_6_gram30.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram28_right = true :=
  Tree.checkToFrom_close_eq box10541_6_gram30_run (by decide +kernel)

def box10541_6_gram28 : Tree 12 := .split 1 0x7263 4 6 (-183085206186910) box10541_6_gram29 box10541_6_gram30
private theorem box10541_6_gram28_checked : box10541_6_gram28.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram27_left = true :=
  Tree.checkToFrom_split_eq box10541_6_gram28_run box10541_6_gram28_left_eq box10541_6_gram28_right_eq box10541_6_gram29_checked box10541_6_gram30_checked

private def box10541_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram27_right.bind (run row10541Orientation.signs 2 0x60737263))).map Grid.toRows)
private def box10541_6_gram31_run0 : Option (Grid 12) := box10541_6_gram31_run0Rows.map Grid.ofRows
private theorem box10541_6_gram31_run0_eq : (box10541_6_gram27_right.bind (run row10541Orientation.signs 2 0x60737263)) = box10541_6_gram31_run0 := by decide +kernel

private theorem box10541_6_gram31_run : box10541_6_gram27_right.bind (run row10541Orientation.signs 2 0x60737263) = box10541_6_gram31_run0 :=
  box10541_6_gram31_run0_eq

private def box10541_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram31_run0 0 0 4 6 (-183085206186910) false).map Grid.toRows)
private def box10541_6_gram31_left : Option (Grid 12) := box10541_6_gram31_leftRows.map Grid.ofRows
private theorem box10541_6_gram31_left_eq : splitChild? row10541Orientation.signs box10541_6_gram31_run0 0 0 4 6 (-183085206186910) false = box10541_6_gram31_left := by decide +kernel

private def box10541_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram31_run0 0 0 4 6 (-183085206186910) true).map Grid.toRows)
private def box10541_6_gram31_right : Option (Grid 12) := box10541_6_gram31_rightRows.map Grid.ofRows
private theorem box10541_6_gram31_right_eq : splitChild? row10541Orientation.signs box10541_6_gram31_run0 0 0 4 6 (-183085206186910) true = box10541_6_gram31_right := by decide +kernel

private def box10541_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram31_left.bind (run row10541Orientation.signs 11 0x9084906298719271976161a4a1946194a9649764a643))).map Grid.toRows)
private def box10541_6_gram32_run0 : Option (Grid 12) := box10541_6_gram32_run0Rows.map Grid.ofRows
private theorem box10541_6_gram32_run0_eq : (box10541_6_gram31_left.bind (run row10541Orientation.signs 11 0x9084906298719271976161a4a1946194a9649764a643)) = box10541_6_gram32_run0 := by decide +kernel

private theorem box10541_6_gram32_run : box10541_6_gram31_left.bind (run row10541Orientation.signs 11 0x9084906298719271976161a4a1946194a9649764a643) = box10541_6_gram32_run0 :=
  box10541_6_gram32_run0_eq

def box10541_6_gram32 : Tree 12 := .close 11 0x9084906298719271976161a4a1946194a9649764a643
private theorem box10541_6_gram32_checked : box10541_6_gram32.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram31_left = true :=
  Tree.checkToFrom_close_eq box10541_6_gram32_run (by decide +kernel)

private def box10541_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram31_right.bind (run row10541Orientation.signs 6 0x908490629871927197647463))).map Grid.toRows)
private def box10541_6_gram33_run0 : Option (Grid 12) := box10541_6_gram33_run0Rows.map Grid.ofRows
private theorem box10541_6_gram33_run0_eq : (box10541_6_gram31_right.bind (run row10541Orientation.signs 6 0x908490629871927197647463)) = box10541_6_gram33_run0 := by decide +kernel

private theorem box10541_6_gram33_run : box10541_6_gram31_right.bind (run row10541Orientation.signs 6 0x908490629871927197647463) = box10541_6_gram33_run0 :=
  box10541_6_gram33_run0_eq

def box10541_6_gram33 : Tree 12 := .close 6 0x908490629871927197647463
private theorem box10541_6_gram33_checked : box10541_6_gram33.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram31_right = true :=
  Tree.checkToFrom_close_eq box10541_6_gram33_run (by decide +kernel)

def box10541_6_gram31 : Tree 12 := .split 2 0x60737263 4 6 (-183085206186910) box10541_6_gram32 box10541_6_gram33
private theorem box10541_6_gram31_checked : box10541_6_gram31.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram27_right = true :=
  Tree.checkToFrom_split_eq box10541_6_gram31_run box10541_6_gram31_left_eq box10541_6_gram31_right_eq box10541_6_gram32_checked box10541_6_gram33_checked

def box10541_6_gram27 : Tree 12 := .split 5 0x938498a4a9647496a694 3 6 (89930292986377) box10541_6_gram28 box10541_6_gram31
private theorem box10541_6_gram27_checked : box10541_6_gram27.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram26_left = true :=
  Tree.checkToFrom_split_eq box10541_6_gram27_run box10541_6_gram27_left_eq box10541_6_gram27_right_eq box10541_6_gram28_checked box10541_6_gram31_checked

private def box10541_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram26_right.bind (run row10541Orientation.signs 9 0x908490629871927197617260613097646043))).map Grid.toRows)
private def box10541_6_gram34_run0 : Option (Grid 12) := box10541_6_gram34_run0Rows.map Grid.ofRows
private theorem box10541_6_gram34_run0_eq : (box10541_6_gram26_right.bind (run row10541Orientation.signs 9 0x908490629871927197617260613097646043)) = box10541_6_gram34_run0 := by decide +kernel

private theorem box10541_6_gram34_run : box10541_6_gram26_right.bind (run row10541Orientation.signs 9 0x908490629871927197617260613097646043) = box10541_6_gram34_run0 :=
  box10541_6_gram34_run0_eq

def box10541_6_gram34 : Tree 12 := .close 9 0x908490629871927197617260613097646043
private theorem box10541_6_gram34_checked : box10541_6_gram34.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram26_right = true :=
  Tree.checkToFrom_close_eq box10541_6_gram34_run (by decide +kernel)

def box10541_6_gram26 : Tree 12 := .split 11 0x60737083814380439041743043104031431040314310 4 6 (-159796477886777) box10541_6_gram27 box10541_6_gram34
private theorem box10541_6_gram26_checked : box10541_6_gram26.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram22_right = true :=
  Tree.checkToFrom_split_eq box10541_6_gram26_run box10541_6_gram26_left_eq box10541_6_gram26_right_eq box10541_6_gram27_checked box10541_6_gram34_checked

def box10541_6_gram22 : Tree 12 := .split 13 0x4031431040314310403143104031431040314310403143104031 3 6 (66641564686244) box10541_6_gram23 box10541_6_gram26
private theorem box10541_6_gram22_checked : box10541_6_gram22.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box10541_6_gram22_run box10541_6_gram22_left_eq box10541_6_gram22_right_eq box10541_6_gram23_checked box10541_6_gram26_checked

def box10541_6_gram2 : Tree 12 := .split 0 0x0 3 4 (92782523551194) box10541_6_gram3 box10541_6_gram22
private theorem box10541_6_gram2_checked : box10541_6_gram2.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box10541_6_gram2_run box10541_6_gram2_left_eq box10541_6_gram2_right_eq box10541_6_gram3_checked box10541_6_gram22_checked

private def box10541_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram1_right.bind (run row10541Orientation.signs 2 0x61944310))).map Grid.toRows)
private def box10541_6_gram35_run0 : Option (Grid 12) := box10541_6_gram35_run0Rows.map Grid.ofRows
private theorem box10541_6_gram35_run0_eq : (box10541_6_gram1_right.bind (run row10541Orientation.signs 2 0x61944310)) = box10541_6_gram35_run0 := by decide +kernel

private theorem box10541_6_gram35_run : box10541_6_gram1_right.bind (run row10541Orientation.signs 2 0x61944310) = box10541_6_gram35_run0 :=
  box10541_6_gram35_run0_eq

private def box10541_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram35_run0 0 0 3 4 (92782523551194) false).map Grid.toRows)
private def box10541_6_gram35_left : Option (Grid 12) := box10541_6_gram35_leftRows.map Grid.ofRows
private theorem box10541_6_gram35_left_eq : splitChild? row10541Orientation.signs box10541_6_gram35_run0 0 0 3 4 (92782523551194) false = box10541_6_gram35_left := by decide +kernel

private def box10541_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram35_run0 0 0 3 4 (92782523551194) true).map Grid.toRows)
private def box10541_6_gram35_right : Option (Grid 12) := box10541_6_gram35_rightRows.map Grid.ofRows
private theorem box10541_6_gram35_right_eq : splitChild? row10541Orientation.signs box10541_6_gram35_run0 0 0 3 4 (92782523551194) true = box10541_6_gram35_right := by decide +kernel

private def box10541_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram35_left.bind (run row10541Orientation.signs 8 0x81436043403143804031438093414031))).map Grid.toRows)
private def box10541_6_gram36_run0 : Option (Grid 12) := box10541_6_gram36_run0Rows.map Grid.ofRows
private theorem box10541_6_gram36_run0_eq : (box10541_6_gram35_left.bind (run row10541Orientation.signs 8 0x81436043403143804031438093414031)) = box10541_6_gram36_run0 := by decide +kernel

private theorem box10541_6_gram36_run : box10541_6_gram35_left.bind (run row10541Orientation.signs 8 0x81436043403143804031438093414031) = box10541_6_gram36_run0 :=
  box10541_6_gram36_run0_eq

private def box10541_6_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram36_run0 0 0 4 6 (-66641564686245) false).map Grid.toRows)
private def box10541_6_gram36_left : Option (Grid 12) := box10541_6_gram36_leftRows.map Grid.ofRows
private theorem box10541_6_gram36_left_eq : splitChild? row10541Orientation.signs box10541_6_gram36_run0 0 0 4 6 (-66641564686245) false = box10541_6_gram36_left := by decide +kernel

private def box10541_6_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram36_run0 0 0 4 6 (-66641564686245) true).map Grid.toRows)
private def box10541_6_gram36_right : Option (Grid 12) := box10541_6_gram36_rightRows.map Grid.ofRows
private theorem box10541_6_gram36_right_eq : splitChild? row10541Orientation.signs box10541_6_gram36_run0 0 0 4 6 (-66641564686245) true = box10541_6_gram36_right := by decide +kernel

private def box10541_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram36_left.bind (run row10541Orientation.signs 1 0x8694))).map Grid.toRows)
private def box10541_6_gram37_run0 : Option (Grid 12) := box10541_6_gram37_run0Rows.map Grid.ofRows
private theorem box10541_6_gram37_run0_eq : (box10541_6_gram36_left.bind (run row10541Orientation.signs 1 0x8694)) = box10541_6_gram37_run0 := by decide +kernel

private theorem box10541_6_gram37_run : box10541_6_gram36_left.bind (run row10541Orientation.signs 1 0x8694) = box10541_6_gram37_run0 :=
  box10541_6_gram37_run0_eq

private def box10541_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram37_run0 0 0 3 6 (66641564686244) false).map Grid.toRows)
private def box10541_6_gram37_left : Option (Grid 12) := box10541_6_gram37_leftRows.map Grid.ofRows
private theorem box10541_6_gram37_left_eq : splitChild? row10541Orientation.signs box10541_6_gram37_run0 0 0 3 6 (66641564686244) false = box10541_6_gram37_left := by decide +kernel

private def box10541_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_6_gram37_run0 0 0 3 6 (66641564686244) true).map Grid.toRows)
private def box10541_6_gram37_right : Option (Grid 12) := box10541_6_gram37_rightRows.map Grid.ofRows
private theorem box10541_6_gram37_right_eq : splitChild? row10541Orientation.signs box10541_6_gram37_run0 0 0 3 6 (66641564686244) true = box10541_6_gram37_right := by decide +kernel

private def box10541_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram37_left.bind (run row10541Orientation.signs 4 0x8641618486736173))).map Grid.toRows)
private def box10541_6_gram38_run0 : Option (Grid 12) := box10541_6_gram38_run0Rows.map Grid.ofRows
private theorem box10541_6_gram38_run0_eq : (box10541_6_gram37_left.bind (run row10541Orientation.signs 4 0x8641618486736173)) = box10541_6_gram38_run0 := by decide +kernel

private theorem box10541_6_gram38_run : box10541_6_gram37_left.bind (run row10541Orientation.signs 4 0x8641618486736173) = box10541_6_gram38_run0 :=
  box10541_6_gram38_run0_eq

def box10541_6_gram38 : Tree 12 := .close 4 0x8641618486736173
private theorem box10541_6_gram38_checked : box10541_6_gram38.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram37_left = true :=
  Tree.checkToFrom_close_eq box10541_6_gram38_run (by decide +kernel)

private def box10541_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram37_right.bind (run row10541Orientation.signs 18 0x916391436143936292719761436172613260634061302130618486737263604332606430))).map Grid.toRows)
private def box10541_6_gram39_run0 : Option (Grid 12) := box10541_6_gram39_run0Rows.map Grid.ofRows
private theorem box10541_6_gram39_run0_eq : (box10541_6_gram37_right.bind (run row10541Orientation.signs 18 0x916391436143936292719761436172613260634061302130618486737263604332606430)) = box10541_6_gram39_run0 := by decide +kernel

private theorem box10541_6_gram39_run : box10541_6_gram37_right.bind (run row10541Orientation.signs 18 0x916391436143936292719761436172613260634061302130618486737263604332606430) = box10541_6_gram39_run0 :=
  box10541_6_gram39_run0_eq

def box10541_6_gram39 : Tree 12 := .close 18 0x916391436143936292719761436172613260634061302130618486737263604332606430
private theorem box10541_6_gram39_checked : box10541_6_gram39.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram37_right = true :=
  Tree.checkToFrom_close_eq box10541_6_gram39_run (by decide +kernel)

def box10541_6_gram37 : Tree 12 := .split 1 0x8694 3 6 (66641564686244) box10541_6_gram38 box10541_6_gram39
private theorem box10541_6_gram37_checked : box10541_6_gram37.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram36_left = true :=
  Tree.checkToFrom_split_eq box10541_6_gram37_run box10541_6_gram37_left_eq box10541_6_gram37_right_eq box10541_6_gram38_checked box10541_6_gram39_checked

private def box10541_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram36_right.bind (run row10541Orientation.signs 5 0x64306320604360326340))).map Grid.toRows)
private def box10541_6_gram40_run0 : Option (Grid 12) := box10541_6_gram40_run0Rows.map Grid.ofRows
private theorem box10541_6_gram40_run0_eq : (box10541_6_gram36_right.bind (run row10541Orientation.signs 5 0x64306320604360326340)) = box10541_6_gram40_run0 := by decide +kernel

private theorem box10541_6_gram40_run : box10541_6_gram36_right.bind (run row10541Orientation.signs 5 0x64306320604360326340) = box10541_6_gram40_run0 :=
  box10541_6_gram40_run0_eq

def box10541_6_gram40 : Tree 12 := .close 5 0x64306320604360326340
private theorem box10541_6_gram40_checked : box10541_6_gram40.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram36_right = true :=
  Tree.checkToFrom_close_eq box10541_6_gram40_run (by decide +kernel)

def box10541_6_gram36 : Tree 12 := .split 8 0x81436043403143804031438093414031 4 6 (-66641564686245) box10541_6_gram37 box10541_6_gram40
private theorem box10541_6_gram36_checked : box10541_6_gram36.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram35_left = true :=
  Tree.checkToFrom_split_eq box10541_6_gram36_run box10541_6_gram36_left_eq box10541_6_gram36_right_eq box10541_6_gram37_checked box10541_6_gram40_checked

private def box10541_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_6_gram35_right.bind (run row10541Orientation.signs 9 0x617361436340614043106043403143104031))).map Grid.toRows)
private def box10541_6_gram41_run0 : Option (Grid 12) := box10541_6_gram41_run0Rows.map Grid.ofRows
private theorem box10541_6_gram41_run0_eq : (box10541_6_gram35_right.bind (run row10541Orientation.signs 9 0x617361436340614043106043403143104031)) = box10541_6_gram41_run0 := by decide +kernel

private theorem box10541_6_gram41_run : box10541_6_gram35_right.bind (run row10541Orientation.signs 9 0x617361436340614043106043403143104031) = box10541_6_gram41_run0 :=
  box10541_6_gram41_run0_eq

def box10541_6_gram41 : Tree 12 := .close 9 0x617361436340614043106043403143104031
private theorem box10541_6_gram41_checked : box10541_6_gram41.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram35_right = true :=
  Tree.checkToFrom_close_eq box10541_6_gram41_run (by decide +kernel)

def box10541_6_gram35 : Tree 12 := .split 2 0x61944310 3 4 (92782523551194) box10541_6_gram36 box10541_6_gram41
private theorem box10541_6_gram35_checked : box10541_6_gram35.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box10541_6_gram35_run box10541_6_gram35_left_eq box10541_6_gram35_right_eq box10541_6_gram36_checked box10541_6_gram41_checked

def box10541_6_gram1 : Tree 12 := .split 6 0x403143104031438040314380 4 6 (-113219021286511) box10541_6_gram2 box10541_6_gram35
theorem box10541_6_gram1_checked : box10541_6_gram1.checkToFrom row10541Orientation.signs (fun _ => false) box10541_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box10541_6_gram1_run box10541_6_gram1_left_eq box10541_6_gram1_right_eq box10541_6_gram2_checked box10541_6_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
