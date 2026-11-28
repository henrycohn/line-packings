module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Box10.Bounds

/-! # Gram checks for row 23069 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23069_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram0_left.bind (run row23069Orientation.signs 18 0x213032102153703221303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box23069_10_gram1_run0 : Option (Grid 12) := box23069_10_gram1_run0Rows.map Grid.ofRows
private theorem box23069_10_gram1_run0_eq : (box23069_10_gram0_left.bind (run row23069Orientation.signs 18 0x213032102153703221303210215321303210215321303210215321303210215321303210)) = box23069_10_gram1_run0 := by decide +kernel

private theorem box23069_10_gram1_run : box23069_10_gram0_left.bind (run row23069Orientation.signs 18 0x213032102153703221303210215321303210215321303210215321303210215321303210) = box23069_10_gram1_run0 :=
  box23069_10_gram1_run0_eq

private def box23069_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram1_run0 0 0 9 10 (98437700631956) false).map Grid.toRows)
private def box23069_10_gram1_left : Option (Grid 12) := box23069_10_gram1_leftRows.map Grid.ofRows
private theorem box23069_10_gram1_left_eq : splitChild? row23069Orientation.signs box23069_10_gram1_run0 0 0 9 10 (98437700631956) false = box23069_10_gram1_left := by decide +kernel

private def box23069_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram1_run0 0 0 9 10 (98437700631956) true).map Grid.toRows)
private def box23069_10_gram1_right : Option (Grid 12) := box23069_10_gram1_rightRows.map Grid.ofRows
private theorem box23069_10_gram1_right_eq : splitChild? row23069Orientation.signs box23069_10_gram1_run0 0 0 9 10 (98437700631956) true = box23069_10_gram1_right := by decide +kernel

private def box23069_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram1_left.bind (run row23069Orientation.signs 3 0x7120709474a9))).map Grid.toRows)
private def box23069_10_gram2_run0 : Option (Grid 12) := box23069_10_gram2_run0Rows.map Grid.ofRows
private theorem box23069_10_gram2_run0_eq : (box23069_10_gram1_left.bind (run row23069Orientation.signs 3 0x7120709474a9)) = box23069_10_gram2_run0 := by decide +kernel

private theorem box23069_10_gram2_run : box23069_10_gram1_left.bind (run row23069Orientation.signs 3 0x7120709474a9) = box23069_10_gram2_run0 :=
  box23069_10_gram2_run0_eq

private def box23069_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram2_run0 0 0 8 9 (74288966524605) false).map Grid.toRows)
private def box23069_10_gram2_left : Option (Grid 12) := box23069_10_gram2_leftRows.map Grid.ofRows
private theorem box23069_10_gram2_left_eq : splitChild? row23069Orientation.signs box23069_10_gram2_run0 0 0 8 9 (74288966524605) false = box23069_10_gram2_left := by decide +kernel

private def box23069_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram2_run0 0 0 8 9 (74288966524605) true).map Grid.toRows)
private def box23069_10_gram2_right : Option (Grid 12) := box23069_10_gram2_rightRows.map Grid.ofRows
private theorem box23069_10_gram2_right_eq : splitChild? row23069Orientation.signs box23069_10_gram2_run0 0 0 8 9 (74288966524605) true = box23069_10_gram2_right := by decide +kernel

private def box23069_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram2_left.bind (run row23069Orientation.signs 17 0x32712130712032107094217340317120321070942153439153719031719491849183))).map Grid.toRows)
private def box23069_10_gram3_run0 : Option (Grid 12) := box23069_10_gram3_run0Rows.map Grid.ofRows
private theorem box23069_10_gram3_run0_eq : (box23069_10_gram2_left.bind (run row23069Orientation.signs 17 0x32712130712032107094217340317120321070942153439153719031719491849183)) = box23069_10_gram3_run0 := by decide +kernel

private theorem box23069_10_gram3_run : box23069_10_gram2_left.bind (run row23069Orientation.signs 17 0x32712130712032107094217340317120321070942153439153719031719491849183) = box23069_10_gram3_run0 :=
  box23069_10_gram3_run0_eq

def box23069_10_gram3 : Tree 12 := .close 17 0x32712130712032107094217340317120321070942153439153719031719491849183
private theorem box23069_10_gram3_checked : box23069_10_gram3.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box23069_10_gram3_run (by decide +kernel)

private theorem box23069_10_gram4_run : box23069_10_gram2_right.bind (run row23069Orientation.signs 0 0x0) = box23069_10_gram2_right :=
  run_from_zero row23069Orientation.signs 0 box23069_10_gram2_right

private def box23069_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram2_right 0 0 9 10 (63608031445333) false).map Grid.toRows)
private def box23069_10_gram4_left : Option (Grid 12) := box23069_10_gram4_leftRows.map Grid.ofRows
private theorem box23069_10_gram4_left_eq : splitChild? row23069Orientation.signs box23069_10_gram2_right 0 0 9 10 (63608031445333) false = box23069_10_gram4_left := by decide +kernel

private def box23069_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram2_right 0 0 9 10 (63608031445333) true).map Grid.toRows)
private def box23069_10_gram4_right : Option (Grid 12) := box23069_10_gram4_rightRows.map Grid.ofRows
private theorem box23069_10_gram4_right_eq : splitChild? row23069Orientation.signs box23069_10_gram2_right 0 0 9 10 (63608031445333) true = box23069_10_gram4_right := by decide +kernel

private def box23069_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram4_left.bind (run row23069Orientation.signs 1 0xa794))).map Grid.toRows)
private def box23069_10_gram5_run0 : Option (Grid 12) := box23069_10_gram5_run0Rows.map Grid.ofRows
private theorem box23069_10_gram5_run0_eq : (box23069_10_gram4_left.bind (run row23069Orientation.signs 1 0xa794)) = box23069_10_gram5_run0 := by decide +kernel

private theorem box23069_10_gram5_run : box23069_10_gram4_left.bind (run row23069Orientation.signs 1 0xa794) = box23069_10_gram5_run0 :=
  box23069_10_gram5_run0_eq

def box23069_10_gram5 : Tree 12 := .close 1 0xa794
private theorem box23069_10_gram5_checked : box23069_10_gram5.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box23069_10_gram5_run (by decide +kernel)

private theorem box23069_10_gram6_run : box23069_10_gram4_right.bind (run row23069Orientation.signs 0 0x0) = box23069_10_gram4_right :=
  run_from_zero row23069Orientation.signs 0 box23069_10_gram4_right

private def box23069_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram4_right 0 0 8 9 (95074690371571) false).map Grid.toRows)
private def box23069_10_gram6_left : Option (Grid 12) := box23069_10_gram6_leftRows.map Grid.ofRows
private theorem box23069_10_gram6_left_eq : splitChild? row23069Orientation.signs box23069_10_gram4_right 0 0 8 9 (95074690371571) false = box23069_10_gram6_left := by decide +kernel

private def box23069_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram4_right 0 0 8 9 (95074690371571) true).map Grid.toRows)
private def box23069_10_gram6_right : Option (Grid 12) := box23069_10_gram6_rightRows.map Grid.ofRows
private theorem box23069_10_gram6_right_eq : splitChild? row23069Orientation.signs box23069_10_gram4_right 0 0 8 9 (95074690371571) true = box23069_10_gram6_right := by decide +kernel

private def box23069_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram6_left.bind (run row23069Orientation.signs 2 0x91849183))).map Grid.toRows)
private def box23069_10_gram7_run0 : Option (Grid 12) := box23069_10_gram7_run0Rows.map Grid.ofRows
private theorem box23069_10_gram7_run0_eq : (box23069_10_gram6_left.bind (run row23069Orientation.signs 2 0x91849183)) = box23069_10_gram7_run0 := by decide +kernel

private theorem box23069_10_gram7_run : box23069_10_gram6_left.bind (run row23069Orientation.signs 2 0x91849183) = box23069_10_gram7_run0 :=
  box23069_10_gram7_run0_eq

private def box23069_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram7_run0 0 0 9 10 (81022866038644) false).map Grid.toRows)
private def box23069_10_gram7_left : Option (Grid 12) := box23069_10_gram7_leftRows.map Grid.ofRows
private theorem box23069_10_gram7_left_eq : splitChild? row23069Orientation.signs box23069_10_gram7_run0 0 0 9 10 (81022866038644) false = box23069_10_gram7_left := by decide +kernel

private def box23069_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram7_run0 0 0 9 10 (81022866038644) true).map Grid.toRows)
private def box23069_10_gram7_right : Option (Grid 12) := box23069_10_gram7_rightRows.map Grid.ofRows
private theorem box23069_10_gram7_right_eq : splitChild? row23069Orientation.signs box23069_10_gram7_run0 0 0 9 10 (81022866038644) true = box23069_10_gram7_right := by decide +kernel

private def box23069_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram7_left.bind (run row23069Orientation.signs 12 0x732121303210217371322130321021737194918484a974a9))).map Grid.toRows)
private def box23069_10_gram8_run0 : Option (Grid 12) := box23069_10_gram8_run0Rows.map Grid.ofRows
private theorem box23069_10_gram8_run0_eq : (box23069_10_gram7_left.bind (run row23069Orientation.signs 12 0x732121303210217371322130321021737194918484a974a9)) = box23069_10_gram8_run0 := by decide +kernel

private theorem box23069_10_gram8_run : box23069_10_gram7_left.bind (run row23069Orientation.signs 12 0x732121303210217371322130321021737194918484a974a9) = box23069_10_gram8_run0 :=
  box23069_10_gram8_run0_eq

def box23069_10_gram8 : Tree 12 := .close 12 0x732121303210217371322130321021737194918484a974a9
private theorem box23069_10_gram8_checked : box23069_10_gram8.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box23069_10_gram8_run (by decide +kernel)

private def box23069_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram7_right.bind (run row23069Orientation.signs 8 0x71207194709474a992a7a29792a6a194))).map Grid.toRows)
private def box23069_10_gram9_run0 : Option (Grid 12) := box23069_10_gram9_run0Rows.map Grid.ofRows
private theorem box23069_10_gram9_run0_eq : (box23069_10_gram7_right.bind (run row23069Orientation.signs 8 0x71207194709474a992a7a29792a6a194)) = box23069_10_gram9_run0 := by decide +kernel

private theorem box23069_10_gram9_run : box23069_10_gram7_right.bind (run row23069Orientation.signs 8 0x71207194709474a992a7a29792a6a194) = box23069_10_gram9_run0 :=
  box23069_10_gram9_run0_eq

private def box23069_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram9_run0 0 0 8 9 (84681828448088) false).map Grid.toRows)
private def box23069_10_gram9_left : Option (Grid 12) := box23069_10_gram9_leftRows.map Grid.ofRows
private theorem box23069_10_gram9_left_eq : splitChild? row23069Orientation.signs box23069_10_gram9_run0 0 0 8 9 (84681828448088) false = box23069_10_gram9_left := by decide +kernel

private def box23069_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram9_run0 0 0 8 9 (84681828448088) true).map Grid.toRows)
private def box23069_10_gram9_right : Option (Grid 12) := box23069_10_gram9_rightRows.map Grid.ofRows
private theorem box23069_10_gram9_right_eq : splitChild? row23069Orientation.signs box23069_10_gram9_run0 0 0 8 9 (84681828448088) true = box23069_10_gram9_right := by decide +kernel

private def box23069_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram9_left.bind (run row23069Orientation.signs 16 0x327121307120321073a971a921a9a3b891a8b398a19881a9b9a8a19491849183))).map Grid.toRows)
private def box23069_10_gram10_run0 : Option (Grid 12) := box23069_10_gram10_run0Rows.map Grid.ofRows
private theorem box23069_10_gram10_run0_eq : (box23069_10_gram9_left.bind (run row23069Orientation.signs 16 0x327121307120321073a971a921a9a3b891a8b398a19881a9b9a8a19491849183)) = box23069_10_gram10_run0 := by decide +kernel

private theorem box23069_10_gram10_run : box23069_10_gram9_left.bind (run row23069Orientation.signs 16 0x327121307120321073a971a921a9a3b891a8b398a19881a9b9a8a19491849183) = box23069_10_gram10_run0 :=
  box23069_10_gram10_run0_eq

def box23069_10_gram10 : Tree 12 := .close 16 0x327121307120321073a971a921a9a3b891a8b398a19881a9b9a8a19491849183
private theorem box23069_10_gram10_checked : box23069_10_gram10.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box23069_10_gram10_run (by decide +kernel)

private def box23069_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram9_right.bind (run row23069Orientation.signs 24 0x407270427032423170314031432121307120321043a943a7429792a621a3a23121303210a398217373a9a3b8b398b9a8))).map Grid.toRows)
private def box23069_10_gram11_run0 : Option (Grid 12) := box23069_10_gram11_run0Rows.map Grid.ofRows
private theorem box23069_10_gram11_run0_eq : (box23069_10_gram9_right.bind (run row23069Orientation.signs 24 0x407270427032423170314031432121307120321043a943a7429792a621a3a23121303210a398217373a9a3b8b398b9a8)) = box23069_10_gram11_run0 := by decide +kernel

private theorem box23069_10_gram11_run : box23069_10_gram9_right.bind (run row23069Orientation.signs 24 0x407270427032423170314031432121307120321043a943a7429792a621a3a23121303210a398217373a9a3b8b398b9a8) = box23069_10_gram11_run0 :=
  box23069_10_gram11_run0_eq

def box23069_10_gram11 : Tree 12 := .close 24 0x407270427032423170314031432121307120321043a943a7429792a621a3a23121303210a398217373a9a3b8b398b9a8
private theorem box23069_10_gram11_checked : box23069_10_gram11.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box23069_10_gram11_run (by decide +kernel)

def box23069_10_gram9 : Tree 12 := .split 8 0x71207194709474a992a7a29792a6a194 8 9 (84681828448088) box23069_10_gram10 box23069_10_gram11
private theorem box23069_10_gram9_checked : box23069_10_gram9.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box23069_10_gram9_run box23069_10_gram9_left_eq box23069_10_gram9_right_eq box23069_10_gram10_checked box23069_10_gram11_checked

def box23069_10_gram7 : Tree 12 := .split 2 0x91849183 9 10 (81022866038644) box23069_10_gram8 box23069_10_gram9
private theorem box23069_10_gram7_checked : box23069_10_gram7.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box23069_10_gram7_run box23069_10_gram7_left_eq box23069_10_gram7_right_eq box23069_10_gram8_checked box23069_10_gram9_checked

private theorem box23069_10_gram12_run : box23069_10_gram6_right.bind (run row23069Orientation.signs 0 0x0) = box23069_10_gram6_right :=
  run_from_zero row23069Orientation.signs 0 box23069_10_gram6_right

private def box23069_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram6_right 0 0 9 10 (81022866038644) false).map Grid.toRows)
private def box23069_10_gram12_left : Option (Grid 12) := box23069_10_gram12_leftRows.map Grid.ofRows
private theorem box23069_10_gram12_left_eq : splitChild? row23069Orientation.signs box23069_10_gram6_right 0 0 9 10 (81022866038644) false = box23069_10_gram12_left := by decide +kernel

private def box23069_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram6_right 0 0 9 10 (81022866038644) true).map Grid.toRows)
private def box23069_10_gram12_right : Option (Grid 12) := box23069_10_gram12_rightRows.map Grid.ofRows
private theorem box23069_10_gram12_right_eq : splitChild? row23069Orientation.signs box23069_10_gram6_right 0 0 9 10 (81022866038644) true = box23069_10_gram12_right := by decide +kernel

private def box23069_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram12_left.bind (run row23069Orientation.signs 1 0x74a9))).map Grid.toRows)
private def box23069_10_gram13_run0 : Option (Grid 12) := box23069_10_gram13_run0Rows.map Grid.ofRows
private theorem box23069_10_gram13_run0_eq : (box23069_10_gram12_left.bind (run row23069Orientation.signs 1 0x74a9)) = box23069_10_gram13_run0 := by decide +kernel

private theorem box23069_10_gram13_run : box23069_10_gram12_left.bind (run row23069Orientation.signs 1 0x74a9) = box23069_10_gram13_run0 :=
  box23069_10_gram13_run0_eq

private def box23069_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram13_run0 0 0 8 9 (105467552295054) false).map Grid.toRows)
private def box23069_10_gram13_left : Option (Grid 12) := box23069_10_gram13_leftRows.map Grid.ofRows
private theorem box23069_10_gram13_left_eq : splitChild? row23069Orientation.signs box23069_10_gram13_run0 0 0 8 9 (105467552295054) false = box23069_10_gram13_left := by decide +kernel

private def box23069_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram13_run0 0 0 8 9 (105467552295054) true).map Grid.toRows)
private def box23069_10_gram13_right : Option (Grid 12) := box23069_10_gram13_rightRows.map Grid.ofRows
private theorem box23069_10_gram13_right_eq : splitChild? row23069Orientation.signs box23069_10_gram13_run0 0 0 8 9 (105467552295054) true = box23069_10_gram13_right := by decide +kernel

private def box23069_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram13_left.bind (run row23069Orientation.signs 32 0x312032baa297b29692744231924021303210429792a4a27492a3a273217342312130321042a7a27321737132213032102173719491a3403173a943a9b3a8a39843a7a3b8b398b9a8a1949183))).map Grid.toRows)
private def box23069_10_gram14_run0 : Option (Grid 12) := box23069_10_gram14_run0Rows.map Grid.ofRows
private theorem box23069_10_gram14_run0_eq : (box23069_10_gram13_left.bind (run row23069Orientation.signs 32 0x312032baa297b29692744231924021303210429792a4a27492a3a273217342312130321042a7a27321737132213032102173719491a3403173a943a9b3a8a39843a7a3b8b398b9a8a1949183)) = box23069_10_gram14_run0 := by decide +kernel

private def box23069_10_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram14_run0.bind (run row23069Orientation.signs 6 0x312032baa297b29692744231))).map Grid.toRows)
private def box23069_10_gram14_run32 : Option (Grid 12) := box23069_10_gram14_run32Rows.map Grid.ofRows
private theorem box23069_10_gram14_run32_eq : (box23069_10_gram14_run0.bind (run row23069Orientation.signs 6 0x312032baa297b29692744231)) = box23069_10_gram14_run32 := by decide +kernel

private theorem box23069_10_gram14_run : box23069_10_gram13_left.bind (run row23069Orientation.signs 38 0x312032baa297b29692744231924021303210429792a4a27492a3a273217342312130321042a7a27321737132213032102173719491a3403173a943a9b3a8a39843a7a3b8b398b9a8a1949183) = box23069_10_gram14_run32 :=
  run_from_eq row23069Orientation.signs 32 6 0x312032baa297b29692744231924021303210429792a4a27492a3a273217342312130321042a7a27321737132213032102173719491a3403173a943a9b3a8a39843a7a3b8b398b9a8a1949183 box23069_10_gram14_run0_eq (box23069_10_gram14_run32_eq)

def box23069_10_gram14 : Tree 12 := .close 38 0x312032baa297b29692744231924021303210429792a4a27492a3a273217342312130321042a7a27321737132213032102173719491a3403173a943a9b3a8a39843a7a3b8b398b9a8a1949183
private theorem box23069_10_gram14_checked : box23069_10_gram14.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box23069_10_gram14_run (by decide +kernel)

private def box23069_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram13_right.bind (run row23069Orientation.signs 5 0x65b2b253b398b9a89583))).map Grid.toRows)
private def box23069_10_gram15_run0 : Option (Grid 12) := box23069_10_gram15_run0Rows.map Grid.ofRows
private theorem box23069_10_gram15_run0_eq : (box23069_10_gram13_right.bind (run row23069Orientation.signs 5 0x65b2b253b398b9a89583)) = box23069_10_gram15_run0 := by decide +kernel

private theorem box23069_10_gram15_run : box23069_10_gram13_right.bind (run row23069Orientation.signs 5 0x65b2b253b398b9a89583) = box23069_10_gram15_run0 :=
  box23069_10_gram15_run0_eq

private def box23069_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram15_run0 0 0 9 10 (72315448741988) false).map Grid.toRows)
private def box23069_10_gram15_left : Option (Grid 12) := box23069_10_gram15_leftRows.map Grid.ofRows
private theorem box23069_10_gram15_left_eq : splitChild? row23069Orientation.signs box23069_10_gram15_run0 0 0 9 10 (72315448741988) false = box23069_10_gram15_left := by decide +kernel

private def box23069_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram15_run0 0 0 9 10 (72315448741988) true).map Grid.toRows)
private def box23069_10_gram15_right : Option (Grid 12) := box23069_10_gram15_rightRows.map Grid.ofRows
private theorem box23069_10_gram15_right_eq : splitChild? row23069Orientation.signs box23069_10_gram15_run0 0 0 9 10 (72315448741988) true = box23069_10_gram15_right := by decide +kernel

private def box23069_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram15_left.bind (run row23069Orientation.signs 2 0xa97474a9))).map Grid.toRows)
private def box23069_10_gram16_run0 : Option (Grid 12) := box23069_10_gram16_run0Rows.map Grid.ofRows
private theorem box23069_10_gram16_run0_eq : (box23069_10_gram15_left.bind (run row23069Orientation.signs 2 0xa97474a9)) = box23069_10_gram16_run0 := by decide +kernel

private theorem box23069_10_gram16_run : box23069_10_gram15_left.bind (run row23069Orientation.signs 2 0xa97474a9) = box23069_10_gram16_run0 :=
  box23069_10_gram16_run0_eq

def box23069_10_gram16 : Tree 12 := .close 2 0xa97474a9
private theorem box23069_10_gram16_checked : box23069_10_gram16.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box23069_10_gram16_run (by decide +kernel)

private def box23069_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram15_right.bind (run row23069Orientation.signs 12 0x75626597b253756276a9b39895b676a487a964a9b9a892a7))).map Grid.toRows)
private def box23069_10_gram17_run0 : Option (Grid 12) := box23069_10_gram17_run0Rows.map Grid.ofRows
private theorem box23069_10_gram17_run0_eq : (box23069_10_gram15_right.bind (run row23069Orientation.signs 12 0x75626597b253756276a9b39895b676a487a964a9b9a892a7)) = box23069_10_gram17_run0 := by decide +kernel

private theorem box23069_10_gram17_run : box23069_10_gram15_right.bind (run row23069Orientation.signs 12 0x75626597b253756276a9b39895b676a487a964a9b9a892a7) = box23069_10_gram17_run0 :=
  box23069_10_gram17_run0_eq

private def box23069_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram17_run0 0 0 8 9 (110663983256795) false).map Grid.toRows)
private def box23069_10_gram17_left : Option (Grid 12) := box23069_10_gram17_leftRows.map Grid.ofRows
private theorem box23069_10_gram17_left_eq : splitChild? row23069Orientation.signs box23069_10_gram17_run0 0 0 8 9 (110663983256795) false = box23069_10_gram17_left := by decide +kernel

private def box23069_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram17_run0 0 0 8 9 (110663983256795) true).map Grid.toRows)
private def box23069_10_gram17_right : Option (Grid 12) := box23069_10_gram17_rightRows.map Grid.ofRows
private theorem box23069_10_gram17_right_eq : splitChild? row23069Orientation.signs box23069_10_gram17_run0 0 0 8 9 (110663983256795) true = box23069_10_gram17_right := by decide +kernel

private def box23069_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram17_left.bind (run row23069Orientation.signs 15 0xa5b3a573534173a943a9b398a398549795b643bab4a9a3b8b9a8b398b487))).map Grid.toRows)
private def box23069_10_gram18_run0 : Option (Grid 12) := box23069_10_gram18_run0Rows.map Grid.ofRows
private theorem box23069_10_gram18_run0_eq : (box23069_10_gram17_left.bind (run row23069Orientation.signs 15 0xa5b3a573534173a943a9b398a398549795b643bab4a9a3b8b9a8b398b487)) = box23069_10_gram18_run0 := by decide +kernel

private theorem box23069_10_gram18_run : box23069_10_gram17_left.bind (run row23069Orientation.signs 15 0xa5b3a573534173a943a9b398a398549795b643bab4a9a3b8b9a8b398b487) = box23069_10_gram18_run0 :=
  box23069_10_gram18_run0_eq

def box23069_10_gram18 : Tree 12 := .close 15 0xa5b3a573534173a943a9b398a398549795b643bab4a9a3b8b9a8b398b487
private theorem box23069_10_gram18_checked : box23069_10_gram18.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box23069_10_gram18_run (by decide +kernel)

private def box23069_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram17_right.bind (run row23069Orientation.signs 32 0x543243515341324154312130321053ba43a9a39854a7a5974287829687959275a5b3958382532153534185ba43a9a3b8b398539895a7a597548795b6a5b384ba43ba82b987a986a9b4a9a3b8b9a8b398a597b48787959583))).map Grid.toRows)
private def box23069_10_gram19_run0 : Option (Grid 12) := box23069_10_gram19_run0Rows.map Grid.ofRows
private theorem box23069_10_gram19_run0_eq : (box23069_10_gram17_right.bind (run row23069Orientation.signs 32 0x543243515341324154312130321053ba43a9a39854a7a5974287829687959275a5b3958382532153534185ba43a9a3b8b398539895a7a597548795b6a5b384ba43ba82b987a986a9b4a9a3b8b9a8b398a597b48787959583)) = box23069_10_gram19_run0 := by decide +kernel

private def box23069_10_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram19_run0.bind (run row23069Orientation.signs 12 0x543243515341324154312130321053ba43a9a39854a7a597))).map Grid.toRows)
private def box23069_10_gram19_run32 : Option (Grid 12) := box23069_10_gram19_run32Rows.map Grid.ofRows
private theorem box23069_10_gram19_run32_eq : (box23069_10_gram19_run0.bind (run row23069Orientation.signs 12 0x543243515341324154312130321053ba43a9a39854a7a597)) = box23069_10_gram19_run32 := by decide +kernel

private theorem box23069_10_gram19_run : box23069_10_gram17_right.bind (run row23069Orientation.signs 44 0x543243515341324154312130321053ba43a9a39854a7a5974287829687959275a5b3958382532153534185ba43a9a3b8b398539895a7a597548795b6a5b384ba43ba82b987a986a9b4a9a3b8b9a8b398a597b48787959583) = box23069_10_gram19_run32 :=
  run_from_eq row23069Orientation.signs 32 12 0x543243515341324154312130321053ba43a9a39854a7a5974287829687959275a5b3958382532153534185ba43a9a3b8b398539895a7a597548795b6a5b384ba43ba82b987a986a9b4a9a3b8b9a8b398a597b48787959583 box23069_10_gram19_run0_eq (box23069_10_gram19_run32_eq)

def box23069_10_gram19 : Tree 12 := .close 44 0x543243515341324154312130321053ba43a9a39854a7a5974287829687959275a5b3958382532153534185ba43a9a3b8b398539895a7a597548795b6a5b384ba43ba82b987a986a9b4a9a3b8b9a8b398a597b48787959583
private theorem box23069_10_gram19_checked : box23069_10_gram19.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box23069_10_gram19_run (by decide +kernel)

def box23069_10_gram17 : Tree 12 := .split 12 0x75626597b253756276a9b39895b676a487a964a9b9a892a7 8 9 (110663983256795) box23069_10_gram18 box23069_10_gram19
private theorem box23069_10_gram17_checked : box23069_10_gram17.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram15_right = true :=
  Tree.checkToFrom_split_eq box23069_10_gram17_run box23069_10_gram17_left_eq box23069_10_gram17_right_eq box23069_10_gram18_checked box23069_10_gram19_checked

def box23069_10_gram15 : Tree 12 := .split 5 0x65b2b253b398b9a89583 9 10 (72315448741988) box23069_10_gram16 box23069_10_gram17
private theorem box23069_10_gram15_checked : box23069_10_gram15.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box23069_10_gram15_run box23069_10_gram15_left_eq box23069_10_gram15_right_eq box23069_10_gram16_checked box23069_10_gram17_checked

def box23069_10_gram13 : Tree 12 := .split 1 0x74a9 8 9 (105467552295054) box23069_10_gram14 box23069_10_gram15
private theorem box23069_10_gram13_checked : box23069_10_gram13.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box23069_10_gram13_run box23069_10_gram13_left_eq box23069_10_gram13_right_eq box23069_10_gram14_checked box23069_10_gram15_checked

private def box23069_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram12_right.bind (run row23069Orientation.signs 7 0x763286a963a9b9a892a7429792a6))).map Grid.toRows)
private def box23069_10_gram20_run0 : Option (Grid 12) := box23069_10_gram20_run0Rows.map Grid.ofRows
private theorem box23069_10_gram20_run0_eq : (box23069_10_gram12_right.bind (run row23069Orientation.signs 7 0x763286a963a9b9a892a7429792a6)) = box23069_10_gram20_run0 := by decide +kernel

private theorem box23069_10_gram20_run : box23069_10_gram12_right.bind (run row23069Orientation.signs 7 0x763286a963a9b9a892a7429792a6) = box23069_10_gram20_run0 :=
  box23069_10_gram20_run0_eq

private def box23069_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram20_run0 0 0 8 9 (105467552295054) false).map Grid.toRows)
private def box23069_10_gram20_left : Option (Grid 12) := box23069_10_gram20_leftRows.map Grid.ofRows
private theorem box23069_10_gram20_left_eq : splitChild? row23069Orientation.signs box23069_10_gram20_run0 0 0 8 9 (105467552295054) false = box23069_10_gram20_left := by decide +kernel

private def box23069_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram20_run0 0 0 8 9 (105467552295054) true).map Grid.toRows)
private def box23069_10_gram20_right : Option (Grid 12) := box23069_10_gram20_rightRows.map Grid.ofRows
private theorem box23069_10_gram20_right_eq : splitChild? row23069Orientation.signs box23069_10_gram20_run0 0 0 8 9 (105467552295054) true = box23069_10_gram20_right := by decide +kernel

private def box23069_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram20_left.bind (run row23069Orientation.signs 10 0x4281825365b282b9b253b398b9a8829691849183))).map Grid.toRows)
private def box23069_10_gram21_run0 : Option (Grid 12) := box23069_10_gram21_run0Rows.map Grid.ofRows
private theorem box23069_10_gram21_run0_eq : (box23069_10_gram20_left.bind (run row23069Orientation.signs 10 0x4281825365b282b9b253b398b9a8829691849183)) = box23069_10_gram21_run0 := by decide +kernel

private theorem box23069_10_gram21_run : box23069_10_gram20_left.bind (run row23069Orientation.signs 10 0x4281825365b282b9b253b398b9a8829691849183) = box23069_10_gram21_run0 :=
  box23069_10_gram21_run0_eq

private def box23069_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram21_run0 0 0 9 10 (89730283335300) false).map Grid.toRows)
private def box23069_10_gram21_left : Option (Grid 12) := box23069_10_gram21_leftRows.map Grid.ofRows
private theorem box23069_10_gram21_left_eq : splitChild? row23069Orientation.signs box23069_10_gram21_run0 0 0 9 10 (89730283335300) false = box23069_10_gram21_left := by decide +kernel

private def box23069_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram21_run0 0 0 9 10 (89730283335300) true).map Grid.toRows)
private def box23069_10_gram21_right : Option (Grid 12) := box23069_10_gram21_rightRows.map Grid.ofRows
private theorem box23069_10_gram21_right_eq : splitChild? row23069Orientation.signs box23069_10_gram21_run0 0 0 9 10 (89730283335300) true = box23069_10_gram21_right := by decide +kernel

private def box23069_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram21_left.bind (run row23069Orientation.signs 25 0x70627642704260427032423140312130321043a9a39843a7217373a9a3b8b398429771857194756287a976a974a964a9b9a8))).map Grid.toRows)
private def box23069_10_gram22_run0 : Option (Grid 12) := box23069_10_gram22_run0Rows.map Grid.ofRows
private theorem box23069_10_gram22_run0_eq : (box23069_10_gram21_left.bind (run row23069Orientation.signs 25 0x70627642704260427032423140312130321043a9a39843a7217373a9a3b8b398429771857194756287a976a974a964a9b9a8)) = box23069_10_gram22_run0 := by decide +kernel

private theorem box23069_10_gram22_run : box23069_10_gram21_left.bind (run row23069Orientation.signs 25 0x70627642704260427032423140312130321043a9a39843a7217373a9a3b8b398429771857194756287a976a974a964a9b9a8) = box23069_10_gram22_run0 :=
  box23069_10_gram22_run0_eq

def box23069_10_gram22 : Tree 12 := .close 25 0x70627642704260427032423140312130321043a9a39843a7217373a9a3b8b398429771857194756287a976a974a964a9b9a8
private theorem box23069_10_gram22_checked : box23069_10_gram22.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box23069_10_gram22_run (by decide +kernel)

private def box23069_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram21_right.bind (run row23069Orientation.signs 32 0x843232718241432121307120321084ba7194709491842184b47391434382428182414031432184ba43bab4a9a3b8b3984297b487829687a986a974a943a9b9a892a792a6))).map Grid.toRows)
private def box23069_10_gram23_run0 : Option (Grid 12) := box23069_10_gram23_run0Rows.map Grid.ofRows
private theorem box23069_10_gram23_run0_eq : (box23069_10_gram21_right.bind (run row23069Orientation.signs 32 0x843232718241432121307120321084ba7194709491842184b47391434382428182414031432184ba43bab4a9a3b8b3984297b487829687a986a974a943a9b9a892a792a6)) = box23069_10_gram23_run0 := by decide +kernel

private def box23069_10_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram23_run0.bind (run row23069Orientation.signs 2 0x84323271))).map Grid.toRows)
private def box23069_10_gram23_run32 : Option (Grid 12) := box23069_10_gram23_run32Rows.map Grid.ofRows
private theorem box23069_10_gram23_run32_eq : (box23069_10_gram23_run0.bind (run row23069Orientation.signs 2 0x84323271)) = box23069_10_gram23_run32 := by decide +kernel

private theorem box23069_10_gram23_run : box23069_10_gram21_right.bind (run row23069Orientation.signs 34 0x843232718241432121307120321084ba7194709491842184b47391434382428182414031432184ba43bab4a9a3b8b3984297b487829687a986a974a943a9b9a892a792a6) = box23069_10_gram23_run32 :=
  run_from_eq row23069Orientation.signs 32 2 0x843232718241432121307120321084ba7194709491842184b47391434382428182414031432184ba43bab4a9a3b8b3984297b487829687a986a974a943a9b9a892a792a6 box23069_10_gram23_run0_eq (box23069_10_gram23_run32_eq)

def box23069_10_gram23 : Tree 12 := .close 34 0x843232718241432121307120321084ba7194709491842184b47391434382428182414031432184ba43bab4a9a3b8b3984297b487829687a986a974a943a9b9a892a792a6
private theorem box23069_10_gram23_checked : box23069_10_gram23.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box23069_10_gram23_run (by decide +kernel)

def box23069_10_gram21 : Tree 12 := .split 10 0x4281825365b282b9b253b398b9a8829691849183 9 10 (89730283335300) box23069_10_gram22 box23069_10_gram23
private theorem box23069_10_gram21_checked : box23069_10_gram21.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box23069_10_gram21_run box23069_10_gram21_left_eq box23069_10_gram21_right_eq box23069_10_gram22_checked box23069_10_gram23_checked

private def box23069_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram20_right.bind (run row23069Orientation.signs 21 0xa5b3a385a5b3a597829665b2956292b6b25365b282b9b398b487b25387a986a9b9a8a598b398a3989583))).map Grid.toRows)
private def box23069_10_gram24_run0 : Option (Grid 12) := box23069_10_gram24_run0Rows.map Grid.ofRows
private theorem box23069_10_gram24_run0_eq : (box23069_10_gram20_right.bind (run row23069Orientation.signs 21 0xa5b3a385a5b3a597829665b2956292b6b25365b282b9b398b487b25387a986a9b9a8a598b398a3989583)) = box23069_10_gram24_run0 := by decide +kernel

private theorem box23069_10_gram24_run : box23069_10_gram20_right.bind (run row23069Orientation.signs 21 0xa5b3a385a5b3a597829665b2956292b6b25365b282b9b398b487b25387a986a9b9a8a598b398a3989583) = box23069_10_gram24_run0 :=
  box23069_10_gram24_run0_eq

private def box23069_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram24_run0 0 0 9 10 (89730283335300) false).map Grid.toRows)
private def box23069_10_gram24_left : Option (Grid 12) := box23069_10_gram24_leftRows.map Grid.ofRows
private theorem box23069_10_gram24_left_eq : splitChild? row23069Orientation.signs box23069_10_gram24_run0 0 0 9 10 (89730283335300) false = box23069_10_gram24_left := by decide +kernel

private def box23069_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram24_run0 0 0 9 10 (89730283335300) true).map Grid.toRows)
private def box23069_10_gram24_right : Option (Grid 12) := box23069_10_gram24_rightRows.map Grid.ofRows
private theorem box23069_10_gram24_right_eq : splitChild? row23069Orientation.signs box23069_10_gram24_run0 0 0 9 10 (89730283335300) true = box23069_10_gram24_right := by decide +kernel

private def box23069_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram24_left.bind (run row23069Orientation.signs 32 0xa1b8b1a8b1a581a5a185a1949154a5b38193958391539143438254814281824143212130321085ba84ba5398a5975497b4874287879521849583825385ba84bab4a9539895a7a5974297b487756287a976a974a943a9))).map Grid.toRows)
private def box23069_10_gram25_run0 : Option (Grid 12) := box23069_10_gram25_run0Rows.map Grid.ofRows
private theorem box23069_10_gram25_run0_eq : (box23069_10_gram24_left.bind (run row23069Orientation.signs 32 0xa1b8b1a8b1a581a5a185a1949154a5b38193958391539143438254814281824143212130321085ba84ba5398a5975497b4874287879521849583825385ba84bab4a9539895a7a5974297b487756287a976a974a943a9)) = box23069_10_gram25_run0 := by decide +kernel

private def box23069_10_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram25_run0.bind (run row23069Orientation.signs 11 0xa1b8b1a8b1a581a5a185a1949154a5b3819395839153))).map Grid.toRows)
private def box23069_10_gram25_run32 : Option (Grid 12) := box23069_10_gram25_run32Rows.map Grid.ofRows
private theorem box23069_10_gram25_run32_eq : (box23069_10_gram25_run0.bind (run row23069Orientation.signs 11 0xa1b8b1a8b1a581a5a185a1949154a5b3819395839153)) = box23069_10_gram25_run32 := by decide +kernel

private theorem box23069_10_gram25_run : box23069_10_gram24_left.bind (run row23069Orientation.signs 43 0xa1b8b1a8b1a581a5a185a1949154a5b38193958391539143438254814281824143212130321085ba84ba5398a5975497b4874287879521849583825385ba84bab4a9539895a7a5974297b487756287a976a974a943a9) = box23069_10_gram25_run32 :=
  run_from_eq row23069Orientation.signs 32 11 0xa1b8b1a8b1a581a5a185a1949154a5b38193958391539143438254814281824143212130321085ba84ba5398a5975497b4874287879521849583825385ba84bab4a9539895a7a5974297b487756287a976a974a943a9 box23069_10_gram25_run0_eq (box23069_10_gram25_run32_eq)

def box23069_10_gram25 : Tree 12 := .close 43 0xa1b8b1a8b1a581a5a185a1949154a5b38193958391539143438254814281824143212130321085ba84ba5398a5975497b4874287879521849583825385ba84bab4a9539895a7a5974297b487756287a976a974a943a9
private theorem box23069_10_gram25_checked : box23069_10_gram25.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box23069_10_gram25_run (by decide +kernel)

private def box23069_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram24_right.bind (run row23069Orientation.signs 23 0x321032ba21baa1b8b398a297b18792b6b175a194918471847182756284bab7a987a976a9b4a974a982a9b9a8a297))).map Grid.toRows)
private def box23069_10_gram26_run0 : Option (Grid 12) := box23069_10_gram26_run0Rows.map Grid.ofRows
private theorem box23069_10_gram26_run0_eq : (box23069_10_gram24_right.bind (run row23069Orientation.signs 23 0x321032ba21baa1b8b398a297b18792b6b175a194918471847182756284bab7a987a976a9b4a974a982a9b9a8a297)) = box23069_10_gram26_run0 := by decide +kernel

private theorem box23069_10_gram26_run : box23069_10_gram24_right.bind (run row23069Orientation.signs 23 0x321032ba21baa1b8b398a297b18792b6b175a194918471847182756284bab7a987a976a9b4a974a982a9b9a8a297) = box23069_10_gram26_run0 :=
  box23069_10_gram26_run0_eq

def box23069_10_gram26 : Tree 12 := .close 23 0x321032ba21baa1b8b398a297b18792b6b175a194918471847182756284bab7a987a976a9b4a974a982a9b9a8a297
private theorem box23069_10_gram26_checked : box23069_10_gram26.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box23069_10_gram26_run (by decide +kernel)

def box23069_10_gram24 : Tree 12 := .split 21 0xa5b3a385a5b3a597829665b2956292b6b25365b282b9b398b487b25387a986a9b9a8a598b398a3989583 9 10 (89730283335300) box23069_10_gram25 box23069_10_gram26
private theorem box23069_10_gram24_checked : box23069_10_gram24.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box23069_10_gram24_run box23069_10_gram24_left_eq box23069_10_gram24_right_eq box23069_10_gram25_checked box23069_10_gram26_checked

def box23069_10_gram20 : Tree 12 := .split 7 0x763286a963a9b9a892a7429792a6 8 9 (105467552295054) box23069_10_gram21 box23069_10_gram24
private theorem box23069_10_gram20_checked : box23069_10_gram20.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box23069_10_gram20_run box23069_10_gram20_left_eq box23069_10_gram20_right_eq box23069_10_gram21_checked box23069_10_gram24_checked

def box23069_10_gram12 : Tree 12 := .split 0 0x0 9 10 (81022866038644) box23069_10_gram13 box23069_10_gram20
private theorem box23069_10_gram12_checked : box23069_10_gram12.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box23069_10_gram12_run box23069_10_gram12_left_eq box23069_10_gram12_right_eq box23069_10_gram13_checked box23069_10_gram20_checked

def box23069_10_gram6 : Tree 12 := .split 0 0x0 8 9 (95074690371571) box23069_10_gram7 box23069_10_gram12
private theorem box23069_10_gram6_checked : box23069_10_gram6.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box23069_10_gram6_run box23069_10_gram6_left_eq box23069_10_gram6_right_eq box23069_10_gram7_checked box23069_10_gram12_checked

def box23069_10_gram4 : Tree 12 := .split 0 0x0 9 10 (63608031445333) box23069_10_gram5 box23069_10_gram6
private theorem box23069_10_gram4_checked : box23069_10_gram4.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box23069_10_gram4_run box23069_10_gram4_left_eq box23069_10_gram4_right_eq box23069_10_gram5_checked box23069_10_gram6_checked

def box23069_10_gram2 : Tree 12 := .split 3 0x7120709474a9 8 9 (74288966524605) box23069_10_gram3 box23069_10_gram4
private theorem box23069_10_gram2_checked : box23069_10_gram2.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box23069_10_gram2_run box23069_10_gram2_left_eq box23069_10_gram2_right_eq box23069_10_gram3_checked box23069_10_gram4_checked

private def box23069_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram1_right.bind (run row23069Orientation.signs 32 0xa1b8b1a8a197b1a581a591a4a194a5b391434382a532a132713282a14281432182a02130a3207120321085bab3a943a9a3b8b3a8a297429792a6a194a0942184a5b391a3a2738253a532428182a032a0a690a32082b974a9b3a9a3b8b3a892a790a7a297429792a642a6a094b9a3a273b253a072a690a960a32074a9b3a9a3b8b3a892a790a7a29792a6a385a094a573a273a072a532a690a960a320b3a990a7a29792a6a27370a2a372a072a690a960a320a29792a6a094))).map Grid.toRows)
private def box23069_10_gram27_run0 : Option (Grid 12) := box23069_10_gram27_run0Rows.map Grid.ofRows
private theorem box23069_10_gram27_run0_eq : (box23069_10_gram1_right.bind (run row23069Orientation.signs 32 0xa1b8b1a8a197b1a581a591a4a194a5b391434382a532a132713282a14281432182a02130a3207120321085bab3a943a9a3b8b3a8a297429792a6a194a0942184a5b391a3a2738253a532428182a032a0a690a32082b974a9b3a9a3b8b3a892a790a7a297429792a642a6a094b9a3a273b253a072a690a960a32074a9b3a9a3b8b3a892a790a7a29792a6a385a094a573a273a072a532a690a960a320b3a990a7a29792a6a27370a2a372a072a690a960a320a29792a6a094)) = box23069_10_gram27_run0 := by decide +kernel

private def box23069_10_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram27_run0.bind (run row23069Orientation.signs 32 0xa1b8b1a8a197b1a581a591a4a194a5b391434382a532a132713282a14281432182a02130a3207120321085bab3a943a9a3b8b3a8a297429792a6a194a0942184a5b391a3a2738253a532428182a032a0a690a32082b974a9b3a9a3b8b3a892a790a7a297429792a642a6a094b9a3a273b253a072a690a960))).map Grid.toRows)
private def box23069_10_gram27_run32 : Option (Grid 12) := box23069_10_gram27_run32Rows.map Grid.ofRows
private theorem box23069_10_gram27_run32_eq : (box23069_10_gram27_run0.bind (run row23069Orientation.signs 32 0xa1b8b1a8a197b1a581a591a4a194a5b391434382a532a132713282a14281432182a02130a3207120321085bab3a943a9a3b8b3a8a297429792a6a194a0942184a5b391a3a2738253a532428182a032a0a690a32082b974a9b3a9a3b8b3a892a790a7a297429792a642a6a094b9a3a273b253a072a690a960)) = box23069_10_gram27_run32 := by decide +kernel

private def box23069_10_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram27_run32.bind (run row23069Orientation.signs 28 0xa1b8b1a8a197b1a581a591a4a194a5b391434382a532a132713282a14281432182a02130a3207120321085bab3a943a9a3b8b3a8a2974297))).map Grid.toRows)
private def box23069_10_gram27_run64 : Option (Grid 12) := box23069_10_gram27_run64Rows.map Grid.ofRows
private theorem box23069_10_gram27_run64_eq : (box23069_10_gram27_run32.bind (run row23069Orientation.signs 28 0xa1b8b1a8a197b1a581a591a4a194a5b391434382a532a132713282a14281432182a02130a3207120321085bab3a943a9a3b8b3a8a2974297)) = box23069_10_gram27_run64 := by decide +kernel

private theorem box23069_10_gram27_run : box23069_10_gram1_right.bind (run row23069Orientation.signs 92 0xa1b8b1a8a197b1a581a591a4a194a5b391434382a532a132713282a14281432182a02130a3207120321085bab3a943a9a3b8b3a8a297429792a6a194a0942184a5b391a3a2738253a532428182a032a0a690a32082b974a9b3a9a3b8b3a892a790a7a297429792a642a6a094b9a3a273b253a072a690a960a32074a9b3a9a3b8b3a892a790a7a29792a6a385a094a573a273a072a532a690a960a320b3a990a7a29792a6a27370a2a372a072a690a960a320a29792a6a094) = box23069_10_gram27_run64 :=
  run_from_eq row23069Orientation.signs 32 60 0xa1b8b1a8a197b1a581a591a4a194a5b391434382a532a132713282a14281432182a02130a3207120321085bab3a943a9a3b8b3a8a297429792a6a194a0942184a5b391a3a2738253a532428182a032a0a690a32082b974a9b3a9a3b8b3a892a790a7a297429792a642a6a094b9a3a273b253a072a690a960a32074a9b3a9a3b8b3a892a790a7a29792a6a385a094a573a273a072a532a690a960a320b3a990a7a29792a6a27370a2a372a072a690a960a320a29792a6a094 box23069_10_gram27_run0_eq (run_from_eq row23069Orientation.signs 32 28 0xa1b8b1a8a197b1a581a591a4a194a5b391434382a532a132713282a14281432182a02130a3207120321085bab3a943a9a3b8b3a8a297429792a6a194a0942184a5b391a3a2738253a532428182a032a0a690a32082b974a9b3a9a3b8b3a892a790a7a297429792a642a6a094b9a3a273b253a072a690a960 box23069_10_gram27_run32_eq (box23069_10_gram27_run64_eq))

def box23069_10_gram27 : Tree 12 := .close 92 0xa1b8b1a8a197b1a581a591a4a194a5b391434382a532a132713282a14281432182a02130a3207120321085bab3a943a9a3b8b3a8a297429792a6a194a0942184a5b391a3a2738253a532428182a032a0a690a32082b974a9b3a9a3b8b3a892a790a7a297429792a642a6a094b9a3a273b253a072a690a960a32074a9b3a9a3b8b3a892a790a7a29792a6a385a094a573a273a072a532a690a960a320b3a990a7a29792a6a27370a2a372a072a690a960a320a29792a6a094
private theorem box23069_10_gram27_checked : box23069_10_gram27.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box23069_10_gram27_run (by decide +kernel)

def box23069_10_gram1 : Tree 12 := .split 18 0x213032102153703221303210215321303210215321303210215321303210215321303210 9 10 (98437700631956) box23069_10_gram2 box23069_10_gram27
theorem box23069_10_gram1_checked : box23069_10_gram1.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box23069_10_gram1_run box23069_10_gram1_left_eq box23069_10_gram1_right_eq box23069_10_gram2_checked box23069_10_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
