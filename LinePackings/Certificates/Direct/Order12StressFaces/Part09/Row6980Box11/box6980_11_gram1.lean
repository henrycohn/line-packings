module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box11.Bounds

/-! # Gram checks for row 6980 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box6980_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram0_left.bind (run row6980Orientation.signs 8 0x3210326121303210326121303210326121303210))).map Grid.toRows)
private def box6980_11_gram1_run0 : Option (Grid 12) := box6980_11_gram1_run0Rows.map Grid.ofRows
private theorem box6980_11_gram1_run0_eq : (box6980_11_gram0_left.bind (run row6980Orientation.signs 8 0x3210326121303210326121303210326121303210)) = box6980_11_gram1_run0 := by decide +kernel

private def box6980_11_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram1_run0.bind (run row6980Orientation.signs 2 0x32103261))).map Grid.toRows)
private def box6980_11_gram1_run8 : Option (Grid 12) := box6980_11_gram1_run8Rows.map Grid.ofRows
private theorem box6980_11_gram1_run8_eq : (box6980_11_gram1_run0.bind (run row6980Orientation.signs 2 0x32103261)) = box6980_11_gram1_run8 := by decide +kernel

private theorem box6980_11_gram1_run : box6980_11_gram0_left.bind (run row6980Orientation.signs 10 0x3210326121303210326121303210326121303210) = box6980_11_gram1_run8 :=
  run_from_eq row6980Orientation.signs 8 2 0x3210326121303210326121303210326121303210 box6980_11_gram1_run0_eq (box6980_11_gram1_run8_eq)

private def box6980_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram1_run8 0 0 3 4 (113776093153319) false).map Grid.toRows)
private def box6980_11_gram1_left : Option (Grid 12) := box6980_11_gram1_leftRows.map Grid.ofRows
private theorem box6980_11_gram1_left_eq : splitChild? row6980Orientation.signs box6980_11_gram1_run8 0 0 3 4 (113776093153319) false = box6980_11_gram1_left := by decide +kernel

private def box6980_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram1_run8 0 0 3 4 (113776093153319) true).map Grid.toRows)
private def box6980_11_gram1_right : Option (Grid 12) := box6980_11_gram1_rightRows.map Grid.ofRows
private theorem box6980_11_gram1_right_eq : splitChild? row6980Orientation.signs box6980_11_gram1_run8 0 0 3 4 (113776093153319) true = box6980_11_gram1_right := by decide +kernel

private theorem box6980_11_gram2_run : box6980_11_gram1_left.bind (run row6980Orientation.signs 0 0x0) = box6980_11_gram1_left :=
  run_from_zero row6980Orientation.signs 0 box6980_11_gram1_left

private def box6980_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram1_left 0 0 3 5 (-126324774285290) false).map Grid.toRows)
private def box6980_11_gram2_left : Option (Grid 12) := box6980_11_gram2_leftRows.map Grid.ofRows
private theorem box6980_11_gram2_left_eq : splitChild? row6980Orientation.signs box6980_11_gram1_left 0 0 3 5 (-126324774285290) false = box6980_11_gram2_left := by decide +kernel

private def box6980_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram1_left 0 0 3 5 (-126324774285290) true).map Grid.toRows)
private def box6980_11_gram2_right : Option (Grid 12) := box6980_11_gram2_rightRows.map Grid.ofRows
private theorem box6980_11_gram2_right_eq : splitChild? row6980Orientation.signs box6980_11_gram1_left 0 0 3 5 (-126324774285290) true = box6980_11_gram2_right := by decide +kernel

private def box6980_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram2_left.bind (run row6980Orientation.signs 4 0x6185518365735163))).map Grid.toRows)
private def box6980_11_gram3_run0 : Option (Grid 12) := box6980_11_gram3_run0Rows.map Grid.ofRows
private theorem box6980_11_gram3_run0_eq : (box6980_11_gram2_left.bind (run row6980Orientation.signs 4 0x6185518365735163)) = box6980_11_gram3_run0 := by decide +kernel

private theorem box6980_11_gram3_run : box6980_11_gram2_left.bind (run row6980Orientation.signs 4 0x6185518365735163) = box6980_11_gram3_run0 :=
  box6980_11_gram3_run0_eq

def box6980_11_gram3 : Tree 12 := .close 4 0x6185518365735163
private theorem box6980_11_gram3_checked : box6980_11_gram3.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box6980_11_gram3_run (by decide +kernel)

private def box6980_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram2_right.bind (run row6980Orientation.signs 8 0x817551835371518353715183537151835371))).map Grid.toRows)
private def box6980_11_gram4_run0 : Option (Grid 12) := box6980_11_gram4_run0Rows.map Grid.ofRows
private theorem box6980_11_gram4_run0_eq : (box6980_11_gram2_right.bind (run row6980Orientation.signs 8 0x817551835371518353715183537151835371)) = box6980_11_gram4_run0 := by decide +kernel

private def box6980_11_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram4_run0.bind (run row6980Orientation.signs 1 0x8175))).map Grid.toRows)
private def box6980_11_gram4_run8 : Option (Grid 12) := box6980_11_gram4_run8Rows.map Grid.ofRows
private theorem box6980_11_gram4_run8_eq : (box6980_11_gram4_run0.bind (run row6980Orientation.signs 1 0x8175)) = box6980_11_gram4_run8 := by decide +kernel

private theorem box6980_11_gram4_run : box6980_11_gram2_right.bind (run row6980Orientation.signs 9 0x817551835371518353715183537151835371) = box6980_11_gram4_run8 :=
  run_from_eq row6980Orientation.signs 8 1 0x817551835371518353715183537151835371 box6980_11_gram4_run0_eq (box6980_11_gram4_run8_eq)

private def box6980_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram4_run8 0 0 3 4 (69636031779208) false).map Grid.toRows)
private def box6980_11_gram4_left : Option (Grid 12) := box6980_11_gram4_leftRows.map Grid.ofRows
private theorem box6980_11_gram4_left_eq : splitChild? row6980Orientation.signs box6980_11_gram4_run8 0 0 3 4 (69636031779208) false = box6980_11_gram4_left := by decide +kernel

private def box6980_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram4_run8 0 0 3 4 (69636031779208) true).map Grid.toRows)
private def box6980_11_gram4_right : Option (Grid 12) := box6980_11_gram4_rightRows.map Grid.ofRows
private theorem box6980_11_gram4_right_eq : splitChild? row6980Orientation.signs box6980_11_gram4_run8 0 0 3 4 (69636031779208) true = box6980_11_gram4_right := by decide +kernel

private theorem box6980_11_gram5_run : box6980_11_gram4_left.bind (run row6980Orientation.signs 0 0x0) = box6980_11_gram4_left :=
  run_from_zero row6980Orientation.signs 0 box6980_11_gram4_left

private def box6980_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram4_left 0 0 3 5 (-89720958778609) false).map Grid.toRows)
private def box6980_11_gram5_left : Option (Grid 12) := box6980_11_gram5_leftRows.map Grid.ofRows
private theorem box6980_11_gram5_left_eq : splitChild? row6980Orientation.signs box6980_11_gram4_left 0 0 3 5 (-89720958778609) false = box6980_11_gram5_left := by decide +kernel

private def box6980_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram4_left 0 0 3 5 (-89720958778609) true).map Grid.toRows)
private def box6980_11_gram5_right : Option (Grid 12) := box6980_11_gram5_rightRows.map Grid.ofRows
private theorem box6980_11_gram5_right_eq : splitChild? row6980Orientation.signs box6980_11_gram4_left 0 0 3 5 (-89720958778609) true = box6980_11_gram5_right := by decide +kernel

private def box6980_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram5_left.bind (run row6980Orientation.signs 8 0x817572512170873070637651725121707063615376517251803150318175718351838753))).map Grid.toRows)
private def box6980_11_gram6_run0 : Option (Grid 12) := box6980_11_gram6_run0Rows.map Grid.ofRows
private theorem box6980_11_gram6_run0_eq : (box6980_11_gram5_left.bind (run row6980Orientation.signs 8 0x817572512170873070637651725121707063615376517251803150318175718351838753)) = box6980_11_gram6_run0 := by decide +kernel

private def box6980_11_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram6_run0.bind (run row6980Orientation.signs 8 0x8175725121708730706376517251217070636153))).map Grid.toRows)
private def box6980_11_gram6_run8 : Option (Grid 12) := box6980_11_gram6_run8Rows.map Grid.ofRows
private theorem box6980_11_gram6_run8_eq : (box6980_11_gram6_run0.bind (run row6980Orientation.signs 8 0x8175725121708730706376517251217070636153)) = box6980_11_gram6_run8 := by decide +kernel

private def box6980_11_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram6_run8.bind (run row6980Orientation.signs 2 0x81757251))).map Grid.toRows)
private def box6980_11_gram6_run16 : Option (Grid 12) := box6980_11_gram6_run16Rows.map Grid.ofRows
private theorem box6980_11_gram6_run16_eq : (box6980_11_gram6_run8.bind (run row6980Orientation.signs 2 0x81757251)) = box6980_11_gram6_run16 := by decide +kernel

private theorem box6980_11_gram6_run : box6980_11_gram5_left.bind (run row6980Orientation.signs 18 0x817572512170873070637651725121707063615376517251803150318175718351838753) = box6980_11_gram6_run16 :=
  run_from_eq row6980Orientation.signs 8 10 0x817572512170873070637651725121707063615376517251803150318175718351838753 box6980_11_gram6_run0_eq (run_from_eq row6980Orientation.signs 8 2 0x8175725121708730706376517251217070636153 box6980_11_gram6_run8_eq (box6980_11_gram6_run16_eq))

private def box6980_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram6_run16 0 0 3 4 (47566001092153) false).map Grid.toRows)
private def box6980_11_gram6_left : Option (Grid 12) := box6980_11_gram6_leftRows.map Grid.ofRows
private theorem box6980_11_gram6_left_eq : splitChild? row6980Orientation.signs box6980_11_gram6_run16 0 0 3 4 (47566001092153) false = box6980_11_gram6_left := by decide +kernel

private def box6980_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram6_run16 0 0 3 4 (47566001092153) true).map Grid.toRows)
private def box6980_11_gram6_right : Option (Grid 12) := box6980_11_gram6_rightRows.map Grid.ofRows
private theorem box6980_11_gram6_right_eq : splitChild? row6980Orientation.signs box6980_11_gram6_run16 0 0 3 4 (47566001092153) true = box6980_11_gram6_right := by decide +kernel

private theorem box6980_11_gram7_run : box6980_11_gram6_left.bind (run row6980Orientation.signs 0 0x0) = box6980_11_gram6_left :=
  run_from_zero row6980Orientation.signs 0 box6980_11_gram6_left

private def box6980_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram6_left 0 0 3 5 (-108022866531950) false).map Grid.toRows)
private def box6980_11_gram7_left : Option (Grid 12) := box6980_11_gram7_leftRows.map Grid.ofRows
private theorem box6980_11_gram7_left_eq : splitChild? row6980Orientation.signs box6980_11_gram6_left 0 0 3 5 (-108022866531950) false = box6980_11_gram7_left := by decide +kernel

private def box6980_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram6_left 0 0 3 5 (-108022866531950) true).map Grid.toRows)
private def box6980_11_gram7_right : Option (Grid 12) := box6980_11_gram7_rightRows.map Grid.ofRows
private theorem box6980_11_gram7_right_eq : splitChild? row6980Orientation.signs box6980_11_gram6_left 0 0 3 5 (-108022866531950) true = box6980_11_gram7_right := by decide +kernel

private def box6980_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram7_left.bind (run row6980Orientation.signs 5 0x31858175718351838753))).map Grid.toRows)
private def box6980_11_gram8_run0 : Option (Grid 12) := box6980_11_gram8_run0Rows.map Grid.ofRows
private theorem box6980_11_gram8_run0_eq : (box6980_11_gram7_left.bind (run row6980Orientation.signs 5 0x31858175718351838753)) = box6980_11_gram8_run0 := by decide +kernel

private theorem box6980_11_gram8_run : box6980_11_gram7_left.bind (run row6980Orientation.signs 5 0x31858175718351838753) = box6980_11_gram8_run0 :=
  box6980_11_gram8_run0_eq

def box6980_11_gram8 : Tree 12 := .close 5 0x31858175718351838753
private theorem box6980_11_gram8_checked : box6980_11_gram8.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box6980_11_gram8_run (by decide +kernel)

private def box6980_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram7_right.bind (run row6980Orientation.signs 4 0x3185817551838753))).map Grid.toRows)
private def box6980_11_gram9_run0 : Option (Grid 12) := box6980_11_gram9_run0Rows.map Grid.ofRows
private theorem box6980_11_gram9_run0_eq : (box6980_11_gram7_right.bind (run row6980Orientation.signs 4 0x3185817551838753)) = box6980_11_gram9_run0 := by decide +kernel

private theorem box6980_11_gram9_run : box6980_11_gram7_right.bind (run row6980Orientation.signs 4 0x3185817551838753) = box6980_11_gram9_run0 :=
  box6980_11_gram9_run0_eq

def box6980_11_gram9 : Tree 12 := .close 4 0x3185817551838753
private theorem box6980_11_gram9_checked : box6980_11_gram9.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box6980_11_gram9_run (by decide +kernel)

def box6980_11_gram7 : Tree 12 := .split 0 0x0 3 5 (-108022866531950) box6980_11_gram8 box6980_11_gram9
private theorem box6980_11_gram7_checked : box6980_11_gram7.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box6980_11_gram7_run box6980_11_gram7_left_eq box6980_11_gram7_right_eq box6980_11_gram8_checked box6980_11_gram9_checked

private def box6980_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram6_right.bind (run row6980Orientation.signs 8 0x8351534154318175538454837183518381438490907292709740978595439043907290529071904197859385928595435498938595435498725195418270217054989143725195415431217074309384548391437251843140312170))).map Grid.toRows)
private def box6980_11_gram10_run0 : Option (Grid 12) := box6980_11_gram10_run0Rows.map Grid.ofRows
private theorem box6980_11_gram10_run0_eq : (box6980_11_gram6_right.bind (run row6980Orientation.signs 8 0x8351534154318175538454837183518381438490907292709740978595439043907290529071904197859385928595435498938595435498725195418270217054989143725195415431217074309384548391437251843140312170)) = box6980_11_gram10_run0 := by decide +kernel

private def box6980_11_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram10_run0.bind (run row6980Orientation.signs 8 0x83515341543181755384548371835183814384909072927097409785954390439072905290719041978593859285954354989385954354987251954182702170549891437251954154312170))).map Grid.toRows)
private def box6980_11_gram10_run8 : Option (Grid 12) := box6980_11_gram10_run8Rows.map Grid.ofRows
private theorem box6980_11_gram10_run8_eq : (box6980_11_gram10_run0.bind (run row6980Orientation.signs 8 0x83515341543181755384548371835183814384909072927097409785954390439072905290719041978593859285954354989385954354987251954182702170549891437251954154312170)) = box6980_11_gram10_run8 := by decide +kernel

private def box6980_11_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram10_run8.bind (run row6980Orientation.signs 8 0x835153415431817553845483718351838143849090729270974097859543904390729052907190419785938592859543549893859543549872519541))).map Grid.toRows)
private def box6980_11_gram10_run16 : Option (Grid 12) := box6980_11_gram10_run16Rows.map Grid.ofRows
private theorem box6980_11_gram10_run16_eq : (box6980_11_gram10_run8.bind (run row6980Orientation.signs 8 0x835153415431817553845483718351838143849090729270974097859543904390729052907190419785938592859543549893859543549872519541)) = box6980_11_gram10_run16 := by decide +kernel

private def box6980_11_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram10_run16.bind (run row6980Orientation.signs 8 0x8351534154318175538454837183518381438490907292709740978595439043907290529071904197859385))).map Grid.toRows)
private def box6980_11_gram10_run24 : Option (Grid 12) := box6980_11_gram10_run24Rows.map Grid.ofRows
private theorem box6980_11_gram10_run24_eq : (box6980_11_gram10_run16.bind (run row6980Orientation.signs 8 0x8351534154318175538454837183518381438490907292709740978595439043907290529071904197859385)) = box6980_11_gram10_run24 := by decide +kernel

private def box6980_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram10_run24.bind (run row6980Orientation.signs 8 0x83515341543181755384548371835183814384909072927097409785))).map Grid.toRows)
private def box6980_11_gram10_run32 : Option (Grid 12) := box6980_11_gram10_run32Rows.map Grid.ofRows
private theorem box6980_11_gram10_run32_eq : (box6980_11_gram10_run24.bind (run row6980Orientation.signs 8 0x83515341543181755384548371835183814384909072927097409785)) = box6980_11_gram10_run32 := by decide +kernel

private def box6980_11_gram10_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram10_run32.bind (run row6980Orientation.signs 6 0x835153415431817553845483))).map Grid.toRows)
private def box6980_11_gram10_run40 : Option (Grid 12) := box6980_11_gram10_run40Rows.map Grid.ofRows
private theorem box6980_11_gram10_run40_eq : (box6980_11_gram10_run32.bind (run row6980Orientation.signs 6 0x835153415431817553845483)) = box6980_11_gram10_run40 := by decide +kernel

private theorem box6980_11_gram10_run : box6980_11_gram6_right.bind (run row6980Orientation.signs 46 0x8351534154318175538454837183518381438490907292709740978595439043907290529071904197859385928595435498938595435498725195418270217054989143725195415431217074309384548391437251843140312170) = box6980_11_gram10_run40 :=
  run_from_eq row6980Orientation.signs 8 38 0x8351534154318175538454837183518381438490907292709740978595439043907290529071904197859385928595435498938595435498725195418270217054989143725195415431217074309384548391437251843140312170 box6980_11_gram10_run0_eq (run_from_eq row6980Orientation.signs 8 30 0x83515341543181755384548371835183814384909072927097409785954390439072905290719041978593859285954354989385954354987251954182702170549891437251954154312170 box6980_11_gram10_run8_eq (run_from_eq row6980Orientation.signs 8 22 0x835153415431817553845483718351838143849090729270974097859543904390729052907190419785938592859543549893859543549872519541 box6980_11_gram10_run16_eq (run_from_eq row6980Orientation.signs 8 14 0x8351534154318175538454837183518381438490907292709740978595439043907290529071904197859385 box6980_11_gram10_run24_eq (run_from_eq row6980Orientation.signs 8 6 0x83515341543181755384548371835183814384909072927097409785 box6980_11_gram10_run32_eq (box6980_11_gram10_run40_eq)))))

def box6980_11_gram10 : Tree 12 := .close 46 0x8351534154318175538454837183518381438490907292709740978595439043907290529071904197859385928595435498938595435498725195418270217054989143725195415431217074309384548391437251843140312170
private theorem box6980_11_gram10_checked : box6980_11_gram10.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box6980_11_gram10_run (by decide +kernel)

def box6980_11_gram6 : Tree 12 := .split 18 0x817572512170873070637651725121707063615376517251803150318175718351838753 3 4 (47566001092153) box6980_11_gram7 box6980_11_gram10
private theorem box6980_11_gram6_checked : box6980_11_gram6.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box6980_11_gram6_run box6980_11_gram6_left_eq box6980_11_gram6_right_eq box6980_11_gram7_checked box6980_11_gram10_checked

private def box6980_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram5_right.bind (run row6980Orientation.signs 8 0x5183537181755183875371535371518371535371))).map Grid.toRows)
private def box6980_11_gram11_run0 : Option (Grid 12) := box6980_11_gram11_run0Rows.map Grid.ofRows
private theorem box6980_11_gram11_run0_eq : (box6980_11_gram5_right.bind (run row6980Orientation.signs 8 0x5183537181755183875371535371518371535371)) = box6980_11_gram11_run0 := by decide +kernel

private def box6980_11_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram11_run0.bind (run row6980Orientation.signs 2 0x51835371))).map Grid.toRows)
private def box6980_11_gram11_run8 : Option (Grid 12) := box6980_11_gram11_run8Rows.map Grid.ofRows
private theorem box6980_11_gram11_run8_eq : (box6980_11_gram11_run0.bind (run row6980Orientation.signs 2 0x51835371)) = box6980_11_gram11_run8 := by decide +kernel

private theorem box6980_11_gram11_run : box6980_11_gram5_right.bind (run row6980Orientation.signs 10 0x5183537181755183875371535371518371535371) = box6980_11_gram11_run8 :=
  run_from_eq row6980Orientation.signs 8 2 0x5183537181755183875371535371518371535371 box6980_11_gram11_run0_eq (box6980_11_gram11_run8_eq)

private def box6980_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram11_run8 0 0 3 4 (47566001092153) false).map Grid.toRows)
private def box6980_11_gram11_left : Option (Grid 12) := box6980_11_gram11_leftRows.map Grid.ofRows
private theorem box6980_11_gram11_left_eq : splitChild? row6980Orientation.signs box6980_11_gram11_run8 0 0 3 4 (47566001092153) false = box6980_11_gram11_left := by decide +kernel

private def box6980_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram11_run8 0 0 3 4 (47566001092153) true).map Grid.toRows)
private def box6980_11_gram11_right : Option (Grid 12) := box6980_11_gram11_rightRows.map Grid.ofRows
private theorem box6980_11_gram11_right_eq : splitChild? row6980Orientation.signs box6980_11_gram11_run8 0 0 3 4 (47566001092153) true = box6980_11_gram11_right := by decide +kernel

private theorem box6980_11_gram12_run : box6980_11_gram11_left.bind (run row6980Orientation.signs 0 0x0) = box6980_11_gram11_left :=
  run_from_zero row6980Orientation.signs 0 box6980_11_gram11_left

private def box6980_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram11_left 0 0 3 5 (-75572508655793) false).map Grid.toRows)
private def box6980_11_gram12_left : Option (Grid 12) := box6980_11_gram12_leftRows.map Grid.ofRows
private theorem box6980_11_gram12_left_eq : splitChild? row6980Orientation.signs box6980_11_gram11_left 0 0 3 5 (-75572508655793) false = box6980_11_gram12_left := by decide +kernel

private def box6980_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram11_left 0 0 3 5 (-75572508655793) true).map Grid.toRows)
private def box6980_11_gram12_right : Option (Grid 12) := box6980_11_gram12_rightRows.map Grid.ofRows
private theorem box6980_11_gram12_right_eq : splitChild? row6980Orientation.signs box6980_11_gram11_left 0 0 3 5 (-75572508655793) true = box6980_11_gram12_right := by decide +kernel

private def box6980_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram12_left.bind (run row6980Orientation.signs 2 0x31855183))).map Grid.toRows)
private def box6980_11_gram13_run0 : Option (Grid 12) := box6980_11_gram13_run0Rows.map Grid.ofRows
private theorem box6980_11_gram13_run0_eq : (box6980_11_gram12_left.bind (run row6980Orientation.signs 2 0x31855183)) = box6980_11_gram13_run0 := by decide +kernel

private theorem box6980_11_gram13_run : box6980_11_gram12_left.bind (run row6980Orientation.signs 2 0x31855183) = box6980_11_gram13_run0 :=
  box6980_11_gram13_run0_eq

def box6980_11_gram13 : Tree 12 := .close 2 0x31855183
private theorem box6980_11_gram13_checked : box6980_11_gram13.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box6980_11_gram13_run (by decide +kernel)

private def box6980_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram12_right.bind (run row6980Orientation.signs 4 0x5371718551737153))).map Grid.toRows)
private def box6980_11_gram14_run0 : Option (Grid 12) := box6980_11_gram14_run0Rows.map Grid.ofRows
private theorem box6980_11_gram14_run0_eq : (box6980_11_gram12_right.bind (run row6980Orientation.signs 4 0x5371718551737153)) = box6980_11_gram14_run0 := by decide +kernel

private theorem box6980_11_gram14_run : box6980_11_gram12_right.bind (run row6980Orientation.signs 4 0x5371718551737153) = box6980_11_gram14_run0 :=
  box6980_11_gram14_run0_eq

def box6980_11_gram14 : Tree 12 := .close 4 0x5371718551737153
private theorem box6980_11_gram14_checked : box6980_11_gram14.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box6980_11_gram14_run (by decide +kernel)

def box6980_11_gram12 : Tree 12 := .split 0 0x0 3 5 (-75572508655793) box6980_11_gram13 box6980_11_gram14
private theorem box6980_11_gram12_checked : box6980_11_gram12.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram11_left = true :=
  Tree.checkToFrom_split_eq box6980_11_gram12_run box6980_11_gram12_left_eq box6980_11_gram12_right_eq box6980_11_gram13_checked box6980_11_gram14_checked

private def box6980_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram11_right.bind (run row6980Orientation.signs 8 0x318553949384537454734351954154315483547391438431))).map Grid.toRows)
private def box6980_11_gram15_run0 : Option (Grid 12) := box6980_11_gram15_run0Rows.map Grid.ofRows
private theorem box6980_11_gram15_run0_eq : (box6980_11_gram11_right.bind (run row6980Orientation.signs 8 0x318553949384537454734351954154315483547391438431)) = box6980_11_gram15_run0 := by decide +kernel

private def box6980_11_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram15_run0.bind (run row6980Orientation.signs 4 0x3185539493845374))).map Grid.toRows)
private def box6980_11_gram15_run8 : Option (Grid 12) := box6980_11_gram15_run8Rows.map Grid.ofRows
private theorem box6980_11_gram15_run8_eq : (box6980_11_gram15_run0.bind (run row6980Orientation.signs 4 0x3185539493845374)) = box6980_11_gram15_run8 := by decide +kernel

private theorem box6980_11_gram15_run : box6980_11_gram11_right.bind (run row6980Orientation.signs 12 0x318553949384537454734351954154315483547391438431) = box6980_11_gram15_run8 :=
  run_from_eq row6980Orientation.signs 8 4 0x318553949384537454734351954154315483547391438431 box6980_11_gram15_run0_eq (box6980_11_gram15_run8_eq)

def box6980_11_gram15 : Tree 12 := .close 12 0x318553949384537454734351954154315483547391438431
private theorem box6980_11_gram15_checked : box6980_11_gram15.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box6980_11_gram15_run (by decide +kernel)

def box6980_11_gram11 : Tree 12 := .split 10 0x5183537181755183875371535371518371535371 3 4 (47566001092153) box6980_11_gram12 box6980_11_gram15
private theorem box6980_11_gram11_checked : box6980_11_gram11.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box6980_11_gram11_run box6980_11_gram11_left_eq box6980_11_gram11_right_eq box6980_11_gram12_checked box6980_11_gram15_checked

def box6980_11_gram5 : Tree 12 := .split 0 0x0 3 5 (-89720958778609) box6980_11_gram6 box6980_11_gram11
private theorem box6980_11_gram5_checked : box6980_11_gram5.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box6980_11_gram5_run box6980_11_gram5_left_eq box6980_11_gram5_right_eq box6980_11_gram6_checked box6980_11_gram11_checked

private def box6980_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram4_right.bind (run row6980Orientation.signs 8 0x61535143435153415498954395418431918351838153537454315421423042105498938484314031))).map Grid.toRows)
private def box6980_11_gram16_run0 : Option (Grid 12) := box6980_11_gram16_run0Rows.map Grid.ofRows
private theorem box6980_11_gram16_run0_eq : (box6980_11_gram4_right.bind (run row6980Orientation.signs 8 0x61535143435153415498954395418431918351838153537454315421423042105498938484314031)) = box6980_11_gram16_run0 := by decide +kernel

private def box6980_11_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram16_run0.bind (run row6980Orientation.signs 8 0x615351434351534154989543954184319183518381535374))).map Grid.toRows)
private def box6980_11_gram16_run8 : Option (Grid 12) := box6980_11_gram16_run8Rows.map Grid.ofRows
private theorem box6980_11_gram16_run8_eq : (box6980_11_gram16_run0.bind (run row6980Orientation.signs 8 0x615351434351534154989543954184319183518381535374)) = box6980_11_gram16_run8 := by decide +kernel

private def box6980_11_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram16_run8.bind (run row6980Orientation.signs 4 0x6153514343515341))).map Grid.toRows)
private def box6980_11_gram16_run16 : Option (Grid 12) := box6980_11_gram16_run16Rows.map Grid.ofRows
private theorem box6980_11_gram16_run16_eq : (box6980_11_gram16_run8.bind (run row6980Orientation.signs 4 0x6153514343515341)) = box6980_11_gram16_run16 := by decide +kernel

private theorem box6980_11_gram16_run : box6980_11_gram4_right.bind (run row6980Orientation.signs 20 0x61535143435153415498954395418431918351838153537454315421423042105498938484314031) = box6980_11_gram16_run16 :=
  run_from_eq row6980Orientation.signs 8 12 0x61535143435153415498954395418431918351838153537454315421423042105498938484314031 box6980_11_gram16_run0_eq (run_from_eq row6980Orientation.signs 8 4 0x615351434351534154989543954184319183518381535374 box6980_11_gram16_run8_eq (box6980_11_gram16_run16_eq))

def box6980_11_gram16 : Tree 12 := .close 20 0x61535143435153415498954395418431918351838153537454315421423042105498938484314031
private theorem box6980_11_gram16_checked : box6980_11_gram16.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box6980_11_gram16_run (by decide +kernel)

def box6980_11_gram4 : Tree 12 := .split 9 0x817551835371518353715183537151835371 3 4 (69636031779208) box6980_11_gram5 box6980_11_gram16
private theorem box6980_11_gram4_checked : box6980_11_gram4.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box6980_11_gram4_run box6980_11_gram4_left_eq box6980_11_gram4_right_eq box6980_11_gram5_checked box6980_11_gram16_checked

def box6980_11_gram2 : Tree 12 := .split 0 0x0 3 5 (-126324774285290) box6980_11_gram3 box6980_11_gram4
private theorem box6980_11_gram2_checked : box6980_11_gram2.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box6980_11_gram2_run box6980_11_gram2_left_eq box6980_11_gram2_right_eq box6980_11_gram3_checked box6980_11_gram4_checked

private def box6980_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram1_right.bind (run row6980Orientation.signs 1 0x3041))).map Grid.toRows)
private def box6980_11_gram17_run0 : Option (Grid 12) := box6980_11_gram17_run0Rows.map Grid.ofRows
private theorem box6980_11_gram17_run0_eq : (box6980_11_gram1_right.bind (run row6980Orientation.signs 1 0x3041)) = box6980_11_gram17_run0 := by decide +kernel

private theorem box6980_11_gram17_run : box6980_11_gram1_right.bind (run row6980Orientation.signs 1 0x3041) = box6980_11_gram17_run0 :=
  box6980_11_gram17_run0_eq

def box6980_11_gram17 : Tree 12 := .close 1 0x3041
private theorem box6980_11_gram17_checked : box6980_11_gram17.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box6980_11_gram17_run (by decide +kernel)

def box6980_11_gram1 : Tree 12 := .split 10 0x3210326121303210326121303210326121303210 3 4 (113776093153319) box6980_11_gram2 box6980_11_gram17
theorem box6980_11_gram1_checked : box6980_11_gram1.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box6980_11_gram1_run box6980_11_gram1_left_eq box6980_11_gram1_right_eq box6980_11_gram2_checked box6980_11_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
