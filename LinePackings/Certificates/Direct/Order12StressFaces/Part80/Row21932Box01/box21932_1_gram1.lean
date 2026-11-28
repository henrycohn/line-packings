module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box01.Bounds

/-! # Gram checks for row 21932 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram0_left.bind (run row21932Orientation.signs 13 0x3210215332102130321021533210215321303210215321303210))).map Grid.toRows)
private def box21932_1_gram1_run0 : Option (Grid 12) := box21932_1_gram1_run0Rows.map Grid.ofRows
private theorem box21932_1_gram1_run0_eq : (box21932_1_gram0_left.bind (run row21932Orientation.signs 13 0x3210215332102130321021533210215321303210215321303210)) = box21932_1_gram1_run0 := by decide +kernel

private theorem box21932_1_gram1_run : box21932_1_gram0_left.bind (run row21932Orientation.signs 13 0x3210215332102130321021533210215321303210215321303210) = box21932_1_gram1_run0 :=
  box21932_1_gram1_run0_eq

private def box21932_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram1_run0 0 0 2 4 (-147920498516174) false).map Grid.toRows)
private def box21932_1_gram1_left : Option (Grid 12) := box21932_1_gram1_leftRows.map Grid.ofRows
private theorem box21932_1_gram1_left_eq : splitChild? row21932Orientation.signs box21932_1_gram1_run0 0 0 2 4 (-147920498516174) false = box21932_1_gram1_left := by decide +kernel

private def box21932_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram1_run0 0 0 2 4 (-147920498516174) true).map Grid.toRows)
private def box21932_1_gram1_right : Option (Grid 12) := box21932_1_gram1_rightRows.map Grid.ofRows
private theorem box21932_1_gram1_right_eq : splitChild? row21932Orientation.signs box21932_1_gram1_run0 0 0 2 4 (-147920498516174) true = box21932_1_gram1_right := by decide +kernel

private def box21932_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram1_left.bind (run row21932Orientation.signs 32 0x504254314031432132502150531043a2504254315310a27443a25042543142313210a27421747164215343a261727642a732a34142313210a274215343a2a142a7324351a3414231542053103210a176a2742174a743a24361727642504243514231432121405420))).map Grid.toRows)
private def box21932_1_gram2_run0 : Option (Grid 12) := box21932_1_gram2_run0Rows.map Grid.ofRows
private theorem box21932_1_gram2_run0_eq : (box21932_1_gram1_left.bind (run row21932Orientation.signs 32 0x504254314031432132502150531043a2504254315310a27443a25042543142313210a27421747164215343a261727642a732a34142313210a274215343a2a142a7324351a3414231542053103210a176a2742174a743a24361727642504243514231432121405420)) = box21932_1_gram2_run0 := by decide +kernel

private def box21932_1_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram2_run0.bind (run row21932Orientation.signs 20 0x504254314031432132502150531043a2504254315310a27443a25042543142313210a27421747164))).map Grid.toRows)
private def box21932_1_gram2_run32 : Option (Grid 12) := box21932_1_gram2_run32Rows.map Grid.ofRows
private theorem box21932_1_gram2_run32_eq : (box21932_1_gram2_run0.bind (run row21932Orientation.signs 20 0x504254314031432132502150531043a2504254315310a27443a25042543142313210a27421747164)) = box21932_1_gram2_run32 := by decide +kernel

private theorem box21932_1_gram2_run : box21932_1_gram1_left.bind (run row21932Orientation.signs 52 0x504254314031432132502150531043a2504254315310a27443a25042543142313210a27421747164215343a261727642a732a34142313210a274215343a2a142a7324351a3414231542053103210a176a2742174a743a24361727642504243514231432121405420) = box21932_1_gram2_run32 :=
  run_from_eq row21932Orientation.signs 32 20 0x504254314031432132502150531043a2504254315310a27443a25042543142313210a27421747164215343a261727642a732a34142313210a274215343a2a142a7324351a3414231542053103210a176a2742174a743a24361727642504243514231432121405420 box21932_1_gram2_run0_eq (box21932_1_gram2_run32_eq)

def box21932_1_gram2 : Tree 12 := .close 52 0x504254314031432132502150531043a2504254315310a27443a25042543142313210a27421747164215343a261727642a732a34142313210a274215343a2a142a7324351a3414231542053103210a176a2742174a743a24361727642504243514231432121405420
private theorem box21932_1_gram2_checked : box21932_1_gram2.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box21932_1_gram2_run (by decide +kernel)

private theorem box21932_1_gram3_run : box21932_1_gram1_right.bind (run row21932Orientation.signs 0 0x0) = box21932_1_gram1_right :=
  run_from_zero row21932Orientation.signs 0 box21932_1_gram1_right

private def box21932_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram1_right 0 0 1 2 (77388515825662) false).map Grid.toRows)
private def box21932_1_gram3_left : Option (Grid 12) := box21932_1_gram3_leftRows.map Grid.ofRows
private theorem box21932_1_gram3_left_eq : splitChild? row21932Orientation.signs box21932_1_gram1_right 0 0 1 2 (77388515825662) false = box21932_1_gram3_left := by decide +kernel

private def box21932_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram1_right 0 0 1 2 (77388515825662) true).map Grid.toRows)
private def box21932_1_gram3_right : Option (Grid 12) := box21932_1_gram3_rightRows.map Grid.ofRows
private theorem box21932_1_gram3_right_eq : splitChild? row21932Orientation.signs box21932_1_gram1_right 0 0 1 2 (77388515825662) true = box21932_1_gram3_right := by decide +kernel

private def box21932_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram3_left.bind (run row21932Orientation.signs 13 0x2153827170213210215353213210215370515421532150213210))).map Grid.toRows)
private def box21932_1_gram4_run0 : Option (Grid 12) := box21932_1_gram4_run0Rows.map Grid.ofRows
private theorem box21932_1_gram4_run0_eq : (box21932_1_gram3_left.bind (run row21932Orientation.signs 13 0x2153827170213210215353213210215370515421532150213210)) = box21932_1_gram4_run0 := by decide +kernel

private theorem box21932_1_gram4_run : box21932_1_gram3_left.bind (run row21932Orientation.signs 13 0x2153827170213210215353213210215370515421532150213210) = box21932_1_gram4_run0 :=
  box21932_1_gram4_run0_eq

private def box21932_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram4_run0 0 0 2 4 (-126315485006334) false).map Grid.toRows)
private def box21932_1_gram4_left : Option (Grid 12) := box21932_1_gram4_leftRows.map Grid.ofRows
private theorem box21932_1_gram4_left_eq : splitChild? row21932Orientation.signs box21932_1_gram4_run0 0 0 2 4 (-126315485006334) false = box21932_1_gram4_left := by decide +kernel

private def box21932_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram4_run0 0 0 2 4 (-126315485006334) true).map Grid.toRows)
private def box21932_1_gram4_right : Option (Grid 12) := box21932_1_gram4_rightRows.map Grid.ofRows
private theorem box21932_1_gram4_right_eq : splitChild? row21932Orientation.signs box21932_1_gram4_run0 0 0 2 4 (-126315485006334) true = box21932_1_gram4_right := by decide +kernel

private def box21932_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram4_left.bind (run row21932Orientation.signs 24 0x43a2a24343a2a142a24343a2a274a24343a2a76194606072a142a042a274617497647064a743617276424351a2415421))).map Grid.toRows)
private def box21932_1_gram5_run0 : Option (Grid 12) := box21932_1_gram5_run0Rows.map Grid.ofRows
private theorem box21932_1_gram5_run0_eq : (box21932_1_gram4_left.bind (run row21932Orientation.signs 24 0x43a2a24343a2a142a24343a2a274a24343a2a76194606072a142a042a274617497647064a743617276424351a2415421)) = box21932_1_gram5_run0 := by decide +kernel

private theorem box21932_1_gram5_run : box21932_1_gram4_left.bind (run row21932Orientation.signs 24 0x43a2a24343a2a142a24343a2a274a24343a2a76194606072a142a042a274617497647064a743617276424351a2415421) = box21932_1_gram5_run0 :=
  box21932_1_gram5_run0_eq

private def box21932_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram5_run0 0 0 1 2 (61636226976986) false).map Grid.toRows)
private def box21932_1_gram5_left : Option (Grid 12) := box21932_1_gram5_leftRows.map Grid.ofRows
private theorem box21932_1_gram5_left_eq : splitChild? row21932Orientation.signs box21932_1_gram5_run0 0 0 1 2 (61636226976986) false = box21932_1_gram5_left := by decide +kernel

private def box21932_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram5_run0 0 0 1 2 (61636226976986) true).map Grid.toRows)
private def box21932_1_gram5_right : Option (Grid 12) := box21932_1_gram5_rightRows.map Grid.ofRows
private theorem box21932_1_gram5_right_eq : splitChild? row21932Orientation.signs box21932_1_gram5_run0 0 0 1 2 (61636226976986) true = box21932_1_gram5_right := by decide +kernel

private def box21932_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram5_left.bind (run row21932Orientation.signs 32 0xa096a9b5a67490839573a0538053a3826072a732a53285327532a032803270329781987182717321321095baa5b9a9b571a4a2749783a243914343a2a342a142a732a532a132a96097609460215095407320432095105310a2749853a743a243437260724072a3428132a0327032827143513251a2415421732153215021))).map Grid.toRows)
private def box21932_1_gram6_run0 : Option (Grid 12) := box21932_1_gram6_run0Rows.map Grid.ofRows
private theorem box21932_1_gram6_run0_eq : (box21932_1_gram5_left.bind (run row21932Orientation.signs 32 0xa096a9b5a67490839573a0538053a3826072a732a53285327532a032803270329781987182717321321095baa5b9a9b571a4a2749783a243914343a2a342a142a732a532a132a96097609460215095407320432095105310a2749853a743a243437260724072a3428132a0327032827143513251a2415421732153215021)) = box21932_1_gram6_run0 := by decide +kernel

private def box21932_1_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram6_run0.bind (run row21932Orientation.signs 31 0xa096a9b5a67490839573a0538053a3826072a732a53285327532a032803270329781987182717321321095baa5b9a9b571a4a2749783a243914343a2a342))).map Grid.toRows)
private def box21932_1_gram6_run32 : Option (Grid 12) := box21932_1_gram6_run32Rows.map Grid.ofRows
private theorem box21932_1_gram6_run32_eq : (box21932_1_gram6_run0.bind (run row21932Orientation.signs 31 0xa096a9b5a67490839573a0538053a3826072a732a53285327532a032803270329781987182717321321095baa5b9a9b571a4a2749783a243914343a2a342)) = box21932_1_gram6_run32 := by decide +kernel

private theorem box21932_1_gram6_run : box21932_1_gram5_left.bind (run row21932Orientation.signs 63 0xa096a9b5a67490839573a0538053a3826072a732a53285327532a032803270329781987182717321321095baa5b9a9b571a4a2749783a243914343a2a342a142a732a532a132a96097609460215095407320432095105310a2749853a743a243437260724072a3428132a0327032827143513251a2415421732153215021) = box21932_1_gram6_run32 :=
  run_from_eq row21932Orientation.signs 32 31 0xa096a9b5a67490839573a0538053a3826072a732a53285327532a032803270329781987182717321321095baa5b9a9b571a4a2749783a243914343a2a342a142a732a532a132a96097609460215095407320432095105310a2749853a743a243437260724072a3428132a0327032827143513251a2415421732153215021 box21932_1_gram6_run0_eq (box21932_1_gram6_run32_eq)

def box21932_1_gram6 : Tree 12 := .close 63 0xa096a9b5a67490839573a0538053a3826072a732a53285327532a032803270329781987182717321321095baa5b9a9b571a4a2749783a243914343a2a342a142a732a532a132a96097609460215095407320432095105310a2749853a743a243437260724072a3428132a0327032827143513251a2415421732153215021
private theorem box21932_1_gram6_checked : box21932_1_gram6.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box21932_1_gram6_run (by decide +kernel)

private def box21932_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram5_right.bind (run row21932Orientation.signs 32 0xa396a9b5a67463a263727642a732a532a34142317321954095baa5b9a9b571a4a2747164a24343a26172a142a732a532a13295714031a960976094609540a2747164a24343a261726072a342a732a032a341a2414031542173214321702150213210))).map Grid.toRows)
private def box21932_1_gram7_run0 : Option (Grid 12) := box21932_1_gram7_run0Rows.map Grid.ofRows
private theorem box21932_1_gram7_run0_eq : (box21932_1_gram5_right.bind (run row21932Orientation.signs 32 0xa396a9b5a67463a263727642a732a532a34142317321954095baa5b9a9b571a4a2747164a24343a26172a142a732a532a13295714031a960976094609540a2747164a24343a261726072a342a732a032a341a2414031542173214321702150213210)) = box21932_1_gram7_run0 := by decide +kernel

private def box21932_1_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram7_run0.bind (run row21932Orientation.signs 17 0xa396a9b5a67463a263727642a732a532a34142317321954095baa5b9a9b571a4a274))).map Grid.toRows)
private def box21932_1_gram7_run32 : Option (Grid 12) := box21932_1_gram7_run32Rows.map Grid.ofRows
private theorem box21932_1_gram7_run32_eq : (box21932_1_gram7_run0.bind (run row21932Orientation.signs 17 0xa396a9b5a67463a263727642a732a532a34142317321954095baa5b9a9b571a4a274)) = box21932_1_gram7_run32 := by decide +kernel

private theorem box21932_1_gram7_run : box21932_1_gram5_right.bind (run row21932Orientation.signs 49 0xa396a9b5a67463a263727642a732a532a34142317321954095baa5b9a9b571a4a2747164a24343a26172a142a732a532a13295714031a960976094609540a2747164a24343a261726072a342a732a032a341a2414031542173214321702150213210) = box21932_1_gram7_run32 :=
  run_from_eq row21932Orientation.signs 32 17 0xa396a9b5a67463a263727642a732a532a34142317321954095baa5b9a9b571a4a2747164a24343a26172a142a732a532a13295714031a960976094609540a2747164a24343a261726072a342a732a032a341a2414031542173214321702150213210 box21932_1_gram7_run0_eq (box21932_1_gram7_run32_eq)

def box21932_1_gram7 : Tree 12 := .close 49 0xa396a9b5a67463a263727642a732a532a34142317321954095baa5b9a9b571a4a2747164a24343a26172a142a732a532a13295714031a960976094609540a2747164a24343a261726072a342a732a032a341a2414031542173214321702150213210
private theorem box21932_1_gram7_checked : box21932_1_gram7.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box21932_1_gram7_run (by decide +kernel)

def box21932_1_gram5 : Tree 12 := .split 24 0x43a2a24343a2a142a24343a2a274a24343a2a76194606072a142a042a274617497647064a743617276424351a2415421 1 2 (61636226976986) box21932_1_gram6 box21932_1_gram7
private theorem box21932_1_gram5_checked : box21932_1_gram5.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box21932_1_gram5_run box21932_1_gram5_left_eq box21932_1_gram5_right_eq box21932_1_gram6_checked box21932_1_gram7_checked

private def box21932_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram4_right.bind (run row21932Orientation.signs 7 0x9540946070648672607276427042))).map Grid.toRows)
private def box21932_1_gram8_run0 : Option (Grid 12) := box21932_1_gram8_run0Rows.map Grid.ofRows
private theorem box21932_1_gram8_run0_eq : (box21932_1_gram4_right.bind (run row21932Orientation.signs 7 0x9540946070648672607276427042)) = box21932_1_gram8_run0 := by decide +kernel

private theorem box21932_1_gram8_run : box21932_1_gram4_right.bind (run row21932Orientation.signs 7 0x9540946070648672607276427042) = box21932_1_gram8_run0 :=
  box21932_1_gram8_run0_eq

private def box21932_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram8_run0 0 0 1 2 (61636226976986) false).map Grid.toRows)
private def box21932_1_gram8_left : Option (Grid 12) := box21932_1_gram8_leftRows.map Grid.ofRows
private theorem box21932_1_gram8_left_eq : splitChild? row21932Orientation.signs box21932_1_gram8_run0 0 0 1 2 (61636226976986) false = box21932_1_gram8_left := by decide +kernel

private def box21932_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram8_run0 0 0 1 2 (61636226976986) true).map Grid.toRows)
private def box21932_1_gram8_right : Option (Grid 12) := box21932_1_gram8_rightRows.map Grid.ofRows
private theorem box21932_1_gram8_right_eq : splitChild? row21932Orientation.signs box21932_1_gram8_run0 0 0 1 2 (61636226976986) true = box21932_1_gram8_right := by decide +kernel

private def box21932_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram8_left.bind (run row21932Orientation.signs 32 0xa096a9b5a674a754a0549083a573a75380539543a38260728532753282714351542173214321702150214021986094602150951053103210a5b9a0868675a27471648693908398538053a7439543a2436142853281328032827154314031542143215021a9609460215043209510651053103210a08671648693985321536372617260727142853281328032703282713251732153215021))).map Grid.toRows)
private def box21932_1_gram9_run0 : Option (Grid 12) := box21932_1_gram9_run0Rows.map Grid.ofRows
private theorem box21932_1_gram9_run0_eq : (box21932_1_gram8_left.bind (run row21932Orientation.signs 32 0xa096a9b5a674a754a0549083a573a75380539543a38260728532753282714351542173214321702150214021986094602150951053103210a5b9a0868675a27471648693908398538053a7439543a2436142853281328032827154314031542143215021a9609460215043209510651053103210a08671648693985321536372617260727142853281328032703282713251732153215021)) = box21932_1_gram9_run0 := by decide +kernel

private def box21932_1_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram9_run0.bind (run row21932Orientation.signs 32 0xa096a9b5a674a754a0549083a573a75380539543a38260728532753282714351542173214321702150214021986094602150951053103210a5b9a0868675a27471648693908398538053a7439543a2436142853281328032))).map Grid.toRows)
private def box21932_1_gram9_run32 : Option (Grid 12) := box21932_1_gram9_run32Rows.map Grid.ofRows
private theorem box21932_1_gram9_run32_eq : (box21932_1_gram9_run0.bind (run row21932Orientation.signs 32 0xa096a9b5a674a754a0549083a573a75380539543a38260728532753282714351542173214321702150214021986094602150951053103210a5b9a0868675a27471648693908398538053a7439543a2436142853281328032)) = box21932_1_gram9_run32 := by decide +kernel

private def box21932_1_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram9_run32.bind (run row21932Orientation.signs 12 0xa096a9b5a674a754a0549083a573a75380539543a3826072))).map Grid.toRows)
private def box21932_1_gram9_run64 : Option (Grid 12) := box21932_1_gram9_run64Rows.map Grid.ofRows
private theorem box21932_1_gram9_run64_eq : (box21932_1_gram9_run32.bind (run row21932Orientation.signs 12 0xa096a9b5a674a754a0549083a573a75380539543a3826072)) = box21932_1_gram9_run64 := by decide +kernel

private theorem box21932_1_gram9_run : box21932_1_gram8_left.bind (run row21932Orientation.signs 76 0xa096a9b5a674a754a0549083a573a75380539543a38260728532753282714351542173214321702150214021986094602150951053103210a5b9a0868675a27471648693908398538053a7439543a2436142853281328032827154314031542143215021a9609460215043209510651053103210a08671648693985321536372617260727142853281328032703282713251732153215021) = box21932_1_gram9_run64 :=
  run_from_eq row21932Orientation.signs 32 44 0xa096a9b5a674a754a0549083a573a75380539543a38260728532753282714351542173214321702150214021986094602150951053103210a5b9a0868675a27471648693908398538053a7439543a2436142853281328032827154314031542143215021a9609460215043209510651053103210a08671648693985321536372617260727142853281328032703282713251732153215021 box21932_1_gram9_run0_eq (run_from_eq row21932Orientation.signs 32 12 0xa096a9b5a674a754a0549083a573a75380539543a38260728532753282714351542173214321702150214021986094602150951053103210a5b9a0868675a27471648693908398538053a7439543a2436142853281328032 box21932_1_gram9_run32_eq (box21932_1_gram9_run64_eq))

def box21932_1_gram9 : Tree 12 := .close 76 0xa096a9b5a674a754a0549083a573a75380539543a38260728532753282714351542173214321702150214021986094602150951053103210a5b9a0868675a27471648693908398538053a7439543a2436142853281328032827154314031542143215021a9609460215043209510651053103210a08671648693985321536372617260727142853281328032703282713251732153215021
private theorem box21932_1_gram9_checked : box21932_1_gram9.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box21932_1_gram9_run (by decide +kernel)

private def box21932_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram8_right.bind (run row21932Orientation.signs 9 0xa274a7436172732153214321702192303210))).map Grid.toRows)
private def box21932_1_gram10_run0 : Option (Grid 12) := box21932_1_gram10_run0Rows.map Grid.ofRows
private theorem box21932_1_gram10_run0_eq : (box21932_1_gram8_right.bind (run row21932Orientation.signs 9 0xa274a7436172732153214321702192303210)) = box21932_1_gram10_run0 := by decide +kernel

private theorem box21932_1_gram10_run : box21932_1_gram8_right.bind (run row21932Orientation.signs 9 0xa274a7436172732153214321702192303210) = box21932_1_gram10_run0 :=
  box21932_1_gram10_run0_eq

private def box21932_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram10_run0 0 0 2 4 (-115512978251414) false).map Grid.toRows)
private def box21932_1_gram10_left : Option (Grid 12) := box21932_1_gram10_leftRows.map Grid.ofRows
private theorem box21932_1_gram10_left_eq : splitChild? row21932Orientation.signs box21932_1_gram10_run0 0 0 2 4 (-115512978251414) false = box21932_1_gram10_left := by decide +kernel

private def box21932_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram10_run0 0 0 2 4 (-115512978251414) true).map Grid.toRows)
private def box21932_1_gram10_right : Option (Grid 12) := box21932_1_gram10_rightRows.map Grid.ofRows
private theorem box21932_1_gram10_right_eq : splitChild? row21932Orientation.signs box21932_1_gram10_run0 0 0 2 4 (-115512978251414) true = box21932_1_gram10_right := by decide +kernel

private def box21932_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram10_left.bind (run row21932Orientation.signs 32 0x92749754925454939453432154909460954095baa5b9a9b5957343a2a5324091978198719571a960976094609160a5b9a086a9b5a674a27486939283957363726072a3427042a53275328032409197819871867195718271a761983173216190a960976094609160a2749764716470649163a7436372617260727642a342a1427042a032a24154214321))).map Grid.toRows)
private def box21932_1_gram11_run0 : Option (Grid 12) := box21932_1_gram11_run0Rows.map Grid.ofRows
private theorem box21932_1_gram11_run0_eq : (box21932_1_gram10_left.bind (run row21932Orientation.signs 32 0x92749754925454939453432154909460954095baa5b9a9b5957343a2a5324091978198719571a960976094609160a5b9a086a9b5a674a27486939283957363726072a3427042a53275328032409197819871867195718271a761983173216190a960976094609160a2749764716470649163a7436372617260727642a342a1427042a032a24154214321)) = box21932_1_gram11_run0 := by decide +kernel

private def box21932_1_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram11_run0.bind (run row21932Orientation.signs 32 0x92749754925454939453432154909460954095baa5b9a9b5957343a2a5324091978198719571a960976094609160a5b9a086a9b5a674a27486939283957363726072a3427042a5327532))).map Grid.toRows)
private def box21932_1_gram11_run32 : Option (Grid 12) := box21932_1_gram11_run32Rows.map Grid.ofRows
private theorem box21932_1_gram11_run32_eq : (box21932_1_gram11_run0.bind (run row21932Orientation.signs 32 0x92749754925454939453432154909460954095baa5b9a9b5957343a2a5324091978198719571a960976094609160a5b9a086a9b5a674a27486939283957363726072a3427042a5327532)) = box21932_1_gram11_run32 := by decide +kernel

private def box21932_1_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram11_run32.bind (run row21932Orientation.signs 5 0x92749754925454939453))).map Grid.toRows)
private def box21932_1_gram11_run64 : Option (Grid 12) := box21932_1_gram11_run64Rows.map Grid.ofRows
private theorem box21932_1_gram11_run64_eq : (box21932_1_gram11_run32.bind (run row21932Orientation.signs 5 0x92749754925454939453)) = box21932_1_gram11_run64 := by decide +kernel

private theorem box21932_1_gram11_run : box21932_1_gram10_left.bind (run row21932Orientation.signs 69 0x92749754925454939453432154909460954095baa5b9a9b5957343a2a5324091978198719571a960976094609160a5b9a086a9b5a674a27486939283957363726072a3427042a53275328032409197819871867195718271a761983173216190a960976094609160a2749764716470649163a7436372617260727642a342a1427042a032a24154214321) = box21932_1_gram11_run64 :=
  run_from_eq row21932Orientation.signs 32 37 0x92749754925454939453432154909460954095baa5b9a9b5957343a2a5324091978198719571a960976094609160a5b9a086a9b5a674a27486939283957363726072a3427042a53275328032409197819871867195718271a761983173216190a960976094609160a2749764716470649163a7436372617260727642a342a1427042a032a24154214321 box21932_1_gram11_run0_eq (run_from_eq row21932Orientation.signs 32 5 0x92749754925454939453432154909460954095baa5b9a9b5957343a2a5324091978198719571a960976094609160a5b9a086a9b5a674a27486939283957363726072a3427042a5327532 box21932_1_gram11_run32_eq (box21932_1_gram11_run64_eq))

def box21932_1_gram11 : Tree 12 := .close 69 0x92749754925454939453432154909460954095baa5b9a9b5957343a2a5324091978198719571a960976094609160a5b9a086a9b5a674a27486939283957363726072a3427042a53275328032409197819871867195718271a761983173216190a960976094609160a2749764716470649163a7436372617260727642a342a1427042a032a24154214321
private theorem box21932_1_gram11_checked : box21932_1_gram11.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box21932_1_gram11_run (by decide +kernel)

private def box21932_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram10_right.bind (run row21932Orientation.signs 32 0xa096a9b5a065a674a753a532651095baa5b9a9b5a2749573a743a382657261726072a532753297819871957182717321a96097609160a674a27471647064a743a2439143a0436172607297627642a342734271426142704243214021))).map Grid.toRows)
private def box21932_1_gram12_run0 : Option (Grid 12) := box21932_1_gram12_run0Rows.map Grid.ofRows
private theorem box21932_1_gram12_run0_eq : (box21932_1_gram10_right.bind (run row21932Orientation.signs 32 0xa096a9b5a065a674a753a532651095baa5b9a9b5a2749573a743a382657261726072a532753297819871957182717321a96097609160a674a27471647064a743a2439143a0436172607297627642a342734271426142704243214021)) = box21932_1_gram12_run0 := by decide +kernel

private def box21932_1_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram12_run0.bind (run row21932Orientation.signs 14 0xa096a9b5a065a674a753a532651095baa5b9a9b5a2749573a743a382))).map Grid.toRows)
private def box21932_1_gram12_run32 : Option (Grid 12) := box21932_1_gram12_run32Rows.map Grid.ofRows
private theorem box21932_1_gram12_run32_eq : (box21932_1_gram12_run0.bind (run row21932Orientation.signs 14 0xa096a9b5a065a674a753a532651095baa5b9a9b5a2749573a743a382)) = box21932_1_gram12_run32 := by decide +kernel

private theorem box21932_1_gram12_run : box21932_1_gram10_right.bind (run row21932Orientation.signs 46 0xa096a9b5a065a674a753a532651095baa5b9a9b5a2749573a743a382657261726072a532753297819871957182717321a96097609160a674a27471647064a743a2439143a0436172607297627642a342734271426142704243214021) = box21932_1_gram12_run32 :=
  run_from_eq row21932Orientation.signs 32 14 0xa096a9b5a065a674a753a532651095baa5b9a9b5a2749573a743a382657261726072a532753297819871957182717321a96097609160a674a27471647064a743a2439143a0436172607297627642a342734271426142704243214021 box21932_1_gram12_run0_eq (box21932_1_gram12_run32_eq)

def box21932_1_gram12 : Tree 12 := .close 46 0xa096a9b5a065a674a753a532651095baa5b9a9b5a2749573a743a382657261726072a532753297819871957182717321a96097609160a674a27471647064a743a2439143a0436172607297627642a342734271426142704243214021
private theorem box21932_1_gram12_checked : box21932_1_gram12.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box21932_1_gram12_run (by decide +kernel)

def box21932_1_gram10 : Tree 12 := .split 9 0xa274a7436172732153214321702192303210 2 4 (-115512978251414) box21932_1_gram11 box21932_1_gram12
private theorem box21932_1_gram10_checked : box21932_1_gram10.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box21932_1_gram10_run box21932_1_gram10_left_eq box21932_1_gram10_right_eq box21932_1_gram11_checked box21932_1_gram12_checked

def box21932_1_gram8 : Tree 12 := .split 7 0x9540946070648672607276427042 1 2 (61636226976986) box21932_1_gram9 box21932_1_gram10
private theorem box21932_1_gram8_checked : box21932_1_gram8.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box21932_1_gram8_run box21932_1_gram8_left_eq box21932_1_gram8_right_eq box21932_1_gram9_checked box21932_1_gram10_checked

def box21932_1_gram4 : Tree 12 := .split 13 0x2153827170213210215353213210215370515421532150213210 2 4 (-126315485006334) box21932_1_gram5 box21932_1_gram8
private theorem box21932_1_gram4_checked : box21932_1_gram4.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box21932_1_gram4_run box21932_1_gram4_left_eq box21932_1_gram4_right_eq box21932_1_gram5_checked box21932_1_gram8_checked

private def box21932_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram3_right.bind (run row21932Orientation.signs 32 0x532143217021502194603210a274a743753280328271a2414031972154217321432192302130321021303210437281328271823121303210213032107051502121303210))).map Grid.toRows)
private def box21932_1_gram13_run0 : Option (Grid 12) := box21932_1_gram13_run0Rows.map Grid.ofRows
private theorem box21932_1_gram13_run0_eq : (box21932_1_gram3_right.bind (run row21932Orientation.signs 32 0x532143217021502194603210a274a743753280328271a2414031972154217321432192302130321021303210437281328271823121303210213032107051502121303210)) = box21932_1_gram13_run0 := by decide +kernel

private def box21932_1_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram13_run0.bind (run row21932Orientation.signs 2 0x53214321))).map Grid.toRows)
private def box21932_1_gram13_run32 : Option (Grid 12) := box21932_1_gram13_run32Rows.map Grid.ofRows
private theorem box21932_1_gram13_run32_eq : (box21932_1_gram13_run0.bind (run row21932Orientation.signs 2 0x53214321)) = box21932_1_gram13_run32 := by decide +kernel

private theorem box21932_1_gram13_run : box21932_1_gram3_right.bind (run row21932Orientation.signs 34 0x532143217021502194603210a274a743753280328271a2414031972154217321432192302130321021303210437281328271823121303210213032107051502121303210) = box21932_1_gram13_run32 :=
  run_from_eq row21932Orientation.signs 32 2 0x532143217021502194603210a274a743753280328271a2414031972154217321432192302130321021303210437281328271823121303210213032107051502121303210 box21932_1_gram13_run0_eq (box21932_1_gram13_run32_eq)

private def box21932_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram13_run32 0 0 2 4 (-126285574067090) false).map Grid.toRows)
private def box21932_1_gram13_left : Option (Grid 12) := box21932_1_gram13_leftRows.map Grid.ofRows
private theorem box21932_1_gram13_left_eq : splitChild? row21932Orientation.signs box21932_1_gram13_run32 0 0 2 4 (-126285574067090) false = box21932_1_gram13_left := by decide +kernel

private def box21932_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_1_gram13_run32 0 0 2 4 (-126285574067090) true).map Grid.toRows)
private def box21932_1_gram13_right : Option (Grid 12) := box21932_1_gram13_rightRows.map Grid.ofRows
private theorem box21932_1_gram13_right_eq : splitChild? row21932Orientation.signs box21932_1_gram13_run32 0 0 2 4 (-126285574067090) true = box21932_1_gram13_right := by decide +kernel

private def box21932_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram13_left.bind (run row21932Orientation.signs 32 0x92b59264b2a39573a27373a2976294627642a3427342a7327532978198719571976142319721942173219210b3a9a9b571a4a2746174976492647164a573a963a743a243914363a243a263727642a3427342a1426142a132a2419431432195405420))).map Grid.toRows)
private def box21932_1_gram14_run0 : Option (Grid 12) := box21932_1_gram14_run0Rows.map Grid.ofRows
private theorem box21932_1_gram14_run0_eq : (box21932_1_gram13_left.bind (run row21932Orientation.signs 32 0x92b59264b2a39573a27373a2976294627642a3427342a7327532978198719571976142319721942173219210b3a9a9b571a4a2746174976492647164a573a963a743a243914363a243a263727642a3427342a1426142a132a2419431432195405420)) = box21932_1_gram14_run0 := by decide +kernel

private def box21932_1_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram14_run0.bind (run row21932Orientation.signs 17 0x92b59264b2a39573a27373a2976294627642a3427342a73275329781987195719761))).map Grid.toRows)
private def box21932_1_gram14_run32 : Option (Grid 12) := box21932_1_gram14_run32Rows.map Grid.ofRows
private theorem box21932_1_gram14_run32_eq : (box21932_1_gram14_run0.bind (run row21932Orientation.signs 17 0x92b59264b2a39573a27373a2976294627642a3427342a73275329781987195719761)) = box21932_1_gram14_run32 := by decide +kernel

private theorem box21932_1_gram14_run : box21932_1_gram13_left.bind (run row21932Orientation.signs 49 0x92b59264b2a39573a27373a2976294627642a3427342a7327532978198719571976142319721942173219210b3a9a9b571a4a2746174976492647164a573a963a743a243914363a243a263727642a3427342a1426142a132a2419431432195405420) = box21932_1_gram14_run32 :=
  run_from_eq row21932Orientation.signs 32 17 0x92b59264b2a39573a27373a2976294627642a3427342a7327532978198719571976142319721942173219210b3a9a9b571a4a2746174976492647164a573a963a743a243914363a243a263727642a3427342a1426142a132a2419431432195405420 box21932_1_gram14_run0_eq (box21932_1_gram14_run32_eq)

def box21932_1_gram14 : Tree 12 := .close 49 0x92b59264b2a39573a27373a2976294627642a3427342a7327532978198719571976142319721942173219210b3a9a9b571a4a2746174976492647164a573a963a743a243914363a243a263727642a3427342a1426142a132a2419431432195405420
private theorem box21932_1_gram14_checked : box21932_1_gram14.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box21932_1_gram14_run (by decide +kernel)

private def box21932_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram13_right.bind (run row21932Orientation.signs 32 0xa9b5a532a960954095baa5b9a086a9b5a674a2748693a753a253a96098609460954095baa5b9a086a9b58693607286716190a96098609460954095baa086a9b57064869391736072704298718671957198619831403197216190a96097609460954092107064917386a243a26072a532a0324031972197609460921070649173a253914343a26072a342a53240319760a674a27497647064867263724372617260727642a3427042))).map Grid.toRows)
private def box21932_1_gram15_run0 : Option (Grid 12) := box21932_1_gram15_run0Rows.map Grid.ofRows
private theorem box21932_1_gram15_run0_eq : (box21932_1_gram13_right.bind (run row21932Orientation.signs 32 0xa9b5a532a960954095baa5b9a086a9b5a674a2748693a753a253a96098609460954095baa5b9a086a9b58693607286716190a96098609460954095baa086a9b57064869391736072704298718671957198619831403197216190a96097609460954092107064917386a243a26072a532a0324031972197609460921070649173a253914343a26072a342a53240319760a674a27497647064867263724372617260727642a3427042)) = box21932_1_gram15_run0 := by decide +kernel

private def box21932_1_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram15_run0.bind (run row21932Orientation.signs 32 0xa9b5a532a960954095baa5b9a086a9b5a674a2748693a753a253a96098609460954095baa5b9a086a9b58693607286716190a96098609460954095baa086a9b57064869391736072704298718671957198619831403197216190a960976094609540921070649173))).map Grid.toRows)
private def box21932_1_gram15_run32 : Option (Grid 12) := box21932_1_gram15_run32Rows.map Grid.ofRows
private theorem box21932_1_gram15_run32_eq : (box21932_1_gram15_run0.bind (run row21932Orientation.signs 32 0xa9b5a532a960954095baa5b9a086a9b5a674a2748693a753a253a96098609460954095baa5b9a086a9b58693607286716190a96098609460954095baa086a9b57064869391736072704298718671957198619831403197216190a960976094609540921070649173)) = box21932_1_gram15_run32 := by decide +kernel

private def box21932_1_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_1_gram15_run32.bind (run row21932Orientation.signs 20 0xa9b5a532a960954095baa5b9a086a9b5a674a2748693a753a253a96098609460954095baa5b9a086))).map Grid.toRows)
private def box21932_1_gram15_run64 : Option (Grid 12) := box21932_1_gram15_run64Rows.map Grid.ofRows
private theorem box21932_1_gram15_run64_eq : (box21932_1_gram15_run32.bind (run row21932Orientation.signs 20 0xa9b5a532a960954095baa5b9a086a9b5a674a2748693a753a253a96098609460954095baa5b9a086)) = box21932_1_gram15_run64 := by decide +kernel

private theorem box21932_1_gram15_run : box21932_1_gram13_right.bind (run row21932Orientation.signs 84 0xa9b5a532a960954095baa5b9a086a9b5a674a2748693a753a253a96098609460954095baa5b9a086a9b58693607286716190a96098609460954095baa086a9b57064869391736072704298718671957198619831403197216190a96097609460954092107064917386a243a26072a532a0324031972197609460921070649173a253914343a26072a342a53240319760a674a27497647064867263724372617260727642a3427042) = box21932_1_gram15_run64 :=
  run_from_eq row21932Orientation.signs 32 52 0xa9b5a532a960954095baa5b9a086a9b5a674a2748693a753a253a96098609460954095baa5b9a086a9b58693607286716190a96098609460954095baa086a9b57064869391736072704298718671957198619831403197216190a96097609460954092107064917386a243a26072a532a0324031972197609460921070649173a253914343a26072a342a53240319760a674a27497647064867263724372617260727642a3427042 box21932_1_gram15_run0_eq (run_from_eq row21932Orientation.signs 32 20 0xa9b5a532a960954095baa5b9a086a9b5a674a2748693a753a253a96098609460954095baa5b9a086a9b58693607286716190a96098609460954095baa086a9b57064869391736072704298718671957198619831403197216190a960976094609540921070649173 box21932_1_gram15_run32_eq (box21932_1_gram15_run64_eq))

def box21932_1_gram15 : Tree 12 := .close 84 0xa9b5a532a960954095baa5b9a086a9b5a674a2748693a753a253a96098609460954095baa5b9a086a9b58693607286716190a96098609460954095baa086a9b57064869391736072704298718671957198619831403197216190a96097609460954092107064917386a243a26072a532a0324031972197609460921070649173a253914343a26072a342a53240319760a674a27497647064867263724372617260727642a3427042
private theorem box21932_1_gram15_checked : box21932_1_gram15.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box21932_1_gram15_run (by decide +kernel)

def box21932_1_gram13 : Tree 12 := .split 34 0x532143217021502194603210a274a743753280328271a2414031972154217321432192302130321021303210437281328271823121303210213032107051502121303210 2 4 (-126285574067090) box21932_1_gram14 box21932_1_gram15
private theorem box21932_1_gram13_checked : box21932_1_gram13.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box21932_1_gram13_run box21932_1_gram13_left_eq box21932_1_gram13_right_eq box21932_1_gram14_checked box21932_1_gram15_checked

def box21932_1_gram3 : Tree 12 := .split 0 0x0 1 2 (77388515825662) box21932_1_gram4 box21932_1_gram13
private theorem box21932_1_gram3_checked : box21932_1_gram3.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box21932_1_gram3_run box21932_1_gram3_left_eq box21932_1_gram3_right_eq box21932_1_gram4_checked box21932_1_gram13_checked

def box21932_1_gram1 : Tree 12 := .split 13 0x3210215332102130321021533210215321303210215321303210 2 4 (-147920498516174) box21932_1_gram2 box21932_1_gram3
theorem box21932_1_gram1_checked : box21932_1_gram1.checkToFrom row21932Orientation.signs (fun _ => false) box21932_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box21932_1_gram1_run box21932_1_gram1_left_eq box21932_1_gram1_right_eq box21932_1_gram2_checked box21932_1_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
