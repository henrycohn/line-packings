module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box02.Bounds

/-! # Gram checks for row 21932 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram0_left.bind (run row21932Orientation.signs 10 0x3210215321303210215321303210215321303210))).map Grid.toRows)
private def box21932_2_gram1_run0 : Option (Grid 12) := box21932_2_gram1_run0Rows.map Grid.ofRows
private theorem box21932_2_gram1_run0_eq : (box21932_2_gram0_left.bind (run row21932Orientation.signs 10 0x3210215321303210215321303210215321303210)) = box21932_2_gram1_run0 := by decide +kernel

private theorem box21932_2_gram1_run : box21932_2_gram0_left.bind (run row21932Orientation.signs 10 0x3210215321303210215321303210215321303210) = box21932_2_gram1_run0 :=
  box21932_2_gram1_run0_eq

private def box21932_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_2_gram1_run0 0 0 2 4 (-147536859424206) false).map Grid.toRows)
private def box21932_2_gram1_left : Option (Grid 12) := box21932_2_gram1_leftRows.map Grid.ofRows
private theorem box21932_2_gram1_left_eq : splitChild? row21932Orientation.signs box21932_2_gram1_run0 0 0 2 4 (-147536859424206) false = box21932_2_gram1_left := by decide +kernel

private def box21932_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_2_gram1_run0 0 0 2 4 (-147536859424206) true).map Grid.toRows)
private def box21932_2_gram1_right : Option (Grid 12) := box21932_2_gram1_rightRows.map Grid.ofRows
private theorem box21932_2_gram1_right_eq : splitChild? row21932Orientation.signs box21932_2_gram1_run0 0 0 2 4 (-147536859424206) true = box21932_2_gram1_right := by decide +kernel

private def box21932_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram1_left.bind (run row21932Orientation.signs 29 0x5042543143a23210a27421747164215361727642a732423132102153a24343a2a34253103210a2742174a743a243504243514231432121405420))).map Grid.toRows)
private def box21932_2_gram2_run0 : Option (Grid 12) := box21932_2_gram2_run0Rows.map Grid.ofRows
private theorem box21932_2_gram2_run0_eq : (box21932_2_gram1_left.bind (run row21932Orientation.signs 29 0x5042543143a23210a27421747164215361727642a732423132102153a24343a2a34253103210a2742174a743a243504243514231432121405420)) = box21932_2_gram2_run0 := by decide +kernel

private theorem box21932_2_gram2_run : box21932_2_gram1_left.bind (run row21932Orientation.signs 29 0x5042543143a23210a27421747164215361727642a732423132102153a24343a2a34253103210a2742174a743a243504243514231432121405420) = box21932_2_gram2_run0 :=
  box21932_2_gram2_run0_eq

def box21932_2_gram2 : Tree 12 := .close 29 0x5042543143a23210a27421747164215361727642a732423132102153a24343a2a34253103210a2742174a743a243504243514231432121405420
private theorem box21932_2_gram2_checked : box21932_2_gram2.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box21932_2_gram2_run (by decide +kernel)

private theorem box21932_2_gram3_run : box21932_2_gram1_right.bind (run row21932Orientation.signs 0 0x0) = box21932_2_gram1_right :=
  run_from_zero row21932Orientation.signs 0 box21932_2_gram1_right

private def box21932_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_2_gram1_right 0 0 1 2 (78145238784534) false).map Grid.toRows)
private def box21932_2_gram3_left : Option (Grid 12) := box21932_2_gram3_leftRows.map Grid.ofRows
private theorem box21932_2_gram3_left_eq : splitChild? row21932Orientation.signs box21932_2_gram1_right 0 0 1 2 (78145238784534) false = box21932_2_gram3_left := by decide +kernel

private def box21932_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_2_gram1_right 0 0 1 2 (78145238784534) true).map Grid.toRows)
private def box21932_2_gram3_right : Option (Grid 12) := box21932_2_gram3_rightRows.map Grid.ofRows
private theorem box21932_2_gram3_right_eq : splitChild? row21932Orientation.signs box21932_2_gram1_right 0 0 1 2 (78145238784534) true = box21932_2_gram3_right := by decide +kernel

private def box21932_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram3_left.bind (run row21932Orientation.signs 18 0x702121535421532132102153532132102153705150213210215353213210215332515321))).map Grid.toRows)
private def box21932_2_gram4_run0 : Option (Grid 12) := box21932_2_gram4_run0Rows.map Grid.ofRows
private theorem box21932_2_gram4_run0_eq : (box21932_2_gram3_left.bind (run row21932Orientation.signs 18 0x702121535421532132102153532132102153705150213210215353213210215332515321)) = box21932_2_gram4_run0 := by decide +kernel

private theorem box21932_2_gram4_run : box21932_2_gram3_left.bind (run row21932Orientation.signs 18 0x702121535421532132102153532132102153705150213210215353213210215332515321) = box21932_2_gram4_run0 :=
  box21932_2_gram4_run0_eq

private def box21932_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_2_gram4_run0 0 0 2 4 (-126308523360535) false).map Grid.toRows)
private def box21932_2_gram4_left : Option (Grid 12) := box21932_2_gram4_leftRows.map Grid.ofRows
private theorem box21932_2_gram4_left_eq : splitChild? row21932Orientation.signs box21932_2_gram4_run0 0 0 2 4 (-126308523360535) false = box21932_2_gram4_left := by decide +kernel

private def box21932_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_2_gram4_run0 0 0 2 4 (-126308523360535) true).map Grid.toRows)
private def box21932_2_gram4_right : Option (Grid 12) := box21932_2_gram4_rightRows.map Grid.ofRows
private theorem box21932_2_gram4_right_eq : splitChild? row21932Orientation.signs box21932_2_gram4_run0 0 0 2 4 (-126308523360535) true = box21932_2_gram4_right := by decide +kernel

private def box21932_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram4_left.bind (run row21932Orientation.signs 32 0xa27443a2a142a7324031a24343a2a342a274a732a24343a2a342a274a732a24343a2a24343a2a24343a2a342a27497647064a7436072764270424351a2415421))).map Grid.toRows)
private def box21932_2_gram5_run0 : Option (Grid 12) := box21932_2_gram5_run0Rows.map Grid.ofRows
private theorem box21932_2_gram5_run0_eq : (box21932_2_gram4_left.bind (run row21932Orientation.signs 32 0xa27443a2a142a7324031a24343a2a342a274a732a24343a2a342a274a732a24343a2a24343a2a24343a2a342a27497647064a7436072764270424351a2415421)) = box21932_2_gram5_run0 := by decide +kernel

private theorem box21932_2_gram5_run : box21932_2_gram4_left.bind (run row21932Orientation.signs 32 0xa27443a2a142a7324031a24343a2a342a274a732a24343a2a342a274a732a24343a2a24343a2a24343a2a342a27497647064a7436072764270424351a2415421) = box21932_2_gram5_run0 :=
  box21932_2_gram5_run0_eq

private def box21932_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_2_gram5_run0 0 0 1 2 (62454279551934) false).map Grid.toRows)
private def box21932_2_gram5_left : Option (Grid 12) := box21932_2_gram5_leftRows.map Grid.ofRows
private theorem box21932_2_gram5_left_eq : splitChild? row21932Orientation.signs box21932_2_gram5_run0 0 0 1 2 (62454279551934) false = box21932_2_gram5_left := by decide +kernel

private def box21932_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_2_gram5_run0 0 0 1 2 (62454279551934) true).map Grid.toRows)
private def box21932_2_gram5_right : Option (Grid 12) := box21932_2_gram5_rightRows.map Grid.ofRows
private theorem box21932_2_gram5_right_eq : splitChild? row21932Orientation.signs box21932_2_gram5_run0 0 0 1 2 (62454279551934) true = box21932_2_gram5_right := by decide +kernel

private def box21932_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram5_left.bind (run row21932Orientation.signs 32 0xa096a9b5a6749083957380536072a732a5328532a0328032703297819871827173215021321095baa5b9a9b571a4a2749573a243914343a2a342a142a732a5327532a132a241972173215321a9609760946092302130732043203210a2742153a7436072a342a1328132a0327032827143513251542173215321))).map Grid.toRows)
private def box21932_2_gram6_run0 : Option (Grid 12) := box21932_2_gram6_run0Rows.map Grid.ofRows
private theorem box21932_2_gram6_run0_eq : (box21932_2_gram5_left.bind (run row21932Orientation.signs 32 0xa096a9b5a6749083957380536072a732a5328532a0328032703297819871827173215021321095baa5b9a9b571a4a2749573a243914343a2a342a142a732a5327532a132a241972173215321a9609760946092302130732043203210a2742153a7436072a342a1328132a0327032827143513251542173215321)) = box21932_2_gram6_run0 := by decide +kernel

private def box21932_2_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram6_run0.bind (run row21932Orientation.signs 29 0xa096a9b5a6749083957380536072a732a5328532a0328032703297819871827173215021321095baa5b9a9b571a4a2749573a243914343a2a342))).map Grid.toRows)
private def box21932_2_gram6_run32 : Option (Grid 12) := box21932_2_gram6_run32Rows.map Grid.ofRows
private theorem box21932_2_gram6_run32_eq : (box21932_2_gram6_run0.bind (run row21932Orientation.signs 29 0xa096a9b5a6749083957380536072a732a5328532a0328032703297819871827173215021321095baa5b9a9b571a4a2749573a243914343a2a342)) = box21932_2_gram6_run32 := by decide +kernel

private theorem box21932_2_gram6_run : box21932_2_gram5_left.bind (run row21932Orientation.signs 61 0xa096a9b5a6749083957380536072a732a5328532a0328032703297819871827173215021321095baa5b9a9b571a4a2749573a243914343a2a342a142a732a5327532a132a241972173215321a9609760946092302130732043203210a2742153a7436072a342a1328132a0327032827143513251542173215321) = box21932_2_gram6_run32 :=
  run_from_eq row21932Orientation.signs 32 29 0xa096a9b5a6749083957380536072a732a5328532a0328032703297819871827173215021321095baa5b9a9b571a4a2749573a243914343a2a342a142a732a5327532a132a241972173215321a9609760946092302130732043203210a2742153a7436072a342a1328132a0327032827143513251542173215321 box21932_2_gram6_run0_eq (box21932_2_gram6_run32_eq)

def box21932_2_gram6 : Tree 12 := .close 61 0xa096a9b5a6749083957380536072a732a5328532a0328032703297819871827173215021321095baa5b9a9b571a4a2749573a243914343a2a342a142a732a5327532a132a241972173215321a9609760946092302130732043203210a2742153a7436072a342a1328132a0327032827143513251542173215321
private theorem box21932_2_gram6_checked : box21932_2_gram6.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box21932_2_gram6_run (by decide +kernel)

private def box21932_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram5_right.bind (run row21932Orientation.signs 32 0xa396a9b5a67463a263727642a732a532a34142317321954095baa5b9a9b571a4a2747164a24343a26172a142a732a532a13295714031a960976094609540a07671a4a2747164a24343a261726072a342a142a732a132a032a341a24140315421732143217021502194603210))).map Grid.toRows)
private def box21932_2_gram7_run0 : Option (Grid 12) := box21932_2_gram7_run0Rows.map Grid.ofRows
private theorem box21932_2_gram7_run0_eq : (box21932_2_gram5_right.bind (run row21932Orientation.signs 32 0xa396a9b5a67463a263727642a732a532a34142317321954095baa5b9a9b571a4a2747164a24343a26172a142a732a532a13295714031a960976094609540a07671a4a2747164a24343a261726072a342a142a732a132a032a341a24140315421732143217021502194603210)) = box21932_2_gram7_run0 := by decide +kernel

private def box21932_2_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram7_run0.bind (run row21932Orientation.signs 22 0xa396a9b5a67463a263727642a732a532a34142317321954095baa5b9a9b571a4a2747164a24343a26172a142))).map Grid.toRows)
private def box21932_2_gram7_run32 : Option (Grid 12) := box21932_2_gram7_run32Rows.map Grid.ofRows
private theorem box21932_2_gram7_run32_eq : (box21932_2_gram7_run0.bind (run row21932Orientation.signs 22 0xa396a9b5a67463a263727642a732a532a34142317321954095baa5b9a9b571a4a2747164a24343a26172a142)) = box21932_2_gram7_run32 := by decide +kernel

private theorem box21932_2_gram7_run : box21932_2_gram5_right.bind (run row21932Orientation.signs 54 0xa396a9b5a67463a263727642a732a532a34142317321954095baa5b9a9b571a4a2747164a24343a26172a142a732a532a13295714031a960976094609540a07671a4a2747164a24343a261726072a342a142a732a132a032a341a24140315421732143217021502194603210) = box21932_2_gram7_run32 :=
  run_from_eq row21932Orientation.signs 32 22 0xa396a9b5a67463a263727642a732a532a34142317321954095baa5b9a9b571a4a2747164a24343a26172a142a732a532a13295714031a960976094609540a07671a4a2747164a24343a261726072a342a142a732a132a032a341a24140315421732143217021502194603210 box21932_2_gram7_run0_eq (box21932_2_gram7_run32_eq)

def box21932_2_gram7 : Tree 12 := .close 54 0xa396a9b5a67463a263727642a732a532a34142317321954095baa5b9a9b571a4a2747164a24343a26172a142a732a532a13295714031a960976094609540a07671a4a2747164a24343a261726072a342a142a732a132a032a341a24140315421732143217021502194603210
private theorem box21932_2_gram7_checked : box21932_2_gram7.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box21932_2_gram7_run (by decide +kernel)

def box21932_2_gram5 : Tree 12 := .split 32 0xa27443a2a142a7324031a24343a2a342a274a732a24343a2a342a274a732a24343a2a24343a2a24343a2a342a27497647064a7436072764270424351a2415421 1 2 (62454279551934) box21932_2_gram6 box21932_2_gram7
private theorem box21932_2_gram5_checked : box21932_2_gram5.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box21932_2_gram5_run box21932_2_gram5_left_eq box21932_2_gram5_right_eq box21932_2_gram6_checked box21932_2_gram7_checked

private def box21932_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram4_right.bind (run row21932Orientation.signs 6 0x95409460a274706460727642))).map Grid.toRows)
private def box21932_2_gram8_run0 : Option (Grid 12) := box21932_2_gram8_run0Rows.map Grid.ofRows
private theorem box21932_2_gram8_run0_eq : (box21932_2_gram4_right.bind (run row21932Orientation.signs 6 0x95409460a274706460727642)) = box21932_2_gram8_run0 := by decide +kernel

private theorem box21932_2_gram8_run : box21932_2_gram4_right.bind (run row21932Orientation.signs 6 0x95409460a274706460727642) = box21932_2_gram8_run0 :=
  box21932_2_gram8_run0_eq

private def box21932_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_2_gram8_run0 0 0 1 2 (62454279551934) false).map Grid.toRows)
private def box21932_2_gram8_left : Option (Grid 12) := box21932_2_gram8_leftRows.map Grid.ofRows
private theorem box21932_2_gram8_left_eq : splitChild? row21932Orientation.signs box21932_2_gram8_run0 0 0 1 2 (62454279551934) false = box21932_2_gram8_left := by decide +kernel

private def box21932_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_2_gram8_run0 0 0 1 2 (62454279551934) true).map Grid.toRows)
private def box21932_2_gram8_right : Option (Grid 12) := box21932_2_gram8_rightRows.map Grid.ofRows
private theorem box21932_2_gram8_right_eq : splitChild? row21932Orientation.signs box21932_2_gram8_run0 0 0 1 2 (62454279551934) true = box21932_2_gram8_right := by decide +kernel

private def box21932_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram8_left.bind (run row21932Orientation.signs 32 0xa9b5a974a7549783a573a7539543a38282714351542173219760946021505310321095baa5b9a587a9b5a574a27471647064908398538053a7439543a243976273426142a5328532753281328271a2415431403154217321532143215021a960946092602130432095103210a086a2747164869398532153a7438672637261726072a342714285328132803270328271435132515421732153215021))).map Grid.toRows)
private def box21932_2_gram9_run0 : Option (Grid 12) := box21932_2_gram9_run0Rows.map Grid.ofRows
private theorem box21932_2_gram9_run0_eq : (box21932_2_gram8_left.bind (run row21932Orientation.signs 32 0xa9b5a974a7549783a573a7539543a38282714351542173219760946021505310321095baa5b9a587a9b5a574a27471647064908398538053a7439543a243976273426142a5328532753281328271a2415431403154217321532143215021a960946092602130432095103210a086a2747164869398532153a7438672637261726072a342714285328132803270328271435132515421732153215021)) = box21932_2_gram9_run0 := by decide +kernel

private def box21932_2_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram9_run0.bind (run row21932Orientation.signs 32 0xa9b5a974a7549783a573a7539543a38282714351542173219760946021505310321095baa5b9a587a9b5a574a27471647064908398538053a7439543a243976273426142a5328532753281328271a241543140315421732153214321))).map Grid.toRows)
private def box21932_2_gram9_run32 : Option (Grid 12) := box21932_2_gram9_run32Rows.map Grid.ofRows
private theorem box21932_2_gram9_run32_eq : (box21932_2_gram9_run0.bind (run row21932Orientation.signs 32 0xa9b5a974a7549783a573a7539543a38282714351542173219760946021505310321095baa5b9a587a9b5a574a27471647064908398538053a7439543a243976273426142a5328532753281328271a241543140315421732153214321)) = box21932_2_gram9_run32 := by decide +kernel

private def box21932_2_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram9_run32.bind (run row21932Orientation.signs 14 0xa9b5a974a7549783a573a7539543a382827143515421732197609460))).map Grid.toRows)
private def box21932_2_gram9_run64 : Option (Grid 12) := box21932_2_gram9_run64Rows.map Grid.ofRows
private theorem box21932_2_gram9_run64_eq : (box21932_2_gram9_run32.bind (run row21932Orientation.signs 14 0xa9b5a974a7549783a573a7539543a382827143515421732197609460)) = box21932_2_gram9_run64 := by decide +kernel

private theorem box21932_2_gram9_run : box21932_2_gram8_left.bind (run row21932Orientation.signs 78 0xa9b5a974a7549783a573a7539543a38282714351542173219760946021505310321095baa5b9a587a9b5a574a27471647064908398538053a7439543a243976273426142a5328532753281328271a2415431403154217321532143215021a960946092602130432095103210a086a2747164869398532153a7438672637261726072a342714285328132803270328271435132515421732153215021) = box21932_2_gram9_run64 :=
  run_from_eq row21932Orientation.signs 32 46 0xa9b5a974a7549783a573a7539543a38282714351542173219760946021505310321095baa5b9a587a9b5a574a27471647064908398538053a7439543a243976273426142a5328532753281328271a2415431403154217321532143215021a960946092602130432095103210a086a2747164869398532153a7438672637261726072a342714285328132803270328271435132515421732153215021 box21932_2_gram9_run0_eq (run_from_eq row21932Orientation.signs 32 14 0xa9b5a974a7549783a573a7539543a38282714351542173219760946021505310321095baa5b9a587a9b5a574a27471647064908398538053a7439543a243976273426142a5328532753281328271a241543140315421732153214321 box21932_2_gram9_run32_eq (box21932_2_gram9_run64_eq))

def box21932_2_gram9 : Tree 12 := .close 78 0xa9b5a974a7549783a573a7539543a38282714351542173219760946021505310321095baa5b9a587a9b5a574a27471647064908398538053a7439543a243976273426142a5328532753281328271a2415431403154217321532143215021a960946092602130432095103210a086a2747164869398532153a7438672637261726072a342714285328132803270328271435132515421732153215021
private theorem box21932_2_gram9_checked : box21932_2_gram9.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box21932_2_gram9_run (by decide +kernel)

private def box21932_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram8_right.bind (run row21932Orientation.signs 10 0xa274a74343726172732153214321702192303210))).map Grid.toRows)
private def box21932_2_gram10_run0 : Option (Grid 12) := box21932_2_gram10_run0Rows.map Grid.ofRows
private theorem box21932_2_gram10_run0_eq : (box21932_2_gram8_right.bind (run row21932Orientation.signs 10 0xa274a74343726172732153214321702192303210)) = box21932_2_gram10_run0 := by decide +kernel

private theorem box21932_2_gram10_run : box21932_2_gram8_right.bind (run row21932Orientation.signs 10 0xa274a74343726172732153214321702192303210) = box21932_2_gram10_run0 :=
  box21932_2_gram10_run0_eq

private def box21932_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_2_gram10_run0 0 0 2 4 (-115694355328700) false).map Grid.toRows)
private def box21932_2_gram10_left : Option (Grid 12) := box21932_2_gram10_leftRows.map Grid.ofRows
private theorem box21932_2_gram10_left_eq : splitChild? row21932Orientation.signs box21932_2_gram10_run0 0 0 2 4 (-115694355328700) false = box21932_2_gram10_left := by decide +kernel

private def box21932_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_2_gram10_run0 0 0 2 4 (-115694355328700) true).map Grid.toRows)
private def box21932_2_gram10_right : Option (Grid 12) := box21932_2_gram10_rightRows.map Grid.ofRows
private theorem box21932_2_gram10_right_eq : splitChild? row21932Orientation.signs box21932_2_gram10_run0 0 0 2 4 (-115694355328700) true = box21932_2_gram10_right := by decide +kernel

private def box21932_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram10_left.bind (run row21932Orientation.signs 32 0xa9b5a974a754a7539453a53297819871432154909460954095baa5b9a9b5a2749573a24343a26072a3427042a5324091978198719571a960a760976094609160a5b9a086a076a9b5a674a274716486939573a24343a2637261726072a3427042a53275328032409197819871867195718271a761983173216190a960976094609160a2747164706486939163a74363726172607297627642a342a1427042a032a241403154214321))).map Grid.toRows)
private def box21932_2_gram11_run0 : Option (Grid 12) := box21932_2_gram11_run0Rows.map Grid.ofRows
private theorem box21932_2_gram11_run0_eq : (box21932_2_gram10_left.bind (run row21932Orientation.signs 32 0xa9b5a974a754a7539453a53297819871432154909460954095baa5b9a9b5a2749573a24343a26072a3427042a5324091978198719571a960a760976094609160a5b9a086a076a9b5a674a274716486939573a24343a2637261726072a3427042a53275328032409197819871867195718271a761983173216190a960976094609160a2747164706486939163a74363726172607297627642a342a1427042a032a241403154214321)) = box21932_2_gram11_run0 := by decide +kernel

private def box21932_2_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram11_run0.bind (run row21932Orientation.signs 32 0xa9b5a974a754a7539453a53297819871432154909460954095baa5b9a9b5a2749573a24343a26072a3427042a5324091978198719571a960a760976094609160a5b9a086a076a9b5a674a274716486939573a24343a2637261726072a3427042a532753280324091))).map Grid.toRows)
private def box21932_2_gram11_run32 : Option (Grid 12) := box21932_2_gram11_run32Rows.map Grid.ofRows
private theorem box21932_2_gram11_run32_eq : (box21932_2_gram11_run0.bind (run row21932Orientation.signs 32 0xa9b5a974a754a7539453a53297819871432154909460954095baa5b9a9b5a2749573a24343a26072a3427042a5324091978198719571a960a760976094609160a5b9a086a076a9b5a674a274716486939573a24343a2637261726072a3427042a532753280324091)) = box21932_2_gram11_run32 := by decide +kernel

private def box21932_2_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram11_run32.bind (run row21932Orientation.signs 20 0xa9b5a974a754a7539453a53297819871432154909460954095baa5b9a9b5a2749573a24343a26072))).map Grid.toRows)
private def box21932_2_gram11_run64 : Option (Grid 12) := box21932_2_gram11_run64Rows.map Grid.ofRows
private theorem box21932_2_gram11_run64_eq : (box21932_2_gram11_run32.bind (run row21932Orientation.signs 20 0xa9b5a974a754a7539453a53297819871432154909460954095baa5b9a9b5a2749573a24343a26072)) = box21932_2_gram11_run64 := by decide +kernel

private theorem box21932_2_gram11_run : box21932_2_gram10_left.bind (run row21932Orientation.signs 84 0xa9b5a974a754a7539453a53297819871432154909460954095baa5b9a9b5a2749573a24343a26072a3427042a5324091978198719571a960a760976094609160a5b9a086a076a9b5a674a274716486939573a24343a2637261726072a3427042a53275328032409197819871867195718271a761983173216190a960976094609160a2747164706486939163a74363726172607297627642a342a1427042a032a241403154214321) = box21932_2_gram11_run64 :=
  run_from_eq row21932Orientation.signs 32 52 0xa9b5a974a754a7539453a53297819871432154909460954095baa5b9a9b5a2749573a24343a26072a3427042a5324091978198719571a960a760976094609160a5b9a086a076a9b5a674a274716486939573a24343a2637261726072a3427042a53275328032409197819871867195718271a761983173216190a960976094609160a2747164706486939163a74363726172607297627642a342a1427042a032a241403154214321 box21932_2_gram11_run0_eq (run_from_eq row21932Orientation.signs 32 20 0xa9b5a974a754a7539453a53297819871432154909460954095baa5b9a9b5a2749573a24343a26072a3427042a5324091978198719571a960a760976094609160a5b9a086a076a9b5a674a274716486939573a24343a2637261726072a3427042a532753280324091 box21932_2_gram11_run32_eq (box21932_2_gram11_run64_eq))

def box21932_2_gram11 : Tree 12 := .close 84 0xa9b5a974a754a7539453a53297819871432154909460954095baa5b9a9b5a2749573a24343a26072a3427042a5324091978198719571a960a760976094609160a5b9a086a076a9b5a674a274716486939573a24343a2637261726072a3427042a53275328032409197819871867195718271a761983173216190a960976094609160a2747164706486939163a74363726172607297627642a342a1427042a032a241403154214321
private theorem box21932_2_gram11_checked : box21932_2_gram11.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box21932_2_gram11_run (by decide +kernel)

private def box21932_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram10_right.bind (run row21932Orientation.signs 32 0xa396a9b5a674a753a3826372a532a94095baa5b9a9b5a2749573a743a382a042a532753297819871957182717321a96097609460a674a274716470649163a743a243a0436372607297627642a34273426142704243214021))).map Grid.toRows)
private def box21932_2_gram12_run0 : Option (Grid 12) := box21932_2_gram12_run0Rows.map Grid.ofRows
private theorem box21932_2_gram12_run0_eq : (box21932_2_gram10_right.bind (run row21932Orientation.signs 32 0xa396a9b5a674a753a3826372a532a94095baa5b9a9b5a2749573a743a382a042a532753297819871957182717321a96097609460a674a274716470649163a743a243a0436372607297627642a34273426142704243214021)) = box21932_2_gram12_run0 := by decide +kernel

private def box21932_2_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram12_run0.bind (run row21932Orientation.signs 12 0xa396a9b5a674a753a3826372a532a94095baa5b9a9b5a274))).map Grid.toRows)
private def box21932_2_gram12_run32 : Option (Grid 12) := box21932_2_gram12_run32Rows.map Grid.ofRows
private theorem box21932_2_gram12_run32_eq : (box21932_2_gram12_run0.bind (run row21932Orientation.signs 12 0xa396a9b5a674a753a3826372a532a94095baa5b9a9b5a274)) = box21932_2_gram12_run32 := by decide +kernel

private theorem box21932_2_gram12_run : box21932_2_gram10_right.bind (run row21932Orientation.signs 44 0xa396a9b5a674a753a3826372a532a94095baa5b9a9b5a2749573a743a382a042a532753297819871957182717321a96097609460a674a274716470649163a743a243a0436372607297627642a34273426142704243214021) = box21932_2_gram12_run32 :=
  run_from_eq row21932Orientation.signs 32 12 0xa396a9b5a674a753a3826372a532a94095baa5b9a9b5a2749573a743a382a042a532753297819871957182717321a96097609460a674a274716470649163a743a243a0436372607297627642a34273426142704243214021 box21932_2_gram12_run0_eq (box21932_2_gram12_run32_eq)

def box21932_2_gram12 : Tree 12 := .close 44 0xa396a9b5a674a753a3826372a532a94095baa5b9a9b5a2749573a743a382a042a532753297819871957182717321a96097609460a674a274716470649163a743a243a0436372607297627642a34273426142704243214021
private theorem box21932_2_gram12_checked : box21932_2_gram12.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box21932_2_gram12_run (by decide +kernel)

def box21932_2_gram10 : Tree 12 := .split 10 0xa274a74343726172732153214321702192303210 2 4 (-115694355328700) box21932_2_gram11 box21932_2_gram12
private theorem box21932_2_gram10_checked : box21932_2_gram10.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram8_right = true :=
  Tree.checkToFrom_split_eq box21932_2_gram10_run box21932_2_gram10_left_eq box21932_2_gram10_right_eq box21932_2_gram11_checked box21932_2_gram12_checked

def box21932_2_gram8 : Tree 12 := .split 6 0x95409460a274706460727642 1 2 (62454279551934) box21932_2_gram9 box21932_2_gram10
private theorem box21932_2_gram8_checked : box21932_2_gram8.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box21932_2_gram8_run box21932_2_gram8_left_eq box21932_2_gram8_right_eq box21932_2_gram9_checked box21932_2_gram10_checked

def box21932_2_gram4 : Tree 12 := .split 18 0x702121535421532132102153532132102153705150213210215353213210215332515321 2 4 (-126308523360535) box21932_2_gram5 box21932_2_gram8
private theorem box21932_2_gram4_checked : box21932_2_gram4.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box21932_2_gram4_run box21932_2_gram4_left_eq box21932_2_gram4_right_eq box21932_2_gram5_checked box21932_2_gram8_checked

private def box21932_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram3_right.bind (run row21932Orientation.signs 24 0x75328132803282718231542173214321502121303210a743432121303210437221303210213032107031732121303210))).map Grid.toRows)
private def box21932_2_gram13_run0 : Option (Grid 12) := box21932_2_gram13_run0Rows.map Grid.ofRows
private theorem box21932_2_gram13_run0_eq : (box21932_2_gram3_right.bind (run row21932Orientation.signs 24 0x75328132803282718231542173214321502121303210a743432121303210437221303210213032107031732121303210)) = box21932_2_gram13_run0 := by decide +kernel

private theorem box21932_2_gram13_run : box21932_2_gram3_right.bind (run row21932Orientation.signs 24 0x75328132803282718231542173214321502121303210a743432121303210437221303210213032107031732121303210) = box21932_2_gram13_run0 :=
  box21932_2_gram13_run0_eq

private def box21932_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_2_gram13_run0 0 0 2 4 (-125302741324675) false).map Grid.toRows)
private def box21932_2_gram13_left : Option (Grid 12) := box21932_2_gram13_leftRows.map Grid.ofRows
private theorem box21932_2_gram13_left_eq : splitChild? row21932Orientation.signs box21932_2_gram13_run0 0 0 2 4 (-125302741324675) false = box21932_2_gram13_left := by decide +kernel

private def box21932_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_2_gram13_run0 0 0 2 4 (-125302741324675) true).map Grid.toRows)
private def box21932_2_gram13_right : Option (Grid 12) := box21932_2_gram13_rightRows.map Grid.ofRows
private theorem box21932_2_gram13_right_eq : splitChild? row21932Orientation.signs box21932_2_gram13_run0 0 0 2 4 (-125302741324675) true = box21932_2_gram13_right := by decide +kernel

private def box21932_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram13_left.bind (run row21932Orientation.signs 7 0xa74373a2a342a274a743a2434321))).map Grid.toRows)
private def box21932_2_gram14_run0 : Option (Grid 12) := box21932_2_gram14_run0Rows.map Grid.ofRows
private theorem box21932_2_gram14_run0_eq : (box21932_2_gram13_left.bind (run row21932Orientation.signs 7 0xa74373a2a342a274a743a2434321)) = box21932_2_gram14_run0 := by decide +kernel

private theorem box21932_2_gram14_run : box21932_2_gram13_left.bind (run row21932Orientation.signs 7 0xa74373a2a342a274a743a2434321) = box21932_2_gram14_run0 :=
  box21932_2_gram14_run0_eq

def box21932_2_gram14 : Tree 12 := .close 7 0xa74373a2a342a274a743a2434321
private theorem box21932_2_gram14_checked : box21932_2_gram14.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box21932_2_gram14_run (by decide +kernel)

private def box21932_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram13_right.bind (run row21932Orientation.signs 32 0xa54154909460945095baa5b9a9b56072a1427042a5324031a960954095baa5b9a086a9b5a674a2748693a24343a260727042a732a5329871867195719831403197216190a96097609460954092107064a243914343a26072a3427042a03240319460a674a27497647064a24386726372437261726072764270424031))).map Grid.toRows)
private def box21932_2_gram15_run0 : Option (Grid 12) := box21932_2_gram15_run0Rows.map Grid.ofRows
private theorem box21932_2_gram15_run0_eq : (box21932_2_gram13_right.bind (run row21932Orientation.signs 32 0xa54154909460945095baa5b9a9b56072a1427042a5324031a960954095baa5b9a086a9b5a674a2748693a24343a260727042a732a5329871867195719831403197216190a96097609460954092107064a243914343a26072a3427042a03240319460a674a27497647064a24386726372437261726072764270424031)) = box21932_2_gram15_run0 := by decide +kernel

private def box21932_2_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram15_run0.bind (run row21932Orientation.signs 30 0xa54154909460945095baa5b9a9b56072a1427042a5324031a960954095baa5b9a086a9b5a674a2748693a24343a260727042a732a532987186719571))).map Grid.toRows)
private def box21932_2_gram15_run32 : Option (Grid 12) := box21932_2_gram15_run32Rows.map Grid.ofRows
private theorem box21932_2_gram15_run32_eq : (box21932_2_gram15_run0.bind (run row21932Orientation.signs 30 0xa54154909460945095baa5b9a9b56072a1427042a5324031a960954095baa5b9a086a9b5a674a2748693a24343a260727042a732a532987186719571)) = box21932_2_gram15_run32 := by decide +kernel

private theorem box21932_2_gram15_run : box21932_2_gram13_right.bind (run row21932Orientation.signs 62 0xa54154909460945095baa5b9a9b56072a1427042a5324031a960954095baa5b9a086a9b5a674a2748693a24343a260727042a732a5329871867195719831403197216190a96097609460954092107064a243914343a26072a3427042a03240319460a674a27497647064a24386726372437261726072764270424031) = box21932_2_gram15_run32 :=
  run_from_eq row21932Orientation.signs 32 30 0xa54154909460945095baa5b9a9b56072a1427042a5324031a960954095baa5b9a086a9b5a674a2748693a24343a260727042a732a5329871867195719831403197216190a96097609460954092107064a243914343a26072a3427042a03240319460a674a27497647064a24386726372437261726072764270424031 box21932_2_gram15_run0_eq (box21932_2_gram15_run32_eq)

def box21932_2_gram15 : Tree 12 := .close 62 0xa54154909460945095baa5b9a9b56072a1427042a5324031a960954095baa5b9a086a9b5a674a2748693a24343a260727042a732a5329871867195719831403197216190a96097609460954092107064a243914343a26072a3427042a03240319460a674a27497647064a24386726372437261726072764270424031
private theorem box21932_2_gram15_checked : box21932_2_gram15.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box21932_2_gram15_run (by decide +kernel)

def box21932_2_gram13 : Tree 12 := .split 24 0x75328132803282718231542173214321502121303210a743432121303210437221303210213032107031732121303210 2 4 (-125302741324675) box21932_2_gram14 box21932_2_gram15
private theorem box21932_2_gram13_checked : box21932_2_gram13.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box21932_2_gram13_run box21932_2_gram13_left_eq box21932_2_gram13_right_eq box21932_2_gram14_checked box21932_2_gram15_checked

def box21932_2_gram3 : Tree 12 := .split 0 0x0 1 2 (78145238784534) box21932_2_gram4 box21932_2_gram13
private theorem box21932_2_gram3_checked : box21932_2_gram3.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box21932_2_gram3_run box21932_2_gram3_left_eq box21932_2_gram3_right_eq box21932_2_gram4_checked box21932_2_gram13_checked

def box21932_2_gram1 : Tree 12 := .split 10 0x3210215321303210215321303210215321303210 2 4 (-147536859424206) box21932_2_gram2 box21932_2_gram3
theorem box21932_2_gram1_checked : box21932_2_gram1.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box21932_2_gram1_run box21932_2_gram1_left_eq box21932_2_gram1_right_eq box21932_2_gram2_checked box21932_2_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
