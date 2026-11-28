module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28249Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28249Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28249 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28249_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28249Pattern row28249Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box28249_10_start : Option (Grid 12) := box28249_10_startRows.map Grid.ofRows
private theorem box28249_10_start_eq : (some (angleStart row28249Pattern row28249Cuts (207482242207841, 207851678114774))) = box28249_10_start := by decide +kernel

private def box28249_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_start.bind (run row28249Orientation.signs 6 0x6390a083a273904395318230))).map Grid.toRows)
private def box28249_10_gram0_run0 : Option (Grid 12) := box28249_10_gram0_run0Rows.map Grid.ofRows
private theorem box28249_10_gram0_run0_eq : (box28249_10_start.bind (run row28249Orientation.signs 6 0x6390a083a273904395318230)) = box28249_10_gram0_run0 := by decide +kernel

private theorem box28249_10_gram0_run : box28249_10_start.bind (run row28249Orientation.signs 6 0x6390a083a273904395318230) = box28249_10_gram0_run0 :=
  box28249_10_gram0_run0_eq

private def box28249_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_10_gram0_run0 0 0 0 10 (-82352567530063) false).map Grid.toRows)
private def box28249_10_gram0_left : Option (Grid 12) := box28249_10_gram0_leftRows.map Grid.ofRows
private theorem box28249_10_gram0_left_eq : splitChild? row28249Orientation.signs box28249_10_gram0_run0 0 0 0 10 (-82352567530063) false = box28249_10_gram0_left := by decide +kernel

private def box28249_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_10_gram0_run0 0 0 0 10 (-82352567530063) true).map Grid.toRows)
private def box28249_10_gram0_right : Option (Grid 12) := box28249_10_gram0_rightRows.map Grid.ofRows
private theorem box28249_10_gram0_right_eq : splitChild? row28249Orientation.signs box28249_10_gram0_run0 0 0 0 10 (-82352567530063) true = box28249_10_gram0_right := by decide +kernel

private def box28249_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram0_left.bind (run row28249Orientation.signs 4 0xa091a981a190a981))).map Grid.toRows)
private def box28249_10_gram1_run0 : Option (Grid 12) := box28249_10_gram1_run0Rows.map Grid.ofRows
private theorem box28249_10_gram1_run0_eq : (box28249_10_gram0_left.bind (run row28249Orientation.signs 4 0xa091a981a190a981)) = box28249_10_gram1_run0 := by decide +kernel

private theorem box28249_10_gram1_run : box28249_10_gram0_left.bind (run row28249Orientation.signs 4 0xa091a981a190a981) = box28249_10_gram1_run0 :=
  box28249_10_gram1_run0_eq

private def box28249_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_10_gram1_run0 0 0 0 7 (80900398693581) false).map Grid.toRows)
private def box28249_10_gram1_left : Option (Grid 12) := box28249_10_gram1_leftRows.map Grid.ofRows
private theorem box28249_10_gram1_left_eq : splitChild? row28249Orientation.signs box28249_10_gram1_run0 0 0 0 7 (80900398693581) false = box28249_10_gram1_left := by decide +kernel

private def box28249_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_10_gram1_run0 0 0 0 7 (80900398693581) true).map Grid.toRows)
private def box28249_10_gram1_right : Option (Grid 12) := box28249_10_gram1_rightRows.map Grid.ofRows
private theorem box28249_10_gram1_right_eq : splitChild? row28249Orientation.signs box28249_10_gram1_run0 0 0 0 7 (80900398693581) true = box28249_10_gram1_right := by decide +kernel

private def box28249_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram1_left.bind (run row28249Orientation.signs 30 0x73a8a37070a88793a091a9709740734070a88793a953a0919740734070a887939573a953a0919740734070a887939573a95395719740734071407130))).map Grid.toRows)
private def box28249_10_gram2_run0 : Option (Grid 12) := box28249_10_gram2_run0Rows.map Grid.ofRows
private theorem box28249_10_gram2_run0_eq : (box28249_10_gram1_left.bind (run row28249Orientation.signs 30 0x73a8a37070a88793a091a9709740734070a88793a953a0919740734070a887939573a953a0919740734070a887939573a95395719740734071407130)) = box28249_10_gram2_run0 := by decide +kernel

private theorem box28249_10_gram2_run : box28249_10_gram1_left.bind (run row28249Orientation.signs 30 0x73a8a37070a88793a091a9709740734070a88793a953a0919740734070a887939573a953a0919740734070a887939573a95395719740734071407130) = box28249_10_gram2_run0 :=
  box28249_10_gram2_run0_eq

def box28249_10_gram2 : Tree 12 := .close 30 0x73a8a37070a88793a091a9709740734070a88793a953a0919740734070a887939573a953a0919740734070a887939573a95395719740734071407130
private theorem box28249_10_gram2_checked : box28249_10_gram2.checkToFrom row28249Orientation.signs (fun _ => false) box28249_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box28249_10_gram2_run (by decide +kernel)

private def box28249_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram1_right.bind (run row28249Orientation.signs 1 0x7032))).map Grid.toRows)
private def box28249_10_gram3_run0 : Option (Grid 12) := box28249_10_gram3_run0Rows.map Grid.ofRows
private theorem box28249_10_gram3_run0_eq : (box28249_10_gram1_right.bind (run row28249Orientation.signs 1 0x7032)) = box28249_10_gram3_run0 := by decide +kernel

private theorem box28249_10_gram3_run : box28249_10_gram1_right.bind (run row28249Orientation.signs 1 0x7032) = box28249_10_gram3_run0 :=
  box28249_10_gram3_run0_eq

private def box28249_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_10_gram3_run0 0 0 0 10 (-131755661072236) false).map Grid.toRows)
private def box28249_10_gram3_left : Option (Grid 12) := box28249_10_gram3_leftRows.map Grid.ofRows
private theorem box28249_10_gram3_left_eq : splitChild? row28249Orientation.signs box28249_10_gram3_run0 0 0 0 10 (-131755661072236) false = box28249_10_gram3_left := by decide +kernel

private def box28249_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_10_gram3_run0 0 0 0 10 (-131755661072236) true).map Grid.toRows)
private def box28249_10_gram3_right : Option (Grid 12) := box28249_10_gram3_rightRows.map Grid.ofRows
private theorem box28249_10_gram3_right_eq : splitChild? row28249Orientation.signs box28249_10_gram3_run0 0 0 0 10 (-131755661072236) true = box28249_10_gram3_right := by decide +kernel

private theorem box28249_10_gram4_run : box28249_10_gram3_left.bind (run row28249Orientation.signs 0 0x0) = box28249_10_gram3_left :=
  run_from_zero row28249Orientation.signs 0 box28249_10_gram3_left

private def box28249_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_10_gram3_left 0 0 0 7 (108087295345789) false).map Grid.toRows)
private def box28249_10_gram4_left : Option (Grid 12) := box28249_10_gram4_leftRows.map Grid.ofRows
private theorem box28249_10_gram4_left_eq : splitChild? row28249Orientation.signs box28249_10_gram3_left 0 0 0 7 (108087295345789) false = box28249_10_gram4_left := by decide +kernel

private def box28249_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_10_gram3_left 0 0 0 7 (108087295345789) true).map Grid.toRows)
private def box28249_10_gram4_right : Option (Grid 12) := box28249_10_gram4_rightRows.map Grid.ofRows
private theorem box28249_10_gram4_right_eq : splitChild? row28249Orientation.signs box28249_10_gram3_left 0 0 0 7 (108087295345789) true = box28249_10_gram4_right := by decide +kernel

private def box28249_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram4_left.bind (run row28249Orientation.signs 10 0x8074807387a1874187a0a1907190a97097407340))).map Grid.toRows)
private def box28249_10_gram5_run0 : Option (Grid 12) := box28249_10_gram5_run0Rows.map Grid.ofRows
private theorem box28249_10_gram5_run0_eq : (box28249_10_gram4_left.bind (run row28249Orientation.signs 10 0x8074807387a1874187a0a1907190a97097407340)) = box28249_10_gram5_run0 := by decide +kernel

private theorem box28249_10_gram5_run : box28249_10_gram4_left.bind (run row28249Orientation.signs 10 0x8074807387a1874187a0a1907190a97097407340) = box28249_10_gram5_run0 :=
  box28249_10_gram5_run0_eq

def box28249_10_gram5 : Tree 12 := .close 10 0x8074807387a1874187a0a1907190a97097407340
private theorem box28249_10_gram5_checked : box28249_10_gram5.checkToFrom row28249Orientation.signs (fun _ => false) box28249_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box28249_10_gram5_run (by decide +kernel)

private def box28249_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram4_right.bind (run row28249Orientation.signs 28 0x7184703287a1a091a190a970327021307184703287a1a091a190a97032707032a091a981a1903270714071949743703287a0327097407320))).map Grid.toRows)
private def box28249_10_gram6_run0 : Option (Grid 12) := box28249_10_gram6_run0Rows.map Grid.ofRows
private theorem box28249_10_gram6_run0_eq : (box28249_10_gram4_right.bind (run row28249Orientation.signs 28 0x7184703287a1a091a190a970327021307184703287a1a091a190a97032707032a091a981a1903270714071949743703287a0327097407320)) = box28249_10_gram6_run0 := by decide +kernel

private theorem box28249_10_gram6_run : box28249_10_gram4_right.bind (run row28249Orientation.signs 28 0x7184703287a1a091a190a970327021307184703287a1a091a190a97032707032a091a981a1903270714071949743703287a0327097407320) = box28249_10_gram6_run0 :=
  box28249_10_gram6_run0_eq

private def box28249_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_10_gram6_run0 0 0 0 10 (-152733428137161) false).map Grid.toRows)
private def box28249_10_gram6_left : Option (Grid 12) := box28249_10_gram6_leftRows.map Grid.ofRows
private theorem box28249_10_gram6_left_eq : splitChild? row28249Orientation.signs box28249_10_gram6_run0 0 0 0 10 (-152733428137161) false = box28249_10_gram6_left := by decide +kernel

private def box28249_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_10_gram6_run0 0 0 0 10 (-152733428137161) true).map Grid.toRows)
private def box28249_10_gram6_right : Option (Grid 12) := box28249_10_gram6_rightRows.map Grid.ofRows
private theorem box28249_10_gram6_right_eq : splitChild? row28249Orientation.signs box28249_10_gram6_run0 0 0 0 10 (-152733428137161) true = box28249_10_gram6_right := by decide +kernel

private def box28249_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram6_left.bind (run row28249Orientation.signs 32 0x218771848174718284728742813287a182a1a2714231a190a970a27032402140813021307120421032104287218770947184978382738173807387a1a091a190a970))).map Grid.toRows)
private def box28249_10_gram7_run0 : Option (Grid 12) := box28249_10_gram7_run0Rows.map Grid.ofRows
private theorem box28249_10_gram7_run0_eq : (box28249_10_gram6_left.bind (run row28249Orientation.signs 32 0x218771848174718284728742813287a182a1a2714231a190a970a27032402140813021307120421032104287218770947184978382738173807387a1a091a190a970)) = box28249_10_gram7_run0 := by decide +kernel

private def box28249_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram7_run0.bind (run row28249Orientation.signs 1 0x2187))).map Grid.toRows)
private def box28249_10_gram7_run32 : Option (Grid 12) := box28249_10_gram7_run32Rows.map Grid.ofRows
private theorem box28249_10_gram7_run32_eq : (box28249_10_gram7_run0.bind (run row28249Orientation.signs 1 0x2187)) = box28249_10_gram7_run32 := by decide +kernel

private theorem box28249_10_gram7_run : box28249_10_gram6_left.bind (run row28249Orientation.signs 33 0x218771848174718284728742813287a182a1a2714231a190a970a27032402140813021307120421032104287218770947184978382738173807387a1a091a190a970) = box28249_10_gram7_run32 :=
  run_from_eq row28249Orientation.signs 32 1 0x218771848174718284728742813287a182a1a2714231a190a970a27032402140813021307120421032104287218770947184978382738173807387a1a091a190a970 box28249_10_gram7_run0_eq (box28249_10_gram7_run32_eq)

def box28249_10_gram7 : Tree 12 := .close 33 0x218771848174718284728742813287a182a1a2714231a190a970a27032402140813021307120421032104287218770947184978382738173807387a1a091a190a970
private theorem box28249_10_gram7_checked : box28249_10_gram7.checkToFrom row28249Orientation.signs (fun _ => false) box28249_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box28249_10_gram7_run (by decide +kernel)

private def box28249_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram6_right.bind (run row28249Orientation.signs 32 0x53b2b38282a152a1a190a97097402140a230213032104287b296709452a3a983a2738173a38287327132703287a197a0a190a970a270b9502140a23021307320951092105210321050a9b0a8428770947184a983827381738073ba53a3827132703287a197a032a0a190a970a2702140a2302130a3209510421050a9428771848493a983827381732173a3827132703287a132a0a190a970a2709840a2302130a32071848493a98382738173a3827132703287a132a0a190a970a2709840a2302130a3207184a983827381738073a3827132703287a132a0a190a970a270a2302130a3209510718482738173a3827132703287a132a0a190a970a270a230213071848273a3827132703287a182a032a0a32050a971848073a38287a1a98182a0a190a970a270))).map Grid.toRows)
private def box28249_10_gram8_run0 : Option (Grid 12) := box28249_10_gram8_run0Rows.map Grid.ofRows
private theorem box28249_10_gram8_run0_eq : (box28249_10_gram6_right.bind (run row28249Orientation.signs 32 0x53b2b38282a152a1a190a97097402140a230213032104287b296709452a3a983a2738173a38287327132703287a197a0a190a970a270b9502140a23021307320951092105210321050a9b0a8428770947184a983827381738073ba53a3827132703287a197a032a0a190a970a2702140a2302130a3209510421050a9428771848493a983827381732173a3827132703287a132a0a190a970a2709840a2302130a32071848493a98382738173a3827132703287a132a0a190a970a2709840a2302130a3207184a983827381738073a3827132703287a132a0a190a970a270a2302130a3209510718482738173a3827132703287a132a0a190a970a270a230213071848273a3827132703287a182a032a0a32050a971848073a38287a1a98182a0a190a970a270)) = box28249_10_gram8_run0 := by decide +kernel

private def box28249_10_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram8_run0.bind (run row28249Orientation.signs 32 0x53b2b38282a152a1a190a97097402140a230213032104287b296709452a3a983a2738173a38287327132703287a197a0a190a970a270b9502140a23021307320951092105210321050a9b0a8428770947184a983827381738073ba53a3827132703287a197a032a0a190a970a2702140a2302130a3209510421050a9428771848493a983827381732173a3827132703287a132a0a190a970a2709840a2302130a32071848493a98382738173a3827132703287a132a0a190a970a2709840a2302130a3207184a983827381738073a3827132703287a132a0a190a970a270a2302130a3209510))).map Grid.toRows)
private def box28249_10_gram8_run32 : Option (Grid 12) := box28249_10_gram8_run32Rows.map Grid.ofRows
private theorem box28249_10_gram8_run32_eq : (box28249_10_gram8_run0.bind (run row28249Orientation.signs 32 0x53b2b38282a152a1a190a97097402140a230213032104287b296709452a3a983a2738173a38287327132703287a197a0a190a970a270b9502140a23021307320951092105210321050a9b0a8428770947184a983827381738073ba53a3827132703287a197a032a0a190a970a2702140a2302130a3209510421050a9428771848493a983827381732173a3827132703287a132a0a190a970a2709840a2302130a32071848493a98382738173a3827132703287a132a0a190a970a2709840a2302130a3207184a983827381738073a3827132703287a132a0a190a970a270a2302130a3209510)) = box28249_10_gram8_run32 := by decide +kernel

private def box28249_10_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram8_run32.bind (run row28249Orientation.signs 32 0x53b2b38282a152a1a190a97097402140a230213032104287b296709452a3a983a2738173a38287327132703287a197a0a190a970a270b9502140a23021307320951092105210321050a9b0a8428770947184a983827381738073ba53a3827132703287a197a032a0a190a970a2702140a2302130a3209510421050a9428771848493a983827381732173a3827132703287a132a0a190a970a2709840a2302130a32071848493))).map Grid.toRows)
private def box28249_10_gram8_run64 : Option (Grid 12) := box28249_10_gram8_run64Rows.map Grid.ofRows
private theorem box28249_10_gram8_run64_eq : (box28249_10_gram8_run32.bind (run row28249Orientation.signs 32 0x53b2b38282a152a1a190a97097402140a230213032104287b296709452a3a983a2738173a38287327132703287a197a0a190a970a270b9502140a23021307320951092105210321050a9b0a8428770947184a983827381738073ba53a3827132703287a197a032a0a190a970a2702140a2302130a3209510421050a9428771848493a983827381732173a3827132703287a132a0a190a970a2709840a2302130a32071848493)) = box28249_10_gram8_run64 := by decide +kernel

private def box28249_10_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram8_run64.bind (run row28249Orientation.signs 32 0x53b2b38282a152a1a190a97097402140a230213032104287b296709452a3a983a2738173a38287327132703287a197a0a190a970a270b9502140a23021307320951092105210321050a9b0a8428770947184a983827381738073ba53a3827132703287a197a0))).map Grid.toRows)
private def box28249_10_gram8_run96 : Option (Grid 12) := box28249_10_gram8_run96Rows.map Grid.ofRows
private theorem box28249_10_gram8_run96_eq : (box28249_10_gram8_run64.bind (run row28249Orientation.signs 32 0x53b2b38282a152a1a190a97097402140a230213032104287b296709452a3a983a2738173a38287327132703287a197a0a190a970a270b9502140a23021307320951092105210321050a9b0a8428770947184a983827381738073ba53a3827132703287a197a0)) = box28249_10_gram8_run96 := by decide +kernel

private def box28249_10_gram8_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram8_run96.bind (run row28249Orientation.signs 19 0x53b2b38282a152a1a190a97097402140a230213032104287b296709452a3a983a2738173a382))).map Grid.toRows)
private def box28249_10_gram8_run128 : Option (Grid 12) := box28249_10_gram8_run128Rows.map Grid.ofRows
private theorem box28249_10_gram8_run128_eq : (box28249_10_gram8_run96.bind (run row28249Orientation.signs 19 0x53b2b38282a152a1a190a97097402140a230213032104287b296709452a3a983a2738173a382)) = box28249_10_gram8_run128 := by decide +kernel

private theorem box28249_10_gram8_run : box28249_10_gram6_right.bind (run row28249Orientation.signs 147 0x53b2b38282a152a1a190a97097402140a230213032104287b296709452a3a983a2738173a38287327132703287a197a0a190a970a270b9502140a23021307320951092105210321050a9b0a8428770947184a983827381738073ba53a3827132703287a197a032a0a190a970a2702140a2302130a3209510421050a9428771848493a983827381732173a3827132703287a132a0a190a970a2709840a2302130a32071848493a98382738173a3827132703287a132a0a190a970a2709840a2302130a3207184a983827381738073a3827132703287a132a0a190a970a270a2302130a3209510718482738173a3827132703287a132a0a190a970a270a230213071848273a3827132703287a182a032a0a32050a971848073a38287a1a98182a0a190a970a270) = box28249_10_gram8_run128 :=
  run_from_eq row28249Orientation.signs 32 115 0x53b2b38282a152a1a190a97097402140a230213032104287b296709452a3a983a2738173a38287327132703287a197a0a190a970a270b9502140a23021307320951092105210321050a9b0a8428770947184a983827381738073ba53a3827132703287a197a032a0a190a970a2702140a2302130a3209510421050a9428771848493a983827381732173a3827132703287a132a0a190a970a2709840a2302130a32071848493a98382738173a3827132703287a132a0a190a970a2709840a2302130a3207184a983827381738073a3827132703287a132a0a190a970a270a2302130a3209510718482738173a3827132703287a132a0a190a970a270a230213071848273a3827132703287a182a032a0a32050a971848073a38287a1a98182a0a190a970a270 box28249_10_gram8_run0_eq (run_from_eq row28249Orientation.signs 32 83 0x53b2b38282a152a1a190a97097402140a230213032104287b296709452a3a983a2738173a38287327132703287a197a0a190a970a270b9502140a23021307320951092105210321050a9b0a8428770947184a983827381738073ba53a3827132703287a197a032a0a190a970a2702140a2302130a3209510421050a9428771848493a983827381732173a3827132703287a132a0a190a970a2709840a2302130a32071848493a98382738173a3827132703287a132a0a190a970a2709840a2302130a3207184a983827381738073a3827132703287a132a0a190a970a270a2302130a3209510 box28249_10_gram8_run32_eq (run_from_eq row28249Orientation.signs 32 51 0x53b2b38282a152a1a190a97097402140a230213032104287b296709452a3a983a2738173a38287327132703287a197a0a190a970a270b9502140a23021307320951092105210321050a9b0a8428770947184a983827381738073ba53a3827132703287a197a032a0a190a970a2702140a2302130a3209510421050a9428771848493a983827381732173a3827132703287a132a0a190a970a2709840a2302130a32071848493 box28249_10_gram8_run64_eq (run_from_eq row28249Orientation.signs 32 19 0x53b2b38282a152a1a190a97097402140a230213032104287b296709452a3a983a2738173a38287327132703287a197a0a190a970a270b9502140a23021307320951092105210321050a9b0a8428770947184a983827381738073ba53a3827132703287a197a0 box28249_10_gram8_run96_eq (box28249_10_gram8_run128_eq))))

def box28249_10_gram8 : Tree 12 := .close 147 0x53b2b38282a152a1a190a97097402140a230213032104287b296709452a3a983a2738173a38287327132703287a197a0a190a970a270b9502140a23021307320951092105210321050a9b0a8428770947184a983827381738073ba53a3827132703287a197a032a0a190a970a2702140a2302130a3209510421050a9428771848493a983827381732173a3827132703287a132a0a190a970a2709840a2302130a32071848493a98382738173a3827132703287a132a0a190a970a2709840a2302130a3207184a983827381738073a3827132703287a132a0a190a970a270a2302130a3209510718482738173a3827132703287a132a0a190a970a270a230213071848273a3827132703287a182a032a0a32050a971848073a38287a1a98182a0a190a970a270
private theorem box28249_10_gram8_checked : box28249_10_gram8.checkToFrom row28249Orientation.signs (fun _ => false) box28249_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box28249_10_gram8_run (by decide +kernel)

def box28249_10_gram6 : Tree 12 := .split 28 0x7184703287a1a091a190a970327021307184703287a1a091a190a97032707032a091a981a1903270714071949743703287a0327097407320 0 10 (-152733428137161) box28249_10_gram7 box28249_10_gram8
private theorem box28249_10_gram6_checked : box28249_10_gram6.checkToFrom row28249Orientation.signs (fun _ => false) box28249_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box28249_10_gram6_run box28249_10_gram6_left_eq box28249_10_gram6_right_eq box28249_10_gram7_checked box28249_10_gram8_checked

def box28249_10_gram4 : Tree 12 := .split 0 0x0 0 7 (108087295345789) box28249_10_gram5 box28249_10_gram6
private theorem box28249_10_gram4_checked : box28249_10_gram4.checkToFrom row28249Orientation.signs (fun _ => false) box28249_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box28249_10_gram4_run box28249_10_gram4_left_eq box28249_10_gram4_right_eq box28249_10_gram5_checked box28249_10_gram6_checked

private theorem box28249_10_gram9_run : box28249_10_gram3_right.bind (run row28249Orientation.signs 0 0x0) = box28249_10_gram3_right :=
  run_from_zero row28249Orientation.signs 0 box28249_10_gram3_right

private def box28249_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_10_gram3_right 0 0 0 7 (108087295345789) false).map Grid.toRows)
private def box28249_10_gram9_left : Option (Grid 12) := box28249_10_gram9_leftRows.map Grid.ofRows
private theorem box28249_10_gram9_left_eq : splitChild? row28249Orientation.signs box28249_10_gram3_right 0 0 0 7 (108087295345789) false = box28249_10_gram9_left := by decide +kernel

private def box28249_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_10_gram3_right 0 0 0 7 (108087295345789) true).map Grid.toRows)
private def box28249_10_gram9_right : Option (Grid 12) := box28249_10_gram9_rightRows.map Grid.ofRows
private theorem box28249_10_gram9_right_eq : splitChild? row28249Orientation.signs box28249_10_gram3_right 0 0 0 7 (108087295345789) true = box28249_10_gram9_right := by decide +kernel

private def box28249_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram9_left.bind (run row28249Orientation.signs 6 0x73a88793a390a97097407340))).map Grid.toRows)
private def box28249_10_gram10_run0 : Option (Grid 12) := box28249_10_gram10_run0Rows.map Grid.ofRows
private theorem box28249_10_gram10_run0_eq : (box28249_10_gram9_left.bind (run row28249Orientation.signs 6 0x73a88793a390a97097407340)) = box28249_10_gram10_run0 := by decide +kernel

private theorem box28249_10_gram10_run : box28249_10_gram9_left.bind (run row28249Orientation.signs 6 0x73a88793a390a97097407340) = box28249_10_gram10_run0 :=
  box28249_10_gram10_run0_eq

def box28249_10_gram10 : Tree 12 := .close 6 0x73a88793a390a97097407340
private theorem box28249_10_gram10_checked : box28249_10_gram10.checkToFrom row28249Orientation.signs (fun _ => false) box28249_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box28249_10_gram10_run (by decide +kernel)

private def box28249_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram9_right.bind (run row28249Orientation.signs 4 0x9743703232707320))).map Grid.toRows)
private def box28249_10_gram11_run0 : Option (Grid 12) := box28249_10_gram11_run0Rows.map Grid.ofRows
private theorem box28249_10_gram11_run0_eq : (box28249_10_gram9_right.bind (run row28249Orientation.signs 4 0x9743703232707320)) = box28249_10_gram11_run0 := by decide +kernel

private theorem box28249_10_gram11_run : box28249_10_gram9_right.bind (run row28249Orientation.signs 4 0x9743703232707320) = box28249_10_gram11_run0 :=
  box28249_10_gram11_run0_eq

private def box28249_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_10_gram11_run0 0 0 0 10 (-107054114301150) false).map Grid.toRows)
private def box28249_10_gram11_left : Option (Grid 12) := box28249_10_gram11_leftRows.map Grid.ofRows
private theorem box28249_10_gram11_left_eq : splitChild? row28249Orientation.signs box28249_10_gram11_run0 0 0 0 10 (-107054114301150) false = box28249_10_gram11_left := by decide +kernel

private def box28249_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_10_gram11_run0 0 0 0 10 (-107054114301150) true).map Grid.toRows)
private def box28249_10_gram11_right : Option (Grid 12) := box28249_10_gram11_rightRows.map Grid.ofRows
private theorem box28249_10_gram11_right_eq : splitChild? row28249Orientation.signs box28249_10_gram11_run0 0 0 0 10 (-107054114301150) true = box28249_10_gram11_right := by decide +kernel

private def box28249_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram11_left.bind (run row28249Orientation.signs 22 0x2130a382703282a132a0a190a970a27021302173a382703232a0a27097407140a320703282a032a0a370a270))).map Grid.toRows)
private def box28249_10_gram12_run0 : Option (Grid 12) := box28249_10_gram12_run0Rows.map Grid.ofRows
private theorem box28249_10_gram12_run0_eq : (box28249_10_gram11_left.bind (run row28249Orientation.signs 22 0x2130a382703282a132a0a190a970a27021302173a382703232a0a27097407140a320703282a032a0a370a270)) = box28249_10_gram12_run0 := by decide +kernel

private theorem box28249_10_gram12_run : box28249_10_gram11_left.bind (run row28249Orientation.signs 22 0x2130a382703282a132a0a190a970a27021302173a382703232a0a27097407140a320703282a032a0a370a270) = box28249_10_gram12_run0 :=
  box28249_10_gram12_run0_eq

private def box28249_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_10_gram12_run0 0 0 0 10 (-119404887686693) false).map Grid.toRows)
private def box28249_10_gram12_left : Option (Grid 12) := box28249_10_gram12_leftRows.map Grid.ofRows
private theorem box28249_10_gram12_left_eq : splitChild? row28249Orientation.signs box28249_10_gram12_run0 0 0 0 10 (-119404887686693) false = box28249_10_gram12_left := by decide +kernel

private def box28249_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_10_gram12_run0 0 0 0 10 (-119404887686693) true).map Grid.toRows)
private def box28249_10_gram12_right : Option (Grid 12) := box28249_10_gram12_rightRows.map Grid.ofRows
private theorem box28249_10_gram12_right_eq : splitChild? row28249Orientation.signs box28249_10_gram12_run0 0 0 0 10 (-119404887686693) true = box28249_10_gram12_right := by decide +kernel

private def box28249_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram12_left.bind (run row28249Orientation.signs 32 0x32b7b387b796b296b9a5b7a5739475a37692a3828732763287a195a197a092a082a032a0ba90a1907190a970a270b9509740a2308130a320951050a9b0a895a380a3a983ba53a382703282a132a0a270a130a320))).map Grid.toRows)
private def box28249_10_gram13_run0 : Option (Grid 12) := box28249_10_gram13_run0Rows.map Grid.ofRows
private theorem box28249_10_gram13_run0_eq : (box28249_10_gram12_left.bind (run row28249Orientation.signs 32 0x32b7b387b796b296b9a5b7a5739475a37692a3828732763287a195a197a092a082a032a0ba90a1907190a970a270b9509740a2308130a320951050a9b0a895a380a3a983ba53a382703282a132a0a270a130a320)) = box28249_10_gram13_run0 := by decide +kernel

private def box28249_10_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram13_run0.bind (run row28249Orientation.signs 10 0x32b7b387b796b296b9a5b7a5739475a37692a382))).map Grid.toRows)
private def box28249_10_gram13_run32 : Option (Grid 12) := box28249_10_gram13_run32Rows.map Grid.ofRows
private theorem box28249_10_gram13_run32_eq : (box28249_10_gram13_run0.bind (run row28249Orientation.signs 10 0x32b7b387b796b296b9a5b7a5739475a37692a382)) = box28249_10_gram13_run32 := by decide +kernel

private theorem box28249_10_gram13_run : box28249_10_gram12_left.bind (run row28249Orientation.signs 42 0x32b7b387b796b296b9a5b7a5739475a37692a3828732763287a195a197a092a082a032a0ba90a1907190a970a270b9509740a2308130a320951050a9b0a895a380a3a983ba53a382703282a132a0a270a130a320) = box28249_10_gram13_run32 :=
  run_from_eq row28249Orientation.signs 32 10 0x32b7b387b796b296b9a5b7a5739475a37692a3828732763287a195a197a092a082a032a0ba90a1907190a970a270b9509740a2308130a320951050a9b0a895a380a3a983ba53a382703282a132a0a270a130a320 box28249_10_gram13_run0_eq (box28249_10_gram13_run32_eq)

def box28249_10_gram13 : Tree 12 := .close 42 0x32b7b387b796b296b9a5b7a5739475a37692a3828732763287a195a197a092a082a032a0ba90a1907190a970a270b9509740a2308130a320951050a9b0a895a380a3a983ba53a382703282a132a0a270a130a320
private theorem box28249_10_gram13_checked : box28249_10_gram13.checkToFrom row28249Orientation.signs (fun _ => false) box28249_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box28249_10_gram13_run (by decide +kernel)

private def box28249_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram12_right.bind (run row28249Orientation.signs 32 0x92b6b296b9a595a192a0ba90a190a970a2709740b2a8b0a882a380a3a983a283a382703282a132a0ba90a270a940a430a230a1302130a320b0a8a983a382703282a1ba8132a0a190a270))).map Grid.toRows)
private def box28249_10_gram14_run0 : Option (Grid 12) := box28249_10_gram14_run0Rows.map Grid.ofRows
private theorem box28249_10_gram14_run0_eq : (box28249_10_gram12_right.bind (run row28249Orientation.signs 32 0x92b6b296b9a595a192a0ba90a190a970a2709740b2a8b0a882a380a3a983a283a382703282a132a0ba90a270a940a430a230a1302130a320b0a8a983a382703282a1ba8132a0a190a270)) = box28249_10_gram14_run0 := by decide +kernel

private def box28249_10_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram14_run0.bind (run row28249Orientation.signs 5 0x92b6b296b9a595a192a0))).map Grid.toRows)
private def box28249_10_gram14_run32 : Option (Grid 12) := box28249_10_gram14_run32Rows.map Grid.ofRows
private theorem box28249_10_gram14_run32_eq : (box28249_10_gram14_run0.bind (run row28249Orientation.signs 5 0x92b6b296b9a595a192a0)) = box28249_10_gram14_run32 := by decide +kernel

private theorem box28249_10_gram14_run : box28249_10_gram12_right.bind (run row28249Orientation.signs 37 0x92b6b296b9a595a192a0ba90a190a970a2709740b2a8b0a882a380a3a983a283a382703282a132a0ba90a270a940a430a230a1302130a320b0a8a983a382703282a1ba8132a0a190a270) = box28249_10_gram14_run32 :=
  run_from_eq row28249Orientation.signs 32 5 0x92b6b296b9a595a192a0ba90a190a970a2709740b2a8b0a882a380a3a983a283a382703282a132a0ba90a270a940a430a230a1302130a320b0a8a983a382703282a1ba8132a0a190a270 box28249_10_gram14_run0_eq (box28249_10_gram14_run32_eq)

def box28249_10_gram14 : Tree 12 := .close 37 0x92b6b296b9a595a192a0ba90a190a970a2709740b2a8b0a882a380a3a983a283a382703282a132a0ba90a270a940a430a230a1302130a320b0a8a983a382703282a1ba8132a0a190a270
private theorem box28249_10_gram14_checked : box28249_10_gram14.checkToFrom row28249Orientation.signs (fun _ => false) box28249_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box28249_10_gram14_run (by decide +kernel)

def box28249_10_gram12 : Tree 12 := .split 22 0x2130a382703282a132a0a190a970a27021302173a382703232a0a27097407140a320703282a032a0a370a270 0 10 (-119404887686693) box28249_10_gram13 box28249_10_gram14
private theorem box28249_10_gram12_checked : box28249_10_gram12.checkToFrom row28249Orientation.signs (fun _ => false) box28249_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box28249_10_gram12_run box28249_10_gram12_left_eq box28249_10_gram12_right_eq box28249_10_gram13_checked box28249_10_gram14_checked

private def box28249_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram11_right.bind (run row28249Orientation.signs 7 0xa270703232a0a370a27097407140))).map Grid.toRows)
private def box28249_10_gram15_run0 : Option (Grid 12) := box28249_10_gram15_run0Rows.map Grid.ofRows
private theorem box28249_10_gram15_run0_eq : (box28249_10_gram11_right.bind (run row28249Orientation.signs 7 0xa270703232a0a370a27097407140)) = box28249_10_gram15_run0 := by decide +kernel

private theorem box28249_10_gram15_run : box28249_10_gram11_right.bind (run row28249Orientation.signs 7 0xa270703232a0a370a27097407140) = box28249_10_gram15_run0 :=
  box28249_10_gram15_run0_eq

private def box28249_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_10_gram15_run0 0 0 0 10 (-94703340915607) false).map Grid.toRows)
private def box28249_10_gram15_left : Option (Grid 12) := box28249_10_gram15_leftRows.map Grid.ofRows
private theorem box28249_10_gram15_left_eq : splitChild? row28249Orientation.signs box28249_10_gram15_run0 0 0 0 10 (-94703340915607) false = box28249_10_gram15_left := by decide +kernel

private def box28249_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_10_gram15_run0 0 0 0 10 (-94703340915607) true).map Grid.toRows)
private def box28249_10_gram15_right : Option (Grid 12) := box28249_10_gram15_rightRows.map Grid.ofRows
private theorem box28249_10_gram15_right_eq : splitChild? row28249Orientation.signs box28249_10_gram15_run0 0 0 0 10 (-94703340915607) true = box28249_10_gram15_right := by decide +kernel

private def box28249_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram15_left.bind (run row28249Orientation.signs 29 0xb2a8b296b9a582a3a38295a182a192a032a0ba90a190a970a27097402130a3209510b0a880a3a983a382703250a1ba8182a032a0a270a130a320))).map Grid.toRows)
private def box28249_10_gram16_run0 : Option (Grid 12) := box28249_10_gram16_run0Rows.map Grid.ofRows
private theorem box28249_10_gram16_run0_eq : (box28249_10_gram15_left.bind (run row28249Orientation.signs 29 0xb2a8b296b9a582a3a38295a182a192a032a0ba90a190a970a27097402130a3209510b0a880a3a983a382703250a1ba8182a032a0a270a130a320)) = box28249_10_gram16_run0 := by decide +kernel

private theorem box28249_10_gram16_run : box28249_10_gram15_left.bind (run row28249Orientation.signs 29 0xb2a8b296b9a582a3a38295a182a192a032a0ba90a190a970a27097402130a3209510b0a880a3a983a382703250a1ba8182a032a0a270a130a320) = box28249_10_gram16_run0 :=
  box28249_10_gram16_run0_eq

def box28249_10_gram16 : Tree 12 := .close 29 0xb2a8b296b9a582a3a38295a182a192a032a0ba90a190a970a27097402130a3209510b0a880a3a983a382703250a1ba8182a032a0a270a130a320
private theorem box28249_10_gram16_checked : box28249_10_gram16.checkToFrom row28249Orientation.signs (fun _ => false) box28249_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box28249_10_gram16_run (by decide +kernel)

private def box28249_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram15_right.bind (run row28249Orientation.signs 32 0xb1a2ba82b18282a1ba21a190a970a27097402130b296b9a5a983a3827032b9a195a182a1957192a032a0ba90a1907190a970a2709740a1302130a3209510b0a8b1a52173a382703275a150a1ba8182a032a0a190a970a370a270))).map Grid.toRows)
private def box28249_10_gram17_run0 : Option (Grid 12) := box28249_10_gram17_run0Rows.map Grid.ofRows
private theorem box28249_10_gram17_run0_eq : (box28249_10_gram15_right.bind (run row28249Orientation.signs 32 0xb1a2ba82b18282a1ba21a190a970a27097402130b296b9a5a983a3827032b9a195a182a1957192a032a0ba90a1907190a970a2709740a1302130a3209510b0a8b1a52173a382703275a150a1ba8182a032a0a190a970a370a270)) = box28249_10_gram17_run0 := by decide +kernel

private def box28249_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram17_run0.bind (run row28249Orientation.signs 13 0xb1a2ba82b18282a1ba21a190a970a27097402130b296b9a5a983))).map Grid.toRows)
private def box28249_10_gram17_run32 : Option (Grid 12) := box28249_10_gram17_run32Rows.map Grid.ofRows
private theorem box28249_10_gram17_run32_eq : (box28249_10_gram17_run0.bind (run row28249Orientation.signs 13 0xb1a2ba82b18282a1ba21a190a970a27097402130b296b9a5a983)) = box28249_10_gram17_run32 := by decide +kernel

private theorem box28249_10_gram17_run : box28249_10_gram15_right.bind (run row28249Orientation.signs 45 0xb1a2ba82b18282a1ba21a190a970a27097402130b296b9a5a983a3827032b9a195a182a1957192a032a0ba90a1907190a970a2709740a1302130a3209510b0a8b1a52173a382703275a150a1ba8182a032a0a190a970a370a270) = box28249_10_gram17_run32 :=
  run_from_eq row28249Orientation.signs 32 13 0xb1a2ba82b18282a1ba21a190a970a27097402130b296b9a5a983a3827032b9a195a182a1957192a032a0ba90a1907190a970a2709740a1302130a3209510b0a8b1a52173a382703275a150a1ba8182a032a0a190a970a370a270 box28249_10_gram17_run0_eq (box28249_10_gram17_run32_eq)

def box28249_10_gram17 : Tree 12 := .close 45 0xb1a2ba82b18282a1ba21a190a970a27097402130b296b9a5a983a3827032b9a195a182a1957192a032a0ba90a1907190a970a2709740a1302130a3209510b0a8b1a52173a382703275a150a1ba8182a032a0a190a970a370a270
private theorem box28249_10_gram17_checked : box28249_10_gram17.checkToFrom row28249Orientation.signs (fun _ => false) box28249_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box28249_10_gram17_run (by decide +kernel)

def box28249_10_gram15 : Tree 12 := .split 7 0xa270703232a0a370a27097407140 0 10 (-94703340915607) box28249_10_gram16 box28249_10_gram17
private theorem box28249_10_gram15_checked : box28249_10_gram15.checkToFrom row28249Orientation.signs (fun _ => false) box28249_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box28249_10_gram15_run box28249_10_gram15_left_eq box28249_10_gram15_right_eq box28249_10_gram16_checked box28249_10_gram17_checked

def box28249_10_gram11 : Tree 12 := .split 4 0x9743703232707320 0 10 (-107054114301150) box28249_10_gram12 box28249_10_gram15
private theorem box28249_10_gram11_checked : box28249_10_gram11.checkToFrom row28249Orientation.signs (fun _ => false) box28249_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box28249_10_gram11_run box28249_10_gram11_left_eq box28249_10_gram11_right_eq box28249_10_gram12_checked box28249_10_gram15_checked

def box28249_10_gram9 : Tree 12 := .split 0 0x0 0 7 (108087295345789) box28249_10_gram10 box28249_10_gram11
private theorem box28249_10_gram9_checked : box28249_10_gram9.checkToFrom row28249Orientation.signs (fun _ => false) box28249_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box28249_10_gram9_run box28249_10_gram9_left_eq box28249_10_gram9_right_eq box28249_10_gram10_checked box28249_10_gram11_checked

def box28249_10_gram3 : Tree 12 := .split 1 0x7032 0 10 (-131755661072236) box28249_10_gram4 box28249_10_gram9
private theorem box28249_10_gram3_checked : box28249_10_gram3.checkToFrom row28249Orientation.signs (fun _ => false) box28249_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box28249_10_gram3_run box28249_10_gram3_left_eq box28249_10_gram3_right_eq box28249_10_gram4_checked box28249_10_gram9_checked

def box28249_10_gram1 : Tree 12 := .split 4 0xa091a981a190a981 0 7 (80900398693581) box28249_10_gram2 box28249_10_gram3
private theorem box28249_10_gram1_checked : box28249_10_gram1.checkToFrom row28249Orientation.signs (fun _ => false) box28249_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box28249_10_gram1_run box28249_10_gram1_left_eq box28249_10_gram1_right_eq box28249_10_gram2_checked box28249_10_gram3_checked

private def box28249_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram0_right.bind (run row28249Orientation.signs 1 0xa930))).map Grid.toRows)
private def box28249_10_gram18_run0 : Option (Grid 12) := box28249_10_gram18_run0Rows.map Grid.ofRows
private theorem box28249_10_gram18_run0_eq : (box28249_10_gram0_right.bind (run row28249Orientation.signs 1 0xa930)) = box28249_10_gram18_run0 := by decide +kernel

private theorem box28249_10_gram18_run : box28249_10_gram0_right.bind (run row28249Orientation.signs 1 0xa930) = box28249_10_gram18_run0 :=
  box28249_10_gram18_run0_eq

private def box28249_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_10_gram18_run0 0 0 0 7 (80900398693581) false).map Grid.toRows)
private def box28249_10_gram18_left : Option (Grid 12) := box28249_10_gram18_leftRows.map Grid.ofRows
private theorem box28249_10_gram18_left_eq : splitChild? row28249Orientation.signs box28249_10_gram18_run0 0 0 0 7 (80900398693581) false = box28249_10_gram18_left := by decide +kernel

private def box28249_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_10_gram18_run0 0 0 0 7 (80900398693581) true).map Grid.toRows)
private def box28249_10_gram18_right : Option (Grid 12) := box28249_10_gram18_rightRows.map Grid.ofRows
private theorem box28249_10_gram18_right_eq : splitChild? row28249Orientation.signs box28249_10_gram18_run0 0 0 0 7 (80900398693581) true = box28249_10_gram18_right := by decide +kernel

private def box28249_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram18_left.bind (run row28249Orientation.signs 9 0xb0515091b78187939573a490a97097407130))).map Grid.toRows)
private def box28249_10_gram19_run0 : Option (Grid 12) := box28249_10_gram19_run0Rows.map Grid.ofRows
private theorem box28249_10_gram19_run0_eq : (box28249_10_gram18_left.bind (run row28249Orientation.signs 9 0xb0515091b78187939573a490a97097407130)) = box28249_10_gram19_run0 := by decide +kernel

private theorem box28249_10_gram19_run : box28249_10_gram18_left.bind (run row28249Orientation.signs 9 0xb0515091b78187939573a490a97097407130) = box28249_10_gram19_run0 :=
  box28249_10_gram19_run0_eq

private def box28249_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_10_gram19_run0 0 0 0 10 (-32500531042137) false).map Grid.toRows)
private def box28249_10_gram19_left : Option (Grid 12) := box28249_10_gram19_leftRows.map Grid.ofRows
private theorem box28249_10_gram19_left_eq : splitChild? row28249Orientation.signs box28249_10_gram19_run0 0 0 0 10 (-32500531042137) false = box28249_10_gram19_left := by decide +kernel

private def box28249_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_10_gram19_run0 0 0 0 10 (-32500531042137) true).map Grid.toRows)
private def box28249_10_gram19_right : Option (Grid 12) := box28249_10_gram19_rightRows.map Grid.ofRows
private theorem box28249_10_gram19_right_eq : splitChild? row28249Orientation.signs box28249_10_gram19_run0 0 0 0 10 (-32500531042137) true = box28249_10_gram19_right := by decide +kernel

private def box28249_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram19_left.bind (run row28249Orientation.signs 5 0x40a880a3a083a340a470))).map Grid.toRows)
private def box28249_10_gram20_run0 : Option (Grid 12) := box28249_10_gram20_run0Rows.map Grid.ofRows
private theorem box28249_10_gram20_run0_eq : (box28249_10_gram19_left.bind (run row28249Orientation.signs 5 0x40a880a3a083a340a470)) = box28249_10_gram20_run0 := by decide +kernel

private theorem box28249_10_gram20_run : box28249_10_gram19_left.bind (run row28249Orientation.signs 5 0x40a880a3a083a340a470) = box28249_10_gram20_run0 :=
  box28249_10_gram20_run0_eq

def box28249_10_gram20 : Tree 12 := .close 5 0x40a880a3a083a340a470
private theorem box28249_10_gram20_checked : box28249_10_gram20.checkToFrom row28249Orientation.signs (fun _ => false) box28249_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box28249_10_gram20_run (by decide +kernel)

private def box28249_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram19_right.bind (run row28249Orientation.signs 32 0x90b5b0848493809398b150b1b091b981b481b0818130951050a9a9b8b4a5b1a554a1ba90a190b970984084309510b7a8b0a887a380a3a983ba81a190a970a470a340))).map Grid.toRows)
private def box28249_10_gram21_run0 : Option (Grid 12) := box28249_10_gram21_run0Rows.map Grid.ofRows
private theorem box28249_10_gram21_run0_eq : (box28249_10_gram19_right.bind (run row28249Orientation.signs 32 0x90b5b0848493809398b150b1b091b981b481b0818130951050a9a9b8b4a5b1a554a1ba90a190b970984084309510b7a8b0a887a380a3a983ba81a190a970a470a340)) = box28249_10_gram21_run0 := by decide +kernel

private def box28249_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram21_run0.bind (run row28249Orientation.signs 1 0x90b5))).map Grid.toRows)
private def box28249_10_gram21_run32 : Option (Grid 12) := box28249_10_gram21_run32Rows.map Grid.ofRows
private theorem box28249_10_gram21_run32_eq : (box28249_10_gram21_run0.bind (run row28249Orientation.signs 1 0x90b5)) = box28249_10_gram21_run32 := by decide +kernel

private theorem box28249_10_gram21_run : box28249_10_gram19_right.bind (run row28249Orientation.signs 33 0x90b5b0848493809398b150b1b091b981b481b0818130951050a9a9b8b4a5b1a554a1ba90a190b970984084309510b7a8b0a887a380a3a983ba81a190a970a470a340) = box28249_10_gram21_run32 :=
  run_from_eq row28249Orientation.signs 32 1 0x90b5b0848493809398b150b1b091b981b481b0818130951050a9a9b8b4a5b1a554a1ba90a190b970984084309510b7a8b0a887a380a3a983ba81a190a970a470a340 box28249_10_gram21_run0_eq (box28249_10_gram21_run32_eq)

def box28249_10_gram21 : Tree 12 := .close 33 0x90b5b0848493809398b150b1b091b981b481b0818130951050a9a9b8b4a5b1a554a1ba90a190b970984084309510b7a8b0a887a380a3a983ba81a190a970a470a340
private theorem box28249_10_gram21_checked : box28249_10_gram21.checkToFrom row28249Orientation.signs (fun _ => false) box28249_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box28249_10_gram21_run (by decide +kernel)

def box28249_10_gram19 : Tree 12 := .split 9 0xb0515091b78187939573a490a97097407130 0 10 (-32500531042137) box28249_10_gram20 box28249_10_gram21
private theorem box28249_10_gram19_checked : box28249_10_gram19.checkToFrom row28249Orientation.signs (fun _ => false) box28249_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box28249_10_gram19_run box28249_10_gram19_left_eq box28249_10_gram19_right_eq box28249_10_gram20_checked box28249_10_gram21_checked

private def box28249_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram18_right.bind (run row28249Orientation.signs 2 0x97407032))).map Grid.toRows)
private def box28249_10_gram22_run0 : Option (Grid 12) := box28249_10_gram22_run0Rows.map Grid.ofRows
private theorem box28249_10_gram22_run0_eq : (box28249_10_gram18_right.bind (run row28249Orientation.signs 2 0x97407032)) = box28249_10_gram22_run0 := by decide +kernel

private theorem box28249_10_gram22_run : box28249_10_gram18_right.bind (run row28249Orientation.signs 2 0x97407032) = box28249_10_gram22_run0 :=
  box28249_10_gram22_run0_eq

private def box28249_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_10_gram22_run0 0 0 0 10 (-32835893955821) false).map Grid.toRows)
private def box28249_10_gram22_left : Option (Grid 12) := box28249_10_gram22_leftRows.map Grid.ofRows
private theorem box28249_10_gram22_left_eq : splitChild? row28249Orientation.signs box28249_10_gram22_run0 0 0 0 10 (-32835893955821) false = box28249_10_gram22_left := by decide +kernel

private def box28249_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_10_gram22_run0 0 0 0 10 (-32835893955821) true).map Grid.toRows)
private def box28249_10_gram22_right : Option (Grid 12) := box28249_10_gram22_rightRows.map Grid.ofRows
private theorem box28249_10_gram22_right_eq : splitChild? row28249Orientation.signs box28249_10_gram22_run0 0 0 0 10 (-32835893955821) true = box28249_10_gram22_right := by decide +kernel

private def box28249_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram22_left.bind (run row28249Orientation.signs 1 0xa430))).map Grid.toRows)
private def box28249_10_gram23_run0 : Option (Grid 12) := box28249_10_gram23_run0Rows.map Grid.ofRows
private theorem box28249_10_gram23_run0_eq : (box28249_10_gram22_left.bind (run row28249Orientation.signs 1 0xa430)) = box28249_10_gram23_run0 := by decide +kernel

private theorem box28249_10_gram23_run : box28249_10_gram22_left.bind (run row28249Orientation.signs 1 0xa430) = box28249_10_gram23_run0 :=
  box28249_10_gram23_run0_eq

private def box28249_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_10_gram23_run0 0 0 0 7 (108087295345789) false).map Grid.toRows)
private def box28249_10_gram23_left : Option (Grid 12) := box28249_10_gram23_leftRows.map Grid.ofRows
private theorem box28249_10_gram23_left_eq : splitChild? row28249Orientation.signs box28249_10_gram23_run0 0 0 0 7 (108087295345789) false = box28249_10_gram23_left := by decide +kernel

private def box28249_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_10_gram23_run0 0 0 0 7 (108087295345789) true).map Grid.toRows)
private def box28249_10_gram23_right : Option (Grid 12) := box28249_10_gram23_rightRows.map Grid.ofRows
private theorem box28249_10_gram23_right_eq : splitChild? row28249Orientation.signs box28249_10_gram23_run0 0 0 0 7 (108087295345789) true = box28249_10_gram23_right := by decide +kernel

private def box28249_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram23_left.bind (run row28249Orientation.signs 32 0x6397b2967632b971b7a86397b1a57632ba9063977632b971b7a86397b1a5b0627632ba90b971b7a863976097b796b1a5ba907632b9716397b796b0627632b971b7a863976097b796b1a57632ba90b970b7a86397b0627632b78132707140b0a8639760977394719487a380a3879376927632ba8192a0a190a970a470a3709270327097407340))).map Grid.toRows)
private def box28249_10_gram24_run0 : Option (Grid 12) := box28249_10_gram24_run0Rows.map Grid.ofRows
private theorem box28249_10_gram24_run0_eq : (box28249_10_gram23_left.bind (run row28249Orientation.signs 32 0x6397b2967632b971b7a86397b1a57632ba9063977632b971b7a86397b1a5b0627632ba90b971b7a863976097b796b1a5ba907632b9716397b796b0627632b971b7a863976097b796b1a57632ba90b970b7a86397b0627632b78132707140b0a8639760977394719487a380a3879376927632ba8192a0a190a970a470a3709270327097407340)) = box28249_10_gram24_run0 := by decide +kernel

private def box28249_10_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram24_run0.bind (run row28249Orientation.signs 32 0x6397b2967632b971b7a86397b1a57632ba9063977632b971b7a86397b1a5b0627632ba90b971b7a863976097b796b1a5ba907632b9716397b796b0627632b971b7a863976097))).map Grid.toRows)
private def box28249_10_gram24_run32 : Option (Grid 12) := box28249_10_gram24_run32Rows.map Grid.ofRows
private theorem box28249_10_gram24_run32_eq : (box28249_10_gram24_run0.bind (run row28249Orientation.signs 32 0x6397b2967632b971b7a86397b1a57632ba9063977632b971b7a86397b1a5b0627632ba90b971b7a863976097b796b1a5ba907632b9716397b796b0627632b971b7a863976097)) = box28249_10_gram24_run32 := by decide +kernel

private def box28249_10_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram24_run32.bind (run row28249Orientation.signs 3 0x6397b2967632))).map Grid.toRows)
private def box28249_10_gram24_run64 : Option (Grid 12) := box28249_10_gram24_run64Rows.map Grid.ofRows
private theorem box28249_10_gram24_run64_eq : (box28249_10_gram24_run32.bind (run row28249Orientation.signs 3 0x6397b2967632)) = box28249_10_gram24_run64 := by decide +kernel

private theorem box28249_10_gram24_run : box28249_10_gram23_left.bind (run row28249Orientation.signs 67 0x6397b2967632b971b7a86397b1a57632ba9063977632b971b7a86397b1a5b0627632ba90b971b7a863976097b796b1a5ba907632b9716397b796b0627632b971b7a863976097b796b1a57632ba90b970b7a86397b0627632b78132707140b0a8639760977394719487a380a3879376927632ba8192a0a190a970a470a3709270327097407340) = box28249_10_gram24_run64 :=
  run_from_eq row28249Orientation.signs 32 35 0x6397b2967632b971b7a86397b1a57632ba9063977632b971b7a86397b1a5b0627632ba90b971b7a863976097b796b1a5ba907632b9716397b796b0627632b971b7a863976097b796b1a57632ba90b970b7a86397b0627632b78132707140b0a8639760977394719487a380a3879376927632ba8192a0a190a970a470a3709270327097407340 box28249_10_gram24_run0_eq (run_from_eq row28249Orientation.signs 32 3 0x6397b2967632b971b7a86397b1a57632ba9063977632b971b7a86397b1a5b0627632ba90b971b7a863976097b796b1a5ba907632b9716397b796b0627632b971b7a863976097 box28249_10_gram24_run32_eq (box28249_10_gram24_run64_eq))

private def box28249_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_10_gram24_run64 0 0 0 10 (-57594230742942) false).map Grid.toRows)
private def box28249_10_gram24_left : Option (Grid 12) := box28249_10_gram24_leftRows.map Grid.ofRows
private theorem box28249_10_gram24_left_eq : splitChild? row28249Orientation.signs box28249_10_gram24_run64 0 0 0 10 (-57594230742942) false = box28249_10_gram24_left := by decide +kernel

private def box28249_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_10_gram24_run64 0 0 0 10 (-57594230742942) true).map Grid.toRows)
private def box28249_10_gram24_right : Option (Grid 12) := box28249_10_gram24_rightRows.map Grid.ofRows
private theorem box28249_10_gram24_right_eq : splitChild? row28249Orientation.signs box28249_10_gram24_run64 0 0 0 10 (-57594230742942) true = box28249_10_gram24_right := by decide +kernel

private def box28249_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram24_left.bind (run row28249Orientation.signs 5 0x40a880a3a083a340a470))).map Grid.toRows)
private def box28249_10_gram25_run0 : Option (Grid 12) := box28249_10_gram25_run0Rows.map Grid.ofRows
private theorem box28249_10_gram25_run0_eq : (box28249_10_gram24_left.bind (run row28249Orientation.signs 5 0x40a880a3a083a340a470)) = box28249_10_gram25_run0 := by decide +kernel

private theorem box28249_10_gram25_run : box28249_10_gram24_left.bind (run row28249Orientation.signs 5 0x40a880a3a083a340a470) = box28249_10_gram25_run0 :=
  box28249_10_gram25_run0_eq

def box28249_10_gram25 : Tree 12 := .close 5 0x40a880a3a083a340a470
private theorem box28249_10_gram25_checked : box28249_10_gram25.checkToFrom row28249Orientation.signs (fun _ => false) box28249_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box28249_10_gram25_run (by decide +kernel)

private def box28249_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram24_right.bind (run row28249Orientation.signs 23 0xa950951050a995b6657353915091951050a995b6b98365739543b3a2763275a154a1ba90a190a970a370a270a340))).map Grid.toRows)
private def box28249_10_gram26_run0 : Option (Grid 12) := box28249_10_gram26_run0Rows.map Grid.ofRows
private theorem box28249_10_gram26_run0_eq : (box28249_10_gram24_right.bind (run row28249Orientation.signs 23 0xa950951050a995b6657353915091951050a995b6b98365739543b3a2763275a154a1ba90a190a970a370a270a340)) = box28249_10_gram26_run0 := by decide +kernel

private theorem box28249_10_gram26_run : box28249_10_gram24_right.bind (run row28249Orientation.signs 23 0xa950951050a995b6657353915091951050a995b6b98365739543b3a2763275a154a1ba90a190a970a370a270a340) = box28249_10_gram26_run0 :=
  box28249_10_gram26_run0_eq

def box28249_10_gram26 : Tree 12 := .close 23 0xa950951050a995b6657353915091951050a995b6b98365739543b3a2763275a154a1ba90a190a970a370a270a340
private theorem box28249_10_gram26_checked : box28249_10_gram26.checkToFrom row28249Orientation.signs (fun _ => false) box28249_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box28249_10_gram26_run (by decide +kernel)

def box28249_10_gram24 : Tree 12 := .split 67 0x6397b2967632b971b7a86397b1a57632ba9063977632b971b7a86397b1a5b0627632ba90b971b7a863976097b796b1a5ba907632b9716397b796b0627632b971b7a863976097b796b1a57632ba90b970b7a86397b0627632b78132707140b0a8639760977394719487a380a3879376927632ba8192a0a190a970a470a3709270327097407340 0 10 (-57594230742942) box28249_10_gram25 box28249_10_gram26
private theorem box28249_10_gram24_checked : box28249_10_gram24.checkToFrom row28249Orientation.signs (fun _ => false) box28249_10_gram23_left = true :=
  Tree.checkToFrom_split_eq box28249_10_gram24_run box28249_10_gram24_left_eq box28249_10_gram24_right_eq box28249_10_gram25_checked box28249_10_gram26_checked

private def box28249_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram23_right.bind (run row28249Orientation.signs 14 0xa97097407140b0a880a37032b051a370327070323270703232707320))).map Grid.toRows)
private def box28249_10_gram27_run0 : Option (Grid 12) := box28249_10_gram27_run0Rows.map Grid.ofRows
private theorem box28249_10_gram27_run0_eq : (box28249_10_gram23_right.bind (run row28249Orientation.signs 14 0xa97097407140b0a880a37032b051a370327070323270703232707320)) = box28249_10_gram27_run0 := by decide +kernel

private theorem box28249_10_gram27_run : box28249_10_gram23_right.bind (run row28249Orientation.signs 14 0xa97097407140b0a880a37032b051a370327070323270703232707320) = box28249_10_gram27_run0 :=
  box28249_10_gram27_run0_eq

private def box28249_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_10_gram27_run0 0 0 0 10 (-57594230742942) false).map Grid.toRows)
private def box28249_10_gram27_left : Option (Grid 12) := box28249_10_gram27_leftRows.map Grid.ofRows
private theorem box28249_10_gram27_left_eq : splitChild? row28249Orientation.signs box28249_10_gram27_run0 0 0 0 10 (-57594230742942) false = box28249_10_gram27_left := by decide +kernel

private def box28249_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_10_gram27_run0 0 0 0 10 (-57594230742942) true).map Grid.toRows)
private def box28249_10_gram27_right : Option (Grid 12) := box28249_10_gram27_rightRows.map Grid.ofRows
private theorem box28249_10_gram27_right_eq : splitChild? row28249Orientation.signs box28249_10_gram27_run0 0 0 0 10 (-57594230742942) true = box28249_10_gram27_right := by decide +kernel

private def box28249_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram27_left.bind (run row28249Orientation.signs 32 0xb1a2b192b96292a0a190a970a9309720a3b821b8b3a8b2a892b6b296b1a5b983b3a2a38282b1ba2182a0a190a9709740b296b1a580a3b983b3a29741ba2192a032a0a370a2702130b296b1a5217371327032b9a1ba8192a032a0a190a970a370a270974071402130b1a57032ba8132a0a190a270a940a430a130))).map Grid.toRows)
private def box28249_10_gram28_run0 : Option (Grid 12) := box28249_10_gram28_run0Rows.map Grid.ofRows
private theorem box28249_10_gram28_run0_eq : (box28249_10_gram27_left.bind (run row28249Orientation.signs 32 0xb1a2b192b96292a0a190a970a9309720a3b821b8b3a8b2a892b6b296b1a5b983b3a2a38282b1ba2182a0a190a9709740b296b1a580a3b983b3a29741ba2192a032a0a370a2702130b296b1a5217371327032b9a1ba8192a032a0a190a970a370a270974071402130b1a57032ba8132a0a190a270a940a430a130)) = box28249_10_gram28_run0 := by decide +kernel

private def box28249_10_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram28_run0.bind (run row28249Orientation.signs 29 0xb1a2b192b96292a0a190a970a9309720a3b821b8b3a8b2a892b6b296b1a5b983b3a2a38282b1ba2182a0a190a9709740b296b1a580a3b983b3a2))).map Grid.toRows)
private def box28249_10_gram28_run32 : Option (Grid 12) := box28249_10_gram28_run32Rows.map Grid.ofRows
private theorem box28249_10_gram28_run32_eq : (box28249_10_gram28_run0.bind (run row28249Orientation.signs 29 0xb1a2b192b96292a0a190a970a9309720a3b821b8b3a8b2a892b6b296b1a5b983b3a2a38282b1ba2182a0a190a9709740b296b1a580a3b983b3a2)) = box28249_10_gram28_run32 := by decide +kernel

private theorem box28249_10_gram28_run : box28249_10_gram27_left.bind (run row28249Orientation.signs 61 0xb1a2b192b96292a0a190a970a9309720a3b821b8b3a8b2a892b6b296b1a5b983b3a2a38282b1ba2182a0a190a9709740b296b1a580a3b983b3a29741ba2192a032a0a370a2702130b296b1a5217371327032b9a1ba8192a032a0a190a970a370a270974071402130b1a57032ba8132a0a190a270a940a430a130) = box28249_10_gram28_run32 :=
  run_from_eq row28249Orientation.signs 32 29 0xb1a2b192b96292a0a190a970a9309720a3b821b8b3a8b2a892b6b296b1a5b983b3a2a38282b1ba2182a0a190a9709740b296b1a580a3b983b3a29741ba2192a032a0a370a2702130b296b1a5217371327032b9a1ba8192a032a0a190a970a370a270974071402130b1a57032ba8132a0a190a270a940a430a130 box28249_10_gram28_run0_eq (box28249_10_gram28_run32_eq)

def box28249_10_gram28 : Tree 12 := .close 61 0xb1a2b192b96292a0a190a970a9309720a3b821b8b3a8b2a892b6b296b1a5b983b3a2a38282b1ba2182a0a190a9709740b296b1a580a3b983b3a29741ba2192a032a0a370a2702130b296b1a5217371327032b9a1ba8192a032a0a190a970a370a270974071402130b1a57032ba8132a0a190a270a940a430a130
private theorem box28249_10_gram28_checked : box28249_10_gram28.checkToFrom row28249Orientation.signs (fun _ => false) box28249_10_gram27_left = true :=
  Tree.checkToFrom_close_eq box28249_10_gram28_run (by decide +kernel)

private def box28249_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram27_right.bind (run row28249Orientation.signs 31 0x92b6b983b3a2a382b962ba3282b1b281a27082709840823081302130b296b1a587a380a321737032ba81b9a087a092a032a0a190a970a370a270a940a430))).map Grid.toRows)
private def box28249_10_gram29_run0 : Option (Grid 12) := box28249_10_gram29_run0Rows.map Grid.ofRows
private theorem box28249_10_gram29_run0_eq : (box28249_10_gram27_right.bind (run row28249Orientation.signs 31 0x92b6b983b3a2a382b962ba3282b1b281a27082709840823081302130b296b1a587a380a321737032ba81b9a087a092a032a0a190a970a370a270a940a430)) = box28249_10_gram29_run0 := by decide +kernel

private theorem box28249_10_gram29_run : box28249_10_gram27_right.bind (run row28249Orientation.signs 31 0x92b6b983b3a2a382b962ba3282b1b281a27082709840823081302130b296b1a587a380a321737032ba81b9a087a092a032a0a190a970a370a270a940a430) = box28249_10_gram29_run0 :=
  box28249_10_gram29_run0_eq

def box28249_10_gram29 : Tree 12 := .close 31 0x92b6b983b3a2a382b962ba3282b1b281a27082709840823081302130b296b1a587a380a321737032ba81b9a087a092a032a0a190a970a370a270a940a430
private theorem box28249_10_gram29_checked : box28249_10_gram29.checkToFrom row28249Orientation.signs (fun _ => false) box28249_10_gram27_right = true :=
  Tree.checkToFrom_close_eq box28249_10_gram29_run (by decide +kernel)

def box28249_10_gram27 : Tree 12 := .split 14 0xa97097407140b0a880a37032b051a370327070323270703232707320 0 10 (-57594230742942) box28249_10_gram28 box28249_10_gram29
private theorem box28249_10_gram27_checked : box28249_10_gram27.checkToFrom row28249Orientation.signs (fun _ => false) box28249_10_gram23_right = true :=
  Tree.checkToFrom_split_eq box28249_10_gram27_run box28249_10_gram27_left_eq box28249_10_gram27_right_eq box28249_10_gram28_checked box28249_10_gram29_checked

def box28249_10_gram23 : Tree 12 := .split 1 0xa430 0 7 (108087295345789) box28249_10_gram24 box28249_10_gram27
private theorem box28249_10_gram23_checked : box28249_10_gram23.checkToFrom row28249Orientation.signs (fun _ => false) box28249_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box28249_10_gram23_run box28249_10_gram23_left_eq box28249_10_gram23_right_eq box28249_10_gram24_checked box28249_10_gram27_checked

private def box28249_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_10_gram22_right.bind (run row28249Orientation.signs 24 0x98b1b981b9a0a9408130b0a8b1a5ba90a190a470a9409840b0a880a370a3a073ba8173a0a190a970a470a370a940a430))).map Grid.toRows)
private def box28249_10_gram30_run0 : Option (Grid 12) := box28249_10_gram30_run0Rows.map Grid.ofRows
private theorem box28249_10_gram30_run0_eq : (box28249_10_gram22_right.bind (run row28249Orientation.signs 24 0x98b1b981b9a0a9408130b0a8b1a5ba90a190a470a9409840b0a880a370a3a073ba8173a0a190a970a470a370a940a430)) = box28249_10_gram30_run0 := by decide +kernel

private theorem box28249_10_gram30_run : box28249_10_gram22_right.bind (run row28249Orientation.signs 24 0x98b1b981b9a0a9408130b0a8b1a5ba90a190a470a9409840b0a880a370a3a073ba8173a0a190a970a470a370a940a430) = box28249_10_gram30_run0 :=
  box28249_10_gram30_run0_eq

def box28249_10_gram30 : Tree 12 := .close 24 0x98b1b981b9a0a9408130b0a8b1a5ba90a190a470a9409840b0a880a370a3a073ba8173a0a190a970a470a370a940a430
private theorem box28249_10_gram30_checked : box28249_10_gram30.checkToFrom row28249Orientation.signs (fun _ => false) box28249_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box28249_10_gram30_run (by decide +kernel)

def box28249_10_gram22 : Tree 12 := .split 2 0x97407032 0 10 (-32835893955821) box28249_10_gram23 box28249_10_gram30
private theorem box28249_10_gram22_checked : box28249_10_gram22.checkToFrom row28249Orientation.signs (fun _ => false) box28249_10_gram18_right = true :=
  Tree.checkToFrom_split_eq box28249_10_gram22_run box28249_10_gram22_left_eq box28249_10_gram22_right_eq box28249_10_gram23_checked box28249_10_gram30_checked

def box28249_10_gram18 : Tree 12 := .split 1 0xa930 0 7 (80900398693581) box28249_10_gram19 box28249_10_gram22
private theorem box28249_10_gram18_checked : box28249_10_gram18.checkToFrom row28249Orientation.signs (fun _ => false) box28249_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box28249_10_gram18_run box28249_10_gram18_left_eq box28249_10_gram18_right_eq box28249_10_gram19_checked box28249_10_gram22_checked

def box28249_10_gram0 : Tree 12 := .split 6 0x6390a083a273904395318230 0 10 (-82352567530063) box28249_10_gram1 box28249_10_gram18
private theorem box28249_10_gram0_checked : box28249_10_gram0.checkToFrom row28249Orientation.signs (fun _ => false) box28249_10_start = true :=
  Tree.checkToFrom_split_eq box28249_10_gram0_run box28249_10_gram0_left_eq box28249_10_gram0_right_eq box28249_10_gram1_checked box28249_10_gram18_checked

def box28249_10 : CoherenceTree 12 := .box box28249_10_gram0

theorem box28249_10_checked : box28249_10.withAngles row28249Pattern row28249Orientation.signs row28249Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28249Pattern) (s := row28249Orientation.signs) (cuts := row28249Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box28249_10_gram0)
    box28249_10_start_eq box28249_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
