module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box03.Bounds

/-! # Gram checks for row 23830 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23830_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram0_left.bind (run row23830Orientation.signs 16 0x4251502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box23830_3_gram1_run0 : Option (Grid 12) := box23830_3_gram1_run0Rows.map Grid.ofRows
private theorem box23830_3_gram1_run0_eq : (box23830_3_gram0_left.bind (run row23830Orientation.signs 16 0x4251502121303210215321303210215321303210215321303210215321303210)) = box23830_3_gram1_run0 := by decide +kernel

private theorem box23830_3_gram1_run : box23830_3_gram0_left.bind (run row23830Orientation.signs 16 0x4251502121303210215321303210215321303210215321303210215321303210) = box23830_3_gram1_run0 :=
  box23830_3_gram1_run0_eq

private def box23830_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_3_gram1_run0 0 0 1 11 (63937605559042) false).map Grid.toRows)
private def box23830_3_gram1_left : Option (Grid 12) := box23830_3_gram1_leftRows.map Grid.ofRows
private theorem box23830_3_gram1_left_eq : splitChild? row23830Orientation.signs box23830_3_gram1_run0 0 0 1 11 (63937605559042) false = box23830_3_gram1_left := by decide +kernel

private def box23830_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_3_gram1_run0 0 0 1 11 (63937605559042) true).map Grid.toRows)
private def box23830_3_gram1_right : Option (Grid 12) := box23830_3_gram1_rightRows.map Grid.ofRows
private theorem box23830_3_gram1_right_eq : splitChild? row23830Orientation.signs box23830_3_gram1_run0 0 0 1 11 (63937605559042) true = box23830_3_gram1_right := by decide +kernel

private def box23830_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram1_left.bind (run row23830Orientation.signs 32 0x7385b154425321539043753254b1b051405143215021324021307385b15442532153753254b1405143215021324021307385b1544253753254b1405143215021324021307385b1544253215354b140514321502132402130b1544253215354b140514321502132402130b1544253215354b140514321502132402130b1544253215354b14051432150213240213086b9b1544253215354b14321b69032402130b154425343213240425354b14321b021b640b154425354b1b041))).map Grid.toRows)
private def box23830_3_gram2_run0 : Option (Grid 12) := box23830_3_gram2_run0Rows.map Grid.ofRows
private theorem box23830_3_gram2_run0_eq : (box23830_3_gram1_left.bind (run row23830Orientation.signs 32 0x7385b154425321539043753254b1b051405143215021324021307385b15442532153753254b1405143215021324021307385b1544253753254b1405143215021324021307385b1544253215354b140514321502132402130b1544253215354b140514321502132402130b1544253215354b140514321502132402130b1544253215354b14051432150213240213086b9b1544253215354b14321b69032402130b154425343213240425354b14321b021b640b154425354b1b041)) = box23830_3_gram2_run0 := by decide +kernel

private def box23830_3_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram2_run0.bind (run row23830Orientation.signs 32 0x7385b154425321539043753254b1b051405143215021324021307385b15442532153753254b1405143215021324021307385b1544253753254b1405143215021324021307385b1544253215354b140514321502132402130b1544253215354b140514321502132402130b1544253215354b14051432150213240))).map Grid.toRows)
private def box23830_3_gram2_run32 : Option (Grid 12) := box23830_3_gram2_run32Rows.map Grid.ofRows
private theorem box23830_3_gram2_run32_eq : (box23830_3_gram2_run0.bind (run row23830Orientation.signs 32 0x7385b154425321539043753254b1b051405143215021324021307385b15442532153753254b1405143215021324021307385b1544253753254b1405143215021324021307385b1544253215354b140514321502132402130b1544253215354b140514321502132402130b1544253215354b14051432150213240)) = box23830_3_gram2_run32 := by decide +kernel

private def box23830_3_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram2_run32.bind (run row23830Orientation.signs 29 0x7385b154425321539043753254b1b051405143215021324021307385b15442532153753254b1405143215021324021307385b1544253753254b1))).map Grid.toRows)
private def box23830_3_gram2_run64 : Option (Grid 12) := box23830_3_gram2_run64Rows.map Grid.ofRows
private theorem box23830_3_gram2_run64_eq : (box23830_3_gram2_run32.bind (run row23830Orientation.signs 29 0x7385b154425321539043753254b1b051405143215021324021307385b15442532153753254b1405143215021324021307385b1544253753254b1)) = box23830_3_gram2_run64 := by decide +kernel

private theorem box23830_3_gram2_run : box23830_3_gram1_left.bind (run row23830Orientation.signs 93 0x7385b154425321539043753254b1b051405143215021324021307385b15442532153753254b1405143215021324021307385b1544253753254b1405143215021324021307385b1544253215354b140514321502132402130b1544253215354b140514321502132402130b1544253215354b140514321502132402130b1544253215354b14051432150213240213086b9b1544253215354b14321b69032402130b154425343213240425354b14321b021b640b154425354b1b041) = box23830_3_gram2_run64 :=
  run_from_eq row23830Orientation.signs 32 61 0x7385b154425321539043753254b1b051405143215021324021307385b15442532153753254b1405143215021324021307385b1544253753254b1405143215021324021307385b1544253215354b140514321502132402130b1544253215354b140514321502132402130b1544253215354b140514321502132402130b1544253215354b14051432150213240213086b9b1544253215354b14321b69032402130b154425343213240425354b14321b021b640b154425354b1b041 box23830_3_gram2_run0_eq (run_from_eq row23830Orientation.signs 32 29 0x7385b154425321539043753254b1b051405143215021324021307385b15442532153753254b1405143215021324021307385b1544253753254b1405143215021324021307385b1544253215354b140514321502132402130b1544253215354b140514321502132402130b1544253215354b14051432150213240 box23830_3_gram2_run32_eq (box23830_3_gram2_run64_eq))

private def box23830_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_3_gram2_run64 0 0 0 5 (172175363154166) false).map Grid.toRows)
private def box23830_3_gram2_left : Option (Grid 12) := box23830_3_gram2_leftRows.map Grid.ofRows
private theorem box23830_3_gram2_left_eq : splitChild? row23830Orientation.signs box23830_3_gram2_run64 0 0 0 5 (172175363154166) false = box23830_3_gram2_left := by decide +kernel

private def box23830_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_3_gram2_run64 0 0 0 5 (172175363154166) true).map Grid.toRows)
private def box23830_3_gram2_right : Option (Grid 12) := box23830_3_gram2_rightRows.map Grid.ofRows
private theorem box23830_3_gram2_right_eq : splitChild? row23830Orientation.signs box23830_3_gram2_run64 0 0 0 5 (172175363154166) true = box23830_3_gram2_right := by decide +kernel

private def box23830_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram2_left.bind (run row23830Orientation.signs 24 0x867576a465b276427532743286b164b061b0b69064903240b210738542539043b251b051405143215021215021305310))).map Grid.toRows)
private def box23830_3_gram3_run0 : Option (Grid 12) := box23830_3_gram3_run0Rows.map Grid.ofRows
private theorem box23830_3_gram3_run0_eq : (box23830_3_gram2_left.bind (run row23830Orientation.signs 24 0x867576a465b276427532743286b164b061b0b69064903240b210738542539043b251b051405143215021215021305310)) = box23830_3_gram3_run0 := by decide +kernel

private theorem box23830_3_gram3_run : box23830_3_gram2_left.bind (run row23830Orientation.signs 24 0x867576a465b276427532743286b164b061b0b69064903240b210738542539043b251b051405143215021215021305310) = box23830_3_gram3_run0 :=
  box23830_3_gram3_run0_eq

def box23830_3_gram3 : Tree 12 := .close 24 0x867576a465b276427532743286b164b061b0b69064903240b210738542539043b251b051405143215021215021305310
private theorem box23830_3_gram3_checked : box23830_3_gram3.checkToFrom row23830Orientation.signs (fun _ => false) box23830_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box23830_3_gram3_run (by decide +kernel)

private def box23830_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram2_right.bind (run row23830Orientation.signs 28 0x74a67685867576a476427532743286b165b164b061b0b69064903240431061b5738542539043753254b1b05140514321b690324021305310))).map Grid.toRows)
private def box23830_3_gram4_run0 : Option (Grid 12) := box23830_3_gram4_run0Rows.map Grid.ofRows
private theorem box23830_3_gram4_run0_eq : (box23830_3_gram2_right.bind (run row23830Orientation.signs 28 0x74a67685867576a476427532743286b165b164b061b0b69064903240431061b5738542539043753254b1b05140514321b690324021305310)) = box23830_3_gram4_run0 := by decide +kernel

private theorem box23830_3_gram4_run : box23830_3_gram2_right.bind (run row23830Orientation.signs 28 0x74a67685867576a476427532743286b165b164b061b0b69064903240431061b5738542539043753254b1b05140514321b690324021305310) = box23830_3_gram4_run0 :=
  box23830_3_gram4_run0_eq

def box23830_3_gram4 : Tree 12 := .close 28 0x74a67685867576a476427532743286b165b164b061b0b69064903240431061b5738542539043753254b1b05140514321b690324021305310
private theorem box23830_3_gram4_checked : box23830_3_gram4.checkToFrom row23830Orientation.signs (fun _ => false) box23830_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box23830_3_gram4_run (by decide +kernel)

def box23830_3_gram2 : Tree 12 := .split 93 0x7385b154425321539043753254b1b051405143215021324021307385b15442532153753254b1405143215021324021307385b1544253753254b1405143215021324021307385b1544253215354b140514321502132402130b1544253215354b140514321502132402130b1544253215354b140514321502132402130b1544253215354b14051432150213240213086b9b1544253215354b14321b69032402130b154425343213240425354b14321b021b640b154425354b1b041 0 5 (172175363154166) box23830_3_gram3 box23830_3_gram4
private theorem box23830_3_gram2_checked : box23830_3_gram2.checkToFrom row23830Orientation.signs (fun _ => false) box23830_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box23830_3_gram2_run box23830_3_gram2_left_eq box23830_3_gram2_right_eq box23830_3_gram3_checked box23830_3_gram4_checked

private theorem box23830_3_gram5_run : box23830_3_gram1_right.bind (run row23830Orientation.signs 0 0x0) = box23830_3_gram1_right :=
  run_from_zero row23830Orientation.signs 0 box23830_3_gram1_right

private def box23830_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_3_gram1_right 0 0 0 5 (162140989275806) false).map Grid.toRows)
private def box23830_3_gram5_left : Option (Grid 12) := box23830_3_gram5_leftRows.map Grid.ofRows
private theorem box23830_3_gram5_left_eq : splitChild? row23830Orientation.signs box23830_3_gram1_right 0 0 0 5 (162140989275806) false = box23830_3_gram5_left := by decide +kernel

private def box23830_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_3_gram1_right 0 0 0 5 (162140989275806) true).map Grid.toRows)
private def box23830_3_gram5_right : Option (Grid 12) := box23830_3_gram5_rightRows.map Grid.ofRows
private theorem box23830_3_gram5_right_eq : splitChild? row23830Orientation.signs box23830_3_gram1_right 0 0 0 5 (162140989275806) true = box23830_3_gram5_right := by decide +kernel

private def box23830_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram5_left.bind (run row23830Orientation.signs 25 0x3251213053203210215332515321215021305320321050212150213032105021215021303210502121502130321050212150))).map Grid.toRows)
private def box23830_3_gram6_run0 : Option (Grid 12) := box23830_3_gram6_run0Rows.map Grid.ofRows
private theorem box23830_3_gram6_run0_eq : (box23830_3_gram5_left.bind (run row23830Orientation.signs 25 0x3251213053203210215332515321215021305320321050212150213032105021215021303210502121502130321050212150)) = box23830_3_gram6_run0 := by decide +kernel

private theorem box23830_3_gram6_run : box23830_3_gram5_left.bind (run row23830Orientation.signs 25 0x3251213053203210215332515321215021305320321050212150213032105021215021303210502121502130321050212150) = box23830_3_gram6_run0 :=
  box23830_3_gram6_run0_eq

def box23830_3_gram6 : Tree 12 := .close 25 0x3251213053203210215332515321215021305320321050212150213032105021215021303210502121502130321050212150
private theorem box23830_3_gram6_checked : box23830_3_gram6.checkToFrom row23830Orientation.signs (fun _ => false) box23830_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box23830_3_gram6_run (by decide +kernel)

private theorem box23830_3_gram7_run : box23830_3_gram5_right.bind (run row23830Orientation.signs 0 0x0) = box23830_3_gram5_right :=
  run_from_zero row23830Orientation.signs 0 box23830_3_gram5_right

private def box23830_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_3_gram5_right 0 0 1 11 (87492275760242) false).map Grid.toRows)
private def box23830_3_gram7_left : Option (Grid 12) := box23830_3_gram7_leftRows.map Grid.ofRows
private theorem box23830_3_gram7_left_eq : splitChild? row23830Orientation.signs box23830_3_gram5_right 0 0 1 11 (87492275760242) false = box23830_3_gram7_left := by decide +kernel

private def box23830_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_3_gram5_right 0 0 1 11 (87492275760242) true).map Grid.toRows)
private def box23830_3_gram7_right : Option (Grid 12) := box23830_3_gram7_rightRows.map Grid.ofRows
private theorem box23830_3_gram7_right_eq : splitChild? row23830Orientation.signs box23830_3_gram5_right 0 0 1 11 (87492275760242) true = box23830_3_gram7_right := by decide +kernel

private def box23830_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram7_left.bind (run row23830Orientation.signs 2 0x425354b1))).map Grid.toRows)
private def box23830_3_gram8_run0 : Option (Grid 12) := box23830_3_gram8_run0Rows.map Grid.ofRows
private theorem box23830_3_gram8_run0_eq : (box23830_3_gram7_left.bind (run row23830Orientation.signs 2 0x425354b1)) = box23830_3_gram8_run0 := by decide +kernel

private theorem box23830_3_gram8_run : box23830_3_gram7_left.bind (run row23830Orientation.signs 2 0x425354b1) = box23830_3_gram8_run0 :=
  box23830_3_gram8_run0_eq

private def box23830_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_3_gram8_run0 0 0 0 5 (183703308021025) false).map Grid.toRows)
private def box23830_3_gram8_left : Option (Grid 12) := box23830_3_gram8_leftRows.map Grid.ofRows
private theorem box23830_3_gram8_left_eq : splitChild? row23830Orientation.signs box23830_3_gram8_run0 0 0 0 5 (183703308021025) false = box23830_3_gram8_left := by decide +kernel

private def box23830_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_3_gram8_run0 0 0 0 5 (183703308021025) true).map Grid.toRows)
private def box23830_3_gram8_right : Option (Grid 12) := box23830_3_gram8_rightRows.map Grid.ofRows
private theorem box23830_3_gram8_right_eq : splitChild? row23830Orientation.signs box23830_3_gram8_run0 0 0 0 5 (183703308021025) true = box23830_3_gram8_right := by decide +kernel

private def box23830_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram8_left.bind (run row23830Orientation.signs 25 0x738575327385718571532153753264902130321086b97385753294b0b69021307120321073854351b0514051432121505310))).map Grid.toRows)
private def box23830_3_gram9_run0 : Option (Grid 12) := box23830_3_gram9_run0Rows.map Grid.ofRows
private theorem box23830_3_gram9_run0_eq : (box23830_3_gram8_left.bind (run row23830Orientation.signs 25 0x738575327385718571532153753264902130321086b97385753294b0b69021307120321073854351b0514051432121505310)) = box23830_3_gram9_run0 := by decide +kernel

private theorem box23830_3_gram9_run : box23830_3_gram8_left.bind (run row23830Orientation.signs 25 0x738575327385718571532153753264902130321086b97385753294b0b69021307120321073854351b0514051432121505310) = box23830_3_gram9_run0 :=
  box23830_3_gram9_run0_eq

private def box23830_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_3_gram9_run0 0 0 1 11 (75714940659642) false).map Grid.toRows)
private def box23830_3_gram9_left : Option (Grid 12) := box23830_3_gram9_leftRows.map Grid.ofRows
private theorem box23830_3_gram9_left_eq : splitChild? row23830Orientation.signs box23830_3_gram9_run0 0 0 1 11 (75714940659642) false = box23830_3_gram9_left := by decide +kernel

private def box23830_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_3_gram9_run0 0 0 1 11 (75714940659642) true).map Grid.toRows)
private def box23830_3_gram9_right : Option (Grid 12) := box23830_3_gram9_rightRows.map Grid.ofRows
private theorem box23830_3_gram9_right_eq : splitChild? row23830Orientation.signs box23830_3_gram9_run0 0 0 1 11 (75714940659642) true = box23830_3_gram9_right := by decide +kernel

private def box23830_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram9_left.bind (run row23830Orientation.signs 32 0xa794a964976497439762743294b0946092403240431064a774a67685867576a4745342538672753286b165b14351405176b064b061b0b690738576a4745382537053753254b1b781b751b0513210))).map Grid.toRows)
private def box23830_3_gram10_run0 : Option (Grid 12) := box23830_3_gram10_run0Rows.map Grid.ofRows
private theorem box23830_3_gram10_run0_eq : (box23830_3_gram9_left.bind (run row23830Orientation.signs 32 0xa794a964976497439762743294b0946092403240431064a774a67685867576a4745342538672753286b165b14351405176b064b061b0b690738576a4745382537053753254b1b781b751b0513210)) = box23830_3_gram10_run0 := by decide +kernel

private def box23830_3_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram10_run0.bind (run row23830Orientation.signs 7 0xa794a964976497439762743294b0))).map Grid.toRows)
private def box23830_3_gram10_run32 : Option (Grid 12) := box23830_3_gram10_run32Rows.map Grid.ofRows
private theorem box23830_3_gram10_run32_eq : (box23830_3_gram10_run0.bind (run row23830Orientation.signs 7 0xa794a964976497439762743294b0)) = box23830_3_gram10_run32 := by decide +kernel

private theorem box23830_3_gram10_run : box23830_3_gram9_left.bind (run row23830Orientation.signs 39 0xa794a964976497439762743294b0946092403240431064a774a67685867576a4745342538672753286b165b14351405176b064b061b0b690738576a4745382537053753254b1b781b751b0513210) = box23830_3_gram10_run32 :=
  run_from_eq row23830Orientation.signs 32 7 0xa794a964976497439762743294b0946092403240431064a774a67685867576a4745342538672753286b165b14351405176b064b061b0b690738576a4745382537053753254b1b781b751b0513210 box23830_3_gram10_run0_eq (box23830_3_gram10_run32_eq)

def box23830_3_gram10 : Tree 12 := .close 39 0xa794a964976497439762743294b0946092403240431064a774a67685867576a4745342538672753286b165b14351405176b064b061b0b690738576a4745382537053753254b1b781b751b0513210
private theorem box23830_3_gram10_checked : box23830_3_gram10.checkToFrom row23830Orientation.signs (fun _ => false) box23830_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box23830_3_gram10_run (by decide +kernel)

private def box23830_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram9_right.bind (run row23830Orientation.signs 30 0x64a774a67685867576a4745386726572654164b064a774a67685738576a486727652753286b143514051654164b061b0b69076a47453825354b1b051))).map Grid.toRows)
private def box23830_3_gram11_run0 : Option (Grid 12) := box23830_3_gram11_run0Rows.map Grid.ofRows
private theorem box23830_3_gram11_run0_eq : (box23830_3_gram9_right.bind (run row23830Orientation.signs 30 0x64a774a67685867576a4745386726572654164b064a774a67685738576a486727652753286b143514051654164b061b0b69076a47453825354b1b051)) = box23830_3_gram11_run0 := by decide +kernel

private theorem box23830_3_gram11_run : box23830_3_gram9_right.bind (run row23830Orientation.signs 30 0x64a774a67685867576a4745386726572654164b064a774a67685738576a486727652753286b143514051654164b061b0b69076a47453825354b1b051) = box23830_3_gram11_run0 :=
  box23830_3_gram11_run0_eq

def box23830_3_gram11 : Tree 12 := .close 30 0x64a774a67685867576a4745386726572654164b064a774a67685738576a486727652753286b143514051654164b061b0b69076a47453825354b1b051
private theorem box23830_3_gram11_checked : box23830_3_gram11.checkToFrom row23830Orientation.signs (fun _ => false) box23830_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box23830_3_gram11_run (by decide +kernel)

def box23830_3_gram9 : Tree 12 := .split 25 0x738575327385718571532153753264902130321086b97385753294b0b69021307120321073854351b0514051432121505310 1 11 (75714940659642) box23830_3_gram10 box23830_3_gram11
private theorem box23830_3_gram9_checked : box23830_3_gram9.checkToFrom row23830Orientation.signs (fun _ => false) box23830_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box23830_3_gram9_run box23830_3_gram9_left_eq box23830_3_gram9_right_eq box23830_3_gram10_checked box23830_3_gram11_checked

private def box23830_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram8_right.bind (run row23830Orientation.signs 4 0x7385435140515310))).map Grid.toRows)
private def box23830_3_gram12_run0 : Option (Grid 12) := box23830_3_gram12_run0Rows.map Grid.ofRows
private theorem box23830_3_gram12_run0_eq : (box23830_3_gram8_right.bind (run row23830Orientation.signs 4 0x7385435140515310)) = box23830_3_gram12_run0 := by decide +kernel

private theorem box23830_3_gram12_run : box23830_3_gram8_right.bind (run row23830Orientation.signs 4 0x7385435140515310) = box23830_3_gram12_run0 :=
  box23830_3_gram12_run0_eq

private def box23830_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_3_gram12_run0 0 0 1 11 (75714940659642) false).map Grid.toRows)
private def box23830_3_gram12_left : Option (Grid 12) := box23830_3_gram12_leftRows.map Grid.ofRows
private theorem box23830_3_gram12_left_eq : splitChild? row23830Orientation.signs box23830_3_gram12_run0 0 0 1 11 (75714940659642) false = box23830_3_gram12_left := by decide +kernel

private def box23830_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_3_gram12_run0 0 0 1 11 (75714940659642) true).map Grid.toRows)
private def box23830_3_gram12_right : Option (Grid 12) := box23830_3_gram12_rightRows.map Grid.ofRows
private theorem box23830_3_gram12_right_eq : splitChild? row23830Orientation.signs box23830_3_gram12_run0 0 0 1 11 (75714940659642) true = box23830_3_gram12_right := by decide +kernel

private def box23830_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram12_left.bind (run row23830Orientation.signs 32 0x867576a4649064a774a6768576a49043867276527532743286b165b194b064b061b0b6906490324086b9738576a4825342539043753274324351405194b064b0b6903240425354b1b051))).map Grid.toRows)
private def box23830_3_gram13_run0 : Option (Grid 12) := box23830_3_gram13_run0Rows.map Grid.ofRows
private theorem box23830_3_gram13_run0_eq : (box23830_3_gram12_left.bind (run row23830Orientation.signs 32 0x867576a4649064a774a6768576a49043867276527532743286b165b194b064b061b0b6906490324086b9738576a4825342539043753274324351405194b064b0b6903240425354b1b051)) = box23830_3_gram13_run0 := by decide +kernel

private def box23830_3_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram13_run0.bind (run row23830Orientation.signs 5 0x867576a4649064a774a6))).map Grid.toRows)
private def box23830_3_gram13_run32 : Option (Grid 12) := box23830_3_gram13_run32Rows.map Grid.ofRows
private theorem box23830_3_gram13_run32_eq : (box23830_3_gram13_run0.bind (run row23830Orientation.signs 5 0x867576a4649064a774a6)) = box23830_3_gram13_run32 := by decide +kernel

private theorem box23830_3_gram13_run : box23830_3_gram12_left.bind (run row23830Orientation.signs 37 0x867576a4649064a774a6768576a49043867276527532743286b165b194b064b061b0b6906490324086b9738576a4825342539043753274324351405194b064b0b6903240425354b1b051) = box23830_3_gram13_run32 :=
  run_from_eq row23830Orientation.signs 32 5 0x867576a4649064a774a6768576a49043867276527532743286b165b194b064b061b0b6906490324086b9738576a4825342539043753274324351405194b064b0b6903240425354b1b051 box23830_3_gram13_run0_eq (box23830_3_gram13_run32_eq)

def box23830_3_gram13 : Tree 12 := .close 37 0x867576a4649064a774a6768576a49043867276527532743286b165b194b064b061b0b6906490324086b9738576a4825342539043753274324351405194b064b0b6903240425354b1b051
private theorem box23830_3_gram13_checked : box23830_3_gram13.checkToFrom row23830Orientation.signs (fun _ => false) box23830_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box23830_3_gram13_run (by decide +kernel)

private def box23830_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram12_right.bind (run row23830Orientation.signs 32 0xa974a96497649743946064a774a6768576a465727532743286b1654194b064b0b690324086b964a774a67385867576a4904386729762765275327432654194b064b061b0b690649074a6738576a4978382534253904376527532743298b1654194b064b061b0b690649092403240425390434351405194b03240425354b1b051))).map Grid.toRows)
private def box23830_3_gram14_run0 : Option (Grid 12) := box23830_3_gram14_run0Rows.map Grid.ofRows
private theorem box23830_3_gram14_run0_eq : (box23830_3_gram12_right.bind (run row23830Orientation.signs 32 0xa974a96497649743946064a774a6768576a465727532743286b1654194b064b0b690324086b964a774a67385867576a4904386729762765275327432654194b064b061b0b690649074a6738576a4978382534253904376527532743298b1654194b064b061b0b690649092403240425390434351405194b03240425354b1b051)) = box23830_3_gram14_run0 := by decide +kernel

private def box23830_3_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram14_run0.bind (run row23830Orientation.signs 32 0xa974a96497649743946064a774a6768576a465727532743286b1654194b064b0b690324086b964a774a67385867576a4904386729762765275327432654194b0))).map Grid.toRows)
private def box23830_3_gram14_run32 : Option (Grid 12) := box23830_3_gram14_run32Rows.map Grid.ofRows
private theorem box23830_3_gram14_run32_eq : (box23830_3_gram14_run0.bind (run row23830Orientation.signs 32 0xa974a96497649743946064a774a6768576a465727532743286b1654194b064b0b690324086b964a774a67385867576a4904386729762765275327432654194b0)) = box23830_3_gram14_run32 := by decide +kernel

private theorem box23830_3_gram14_run : box23830_3_gram12_right.bind (run row23830Orientation.signs 64 0xa974a96497649743946064a774a6768576a465727532743286b1654194b064b0b690324086b964a774a67385867576a4904386729762765275327432654194b064b061b0b690649074a6738576a4978382534253904376527532743298b1654194b064b061b0b690649092403240425390434351405194b03240425354b1b051) = box23830_3_gram14_run32 :=
  run_from_eq row23830Orientation.signs 32 32 0xa974a96497649743946064a774a6768576a465727532743286b1654194b064b0b690324086b964a774a67385867576a4904386729762765275327432654194b064b061b0b690649074a6738576a4978382534253904376527532743298b1654194b064b061b0b690649092403240425390434351405194b03240425354b1b051 box23830_3_gram14_run0_eq (box23830_3_gram14_run32_eq)

def box23830_3_gram14 : Tree 12 := .close 64 0xa974a96497649743946064a774a6768576a465727532743286b1654194b064b0b690324086b964a774a67385867576a4904386729762765275327432654194b064b061b0b690649074a6738576a4978382534253904376527532743298b1654194b064b061b0b690649092403240425390434351405194b03240425354b1b051
private theorem box23830_3_gram14_checked : box23830_3_gram14.checkToFrom row23830Orientation.signs (fun _ => false) box23830_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box23830_3_gram14_run (by decide +kernel)

def box23830_3_gram12 : Tree 12 := .split 4 0x7385435140515310 1 11 (75714940659642) box23830_3_gram13 box23830_3_gram14
private theorem box23830_3_gram12_checked : box23830_3_gram12.checkToFrom row23830Orientation.signs (fun _ => false) box23830_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box23830_3_gram12_run box23830_3_gram12_left_eq box23830_3_gram12_right_eq box23830_3_gram13_checked box23830_3_gram14_checked

def box23830_3_gram8 : Tree 12 := .split 2 0x425354b1 0 5 (183703308021025) box23830_3_gram9 box23830_3_gram12
private theorem box23830_3_gram8_checked : box23830_3_gram8.checkToFrom row23830Orientation.signs (fun _ => false) box23830_3_gram7_left = true :=
  Tree.checkToFrom_split_eq box23830_3_gram8_run box23830_3_gram8_left_eq box23830_3_gram8_right_eq box23830_3_gram9_checked box23830_3_gram12_checked

private def box23830_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram7_right.bind (run row23830Orientation.signs 2 0x405154b1))).map Grid.toRows)
private def box23830_3_gram15_run0 : Option (Grid 12) := box23830_3_gram15_run0Rows.map Grid.ofRows
private theorem box23830_3_gram15_run0_eq : (box23830_3_gram7_right.bind (run row23830Orientation.signs 2 0x405154b1)) = box23830_3_gram15_run0 := by decide +kernel

private theorem box23830_3_gram15_run : box23830_3_gram7_right.bind (run row23830Orientation.signs 2 0x405154b1) = box23830_3_gram15_run0 :=
  box23830_3_gram15_run0_eq

private def box23830_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_3_gram15_run0 0 0 0 5 (183703308021025) false).map Grid.toRows)
private def box23830_3_gram15_left : Option (Grid 12) := box23830_3_gram15_leftRows.map Grid.ofRows
private theorem box23830_3_gram15_left_eq : splitChild? row23830Orientation.signs box23830_3_gram15_run0 0 0 0 5 (183703308021025) false = box23830_3_gram15_left := by decide +kernel

private def box23830_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_3_gram15_run0 0 0 0 5 (183703308021025) true).map Grid.toRows)
private def box23830_3_gram15_right : Option (Grid 12) := box23830_3_gram15_rightRows.map Grid.ofRows
private theorem box23830_3_gram15_right_eq : splitChild? row23830Orientation.signs box23830_3_gram15_run0 0 0 0 5 (183703308021025) true = box23830_3_gram15_right := by decide +kernel

private def box23830_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram15_left.bind (run row23830Orientation.signs 20 0x7385753221307385215375323210738575322130321086b9738564b0b6904351b051405121505310))).map Grid.toRows)
private def box23830_3_gram16_run0 : Option (Grid 12) := box23830_3_gram16_run0Rows.map Grid.ofRows
private theorem box23830_3_gram16_run0_eq : (box23830_3_gram15_left.bind (run row23830Orientation.signs 20 0x7385753221307385215375323210738575322130321086b9738564b0b6904351b051405121505310)) = box23830_3_gram16_run0 := by decide +kernel

private theorem box23830_3_gram16_run : box23830_3_gram15_left.bind (run row23830Orientation.signs 20 0x7385753221307385215375323210738575322130321086b9738564b0b6904351b051405121505310) = box23830_3_gram16_run0 :=
  box23830_3_gram16_run0_eq

private def box23830_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_3_gram16_run0 0 0 1 11 (99269610860842) false).map Grid.toRows)
private def box23830_3_gram16_left : Option (Grid 12) := box23830_3_gram16_leftRows.map Grid.ofRows
private theorem box23830_3_gram16_left_eq : splitChild? row23830Orientation.signs box23830_3_gram16_run0 0 0 1 11 (99269610860842) false = box23830_3_gram16_left := by decide +kernel

private def box23830_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_3_gram16_run0 0 0 1 11 (99269610860842) true).map Grid.toRows)
private def box23830_3_gram16_right : Option (Grid 12) := box23830_3_gram16_rightRows.map Grid.ofRows
private theorem box23830_3_gram16_right_eq : splitChild? row23830Orientation.signs box23830_3_gram16_run0 0 0 1 11 (99269610860842) true = box23830_3_gram16_right := by decide +kernel

private def box23830_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram16_left.bind (run row23830Orientation.signs 32 0x64a774a676a47652654164b0742061b864a774a6867576a4745342537053867265727652753243514051654164b061b0b690738576a474538253753254b1b0513210))).map Grid.toRows)
private def box23830_3_gram17_run0 : Option (Grid 12) := box23830_3_gram17_run0Rows.map Grid.ofRows
private theorem box23830_3_gram17_run0_eq : (box23830_3_gram16_left.bind (run row23830Orientation.signs 32 0x64a774a676a47652654164b0742061b864a774a6867576a4745342537053867265727652753243514051654164b061b0b690738576a474538253753254b1b0513210)) = box23830_3_gram17_run0 := by decide +kernel

private def box23830_3_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram17_run0.bind (run row23830Orientation.signs 1 0x64a7))).map Grid.toRows)
private def box23830_3_gram17_run32 : Option (Grid 12) := box23830_3_gram17_run32Rows.map Grid.ofRows
private theorem box23830_3_gram17_run32_eq : (box23830_3_gram17_run0.bind (run row23830Orientation.signs 1 0x64a7)) = box23830_3_gram17_run32 := by decide +kernel

private theorem box23830_3_gram17_run : box23830_3_gram16_left.bind (run row23830Orientation.signs 33 0x64a774a676a47652654164b0742061b864a774a6867576a4745342537053867265727652753243514051654164b061b0b690738576a474538253753254b1b0513210) = box23830_3_gram17_run32 :=
  run_from_eq row23830Orientation.signs 32 1 0x64a774a676a47652654164b0742061b864a774a6867576a4745342537053867265727652753243514051654164b061b0b690738576a474538253753254b1b0513210 box23830_3_gram17_run0_eq (box23830_3_gram17_run32_eq)

def box23830_3_gram17 : Tree 12 := .close 33 0x64a774a676a47652654164b0742061b864a774a6867576a4745342537053867265727652753243514051654164b061b0b690738576a474538253753254b1b0513210
private theorem box23830_3_gram17_checked : box23830_3_gram17.checkToFrom row23830Orientation.signs (fun _ => false) box23830_3_gram16_left = true :=
  Tree.checkToFrom_close_eq box23830_3_gram17_run (by decide +kernel)

private def box23830_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram16_right.bind (run row23830Orientation.signs 32 0x60a4a094a964a07264a774a6a27676a4709497627652654194b064b09240742074a676a497837453425370537652753243514051654164b061b0b69098b154b1b0513210))).map Grid.toRows)
private def box23830_3_gram18_run0 : Option (Grid 12) := box23830_3_gram18_run0Rows.map Grid.ofRows
private theorem box23830_3_gram18_run0_eq : (box23830_3_gram16_right.bind (run row23830Orientation.signs 32 0x60a4a094a964a07264a774a6a27676a4709497627652654194b064b09240742074a676a497837453425370537652753243514051654164b061b0b69098b154b1b0513210)) = box23830_3_gram18_run0 := by decide +kernel

private def box23830_3_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram18_run0.bind (run row23830Orientation.signs 2 0x60a4a094))).map Grid.toRows)
private def box23830_3_gram18_run32 : Option (Grid 12) := box23830_3_gram18_run32Rows.map Grid.ofRows
private theorem box23830_3_gram18_run32_eq : (box23830_3_gram18_run0.bind (run row23830Orientation.signs 2 0x60a4a094)) = box23830_3_gram18_run32 := by decide +kernel

private theorem box23830_3_gram18_run : box23830_3_gram16_right.bind (run row23830Orientation.signs 34 0x60a4a094a964a07264a774a6a27676a4709497627652654194b064b09240742074a676a497837453425370537652753243514051654164b061b0b69098b154b1b0513210) = box23830_3_gram18_run32 :=
  run_from_eq row23830Orientation.signs 32 2 0x60a4a094a964a07264a774a6a27676a4709497627652654194b064b09240742074a676a497837453425370537652753243514051654164b061b0b69098b154b1b0513210 box23830_3_gram18_run0_eq (box23830_3_gram18_run32_eq)

def box23830_3_gram18 : Tree 12 := .close 34 0x60a4a094a964a07264a774a6a27676a4709497627652654194b064b09240742074a676a497837453425370537652753243514051654164b061b0b69098b154b1b0513210
private theorem box23830_3_gram18_checked : box23830_3_gram18.checkToFrom row23830Orientation.signs (fun _ => false) box23830_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box23830_3_gram18_run (by decide +kernel)

def box23830_3_gram16 : Tree 12 := .split 20 0x7385753221307385215375323210738575322130321086b9738564b0b6904351b051405121505310 1 11 (99269610860842) box23830_3_gram17 box23830_3_gram18
private theorem box23830_3_gram16_checked : box23830_3_gram16.checkToFrom row23830Orientation.signs (fun _ => false) box23830_3_gram15_left = true :=
  Tree.checkToFrom_split_eq box23830_3_gram16_run box23830_3_gram16_left_eq box23830_3_gram16_right_eq box23830_3_gram17_checked box23830_3_gram18_checked

private def box23830_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram15_right.bind (run row23830Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box23830_3_gram19_run0 : Option (Grid 12) := box23830_3_gram19_run0Rows.map Grid.ofRows
private theorem box23830_3_gram19_run0_eq : (box23830_3_gram15_right.bind (run row23830Orientation.signs 2 0x73855310)) = box23830_3_gram19_run0 := by decide +kernel

private theorem box23830_3_gram19_run : box23830_3_gram15_right.bind (run row23830Orientation.signs 2 0x73855310) = box23830_3_gram19_run0 :=
  box23830_3_gram19_run0_eq

private def box23830_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_3_gram19_run0 0 0 1 11 (99269610860842) false).map Grid.toRows)
private def box23830_3_gram19_left : Option (Grid 12) := box23830_3_gram19_leftRows.map Grid.ofRows
private theorem box23830_3_gram19_left_eq : splitChild? row23830Orientation.signs box23830_3_gram19_run0 0 0 1 11 (99269610860842) false = box23830_3_gram19_left := by decide +kernel

private def box23830_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_3_gram19_run0 0 0 1 11 (99269610860842) true).map Grid.toRows)
private def box23830_3_gram19_right : Option (Grid 12) := box23830_3_gram19_rightRows.map Grid.ofRows
private theorem box23830_3_gram19_right_eq : splitChild? row23830Orientation.signs box23830_3_gram19_run0 0 0 1 11 (99269610860842) true = box23830_3_gram19_right := by decide +kernel

private def box23830_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram19_left.bind (run row23830Orientation.signs 32 0x60a4a094a964a07264a774a6a27676a47094742064a774a676a470949783745397627652753298b1654164b061b0b69064909240324074a6738576a474534253904376527532654194b064b061b0b69064903240425390434351405194b054b1b051))).map Grid.toRows)
private def box23830_3_gram20_run0 : Option (Grid 12) := box23830_3_gram20_run0Rows.map Grid.ofRows
private theorem box23830_3_gram20_run0_eq : (box23830_3_gram19_left.bind (run row23830Orientation.signs 32 0x60a4a094a964a07264a774a6a27676a47094742064a774a676a470949783745397627652753298b1654164b061b0b69064909240324074a6738576a474534253904376527532654194b064b061b0b69064903240425390434351405194b054b1b051)) = box23830_3_gram20_run0 := by decide +kernel

private def box23830_3_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram20_run0.bind (run row23830Orientation.signs 17 0x60a4a094a964a07264a774a6a27676a47094742064a774a676a47094978374539762))).map Grid.toRows)
private def box23830_3_gram20_run32 : Option (Grid 12) := box23830_3_gram20_run32Rows.map Grid.ofRows
private theorem box23830_3_gram20_run32_eq : (box23830_3_gram20_run0.bind (run row23830Orientation.signs 17 0x60a4a094a964a07264a774a6a27676a47094742064a774a676a47094978374539762)) = box23830_3_gram20_run32 := by decide +kernel

private theorem box23830_3_gram20_run : box23830_3_gram19_left.bind (run row23830Orientation.signs 49 0x60a4a094a964a07264a774a6a27676a47094742064a774a676a470949783745397627652753298b1654164b061b0b69064909240324074a6738576a474534253904376527532654194b064b061b0b69064903240425390434351405194b054b1b051) = box23830_3_gram20_run32 :=
  run_from_eq row23830Orientation.signs 32 17 0x60a4a094a964a07264a774a6a27676a47094742064a774a676a470949783745397627652753298b1654164b061b0b69064909240324074a6738576a474534253904376527532654194b064b061b0b69064903240425390434351405194b054b1b051 box23830_3_gram20_run0_eq (box23830_3_gram20_run32_eq)

def box23830_3_gram20 : Tree 12 := .close 49 0x60a4a094a964a07264a774a6a27676a47094742064a774a676a470949783745397627652753298b1654164b061b0b69064909240324074a6738576a474534253904376527532654194b064b061b0b69064903240425390434351405194b054b1b051
private theorem box23830_3_gram20_checked : box23830_3_gram20.checkToFrom row23830Orientation.signs (fun _ => false) box23830_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box23830_3_gram20_run (by decide +kernel)

private def box23830_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram19_right.bind (run row23830Orientation.signs 32 0x94a66490a94094a6a072a940a27676a47453a072a276738576a470949783745397627652753292403240738576a4745342537532654194b064b0324042534351405161b0b69098b354b1b351b051))).map Grid.toRows)
private def box23830_3_gram21_run0 : Option (Grid 12) := box23830_3_gram21_run0Rows.map Grid.ofRows
private theorem box23830_3_gram21_run0_eq : (box23830_3_gram19_right.bind (run row23830Orientation.signs 32 0x94a66490a94094a6a072a940a27676a47453a072a276738576a470949783745397627652753292403240738576a4745342537532654194b064b0324042534351405161b0b69098b354b1b351b051)) = box23830_3_gram21_run0 := by decide +kernel

private def box23830_3_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram21_run0.bind (run row23830Orientation.signs 7 0x94a66490a94094a6a072a940a276))).map Grid.toRows)
private def box23830_3_gram21_run32 : Option (Grid 12) := box23830_3_gram21_run32Rows.map Grid.ofRows
private theorem box23830_3_gram21_run32_eq : (box23830_3_gram21_run0.bind (run row23830Orientation.signs 7 0x94a66490a94094a6a072a940a276)) = box23830_3_gram21_run32 := by decide +kernel

private theorem box23830_3_gram21_run : box23830_3_gram19_right.bind (run row23830Orientation.signs 39 0x94a66490a94094a6a072a940a27676a47453a072a276738576a470949783745397627652753292403240738576a4745342537532654194b064b0324042534351405161b0b69098b354b1b351b051) = box23830_3_gram21_run32 :=
  run_from_eq row23830Orientation.signs 32 7 0x94a66490a94094a6a072a940a27676a47453a072a276738576a470949783745397627652753292403240738576a4745342537532654194b064b0324042534351405161b0b69098b354b1b351b051 box23830_3_gram21_run0_eq (box23830_3_gram21_run32_eq)

def box23830_3_gram21 : Tree 12 := .close 39 0x94a66490a94094a6a072a940a27676a47453a072a276738576a470949783745397627652753292403240738576a4745342537532654194b064b0324042534351405161b0b69098b354b1b351b051
private theorem box23830_3_gram21_checked : box23830_3_gram21.checkToFrom row23830Orientation.signs (fun _ => false) box23830_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box23830_3_gram21_run (by decide +kernel)

def box23830_3_gram19 : Tree 12 := .split 2 0x73855310 1 11 (99269610860842) box23830_3_gram20 box23830_3_gram21
private theorem box23830_3_gram19_checked : box23830_3_gram19.checkToFrom row23830Orientation.signs (fun _ => false) box23830_3_gram15_right = true :=
  Tree.checkToFrom_split_eq box23830_3_gram19_run box23830_3_gram19_left_eq box23830_3_gram19_right_eq box23830_3_gram20_checked box23830_3_gram21_checked

def box23830_3_gram15 : Tree 12 := .split 2 0x405154b1 0 5 (183703308021025) box23830_3_gram16 box23830_3_gram19
private theorem box23830_3_gram15_checked : box23830_3_gram15.checkToFrom row23830Orientation.signs (fun _ => false) box23830_3_gram7_right = true :=
  Tree.checkToFrom_split_eq box23830_3_gram15_run box23830_3_gram15_left_eq box23830_3_gram15_right_eq box23830_3_gram16_checked box23830_3_gram19_checked

def box23830_3_gram7 : Tree 12 := .split 0 0x0 1 11 (87492275760242) box23830_3_gram8 box23830_3_gram15
private theorem box23830_3_gram7_checked : box23830_3_gram7.checkToFrom row23830Orientation.signs (fun _ => false) box23830_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box23830_3_gram7_run box23830_3_gram7_left_eq box23830_3_gram7_right_eq box23830_3_gram8_checked box23830_3_gram15_checked

def box23830_3_gram5 : Tree 12 := .split 0 0x0 0 5 (162140989275806) box23830_3_gram6 box23830_3_gram7
private theorem box23830_3_gram5_checked : box23830_3_gram5.checkToFrom row23830Orientation.signs (fun _ => false) box23830_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box23830_3_gram5_run box23830_3_gram5_left_eq box23830_3_gram5_right_eq box23830_3_gram6_checked box23830_3_gram7_checked

def box23830_3_gram1 : Tree 12 := .split 16 0x4251502121303210215321303210215321303210215321303210215321303210 1 11 (63937605559042) box23830_3_gram2 box23830_3_gram5
theorem box23830_3_gram1_checked : box23830_3_gram1.checkToFrom row23830Orientation.signs (fun _ => false) box23830_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box23830_3_gram1_run box23830_3_gram1_left_eq box23830_3_gram1_right_eq box23830_3_gram2_checked box23830_3_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
