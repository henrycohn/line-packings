module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box04.Bounds

/-! # Gram checks for row 23830 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23830_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram0_left.bind (run row23830Orientation.signs 15 0x425150212130321021532130321021532130321021532130321021533210))).map Grid.toRows)
private def box23830_4_gram1_run0 : Option (Grid 12) := box23830_4_gram1_run0Rows.map Grid.ofRows
private theorem box23830_4_gram1_run0_eq : (box23830_4_gram0_left.bind (run row23830Orientation.signs 15 0x425150212130321021532130321021532130321021532130321021533210)) = box23830_4_gram1_run0 := by decide +kernel

private theorem box23830_4_gram1_run : box23830_4_gram0_left.bind (run row23830Orientation.signs 15 0x425150212130321021532130321021532130321021532130321021533210) = box23830_4_gram1_run0 :=
  box23830_4_gram1_run0_eq

private def box23830_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram1_run0 0 0 1 11 (64837470614226) false).map Grid.toRows)
private def box23830_4_gram1_left : Option (Grid 12) := box23830_4_gram1_leftRows.map Grid.ofRows
private theorem box23830_4_gram1_left_eq : splitChild? row23830Orientation.signs box23830_4_gram1_run0 0 0 1 11 (64837470614226) false = box23830_4_gram1_left := by decide +kernel

private def box23830_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram1_run0 0 0 1 11 (64837470614226) true).map Grid.toRows)
private def box23830_4_gram1_right : Option (Grid 12) := box23830_4_gram1_rightRows.map Grid.ofRows
private theorem box23830_4_gram1_right_eq : splitChild? row23830Orientation.signs box23830_4_gram1_run0 0 0 1 11 (64837470614226) true = box23830_4_gram1_right := by decide +kernel

private def box23830_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram1_left.bind (run row23830Orientation.signs 32 0x7385b15482534253753254b1405143215021324021307385b154425321537532432132402130738542532153405143215021324021304253215354b140514321502132402130b1544253215354b14051432150213240213086b9b1544253215354b1405143215021b69032402130b1544253215354b1b05140514321502132402130b1544253215354b1432132402130b154425354b143213240b154425354b14321b154425354b1))).map Grid.toRows)
private def box23830_4_gram2_run0 : Option (Grid 12) := box23830_4_gram2_run0Rows.map Grid.ofRows
private theorem box23830_4_gram2_run0_eq : (box23830_4_gram1_left.bind (run row23830Orientation.signs 32 0x7385b15482534253753254b1405143215021324021307385b154425321537532432132402130738542532153405143215021324021304253215354b140514321502132402130b1544253215354b14051432150213240213086b9b1544253215354b1405143215021b69032402130b1544253215354b1b05140514321502132402130b1544253215354b1432132402130b154425354b143213240b154425354b14321b154425354b1)) = box23830_4_gram2_run0 := by decide +kernel

private def box23830_4_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram2_run0.bind (run row23830Orientation.signs 32 0x7385b15482534253753254b1405143215021324021307385b154425321537532432132402130738542532153405143215021324021304253215354b140514321502132402130b1544253215354b14051432150213240213086b9b1544253215354b1405143215021))).map Grid.toRows)
private def box23830_4_gram2_run32 : Option (Grid 12) := box23830_4_gram2_run32Rows.map Grid.ofRows
private theorem box23830_4_gram2_run32_eq : (box23830_4_gram2_run0.bind (run row23830Orientation.signs 32 0x7385b15482534253753254b1405143215021324021307385b154425321537532432132402130738542532153405143215021324021304253215354b140514321502132402130b1544253215354b14051432150213240213086b9b1544253215354b1405143215021)) = box23830_4_gram2_run32 := by decide +kernel

private def box23830_4_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram2_run32.bind (run row23830Orientation.signs 20 0x7385b15482534253753254b1405143215021324021307385b1544253215375324321324021307385))).map Grid.toRows)
private def box23830_4_gram2_run64 : Option (Grid 12) := box23830_4_gram2_run64Rows.map Grid.ofRows
private theorem box23830_4_gram2_run64_eq : (box23830_4_gram2_run32.bind (run row23830Orientation.signs 20 0x7385b15482534253753254b1405143215021324021307385b1544253215375324321324021307385)) = box23830_4_gram2_run64 := by decide +kernel

private theorem box23830_4_gram2_run : box23830_4_gram1_left.bind (run row23830Orientation.signs 84 0x7385b15482534253753254b1405143215021324021307385b154425321537532432132402130738542532153405143215021324021304253215354b140514321502132402130b1544253215354b14051432150213240213086b9b1544253215354b1405143215021b69032402130b1544253215354b1b05140514321502132402130b1544253215354b1432132402130b154425354b143213240b154425354b14321b154425354b1) = box23830_4_gram2_run64 :=
  run_from_eq row23830Orientation.signs 32 52 0x7385b15482534253753254b1405143215021324021307385b154425321537532432132402130738542532153405143215021324021304253215354b140514321502132402130b1544253215354b14051432150213240213086b9b1544253215354b1405143215021b69032402130b1544253215354b1b05140514321502132402130b1544253215354b1432132402130b154425354b143213240b154425354b14321b154425354b1 box23830_4_gram2_run0_eq (run_from_eq row23830Orientation.signs 32 20 0x7385b15482534253753254b1405143215021324021307385b154425321537532432132402130738542532153405143215021324021304253215354b140514321502132402130b1544253215354b14051432150213240213086b9b1544253215354b1405143215021 box23830_4_gram2_run32_eq (box23830_4_gram2_run64_eq))

private def box23830_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram2_run64 0 0 0 5 (172653773399457) false).map Grid.toRows)
private def box23830_4_gram2_left : Option (Grid 12) := box23830_4_gram2_leftRows.map Grid.ofRows
private theorem box23830_4_gram2_left_eq : splitChild? row23830Orientation.signs box23830_4_gram2_run64 0 0 0 5 (172653773399457) false = box23830_4_gram2_left := by decide +kernel

private def box23830_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram2_run64 0 0 0 5 (172653773399457) true).map Grid.toRows)
private def box23830_4_gram2_right : Option (Grid 12) := box23830_4_gram2_rightRows.map Grid.ofRows
private theorem box23830_4_gram2_right_eq : splitChild? row23830Orientation.signs box23830_4_gram2_run64 0 0 0 5 (172653773399457) true = box23830_4_gram2_right := by decide +kernel

private def box23830_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram2_left.bind (run row23830Orientation.signs 32 0x85767685867585b476a465b2764275328432743286b184b154b182b1b251823164b061b0b690649032402140213074205310b2107385b15442537053904375328432703254b1b0514051432150212150324021305310))).map Grid.toRows)
private def box23830_4_gram3_run0 : Option (Grid 12) := box23830_4_gram3_run0Rows.map Grid.ofRows
private theorem box23830_4_gram3_run0_eq : (box23830_4_gram2_left.bind (run row23830Orientation.signs 32 0x85767685867585b476a465b2764275328432743286b184b154b182b1b251823164b061b0b690649032402140213074205310b2107385b15442537053904375328432703254b1b0514051432150212150324021305310)) = box23830_4_gram3_run0 := by decide +kernel

private def box23830_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram3_run0.bind (run row23830Orientation.signs 11 0x85767685867585b476a465b2764275328432743286b1))).map Grid.toRows)
private def box23830_4_gram3_run32 : Option (Grid 12) := box23830_4_gram3_run32Rows.map Grid.ofRows
private theorem box23830_4_gram3_run32_eq : (box23830_4_gram3_run0.bind (run row23830Orientation.signs 11 0x85767685867585b476a465b2764275328432743286b1)) = box23830_4_gram3_run32 := by decide +kernel

private theorem box23830_4_gram3_run : box23830_4_gram2_left.bind (run row23830Orientation.signs 43 0x85767685867585b476a465b2764275328432743286b184b154b182b1b251823164b061b0b690649032402140213074205310b2107385b15442537053904375328432703254b1b0514051432150212150324021305310) = box23830_4_gram3_run32 :=
  run_from_eq row23830Orientation.signs 32 11 0x85767685867585b476a465b2764275328432743286b184b154b182b1b251823164b061b0b690649032402140213074205310b2107385b15442537053904375328432703254b1b0514051432150212150324021305310 box23830_4_gram3_run0_eq (box23830_4_gram3_run32_eq)

def box23830_4_gram3 : Tree 12 := .close 43 0x85767685867585b476a465b2764275328432743286b184b154b182b1b251823164b061b0b690649032402140213074205310b2107385b15442537053904375328432703254b1b0514051432150212150324021305310
private theorem box23830_4_gram3_checked : box23830_4_gram3.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box23830_4_gram3_run (by decide +kernel)

private def box23830_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram2_right.bind (run row23830Orientation.signs 31 0x867576a48672657286b1b6906490742064a774a661b576a442539043765275327432703265b194b064b061b0b69064903240431042539043b05140515310))).map Grid.toRows)
private def box23830_4_gram4_run0 : Option (Grid 12) := box23830_4_gram4_run0Rows.map Grid.ofRows
private theorem box23830_4_gram4_run0_eq : (box23830_4_gram2_right.bind (run row23830Orientation.signs 31 0x867576a48672657286b1b6906490742064a774a661b576a442539043765275327432703265b194b064b061b0b69064903240431042539043b05140515310)) = box23830_4_gram4_run0 := by decide +kernel

private theorem box23830_4_gram4_run : box23830_4_gram2_right.bind (run row23830Orientation.signs 31 0x867576a48672657286b1b6906490742064a774a661b576a442539043765275327432703265b194b064b061b0b69064903240431042539043b05140515310) = box23830_4_gram4_run0 :=
  box23830_4_gram4_run0_eq

def box23830_4_gram4 : Tree 12 := .close 31 0x867576a48672657286b1b6906490742064a774a661b576a442539043765275327432703265b194b064b061b0b69064903240431042539043b05140515310
private theorem box23830_4_gram4_checked : box23830_4_gram4.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box23830_4_gram4_run (by decide +kernel)

def box23830_4_gram2 : Tree 12 := .split 84 0x7385b15482534253753254b1405143215021324021307385b154425321537532432132402130738542532153405143215021324021304253215354b140514321502132402130b1544253215354b14051432150213240213086b9b1544253215354b1405143215021b69032402130b1544253215354b1b05140514321502132402130b1544253215354b1432132402130b154425354b143213240b154425354b14321b154425354b1 0 5 (172653773399457) box23830_4_gram3 box23830_4_gram4
private theorem box23830_4_gram2_checked : box23830_4_gram2.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box23830_4_gram2_run box23830_4_gram2_left_eq box23830_4_gram2_right_eq box23830_4_gram3_checked box23830_4_gram4_checked

private theorem box23830_4_gram5_run : box23830_4_gram1_right.bind (run row23830Orientation.signs 0 0x0) = box23830_4_gram1_right :=
  run_from_zero row23830Orientation.signs 0 box23830_4_gram1_right

private def box23830_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram1_right 0 0 0 5 (162541575793228) false).map Grid.toRows)
private def box23830_4_gram5_left : Option (Grid 12) := box23830_4_gram5_leftRows.map Grid.ofRows
private theorem box23830_4_gram5_left_eq : splitChild? row23830Orientation.signs box23830_4_gram1_right 0 0 0 5 (162541575793228) false = box23830_4_gram5_left := by decide +kernel

private def box23830_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram1_right 0 0 0 5 (162541575793228) true).map Grid.toRows)
private def box23830_4_gram5_right : Option (Grid 12) := box23830_4_gram5_rightRows.map Grid.ofRows
private theorem box23830_4_gram5_right_eq : splitChild? row23830Orientation.signs box23830_4_gram1_right 0 0 0 5 (162541575793228) true = box23830_4_gram5_right := by decide +kernel

private def box23830_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram5_left.bind (run row23830Orientation.signs 28 0x5031502121502130532032102153325153215021215021305320321050212150213032105021215021303210502121502130321050212150))).map Grid.toRows)
private def box23830_4_gram6_run0 : Option (Grid 12) := box23830_4_gram6_run0Rows.map Grid.ofRows
private theorem box23830_4_gram6_run0_eq : (box23830_4_gram5_left.bind (run row23830Orientation.signs 28 0x5031502121502130532032102153325153215021215021305320321050212150213032105021215021303210502121502130321050212150)) = box23830_4_gram6_run0 := by decide +kernel

private theorem box23830_4_gram6_run : box23830_4_gram5_left.bind (run row23830Orientation.signs 28 0x5031502121502130532032102153325153215021215021305320321050212150213032105021215021303210502121502130321050212150) = box23830_4_gram6_run0 :=
  box23830_4_gram6_run0_eq

def box23830_4_gram6 : Tree 12 := .close 28 0x5031502121502130532032102153325153215021215021305320321050212150213032105021215021303210502121502130321050212150
private theorem box23830_4_gram6_checked : box23830_4_gram6.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box23830_4_gram6_run (by decide +kernel)

private theorem box23830_4_gram7_run : box23830_4_gram5_right.bind (run row23830Orientation.signs 0 0x0) = box23830_4_gram5_right :=
  run_from_zero row23830Orientation.signs 0 box23830_4_gram5_right

private def box23830_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram5_right 0 0 1 11 (88303735957384) false).map Grid.toRows)
private def box23830_4_gram7_left : Option (Grid 12) := box23830_4_gram7_leftRows.map Grid.ofRows
private theorem box23830_4_gram7_left_eq : splitChild? row23830Orientation.signs box23830_4_gram5_right 0 0 1 11 (88303735957384) false = box23830_4_gram7_left := by decide +kernel

private def box23830_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram5_right 0 0 1 11 (88303735957384) true).map Grid.toRows)
private def box23830_4_gram7_right : Option (Grid 12) := box23830_4_gram7_rightRows.map Grid.ofRows
private theorem box23830_4_gram7_right_eq : splitChild? row23830Orientation.signs box23830_4_gram5_right 0 0 1 11 (88303735957384) true = box23830_4_gram7_right := by decide +kernel

private def box23830_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram7_left.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_4_gram8_run0 : Option (Grid 12) := box23830_4_gram8_run0Rows.map Grid.ofRows
private theorem box23830_4_gram8_run0_eq : (box23830_4_gram7_left.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_4_gram8_run0 := by decide +kernel

private theorem box23830_4_gram8_run : box23830_4_gram7_left.bind (run row23830Orientation.signs 1 0x54b1) = box23830_4_gram8_run0 :=
  box23830_4_gram8_run0_eq

private def box23830_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram8_run0 0 0 0 5 (184088319233202) false).map Grid.toRows)
private def box23830_4_gram8_left : Option (Grid 12) := box23830_4_gram8_leftRows.map Grid.ofRows
private theorem box23830_4_gram8_left_eq : splitChild? row23830Orientation.signs box23830_4_gram8_run0 0 0 0 5 (184088319233202) false = box23830_4_gram8_left := by decide +kernel

private def box23830_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram8_run0 0 0 0 5 (184088319233202) true).map Grid.toRows)
private def box23830_4_gram8_right : Option (Grid 12) := box23830_4_gram8_rightRows.map Grid.ofRows
private theorem box23830_4_gram8_right_eq : splitChild? row23830Orientation.signs box23830_4_gram8_run0 0 0 0 5 (184088319233202) true = box23830_4_gram8_right := by decide +kernel

private def box23830_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram8_left.bind (run row23830Orientation.signs 30 0x7385715321537532713221303210738521537532213032107385753221303210738575322130712086b973857532b69032107385b051405121505310))).map Grid.toRows)
private def box23830_4_gram9_run0 : Option (Grid 12) := box23830_4_gram9_run0Rows.map Grid.ofRows
private theorem box23830_4_gram9_run0_eq : (box23830_4_gram8_left.bind (run row23830Orientation.signs 30 0x7385715321537532713221303210738521537532213032107385753221303210738575322130712086b973857532b69032107385b051405121505310)) = box23830_4_gram9_run0 := by decide +kernel

private theorem box23830_4_gram9_run : box23830_4_gram8_left.bind (run row23830Orientation.signs 30 0x7385715321537532713221303210738521537532213032107385753221303210738575322130712086b973857532b69032107385b051405121505310) = box23830_4_gram9_run0 :=
  box23830_4_gram9_run0_eq

private def box23830_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram9_run0 0 0 1 11 (76570603285805) false).map Grid.toRows)
private def box23830_4_gram9_left : Option (Grid 12) := box23830_4_gram9_leftRows.map Grid.ofRows
private theorem box23830_4_gram9_left_eq : splitChild? row23830Orientation.signs box23830_4_gram9_run0 0 0 1 11 (76570603285805) false = box23830_4_gram9_left := by decide +kernel

private def box23830_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram9_run0 0 0 1 11 (76570603285805) true).map Grid.toRows)
private def box23830_4_gram9_right : Option (Grid 12) := box23830_4_gram9_rightRows.map Grid.ofRows
private theorem box23830_4_gram9_right_eq : splitChild? row23830Orientation.signs box23830_4_gram9_run0 0 0 1 11 (76570603285805) true = box23830_4_gram9_right := by decide +kernel

private def box23830_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram9_left.bind (run row23830Orientation.signs 32 0x964060b764a774a6b78676858675b76576a465727532743286b165b194b064b0b690324064a774a67685738576a442539043867265727532743294b064b03240431074a6738576a474534253753286b165b143514051432176b064b061b0b6907385825342537053753254b1b781b751b0513210))).map Grid.toRows)
private def box23830_4_gram10_run0 : Option (Grid 12) := box23830_4_gram10_run0Rows.map Grid.ofRows
private theorem box23830_4_gram10_run0_eq : (box23830_4_gram9_left.bind (run row23830Orientation.signs 32 0x964060b764a774a6b78676858675b76576a465727532743286b165b194b064b0b690324064a774a67685738576a442539043867265727532743294b064b03240431074a6738576a474534253753286b165b143514051432176b064b061b0b6907385825342537053753254b1b781b751b0513210)) = box23830_4_gram10_run0 := by decide +kernel

private def box23830_4_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram10_run0.bind (run row23830Orientation.signs 26 0x964060b764a774a6b78676858675b76576a465727532743286b165b194b064b0b690324064a774a67685738576a4425390438672))).map Grid.toRows)
private def box23830_4_gram10_run32 : Option (Grid 12) := box23830_4_gram10_run32Rows.map Grid.ofRows
private theorem box23830_4_gram10_run32_eq : (box23830_4_gram10_run0.bind (run row23830Orientation.signs 26 0x964060b764a774a6b78676858675b76576a465727532743286b165b194b064b0b690324064a774a67685738576a4425390438672)) = box23830_4_gram10_run32 := by decide +kernel

private theorem box23830_4_gram10_run : box23830_4_gram9_left.bind (run row23830Orientation.signs 58 0x964060b764a774a6b78676858675b76576a465727532743286b165b194b064b0b690324064a774a67685738576a442539043867265727532743294b064b03240431074a6738576a474534253753286b165b143514051432176b064b061b0b6907385825342537053753254b1b781b751b0513210) = box23830_4_gram10_run32 :=
  run_from_eq row23830Orientation.signs 32 26 0x964060b764a774a6b78676858675b76576a465727532743286b165b194b064b0b690324064a774a67685738576a442539043867265727532743294b064b03240431074a6738576a474534253753286b165b143514051432176b064b061b0b6907385825342537053753254b1b781b751b0513210 box23830_4_gram10_run0_eq (box23830_4_gram10_run32_eq)

def box23830_4_gram10 : Tree 12 := .close 58 0x964060b764a774a6b78676858675b76576a465727532743286b165b194b064b0b690324064a774a67685738576a442539043867265727532743294b064b03240431074a6738576a474534253753286b165b143514051432176b064b061b0b6907385825342537053753254b1b781b751b0513210
private theorem box23830_4_gram10_checked : box23830_4_gram10.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box23830_4_gram10_run (by decide +kernel)

private def box23830_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram9_right.bind (run row23830Orientation.signs 32 0x906460727042764064a774a67685867576a464a774a6768576a48672657274a6768576a486726572765286b1654194b064b0742086b976a47453425370534351405164b061b0b690825354b1b051))).map Grid.toRows)
private def box23830_4_gram11_run0 : Option (Grid 12) := box23830_4_gram11_run0Rows.map Grid.ofRows
private theorem box23830_4_gram11_run0_eq : (box23830_4_gram9_right.bind (run row23830Orientation.signs 32 0x906460727042764064a774a67685867576a464a774a6768576a48672657274a6768576a486726572765286b1654194b064b0742086b976a47453425370534351405164b061b0b690825354b1b051)) = box23830_4_gram11_run0 := by decide +kernel

private def box23830_4_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram11_run0.bind (run row23830Orientation.signs 7 0x906460727042764064a774a67685))).map Grid.toRows)
private def box23830_4_gram11_run32 : Option (Grid 12) := box23830_4_gram11_run32Rows.map Grid.ofRows
private theorem box23830_4_gram11_run32_eq : (box23830_4_gram11_run0.bind (run row23830Orientation.signs 7 0x906460727042764064a774a67685)) = box23830_4_gram11_run32 := by decide +kernel

private theorem box23830_4_gram11_run : box23830_4_gram9_right.bind (run row23830Orientation.signs 39 0x906460727042764064a774a67685867576a464a774a6768576a48672657274a6768576a486726572765286b1654194b064b0742086b976a47453425370534351405164b061b0b690825354b1b051) = box23830_4_gram11_run32 :=
  run_from_eq row23830Orientation.signs 32 7 0x906460727042764064a774a67685867576a464a774a6768576a48672657274a6768576a486726572765286b1654194b064b0742086b976a47453425370534351405164b061b0b690825354b1b051 box23830_4_gram11_run0_eq (box23830_4_gram11_run32_eq)

def box23830_4_gram11 : Tree 12 := .close 39 0x906460727042764064a774a67685867576a464a774a6768576a48672657274a6768576a486726572765286b1654194b064b0742086b976a47453425370534351405164b061b0b690825354b1b051
private theorem box23830_4_gram11_checked : box23830_4_gram11.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box23830_4_gram11_run (by decide +kernel)

def box23830_4_gram9 : Tree 12 := .split 30 0x7385715321537532713221303210738521537532213032107385753221303210738575322130712086b973857532b69032107385b051405121505310 1 11 (76570603285805) box23830_4_gram10 box23830_4_gram11
private theorem box23830_4_gram9_checked : box23830_4_gram9.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box23830_4_gram9_run box23830_4_gram9_left_eq box23830_4_gram9_right_eq box23830_4_gram10_checked box23830_4_gram11_checked

private def box23830_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram8_right.bind (run row23830Orientation.signs 4 0x3210738521505310))).map Grid.toRows)
private def box23830_4_gram12_run0 : Option (Grid 12) := box23830_4_gram12_run0Rows.map Grid.ofRows
private theorem box23830_4_gram12_run0_eq : (box23830_4_gram8_right.bind (run row23830Orientation.signs 4 0x3210738521505310)) = box23830_4_gram12_run0 := by decide +kernel

private theorem box23830_4_gram12_run : box23830_4_gram8_right.bind (run row23830Orientation.signs 4 0x3210738521505310) = box23830_4_gram12_run0 :=
  box23830_4_gram12_run0_eq

private def box23830_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram12_run0 0 0 1 11 (76570603285805) false).map Grid.toRows)
private def box23830_4_gram12_left : Option (Grid 12) := box23830_4_gram12_leftRows.map Grid.ofRows
private theorem box23830_4_gram12_left_eq : splitChild? row23830Orientation.signs box23830_4_gram12_run0 0 0 1 11 (76570603285805) false = box23830_4_gram12_left := by decide +kernel

private def box23830_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram12_run0 0 0 1 11 (76570603285805) true).map Grid.toRows)
private def box23830_4_gram12_right : Option (Grid 12) := box23830_4_gram12_rightRows.map Grid.ofRows
private theorem box23830_4_gram12_right_eq : splitChild? row23830Orientation.signs box23830_4_gram12_run0 0 0 1 11 (76570603285805) true = box23830_4_gram12_right := by decide +kernel

private def box23830_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram12_left.bind (run row23830Orientation.signs 32 0x907697a476a4a9647064974364a774a67685867576a4867297627652743286b165b161b0b6906490924086b976a4825342539043743294b064b0b69064903240425390434351405194b054b1b051))).map Grid.toRows)
private def box23830_4_gram13_run0 : Option (Grid 12) := box23830_4_gram13_run0Rows.map Grid.ofRows
private theorem box23830_4_gram13_run0_eq : (box23830_4_gram12_left.bind (run row23830Orientation.signs 32 0x907697a476a4a9647064974364a774a67685867576a4867297627652743286b165b161b0b6906490924086b976a4825342539043743294b064b0b69064903240425390434351405194b054b1b051)) = box23830_4_gram13_run0 := by decide +kernel

private def box23830_4_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram13_run0.bind (run row23830Orientation.signs 7 0x907697a476a4a9647064974364a7))).map Grid.toRows)
private def box23830_4_gram13_run32 : Option (Grid 12) := box23830_4_gram13_run32Rows.map Grid.ofRows
private theorem box23830_4_gram13_run32_eq : (box23830_4_gram13_run0.bind (run row23830Orientation.signs 7 0x907697a476a4a9647064974364a7)) = box23830_4_gram13_run32 := by decide +kernel

private theorem box23830_4_gram13_run : box23830_4_gram12_left.bind (run row23830Orientation.signs 39 0x907697a476a4a9647064974364a774a67685867576a4867297627652743286b165b161b0b6906490924086b976a4825342539043743294b064b0b69064903240425390434351405194b054b1b051) = box23830_4_gram13_run32 :=
  run_from_eq row23830Orientation.signs 32 7 0x907697a476a4a9647064974364a774a67685867576a4867297627652743286b165b161b0b6906490924086b976a4825342539043743294b064b0b69064903240425390434351405194b054b1b051 box23830_4_gram13_run0_eq (box23830_4_gram13_run32_eq)

def box23830_4_gram13 : Tree 12 := .close 39 0x907697a476a4a9647064974364a774a67685867576a4867297627652743286b165b161b0b6906490924086b976a4825342539043743294b064b0b69064903240425390434351405194b054b1b051
private theorem box23830_4_gram13_checked : box23830_4_gram13.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box23830_4_gram13_run (by decide +kernel)

private def box23830_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram12_right.bind (run row23830Orientation.signs 11 0x703294b064b0324086b9425343514051b69054b1b051))).map Grid.toRows)
private def box23830_4_gram14_run0 : Option (Grid 12) := box23830_4_gram14_run0Rows.map Grid.ofRows
private theorem box23830_4_gram14_run0_eq : (box23830_4_gram12_right.bind (run row23830Orientation.signs 11 0x703294b064b0324086b9425343514051b69054b1b051)) = box23830_4_gram14_run0 := by decide +kernel

private theorem box23830_4_gram14_run : box23830_4_gram12_right.bind (run row23830Orientation.signs 11 0x703294b064b0324086b9425343514051b69054b1b051) = box23830_4_gram14_run0 :=
  box23830_4_gram14_run0_eq

private def box23830_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram14_run0 0 0 0 5 (194861690953189) false).map Grid.toRows)
private def box23830_4_gram14_left : Option (Grid 12) := box23830_4_gram14_leftRows.map Grid.ofRows
private theorem box23830_4_gram14_left_eq : splitChild? row23830Orientation.signs box23830_4_gram14_run0 0 0 0 5 (194861690953189) false = box23830_4_gram14_left := by decide +kernel

private def box23830_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram14_run0 0 0 0 5 (194861690953189) true).map Grid.toRows)
private def box23830_4_gram14_right : Option (Grid 12) := box23830_4_gram14_rightRows.map Grid.ofRows
private theorem box23830_4_gram14_right_eq : splitChild? row23830Orientation.signs box23830_4_gram14_run0 0 0 0 5 (194861690953189) true = box23830_4_gram14_right := by decide +kernel

private def box23830_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram14_left.bind (run row23830Orientation.signs 27 0x74a67685867576a486727652753286b1654164b061b0b690649032407420738576a48253425370539043753274324351b05140515310))).map Grid.toRows)
private def box23830_4_gram15_run0 : Option (Grid 12) := box23830_4_gram15_run0Rows.map Grid.ofRows
private theorem box23830_4_gram15_run0_eq : (box23830_4_gram14_left.bind (run row23830Orientation.signs 27 0x74a67685867576a486727652753286b1654164b061b0b690649032407420738576a48253425370539043753274324351b05140515310)) = box23830_4_gram15_run0 := by decide +kernel

private theorem box23830_4_gram15_run : box23830_4_gram14_left.bind (run row23830Orientation.signs 27 0x74a67685867576a486727652753286b1654164b061b0b690649032407420738576a48253425370539043753274324351b05140515310) = box23830_4_gram15_run0 :=
  box23830_4_gram15_run0_eq

def box23830_4_gram15 : Tree 12 := .close 27 0x74a67685867576a486727652753286b1654164b061b0b690649032407420738576a48253425370539043753274324351b05140515310
private theorem box23830_4_gram15_checked : box23830_4_gram15.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box23830_4_gram15_run (by decide +kernel)

private def box23830_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram14_right.bind (run row23830Orientation.signs 25 0x64a774a67685867576a486727652743286b1654164b061b0b690649086b976a498b37453825342539043b3514351b0515310))).map Grid.toRows)
private def box23830_4_gram16_run0 : Option (Grid 12) := box23830_4_gram16_run0Rows.map Grid.ofRows
private theorem box23830_4_gram16_run0_eq : (box23830_4_gram14_right.bind (run row23830Orientation.signs 25 0x64a774a67685867576a486727652743286b1654164b061b0b690649086b976a498b37453825342539043b3514351b0515310)) = box23830_4_gram16_run0 := by decide +kernel

private theorem box23830_4_gram16_run : box23830_4_gram14_right.bind (run row23830Orientation.signs 25 0x64a774a67685867576a486727652743286b1654164b061b0b690649086b976a498b37453825342539043b3514351b0515310) = box23830_4_gram16_run0 :=
  box23830_4_gram16_run0_eq

def box23830_4_gram16 : Tree 12 := .close 25 0x64a774a67685867576a486727652743286b1654164b061b0b690649086b976a498b37453825342539043b3514351b0515310
private theorem box23830_4_gram16_checked : box23830_4_gram16.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box23830_4_gram16_run (by decide +kernel)

def box23830_4_gram14 : Tree 12 := .split 11 0x703294b064b0324086b9425343514051b69054b1b051 0 5 (194861690953189) box23830_4_gram15 box23830_4_gram16
private theorem box23830_4_gram14_checked : box23830_4_gram14.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box23830_4_gram14_run box23830_4_gram14_left_eq box23830_4_gram14_right_eq box23830_4_gram15_checked box23830_4_gram16_checked

def box23830_4_gram12 : Tree 12 := .split 4 0x3210738521505310 1 11 (76570603285805) box23830_4_gram13 box23830_4_gram14
private theorem box23830_4_gram12_checked : box23830_4_gram12.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box23830_4_gram12_run box23830_4_gram12_left_eq box23830_4_gram12_right_eq box23830_4_gram13_checked box23830_4_gram14_checked

def box23830_4_gram8 : Tree 12 := .split 1 0x54b1 0 5 (184088319233202) box23830_4_gram9 box23830_4_gram12
private theorem box23830_4_gram8_checked : box23830_4_gram8.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram7_left = true :=
  Tree.checkToFrom_split_eq box23830_4_gram8_run box23830_4_gram8_left_eq box23830_4_gram8_right_eq box23830_4_gram9_checked box23830_4_gram12_checked

private def box23830_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram7_right.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_4_gram17_run0 : Option (Grid 12) := box23830_4_gram17_run0Rows.map Grid.ofRows
private theorem box23830_4_gram17_run0_eq : (box23830_4_gram7_right.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_4_gram17_run0 := by decide +kernel

private theorem box23830_4_gram17_run : box23830_4_gram7_right.bind (run row23830Orientation.signs 1 0x54b1) = box23830_4_gram17_run0 :=
  box23830_4_gram17_run0_eq

private def box23830_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram17_run0 0 0 0 5 (184088319233202) false).map Grid.toRows)
private def box23830_4_gram17_left : Option (Grid 12) := box23830_4_gram17_leftRows.map Grid.ofRows
private theorem box23830_4_gram17_left_eq : splitChild? row23830Orientation.signs box23830_4_gram17_run0 0 0 0 5 (184088319233202) false = box23830_4_gram17_left := by decide +kernel

private def box23830_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram17_run0 0 0 0 5 (184088319233202) true).map Grid.toRows)
private def box23830_4_gram17_right : Option (Grid 12) := box23830_4_gram17_rightRows.map Grid.ofRows
private theorem box23830_4_gram17_right_eq : splitChild? row23830Orientation.signs box23830_4_gram17_run0 0 0 0 5 (184088319233202) true = box23830_4_gram17_right := by decide +kernel

private def box23830_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram17_left.bind (run row23830Orientation.signs 26 0x73852153753221303210738521537532213032107385215375322130321073852153753221303210738521303210405121505310))).map Grid.toRows)
private def box23830_4_gram18_run0 : Option (Grid 12) := box23830_4_gram18_run0Rows.map Grid.ofRows
private theorem box23830_4_gram18_run0_eq : (box23830_4_gram17_left.bind (run row23830Orientation.signs 26 0x73852153753221303210738521537532213032107385215375322130321073852153753221303210738521303210405121505310)) = box23830_4_gram18_run0 := by decide +kernel

private theorem box23830_4_gram18_run : box23830_4_gram17_left.bind (run row23830Orientation.signs 26 0x73852153753221303210738521537532213032107385215375322130321073852153753221303210738521303210405121505310) = box23830_4_gram18_run0 :=
  box23830_4_gram18_run0_eq

private def box23830_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram18_run0 0 0 1 11 (100036868628963) false).map Grid.toRows)
private def box23830_4_gram18_left : Option (Grid 12) := box23830_4_gram18_leftRows.map Grid.ofRows
private theorem box23830_4_gram18_left_eq : splitChild? row23830Orientation.signs box23830_4_gram18_run0 0 0 1 11 (100036868628963) false = box23830_4_gram18_left := by decide +kernel

private def box23830_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram18_run0 0 0 1 11 (100036868628963) true).map Grid.toRows)
private def box23830_4_gram18_right : Option (Grid 12) := box23830_4_gram18_rightRows.map Grid.ofRows
private theorem box23830_4_gram18_right_eq : splitChild? row23830Orientation.signs box23830_4_gram18_run0 0 0 1 11 (100036868628963) true = box23830_4_gram18_right := by decide +kernel

private def box23830_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram18_left.bind (run row23830Orientation.signs 32 0x758685767685867576a4657286b1654161b864a774a661b5867576a46572765275326541742061b864a774a67385867576a442538672657276527532654164b07420431086b9738576a474534253705375324351405164b061b0b69073858253753254b1b0513210))).map Grid.toRows)
private def box23830_4_gram19_run0 : Option (Grid 12) := box23830_4_gram19_run0Rows.map Grid.ofRows
private theorem box23830_4_gram19_run0_eq : (box23830_4_gram18_left.bind (run row23830Orientation.signs 32 0x758685767685867576a4657286b1654161b864a774a661b5867576a46572765275326541742061b864a774a67385867576a442538672657276527532654164b07420431086b9738576a474534253705375324351405164b061b0b69073858253753254b1b0513210)) = box23830_4_gram19_run0 := by decide +kernel

private def box23830_4_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram19_run0.bind (run row23830Orientation.signs 20 0x758685767685867576a4657286b1654161b864a774a661b5867576a46572765275326541742061b8))).map Grid.toRows)
private def box23830_4_gram19_run32 : Option (Grid 12) := box23830_4_gram19_run32Rows.map Grid.ofRows
private theorem box23830_4_gram19_run32_eq : (box23830_4_gram19_run0.bind (run row23830Orientation.signs 20 0x758685767685867576a4657286b1654161b864a774a661b5867576a46572765275326541742061b8)) = box23830_4_gram19_run32 := by decide +kernel

private theorem box23830_4_gram19_run : box23830_4_gram18_left.bind (run row23830Orientation.signs 52 0x758685767685867576a4657286b1654161b864a774a661b5867576a46572765275326541742061b864a774a67385867576a442538672657276527532654164b07420431086b9738576a474534253705375324351405164b061b0b69073858253753254b1b0513210) = box23830_4_gram19_run32 :=
  run_from_eq row23830Orientation.signs 32 20 0x758685767685867576a4657286b1654161b864a774a661b5867576a46572765275326541742061b864a774a67385867576a442538672657276527532654164b07420431086b9738576a474534253705375324351405164b061b0b69073858253753254b1b0513210 box23830_4_gram19_run0_eq (box23830_4_gram19_run32_eq)

def box23830_4_gram19 : Tree 12 := .close 52 0x758685767685867576a4657286b1654161b864a774a661b5867576a46572765275326541742061b864a774a67385867576a442538672657276527532654164b07420431086b9738576a474534253705375324351405164b061b0b69073858253753254b1b0513210
private theorem box23830_4_gram19_checked : box23830_4_gram19.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram18_left = true :=
  Tree.checkToFrom_close_eq box23830_4_gram19_run (by decide +kernel)

private def box23830_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram18_right.bind (run row23830Orientation.signs 32 0x60a4a094a072a962a041a940924094a642a6a296a27676a4a94092407420a164a07294b064b0a27676a47453425370537652753243514051654164b061b0b69054b1b051))).map Grid.toRows)
private def box23830_4_gram20_run0 : Option (Grid 12) := box23830_4_gram20_run0Rows.map Grid.ofRows
private theorem box23830_4_gram20_run0_eq : (box23830_4_gram18_right.bind (run row23830Orientation.signs 32 0x60a4a094a072a962a041a940924094a642a6a296a27676a4a94092407420a164a07294b064b0a27676a47453425370537652753243514051654164b061b0b69054b1b051)) = box23830_4_gram20_run0 := by decide +kernel

private def box23830_4_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram20_run0.bind (run row23830Orientation.signs 2 0x60a4a094))).map Grid.toRows)
private def box23830_4_gram20_run32 : Option (Grid 12) := box23830_4_gram20_run32Rows.map Grid.ofRows
private theorem box23830_4_gram20_run32_eq : (box23830_4_gram20_run0.bind (run row23830Orientation.signs 2 0x60a4a094)) = box23830_4_gram20_run32 := by decide +kernel

private theorem box23830_4_gram20_run : box23830_4_gram18_right.bind (run row23830Orientation.signs 34 0x60a4a094a072a962a041a940924094a642a6a296a27676a4a94092407420a164a07294b064b0a27676a47453425370537652753243514051654164b061b0b69054b1b051) = box23830_4_gram20_run32 :=
  run_from_eq row23830Orientation.signs 32 2 0x60a4a094a072a962a041a940924094a642a6a296a27676a4a94092407420a164a07294b064b0a27676a47453425370537652753243514051654164b061b0b69054b1b051 box23830_4_gram20_run0_eq (box23830_4_gram20_run32_eq)

def box23830_4_gram20 : Tree 12 := .close 34 0x60a4a094a072a962a041a940924094a642a6a296a27676a4a94092407420a164a07294b064b0a27676a47453425370537652753243514051654164b061b0b69054b1b051
private theorem box23830_4_gram20_checked : box23830_4_gram20.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram18_right = true :=
  Tree.checkToFrom_close_eq box23830_4_gram20_run (by decide +kernel)

def box23830_4_gram18 : Tree 12 := .split 26 0x73852153753221303210738521537532213032107385215375322130321073852153753221303210738521303210405121505310 1 11 (100036868628963) box23830_4_gram19 box23830_4_gram20
private theorem box23830_4_gram18_checked : box23830_4_gram18.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram17_left = true :=
  Tree.checkToFrom_split_eq box23830_4_gram18_run box23830_4_gram18_left_eq box23830_4_gram18_right_eq box23830_4_gram19_checked box23830_4_gram20_checked

private def box23830_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram17_right.bind (run row23830Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box23830_4_gram21_run0 : Option (Grid 12) := box23830_4_gram21_run0Rows.map Grid.ofRows
private theorem box23830_4_gram21_run0_eq : (box23830_4_gram17_right.bind (run row23830Orientation.signs 2 0x73855310)) = box23830_4_gram21_run0 := by decide +kernel

private theorem box23830_4_gram21_run : box23830_4_gram17_right.bind (run row23830Orientation.signs 2 0x73855310) = box23830_4_gram21_run0 :=
  box23830_4_gram21_run0_eq

private def box23830_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram21_run0 0 0 1 11 (100036868628963) false).map Grid.toRows)
private def box23830_4_gram21_left : Option (Grid 12) := box23830_4_gram21_leftRows.map Grid.ofRows
private theorem box23830_4_gram21_left_eq : splitChild? row23830Orientation.signs box23830_4_gram21_run0 0 0 1 11 (100036868628963) false = box23830_4_gram21_left := by decide +kernel

private def box23830_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram21_run0 0 0 1 11 (100036868628963) true).map Grid.toRows)
private def box23830_4_gram21_right : Option (Grid 12) := box23830_4_gram21_rightRows.map Grid.ofRows
private theorem box23830_4_gram21_right_eq : splitChild? row23830Orientation.signs box23830_4_gram21_run0 0 0 1 11 (100036868628963) true = box23830_4_gram21_right := by decide +kernel

private def box23830_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram21_left.bind (run row23830Orientation.signs 9 0x94b0904394b0904394b04351405154b1b051))).map Grid.toRows)
private def box23830_4_gram22_run0 : Option (Grid 12) := box23830_4_gram22_run0Rows.map Grid.ofRows
private theorem box23830_4_gram22_run0_eq : (box23830_4_gram21_left.bind (run row23830Orientation.signs 9 0x94b0904394b0904394b04351405154b1b051)) = box23830_4_gram22_run0 := by decide +kernel

private theorem box23830_4_gram22_run : box23830_4_gram21_left.bind (run row23830Orientation.signs 9 0x94b0904394b0904394b04351405154b1b051) = box23830_4_gram22_run0 :=
  box23830_4_gram22_run0_eq

private def box23830_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram22_run0 0 0 0 5 (194861690953189) false).map Grid.toRows)
private def box23830_4_gram22_left : Option (Grid 12) := box23830_4_gram22_leftRows.map Grid.ofRows
private theorem box23830_4_gram22_left_eq : splitChild? row23830Orientation.signs box23830_4_gram22_run0 0 0 0 5 (194861690953189) false = box23830_4_gram22_left := by decide +kernel

private def box23830_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram22_run0 0 0 0 5 (194861690953189) true).map Grid.toRows)
private def box23830_4_gram22_right : Option (Grid 12) := box23830_4_gram22_rightRows.map Grid.ofRows
private theorem box23830_4_gram22_right_eq : splitChild? row23830Orientation.signs box23830_4_gram22_run0 0 0 0 5 (194861690953189) true = box23830_4_gram22_right := by decide +kernel

private def box23830_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram22_left.bind (run row23830Orientation.signs 27 0x946064a774a676a4904376527532654194b064b061b0b6906490742032107385425370539043753270324351b0514051325021505310))).map Grid.toRows)
private def box23830_4_gram23_run0 : Option (Grid 12) := box23830_4_gram23_run0Rows.map Grid.ofRows
private theorem box23830_4_gram23_run0_eq : (box23830_4_gram22_left.bind (run row23830Orientation.signs 27 0x946064a774a676a4904376527532654194b064b061b0b6906490742032107385425370539043753270324351b0514051325021505310)) = box23830_4_gram23_run0 := by decide +kernel

private theorem box23830_4_gram23_run : box23830_4_gram22_left.bind (run row23830Orientation.signs 27 0x946064a774a676a4904376527532654194b064b061b0b6906490742032107385425370539043753270324351b0514051325021505310) = box23830_4_gram23_run0 :=
  box23830_4_gram23_run0_eq

def box23830_4_gram23 : Tree 12 := .close 27 0x946064a774a676a4904376527532654194b064b061b0b6906490742032107385425370539043753270324351b0514051325021505310
private theorem box23830_4_gram23_checked : box23830_4_gram23.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box23830_4_gram23_run (by decide +kernel)

private def box23830_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram22_right.bind (run row23830Orientation.signs 20 0x90649043604264a774a676a4745342537652654194b064b061b0b690649090434351b05140515310))).map Grid.toRows)
private def box23830_4_gram24_run0 : Option (Grid 12) := box23830_4_gram24_run0Rows.map Grid.ofRows
private theorem box23830_4_gram24_run0_eq : (box23830_4_gram22_right.bind (run row23830Orientation.signs 20 0x90649043604264a774a676a4745342537652654194b064b061b0b690649090434351b05140515310)) = box23830_4_gram24_run0 := by decide +kernel

private theorem box23830_4_gram24_run : box23830_4_gram22_right.bind (run row23830Orientation.signs 20 0x90649043604264a774a676a4745342537652654194b064b061b0b690649090434351b05140515310) = box23830_4_gram24_run0 :=
  box23830_4_gram24_run0_eq

def box23830_4_gram24 : Tree 12 := .close 20 0x90649043604264a774a676a4745342537652654194b064b061b0b690649090434351b05140515310
private theorem box23830_4_gram24_checked : box23830_4_gram24.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box23830_4_gram24_run (by decide +kernel)

def box23830_4_gram22 : Tree 12 := .split 9 0x94b0904394b0904394b04351405154b1b051 0 5 (194861690953189) box23830_4_gram23 box23830_4_gram24
private theorem box23830_4_gram22_checked : box23830_4_gram22.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram21_left = true :=
  Tree.checkToFrom_split_eq box23830_4_gram22_run box23830_4_gram22_left_eq box23830_4_gram22_right_eq box23830_4_gram23_checked box23830_4_gram24_checked

private def box23830_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram21_right.bind (run row23830Orientation.signs 5 0x703294b0405154b1b051))).map Grid.toRows)
private def box23830_4_gram25_run0 : Option (Grid 12) := box23830_4_gram25_run0Rows.map Grid.ofRows
private theorem box23830_4_gram25_run0_eq : (box23830_4_gram21_right.bind (run row23830Orientation.signs 5 0x703294b0405154b1b051)) = box23830_4_gram25_run0 := by decide +kernel

private theorem box23830_4_gram25_run : box23830_4_gram21_right.bind (run row23830Orientation.signs 5 0x703294b0405154b1b051) = box23830_4_gram25_run0 :=
  box23830_4_gram25_run0_eq

private def box23830_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram25_run0 0 0 0 5 (194861690953189) false).map Grid.toRows)
private def box23830_4_gram25_left : Option (Grid 12) := box23830_4_gram25_leftRows.map Grid.ofRows
private theorem box23830_4_gram25_left_eq : splitChild? row23830Orientation.signs box23830_4_gram25_run0 0 0 0 5 (194861690953189) false = box23830_4_gram25_left := by decide +kernel

private def box23830_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram25_run0 0 0 0 5 (194861690953189) true).map Grid.toRows)
private def box23830_4_gram25_right : Option (Grid 12) := box23830_4_gram25_rightRows.map Grid.ofRows
private theorem box23830_4_gram25_right_eq : splitChild? row23830Orientation.signs box23830_4_gram25_run0 0 0 0 5 (194861690953189) true = box23830_4_gram25_right := by decide +kernel

private def box23830_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram25_left.bind (run row23830Orientation.signs 28 0x60a4a094a964a072a04194b064a774a6a27676a4a164904376527532654194b064b061b0b69073857453753270324351b051405132505310))).map Grid.toRows)
private def box23830_4_gram26_run0 : Option (Grid 12) := box23830_4_gram26_run0Rows.map Grid.ofRows
private theorem box23830_4_gram26_run0_eq : (box23830_4_gram25_left.bind (run row23830Orientation.signs 28 0x60a4a094a964a072a04194b064a774a6a27676a4a164904376527532654194b064b061b0b69073857453753270324351b051405132505310)) = box23830_4_gram26_run0 := by decide +kernel

private theorem box23830_4_gram26_run : box23830_4_gram25_left.bind (run row23830Orientation.signs 28 0x60a4a094a964a072a04194b064a774a6a27676a4a164904376527532654194b064b061b0b69073857453753270324351b051405132505310) = box23830_4_gram26_run0 :=
  box23830_4_gram26_run0_eq

def box23830_4_gram26 : Tree 12 := .close 28 0x60a4a094a964a072a04194b064a774a6a27676a4a164904376527532654194b064b061b0b69073857453753270324351b051405132505310
private theorem box23830_4_gram26_checked : box23830_4_gram26.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram25_left = true :=
  Tree.checkToFrom_close_eq box23830_4_gram26_run (by decide +kernel)

private def box23830_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram25_right.bind (run row23830Orientation.signs 30 0xa974a96497439762764264b0b6909240742064a742a774a6a27676a474534253705390437652654194b064b061b0b690649090434351b05140515310))).map Grid.toRows)
private def box23830_4_gram27_run0 : Option (Grid 12) := box23830_4_gram27_run0Rows.map Grid.ofRows
private theorem box23830_4_gram27_run0_eq : (box23830_4_gram25_right.bind (run row23830Orientation.signs 30 0xa974a96497439762764264b0b6909240742064a742a774a6a27676a474534253705390437652654194b064b061b0b690649090434351b05140515310)) = box23830_4_gram27_run0 := by decide +kernel

private theorem box23830_4_gram27_run : box23830_4_gram25_right.bind (run row23830Orientation.signs 30 0xa974a96497439762764264b0b6909240742064a742a774a6a27676a474534253705390437652654194b064b061b0b690649090434351b05140515310) = box23830_4_gram27_run0 :=
  box23830_4_gram27_run0_eq

def box23830_4_gram27 : Tree 12 := .close 30 0xa974a96497439762764264b0b6909240742064a742a774a6a27676a474534253705390437652654194b064b061b0b690649090434351b05140515310
private theorem box23830_4_gram27_checked : box23830_4_gram27.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram25_right = true :=
  Tree.checkToFrom_close_eq box23830_4_gram27_run (by decide +kernel)

def box23830_4_gram25 : Tree 12 := .split 5 0x703294b0405154b1b051 0 5 (194861690953189) box23830_4_gram26 box23830_4_gram27
private theorem box23830_4_gram25_checked : box23830_4_gram25.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram21_right = true :=
  Tree.checkToFrom_split_eq box23830_4_gram25_run box23830_4_gram25_left_eq box23830_4_gram25_right_eq box23830_4_gram26_checked box23830_4_gram27_checked

def box23830_4_gram21 : Tree 12 := .split 2 0x73855310 1 11 (100036868628963) box23830_4_gram22 box23830_4_gram25
private theorem box23830_4_gram21_checked : box23830_4_gram21.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram17_right = true :=
  Tree.checkToFrom_split_eq box23830_4_gram21_run box23830_4_gram21_left_eq box23830_4_gram21_right_eq box23830_4_gram22_checked box23830_4_gram25_checked

def box23830_4_gram17 : Tree 12 := .split 1 0x54b1 0 5 (184088319233202) box23830_4_gram18 box23830_4_gram21
private theorem box23830_4_gram17_checked : box23830_4_gram17.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box23830_4_gram17_run box23830_4_gram17_left_eq box23830_4_gram17_right_eq box23830_4_gram18_checked box23830_4_gram21_checked

def box23830_4_gram7 : Tree 12 := .split 0 0x0 1 11 (88303735957384) box23830_4_gram8 box23830_4_gram17
private theorem box23830_4_gram7_checked : box23830_4_gram7.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box23830_4_gram7_run box23830_4_gram7_left_eq box23830_4_gram7_right_eq box23830_4_gram8_checked box23830_4_gram17_checked

def box23830_4_gram5 : Tree 12 := .split 0 0x0 0 5 (162541575793228) box23830_4_gram6 box23830_4_gram7
private theorem box23830_4_gram5_checked : box23830_4_gram5.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box23830_4_gram5_run box23830_4_gram5_left_eq box23830_4_gram5_right_eq box23830_4_gram6_checked box23830_4_gram7_checked

def box23830_4_gram1 : Tree 12 := .split 15 0x425150212130321021532130321021532130321021532130321021533210 1 11 (64837470614226) box23830_4_gram2 box23830_4_gram5
theorem box23830_4_gram1_checked : box23830_4_gram1.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box23830_4_gram1_run box23830_4_gram1_left_eq box23830_4_gram1_right_eq box23830_4_gram2_checked box23830_4_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
