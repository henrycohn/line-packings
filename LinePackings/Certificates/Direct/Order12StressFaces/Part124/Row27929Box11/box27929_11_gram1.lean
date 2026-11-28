module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box11.Bounds

/-! # Gram checks for row 27929 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27929_11_gram1_run : box27929_11_gram0_left.bind (run row27929Orientation.signs 0 0x0) = box27929_11_gram0_left :=
  run_from_zero row27929Orientation.signs 0 box27929_11_gram0_left

private def box27929_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram0_left 0 0 0 7 (93994935261165) false).map Grid.toRows)
private def box27929_11_gram1_left : Option (Grid 12) := box27929_11_gram1_leftRows.map Grid.ofRows
private theorem box27929_11_gram1_left_eq : splitChild? row27929Orientation.signs box27929_11_gram0_left 0 0 0 7 (93994935261165) false = box27929_11_gram1_left := by decide +kernel

private def box27929_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram0_left 0 0 0 7 (93994935261165) true).map Grid.toRows)
private def box27929_11_gram1_right : Option (Grid 12) := box27929_11_gram1_rightRows.map Grid.ofRows
private theorem box27929_11_gram1_right_eq : splitChild? row27929Orientation.signs box27929_11_gram0_left 0 0 0 7 (93994935261165) true = box27929_11_gram1_right := by decide +kernel

private def box27929_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram1_left.bind (run row27929Orientation.signs 6 0x21303210213032102130b072))).map Grid.toRows)
private def box27929_11_gram2_run0 : Option (Grid 12) := box27929_11_gram2_run0Rows.map Grid.ofRows
private theorem box27929_11_gram2_run0_eq : (box27929_11_gram1_left.bind (run row27929Orientation.signs 6 0x21303210213032102130b072)) = box27929_11_gram2_run0 := by decide +kernel

private theorem box27929_11_gram2_run : box27929_11_gram1_left.bind (run row27929Orientation.signs 6 0x21303210213032102130b072) = box27929_11_gram2_run0 :=
  box27929_11_gram2_run0_eq

private def box27929_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram2_run0 0 0 3 7 (75137100611486) false).map Grid.toRows)
private def box27929_11_gram2_left : Option (Grid 12) := box27929_11_gram2_leftRows.map Grid.ofRows
private theorem box27929_11_gram2_left_eq : splitChild? row27929Orientation.signs box27929_11_gram2_run0 0 0 3 7 (75137100611486) false = box27929_11_gram2_left := by decide +kernel

private def box27929_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram2_run0 0 0 3 7 (75137100611486) true).map Grid.toRows)
private def box27929_11_gram2_right : Option (Grid 12) := box27929_11_gram2_rightRows.map Grid.ofRows
private theorem box27929_11_gram2_right_eq : splitChild? row27929Orientation.signs box27929_11_gram2_run0 0 0 3 7 (75137100611486) true = box27929_11_gram2_right := by decide +kernel

private def box27929_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram2_left.bind (run row27929Orientation.signs 9 0x32102190917595109573507375b390737130))).map Grid.toRows)
private def box27929_11_gram3_run0 : Option (Grid 12) := box27929_11_gram3_run0Rows.map Grid.ofRows
private theorem box27929_11_gram3_run0_eq : (box27929_11_gram2_left.bind (run row27929Orientation.signs 9 0x32102190917595109573507375b390737130)) = box27929_11_gram3_run0 := by decide +kernel

private theorem box27929_11_gram3_run : box27929_11_gram2_left.bind (run row27929Orientation.signs 9 0x32102190917595109573507375b390737130) = box27929_11_gram3_run0 :=
  box27929_11_gram3_run0_eq

private def box27929_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram3_run0 0 0 0 7 (64377629375588) false).map Grid.toRows)
private def box27929_11_gram3_left : Option (Grid 12) := box27929_11_gram3_leftRows.map Grid.ofRows
private theorem box27929_11_gram3_left_eq : splitChild? row27929Orientation.signs box27929_11_gram3_run0 0 0 0 7 (64377629375588) false = box27929_11_gram3_left := by decide +kernel

private def box27929_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram3_run0 0 0 0 7 (64377629375588) true).map Grid.toRows)
private def box27929_11_gram3_right : Option (Grid 12) := box27929_11_gram3_rightRows.map Grid.ofRows
private theorem box27929_11_gram3_right_eq : splitChild? row27929Orientation.signs box27929_11_gram3_run0 0 0 0 7 (64377629375588) true = box27929_11_gram3_right := by decide +kernel

private def box27929_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram3_left.bind (run row27929Orientation.signs 32 0x7164765475b353b2647261727162b35261325471427173615261326176517641327071302130751064a954a885b784b7b28794a6a5964296b4866174716475b352b39573b653753261328261526132617651705186217621632153214290b47021309510321064a9b28794a66174716475b352b35073716375326132768182615261b05153212130321064a9b28794a6b165617475b352b3b673b132613276818261632153219470327071302130321064a9b28794a6617452b37092613276818271826192702130321064a994a661746132768171302130321064a994a6947032702130321064a8709286219270213064a96173b07390738271947032707130))).map Grid.toRows)
private def box27929_11_gram4_run0 : Option (Grid 12) := box27929_11_gram4_run0Rows.map Grid.ofRows
private theorem box27929_11_gram4_run0_eq : (box27929_11_gram3_left.bind (run row27929Orientation.signs 32 0x7164765475b353b2647261727162b35261325471427173615261326176517641327071302130751064a954a885b784b7b28794a6a5964296b4866174716475b352b39573b653753261328261526132617651705186217621632153214290b47021309510321064a9b28794a66174716475b352b35073716375326132768182615261b05153212130321064a9b28794a6b165617475b352b3b673b132613276818261632153219470327071302130321064a9b28794a6617452b37092613276818271826192702130321064a994a661746132768171302130321064a994a6947032702130321064a8709286219270213064a96173b07390738271947032707130)) = box27929_11_gram4_run0 := by decide +kernel

private def box27929_11_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram4_run0.bind (run row27929Orientation.signs 32 0x7164765475b353b2647261727162b35261325471427173615261326176517641327071302130751064a954a885b784b7b28794a6a5964296b4866174716475b352b39573b653753261328261526132617651705186217621632153214290b47021309510321064a9b28794a66174716475b352b35073716375326132768182615261b05153212130321064a9b28794a6b165617475b352b3b673b132613276818261632153219470327071302130321064a9b28794a6617452b3709261327681))).map Grid.toRows)
private def box27929_11_gram4_run32 : Option (Grid 12) := box27929_11_gram4_run32Rows.map Grid.ofRows
private theorem box27929_11_gram4_run32_eq : (box27929_11_gram4_run0.bind (run row27929Orientation.signs 32 0x7164765475b353b2647261727162b35261325471427173615261326176517641327071302130751064a954a885b784b7b28794a6a5964296b4866174716475b352b39573b653753261328261526132617651705186217621632153214290b47021309510321064a9b28794a66174716475b352b35073716375326132768182615261b05153212130321064a9b28794a6b165617475b352b3b673b132613276818261632153219470327071302130321064a9b28794a6617452b3709261327681)) = box27929_11_gram4_run32 := by decide +kernel

private def box27929_11_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram4_run32.bind (run row27929Orientation.signs 32 0x7164765475b353b2647261727162b35261325471427173615261326176517641327071302130751064a954a885b784b7b28794a6a5964296b4866174716475b352b39573b653753261328261526132617651705186217621632153214290b47021309510321064a9b28794a66174716475b352b3507371637532613276818261))).map Grid.toRows)
private def box27929_11_gram4_run64 : Option (Grid 12) := box27929_11_gram4_run64Rows.map Grid.ofRows
private theorem box27929_11_gram4_run64_eq : (box27929_11_gram4_run32.bind (run row27929Orientation.signs 32 0x7164765475b353b2647261727162b35261325471427173615261326176517641327071302130751064a954a885b784b7b28794a6a5964296b4866174716475b352b39573b653753261328261526132617651705186217621632153214290b47021309510321064a9b28794a66174716475b352b3507371637532613276818261)) = box27929_11_gram4_run64 := by decide +kernel

private def box27929_11_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram4_run64.bind (run row27929Orientation.signs 32 0x7164765475b353b2647261727162b35261325471427173615261326176517641327071302130751064a954a885b784b7b28794a6a5964296b4866174716475b3))).map Grid.toRows)
private def box27929_11_gram4_run96 : Option (Grid 12) := box27929_11_gram4_run96Rows.map Grid.ofRows
private theorem box27929_11_gram4_run96_eq : (box27929_11_gram4_run64.bind (run row27929Orientation.signs 32 0x7164765475b353b2647261727162b35261325471427173615261326176517641327071302130751064a954a885b784b7b28794a6a5964296b4866174716475b3)) = box27929_11_gram4_run96 := by decide +kernel

private theorem box27929_11_gram4_run : box27929_11_gram3_left.bind (run row27929Orientation.signs 128 0x7164765475b353b2647261727162b35261325471427173615261326176517641327071302130751064a954a885b784b7b28794a6a5964296b4866174716475b352b39573b653753261328261526132617651705186217621632153214290b47021309510321064a9b28794a66174716475b352b35073716375326132768182615261b05153212130321064a9b28794a6b165617475b352b3b673b132613276818261632153219470327071302130321064a9b28794a6617452b37092613276818271826192702130321064a994a661746132768171302130321064a994a6947032702130321064a8709286219270213064a96173b07390738271947032707130) = box27929_11_gram4_run96 :=
  run_from_eq row27929Orientation.signs 32 96 0x7164765475b353b2647261727162b35261325471427173615261326176517641327071302130751064a954a885b784b7b28794a6a5964296b4866174716475b352b39573b653753261328261526132617651705186217621632153214290b47021309510321064a9b28794a66174716475b352b35073716375326132768182615261b05153212130321064a9b28794a6b165617475b352b3b673b132613276818261632153219470327071302130321064a9b28794a6617452b37092613276818271826192702130321064a994a661746132768171302130321064a994a6947032702130321064a8709286219270213064a96173b07390738271947032707130 box27929_11_gram4_run0_eq (run_from_eq row27929Orientation.signs 32 64 0x7164765475b353b2647261727162b35261325471427173615261326176517641327071302130751064a954a885b784b7b28794a6a5964296b4866174716475b352b39573b653753261328261526132617651705186217621632153214290b47021309510321064a9b28794a66174716475b352b35073716375326132768182615261b05153212130321064a9b28794a6b165617475b352b3b673b132613276818261632153219470327071302130321064a9b28794a6617452b3709261327681 box27929_11_gram4_run32_eq (run_from_eq row27929Orientation.signs 32 32 0x7164765475b353b2647261727162b35261325471427173615261326176517641327071302130751064a954a885b784b7b28794a6a5964296b4866174716475b352b39573b653753261328261526132617651705186217621632153214290b47021309510321064a9b28794a66174716475b352b3507371637532613276818261 box27929_11_gram4_run64_eq (box27929_11_gram4_run96_eq)))

def box27929_11_gram4 : Tree 12 := .close 128 0x7164765475b353b2647261727162b35261325471427173615261326176517641327071302130751064a954a885b784b7b28794a6a5964296b4866174716475b352b39573b653753261328261526132617651705186217621632153214290b47021309510321064a9b28794a66174716475b352b35073716375326132768182615261b05153212130321064a9b28794a6b165617475b352b3b673b132613276818261632153219470327071302130321064a9b28794a6617452b37092613276818271826192702130321064a994a661746132768171302130321064a994a6947032702130321064a8709286219270213064a96173b07390738271947032707130
private theorem box27929_11_gram4_checked : box27929_11_gram4.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box27929_11_gram4_run (by decide +kernel)

private theorem box27929_11_gram5_run : box27929_11_gram3_right.bind (run row27929Orientation.signs 0 0x0) = box27929_11_gram3_right :=
  run_from_zero row27929Orientation.signs 0 box27929_11_gram3_right

private def box27929_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram3_right 0 0 3 7 (52894859058627) false).map Grid.toRows)
private def box27929_11_gram5_left : Option (Grid 12) := box27929_11_gram5_leftRows.map Grid.ofRows
private theorem box27929_11_gram5_left_eq : splitChild? row27929Orientation.signs box27929_11_gram3_right 0 0 3 7 (52894859058627) false = box27929_11_gram5_left := by decide +kernel

private def box27929_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram3_right 0 0 3 7 (52894859058627) true).map Grid.toRows)
private def box27929_11_gram5_right : Option (Grid 12) := box27929_11_gram5_rightRows.map Grid.ofRows
private theorem box27929_11_gram5_right_eq : splitChild? row27929Orientation.signs box27929_11_gram3_right 0 0 3 7 (52894859058627) true = box27929_11_gram5_right := by decide +kernel

private def box27929_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram5_left.bind (run row27929Orientation.signs 8 0x54a8a596951075b39573857390735073))).map Grid.toRows)
private def box27929_11_gram6_run0 : Option (Grid 12) := box27929_11_gram6_run0Rows.map Grid.ofRows
private theorem box27929_11_gram6_run0_eq : (box27929_11_gram5_left.bind (run row27929Orientation.signs 8 0x54a8a596951075b39573857390735073)) = box27929_11_gram6_run0 := by decide +kernel

private theorem box27929_11_gram6_run : box27929_11_gram5_left.bind (run row27929Orientation.signs 8 0x54a8a596951075b39573857390735073) = box27929_11_gram6_run0 :=
  box27929_11_gram6_run0_eq

private def box27929_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram6_run0 0 0 0 7 (79186282318376) false).map Grid.toRows)
private def box27929_11_gram6_left : Option (Grid 12) := box27929_11_gram6_leftRows.map Grid.ofRows
private theorem box27929_11_gram6_left_eq : splitChild? row27929Orientation.signs box27929_11_gram6_run0 0 0 0 7 (79186282318376) false = box27929_11_gram6_left := by decide +kernel

private def box27929_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram6_run0 0 0 0 7 (79186282318376) true).map Grid.toRows)
private def box27929_11_gram6_right : Option (Grid 12) := box27929_11_gram6_rightRows.map Grid.ofRows
private theorem box27929_11_gram6_right_eq : splitChild? row27929Orientation.signs box27929_11_gram6_run0 0 0 0 7 (79186282318376) true = box27929_11_gram6_right := by decide +kernel

private def box27929_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram6_left.bind (run row27929Orientation.signs 6 0x548784a585a4547175417130))).map Grid.toRows)
private def box27929_11_gram7_run0 : Option (Grid 12) := box27929_11_gram7_run0Rows.map Grid.ofRows
private theorem box27929_11_gram7_run0_eq : (box27929_11_gram6_left.bind (run row27929Orientation.signs 6 0x548784a585a4547175417130)) = box27929_11_gram7_run0 := by decide +kernel

private theorem box27929_11_gram7_run : box27929_11_gram6_left.bind (run row27929Orientation.signs 6 0x548784a585a4547175417130) = box27929_11_gram7_run0 :=
  box27929_11_gram7_run0_eq

def box27929_11_gram7 : Tree 12 := .close 6 0x548784a585a4547175417130
private theorem box27929_11_gram7_checked : box27929_11_gram7.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box27929_11_gram7_run (by decide +kernel)

private def box27929_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram6_right.bind (run row27929Orientation.signs 11 0x71a5a174a7545471754154a8a78585a4857154717130))).map Grid.toRows)
private def box27929_11_gram8_run0 : Option (Grid 12) := box27929_11_gram8_run0Rows.map Grid.ofRows
private theorem box27929_11_gram8_run0_eq : (box27929_11_gram6_right.bind (run row27929Orientation.signs 11 0x71a5a174a7545471754154a8a78585a4857154717130)) = box27929_11_gram8_run0 := by decide +kernel

private theorem box27929_11_gram8_run : box27929_11_gram6_right.bind (run row27929Orientation.signs 11 0x71a5a174a7545471754154a8a78585a4857154717130) = box27929_11_gram8_run0 :=
  box27929_11_gram8_run0_eq

def box27929_11_gram8 : Tree 12 := .close 11 0x71a5a174a7545471754154a8a78585a4857154717130
private theorem box27929_11_gram8_checked : box27929_11_gram8.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box27929_11_gram8_run (by decide +kernel)

def box27929_11_gram6 : Tree 12 := .split 8 0x54a8a596951075b39573857390735073 0 7 (79186282318376) box27929_11_gram7 box27929_11_gram8
private theorem box27929_11_gram6_checked : box27929_11_gram6.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box27929_11_gram6_run box27929_11_gram6_left_eq box27929_11_gram6_right_eq box27929_11_gram7_checked box27929_11_gram8_checked

private def box27929_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram5_right.bind (run row27929Orientation.signs 32 0x64a994a664a994a6403164a943b794a6b46364a994a664a994a664a99470a041403154a843b7a596a174b4534351951054a843b7a596a78595738571547175b3917390735073b653b387a596978395737130))).map Grid.toRows)
private def box27929_11_gram9_run0 : Option (Grid 12) := box27929_11_gram9_run0Rows.map Grid.ofRows
private theorem box27929_11_gram9_run0_eq : (box27929_11_gram5_right.bind (run row27929Orientation.signs 32 0x64a994a664a994a6403164a943b794a6b46364a994a664a994a664a99470a041403154a843b7a596a174b4534351951054a843b7a596a78595738571547175b3917390735073b653b387a596978395737130)) = box27929_11_gram9_run0 := by decide +kernel

private def box27929_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram9_run0.bind (run row27929Orientation.signs 9 0x64a994a664a994a6403164a943b794a6b463))).map Grid.toRows)
private def box27929_11_gram9_run32 : Option (Grid 12) := box27929_11_gram9_run32Rows.map Grid.ofRows
private theorem box27929_11_gram9_run32_eq : (box27929_11_gram9_run0.bind (run row27929Orientation.signs 9 0x64a994a664a994a6403164a943b794a6b463)) = box27929_11_gram9_run32 := by decide +kernel

private theorem box27929_11_gram9_run : box27929_11_gram5_right.bind (run row27929Orientation.signs 41 0x64a994a664a994a6403164a943b794a6b46364a994a664a994a664a99470a041403154a843b7a596a174b4534351951054a843b7a596a78595738571547175b3917390735073b653b387a596978395737130) = box27929_11_gram9_run32 :=
  run_from_eq row27929Orientation.signs 32 9 0x64a994a664a994a6403164a943b794a6b46364a994a664a994a664a99470a041403154a843b7a596a174b4534351951054a843b7a596a78595738571547175b3917390735073b653b387a596978395737130 box27929_11_gram9_run0_eq (box27929_11_gram9_run32_eq)

private def box27929_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram9_run32 0 0 0 7 (79186282318376) false).map Grid.toRows)
private def box27929_11_gram9_left : Option (Grid 12) := box27929_11_gram9_leftRows.map Grid.ofRows
private theorem box27929_11_gram9_left_eq : splitChild? row27929Orientation.signs box27929_11_gram9_run32 0 0 0 7 (79186282318376) false = box27929_11_gram9_left := by decide +kernel

private def box27929_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram9_run32 0 0 0 7 (79186282318376) true).map Grid.toRows)
private def box27929_11_gram9_right : Option (Grid 12) := box27929_11_gram9_rightRows.map Grid.ofRows
private theorem box27929_11_gram9_right_eq : splitChild? row27929Orientation.signs box27929_11_gram9_run32 0 0 0 7 (79186282318376) true = box27929_11_gram9_right := by decide +kernel

private def box27929_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram9_left.bind (run row27929Orientation.signs 10 0x96a4645354715371435175419470547053707130))).map Grid.toRows)
private def box27929_11_gram10_run0 : Option (Grid 12) := box27929_11_gram10_run0Rows.map Grid.ofRows
private theorem box27929_11_gram10_run0_eq : (box27929_11_gram9_left.bind (run row27929Orientation.signs 10 0x96a4645354715371435175419470547053707130)) = box27929_11_gram10_run0 := by decide +kernel

private theorem box27929_11_gram10_run : box27929_11_gram9_left.bind (run row27929Orientation.signs 10 0x96a4645354715371435175419470547053707130) = box27929_11_gram10_run0 :=
  box27929_11_gram10_run0_eq

def box27929_11_gram10 : Tree 12 := .close 10 0x96a4645354715371435175419470547053707130
private theorem box27929_11_gram10_checked : box27929_11_gram10.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box27929_11_gram10_run (by decide +kernel)

private def box27929_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram9_right.bind (run row27929Orientation.signs 15 0xa087a785a07585a4a084a074a854a7548073857154717541403143707130))).map Grid.toRows)
private def box27929_11_gram11_run0 : Option (Grid 12) := box27929_11_gram11_run0Rows.map Grid.ofRows
private theorem box27929_11_gram11_run0_eq : (box27929_11_gram9_right.bind (run row27929Orientation.signs 15 0xa087a785a07585a4a084a074a854a7548073857154717541403143707130)) = box27929_11_gram11_run0 := by decide +kernel

private theorem box27929_11_gram11_run : box27929_11_gram9_right.bind (run row27929Orientation.signs 15 0xa087a785a07585a4a084a074a854a7548073857154717541403143707130) = box27929_11_gram11_run0 :=
  box27929_11_gram11_run0_eq

def box27929_11_gram11 : Tree 12 := .close 15 0xa087a785a07585a4a084a074a854a7548073857154717541403143707130
private theorem box27929_11_gram11_checked : box27929_11_gram11.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box27929_11_gram11_run (by decide +kernel)

def box27929_11_gram9 : Tree 12 := .split 41 0x64a994a664a994a6403164a943b794a6b46364a994a664a994a664a99470a041403154a843b7a596a174b4534351951054a843b7a596a78595738571547175b3917390735073b653b387a596978395737130 0 7 (79186282318376) box27929_11_gram10 box27929_11_gram11
private theorem box27929_11_gram9_checked : box27929_11_gram9.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box27929_11_gram9_run box27929_11_gram9_left_eq box27929_11_gram9_right_eq box27929_11_gram10_checked box27929_11_gram11_checked

def box27929_11_gram5 : Tree 12 := .split 0 0x0 3 7 (52894859058627) box27929_11_gram6 box27929_11_gram9
private theorem box27929_11_gram5_checked : box27929_11_gram5.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box27929_11_gram5_run box27929_11_gram5_left_eq box27929_11_gram5_right_eq box27929_11_gram6_checked box27929_11_gram9_checked

def box27929_11_gram3 : Tree 12 := .split 9 0x32102190917595109573507375b390737130 0 7 (64377629375588) box27929_11_gram4 box27929_11_gram5
private theorem box27929_11_gram3_checked : box27929_11_gram3.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box27929_11_gram3_run box27929_11_gram3_left_eq box27929_11_gram3_right_eq box27929_11_gram4_checked box27929_11_gram5_checked

private def box27929_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram2_right.bind (run row27929Orientation.signs 10 0x50737032213032102130321075b32130b3873270))).map Grid.toRows)
private def box27929_11_gram12_run0 : Option (Grid 12) := box27929_11_gram12_run0Rows.map Grid.ofRows
private theorem box27929_11_gram12_run0_eq : (box27929_11_gram2_right.bind (run row27929Orientation.signs 10 0x50737032213032102130321075b32130b3873270)) = box27929_11_gram12_run0 := by decide +kernel

private theorem box27929_11_gram12_run : box27929_11_gram2_right.bind (run row27929Orientation.signs 10 0x50737032213032102130321075b32130b3873270) = box27929_11_gram12_run0 :=
  box27929_11_gram12_run0_eq

private def box27929_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram12_run0 0 0 0 7 (66264590869529) false).map Grid.toRows)
private def box27929_11_gram12_left : Option (Grid 12) := box27929_11_gram12_leftRows.map Grid.ofRows
private theorem box27929_11_gram12_left_eq : splitChild? row27929Orientation.signs box27929_11_gram12_run0 0 0 0 7 (66264590869529) false = box27929_11_gram12_left := by decide +kernel

private def box27929_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram12_run0 0 0 0 7 (66264590869529) true).map Grid.toRows)
private def box27929_11_gram12_right : Option (Grid 12) := box27929_11_gram12_rightRows.map Grid.ofRows
private theorem box27929_11_gram12_right_eq : splitChild? row27929Orientation.signs box27929_11_gram12_run0 0 0 0 7 (66264590869529) true = box27929_11_gram12_right := by decide +kernel

private def box27929_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram12_left.bind (run row27929Orientation.signs 8 0xb37575b3537175315370713073203210))).map Grid.toRows)
private def box27929_11_gram13_run0 : Option (Grid 12) := box27929_11_gram13_run0Rows.map Grid.ofRows
private theorem box27929_11_gram13_run0_eq : (box27929_11_gram12_left.bind (run row27929Orientation.signs 8 0xb37575b3537175315370713073203210)) = box27929_11_gram13_run0 := by decide +kernel

private theorem box27929_11_gram13_run : box27929_11_gram12_left.bind (run row27929Orientation.signs 8 0xb37575b3537175315370713073203210) = box27929_11_gram13_run0 :=
  box27929_11_gram13_run0_eq

def box27929_11_gram13 : Tree 12 := .close 8 0xb37575b3537175315370713073203210
private theorem box27929_11_gram13_checked : box27929_11_gram13.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box27929_11_gram13_run (by decide +kernel)

private def box27929_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram12_right.bind (run row27929Orientation.signs 18 0x321053212130321052b3613253212130321021303210765391802130321052b380733270))).map Grid.toRows)
private def box27929_11_gram14_run0 : Option (Grid 12) := box27929_11_gram14_run0Rows.map Grid.ofRows
private theorem box27929_11_gram14_run0_eq : (box27929_11_gram12_right.bind (run row27929Orientation.signs 18 0x321053212130321052b3613253212130321021303210765391802130321052b380733270)) = box27929_11_gram14_run0 := by decide +kernel

private theorem box27929_11_gram14_run : box27929_11_gram12_right.bind (run row27929Orientation.signs 18 0x321053212130321052b3613253212130321021303210765391802130321052b380733270) = box27929_11_gram14_run0 :=
  box27929_11_gram14_run0_eq

private def box27929_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram14_run0 0 0 3 7 (97379342164345) false).map Grid.toRows)
private def box27929_11_gram14_left : Option (Grid 12) := box27929_11_gram14_leftRows.map Grid.ofRows
private theorem box27929_11_gram14_left_eq : splitChild? row27929Orientation.signs box27929_11_gram14_run0 0 0 3 7 (97379342164345) false = box27929_11_gram14_left := by decide +kernel

private def box27929_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram14_run0 0 0 3 7 (97379342164345) true).map Grid.toRows)
private def box27929_11_gram14_right : Option (Grid 12) := box27929_11_gram14_rightRows.map Grid.ofRows
private theorem box27929_11_gram14_right_eq : splitChild? row27929Orientation.signs box27929_11_gram14_run0 0 0 3 7 (97379342164345) true = box27929_11_gram14_right := by decide +kernel

private def box27929_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram14_left.bind (run row27929Orientation.signs 32 0xa054a0815081a541547054a8a59684a5a185a07585a4a1748193857154714051a79095709510851054a885b7a5969175a07575b38193857350737153a062a0815321a79095709510a596a296917575b352b39573b273927390735073a062a2815471532191809510b38775b352b39783b273827390738073607376217130))).map Grid.toRows)
private def box27929_11_gram15_run0 : Option (Grid 12) := box27929_11_gram15_run0Rows.map Grid.ofRows
private theorem box27929_11_gram15_run0_eq : (box27929_11_gram14_left.bind (run row27929Orientation.signs 32 0xa054a0815081a541547054a8a59684a5a185a07585a4a1748193857154714051a79095709510851054a885b7a5969175a07575b38193857350737153a062a0815321a79095709510a596a296917575b352b39573b273927390735073a062a2815471532191809510b38775b352b39783b273827390738073607376217130)) = box27929_11_gram15_run0 := by decide +kernel

private def box27929_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram15_run0.bind (run row27929Orientation.signs 31 0xa054a0815081a541547054a8a59684a5a185a07585a4a1748193857154714051a79095709510851054a885b7a5969175a07575b38193857350737153a062))).map Grid.toRows)
private def box27929_11_gram15_run32 : Option (Grid 12) := box27929_11_gram15_run32Rows.map Grid.ofRows
private theorem box27929_11_gram15_run32_eq : (box27929_11_gram15_run0.bind (run row27929Orientation.signs 31 0xa054a0815081a541547054a8a59684a5a185a07585a4a1748193857154714051a79095709510851054a885b7a5969175a07575b38193857350737153a062)) = box27929_11_gram15_run32 := by decide +kernel

private theorem box27929_11_gram15_run : box27929_11_gram14_left.bind (run row27929Orientation.signs 63 0xa054a0815081a541547054a8a59684a5a185a07585a4a1748193857154714051a79095709510851054a885b7a5969175a07575b38193857350737153a062a0815321a79095709510a596a296917575b352b39573b273927390735073a062a2815471532191809510b38775b352b39783b273827390738073607376217130) = box27929_11_gram15_run32 :=
  run_from_eq row27929Orientation.signs 32 31 0xa054a0815081a541547054a8a59684a5a185a07585a4a1748193857154714051a79095709510851054a885b7a5969175a07575b38193857350737153a062a0815321a79095709510a596a296917575b352b39573b273927390735073a062a2815471532191809510b38775b352b39783b273827390738073607376217130 box27929_11_gram15_run0_eq (box27929_11_gram15_run32_eq)

def box27929_11_gram15 : Tree 12 := .close 63 0xa054a0815081a541547054a8a59684a5a185a07585a4a1748193857154714051a79095709510851054a885b7a5969175a07575b38193857350737153a062a0815321a79095709510a596a296917575b352b39573b273927390735073a062a2815471532191809510b38775b352b39783b273827390738073607376217130
private theorem box27929_11_gram15_checked : box27929_11_gram15.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box27929_11_gram15_run (by decide +kernel)

private def box27929_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram14_right.bind (run row27929Orientation.signs 32 0x52b35293b27395723251523153215370735075302130531032105097957675b352b3b273927376215321957021303297b38775b352b39783b27390736132532132707130))).map Grid.toRows)
private def box27929_11_gram16_run0 : Option (Grid 12) := box27929_11_gram16_run0Rows.map Grid.ofRows
private theorem box27929_11_gram16_run0_eq : (box27929_11_gram14_right.bind (run row27929Orientation.signs 32 0x52b35293b27395723251523153215370735075302130531032105097957675b352b3b273927376215321957021303297b38775b352b39783b27390736132532132707130)) = box27929_11_gram16_run0 := by decide +kernel

private def box27929_11_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram16_run0.bind (run row27929Orientation.signs 2 0x52b35293))).map Grid.toRows)
private def box27929_11_gram16_run32 : Option (Grid 12) := box27929_11_gram16_run32Rows.map Grid.ofRows
private theorem box27929_11_gram16_run32_eq : (box27929_11_gram16_run0.bind (run row27929Orientation.signs 2 0x52b35293)) = box27929_11_gram16_run32 := by decide +kernel

private theorem box27929_11_gram16_run : box27929_11_gram14_right.bind (run row27929Orientation.signs 34 0x52b35293b27395723251523153215370735075302130531032105097957675b352b3b273927376215321957021303297b38775b352b39783b27390736132532132707130) = box27929_11_gram16_run32 :=
  run_from_eq row27929Orientation.signs 32 2 0x52b35293b27395723251523153215370735075302130531032105097957675b352b3b273927376215321957021303297b38775b352b39783b27390736132532132707130 box27929_11_gram16_run0_eq (box27929_11_gram16_run32_eq)

def box27929_11_gram16 : Tree 12 := .close 34 0x52b35293b27395723251523153215370735075302130531032105097957675b352b3b273927376215321957021303297b38775b352b39783b27390736132532132707130
private theorem box27929_11_gram16_checked : box27929_11_gram16.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box27929_11_gram16_run (by decide +kernel)

def box27929_11_gram14 : Tree 12 := .split 18 0x321053212130321052b3613253212130321021303210765391802130321052b380733270 3 7 (97379342164345) box27929_11_gram15 box27929_11_gram16
private theorem box27929_11_gram14_checked : box27929_11_gram14.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box27929_11_gram14_run box27929_11_gram14_left_eq box27929_11_gram14_right_eq box27929_11_gram15_checked box27929_11_gram16_checked

def box27929_11_gram12 : Tree 12 := .split 10 0x50737032213032102130321075b32130b3873270 0 7 (66264590869529) box27929_11_gram13 box27929_11_gram14
private theorem box27929_11_gram12_checked : box27929_11_gram12.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box27929_11_gram12_run box27929_11_gram12_left_eq box27929_11_gram12_right_eq box27929_11_gram13_checked box27929_11_gram14_checked

def box27929_11_gram2 : Tree 12 := .split 6 0x21303210213032102130b072 3 7 (75137100611486) box27929_11_gram3 box27929_11_gram12
private theorem box27929_11_gram2_checked : box27929_11_gram2.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box27929_11_gram2_run box27929_11_gram2_left_eq box27929_11_gram2_right_eq box27929_11_gram3_checked box27929_11_gram12_checked

private theorem box27929_11_gram17_run : box27929_11_gram1_right.bind (run row27929Orientation.signs 0 0x0) = box27929_11_gram1_right :=
  run_from_zero row27929Orientation.signs 0 box27929_11_gram1_right

private def box27929_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram1_right 0 0 3 7 (75137100611486) false).map Grid.toRows)
private def box27929_11_gram17_left : Option (Grid 12) := box27929_11_gram17_leftRows.map Grid.ofRows
private theorem box27929_11_gram17_left_eq : splitChild? row27929Orientation.signs box27929_11_gram1_right 0 0 3 7 (75137100611486) false = box27929_11_gram17_left := by decide +kernel

private def box27929_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram1_right 0 0 3 7 (75137100611486) true).map Grid.toRows)
private def box27929_11_gram17_right : Option (Grid 12) := box27929_11_gram17_rightRows.map Grid.ofRows
private theorem box27929_11_gram17_right_eq : splitChild? row27929Orientation.signs box27929_11_gram1_right 0 0 3 7 (75137100611486) true = box27929_11_gram17_right := by decide +kernel

private def box27929_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram17_left.bind (run row27929Orientation.signs 4 0x91759573213075b3))).map Grid.toRows)
private def box27929_11_gram18_run0 : Option (Grid 12) := box27929_11_gram18_run0Rows.map Grid.ofRows
private theorem box27929_11_gram18_run0_eq : (box27929_11_gram17_left.bind (run row27929Orientation.signs 4 0x91759573213075b3)) = box27929_11_gram18_run0 := by decide +kernel

private theorem box27929_11_gram18_run : box27929_11_gram17_left.bind (run row27929Orientation.signs 4 0x91759573213075b3) = box27929_11_gram18_run0 :=
  box27929_11_gram18_run0_eq

private def box27929_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram18_run0 0 0 0 7 (123612241146742) false).map Grid.toRows)
private def box27929_11_gram18_left : Option (Grid 12) := box27929_11_gram18_leftRows.map Grid.ofRows
private theorem box27929_11_gram18_left_eq : splitChild? row27929Orientation.signs box27929_11_gram18_run0 0 0 0 7 (123612241146742) false = box27929_11_gram18_left := by decide +kernel

private def box27929_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram18_run0 0 0 0 7 (123612241146742) true).map Grid.toRows)
private def box27929_11_gram18_right : Option (Grid 12) := box27929_11_gram18_rightRows.map Grid.ofRows
private theorem box27929_11_gram18_right_eq : splitChild? row27929Orientation.signs box27929_11_gram18_run0 0 0 0 7 (123612241146742) true = box27929_11_gram18_right := by decide +kernel

private def box27929_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram18_left.bind (run row27929Orientation.signs 1 0x7681))).map Grid.toRows)
private def box27929_11_gram19_run0 : Option (Grid 12) := box27929_11_gram19_run0Rows.map Grid.ofRows
private theorem box27929_11_gram19_run0_eq : (box27929_11_gram18_left.bind (run row27929Orientation.signs 1 0x7681)) = box27929_11_gram19_run0 := by decide +kernel

private theorem box27929_11_gram19_run : box27929_11_gram18_left.bind (run row27929Orientation.signs 1 0x7681) = box27929_11_gram19_run0 :=
  box27929_11_gram19_run0_eq

private def box27929_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram19_run0 0 0 3 7 (52894859058627) false).map Grid.toRows)
private def box27929_11_gram19_left : Option (Grid 12) := box27929_11_gram19_leftRows.map Grid.ofRows
private theorem box27929_11_gram19_left_eq : splitChild? row27929Orientation.signs box27929_11_gram19_run0 0 0 3 7 (52894859058627) false = box27929_11_gram19_left := by decide +kernel

private def box27929_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram19_run0 0 0 3 7 (52894859058627) true).map Grid.toRows)
private def box27929_11_gram19_right : Option (Grid 12) := box27929_11_gram19_rightRows.map Grid.ofRows
private theorem box27929_11_gram19_right_eq : splitChild? row27929Orientation.signs box27929_11_gram19_run0 0 0 3 7 (52894859058627) true = box27929_11_gram19_right := by decide +kernel

private def box27929_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram19_left.bind (run row27929Orientation.signs 3 0x9573857375b3))).map Grid.toRows)
private def box27929_11_gram20_run0 : Option (Grid 12) := box27929_11_gram20_run0Rows.map Grid.ofRows
private theorem box27929_11_gram20_run0_eq : (box27929_11_gram19_left.bind (run row27929Orientation.signs 3 0x9573857375b3)) = box27929_11_gram20_run0 := by decide +kernel

private theorem box27929_11_gram20_run : box27929_11_gram19_left.bind (run row27929Orientation.signs 3 0x9573857375b3) = box27929_11_gram20_run0 :=
  box27929_11_gram20_run0_eq

private def box27929_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram20_run0 0 0 0 7 (108803588203953) false).map Grid.toRows)
private def box27929_11_gram20_left : Option (Grid 12) := box27929_11_gram20_leftRows.map Grid.ofRows
private theorem box27929_11_gram20_left_eq : splitChild? row27929Orientation.signs box27929_11_gram20_run0 0 0 0 7 (108803588203953) false = box27929_11_gram20_left := by decide +kernel

private def box27929_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram20_run0 0 0 0 7 (108803588203953) true).map Grid.toRows)
private def box27929_11_gram20_right : Option (Grid 12) := box27929_11_gram20_rightRows.map Grid.ofRows
private theorem box27929_11_gram20_right_eq : splitChild? row27929Orientation.signs box27929_11_gram20_run0 0 0 0 7 (108803588203953) true = box27929_11_gram20_right := by decide +kernel

private def box27929_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram20_left.bind (run row27929Orientation.signs 11 0xa2912190a17454a8a796a59691739073763232707130))).map Grid.toRows)
private def box27929_11_gram21_run0 : Option (Grid 12) := box27929_11_gram21_run0Rows.map Grid.ofRows
private theorem box27929_11_gram21_run0_eq : (box27929_11_gram20_left.bind (run row27929Orientation.signs 11 0xa2912190a17454a8a796a59691739073763232707130)) = box27929_11_gram21_run0 := by decide +kernel

private theorem box27929_11_gram21_run : box27929_11_gram20_left.bind (run row27929Orientation.signs 11 0xa2912190a17454a8a796a59691739073763232707130) = box27929_11_gram21_run0 :=
  box27929_11_gram21_run0_eq

private def box27929_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram21_run0 0 0 3 7 (41773738282197) false).map Grid.toRows)
private def box27929_11_gram21_left : Option (Grid 12) := box27929_11_gram21_leftRows.map Grid.ofRows
private theorem box27929_11_gram21_left_eq : splitChild? row27929Orientation.signs box27929_11_gram21_run0 0 0 3 7 (41773738282197) false = box27929_11_gram21_left := by decide +kernel

private def box27929_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram21_run0 0 0 3 7 (41773738282197) true).map Grid.toRows)
private def box27929_11_gram21_right : Option (Grid 12) := box27929_11_gram21_rightRows.map Grid.ofRows
private theorem box27929_11_gram21_right_eq : splitChild? row27929Orientation.signs box27929_11_gram21_run0 0 0 3 7 (41773738282197) true = box27929_11_gram21_right := by decide +kernel

private def box27929_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram21_left.bind (run row27929Orientation.signs 21 0xa17575a4a174a754a79375a1a5969576a375a175a174a754a793978395737563a3627632547132707130))).map Grid.toRows)
private def box27929_11_gram22_run0 : Option (Grid 12) := box27929_11_gram22_run0Rows.map Grid.ofRows
private theorem box27929_11_gram22_run0_eq : (box27929_11_gram21_left.bind (run row27929Orientation.signs 21 0xa17575a4a174a754a79375a1a5969576a375a175a174a754a793978395737563a3627632547132707130)) = box27929_11_gram22_run0 := by decide +kernel

private theorem box27929_11_gram22_run : box27929_11_gram21_left.bind (run row27929Orientation.signs 21 0xa17575a4a174a754a79375a1a5969576a375a175a174a754a793978395737563a3627632547132707130) = box27929_11_gram22_run0 :=
  box27929_11_gram22_run0_eq

def box27929_11_gram22 : Tree 12 := .close 21 0xa17575a4a174a754a79375a1a5969576a375a175a174a754a793978395737563a3627632547132707130
private theorem box27929_11_gram22_checked : box27929_11_gram22.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram21_left = true :=
  Tree.checkToFrom_close_eq box27929_11_gram22_run (by decide +kernel)

private def box27929_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram21_right.bind (run row27929Orientation.signs 24 0xa76575a4a574a7545471a751754154a8a596a196957661b5a17475b3a7939783b6739573b1739173a362763232707130))).map Grid.toRows)
private def box27929_11_gram23_run0 : Option (Grid 12) := box27929_11_gram23_run0Rows.map Grid.ofRows
private theorem box27929_11_gram23_run0_eq : (box27929_11_gram21_right.bind (run row27929Orientation.signs 24 0xa76575a4a574a7545471a751754154a8a596a196957661b5a17475b3a7939783b6739573b1739173a362763232707130)) = box27929_11_gram23_run0 := by decide +kernel

private theorem box27929_11_gram23_run : box27929_11_gram21_right.bind (run row27929Orientation.signs 24 0xa76575a4a574a7545471a751754154a8a596a196957661b5a17475b3a7939783b6739573b1739173a362763232707130) = box27929_11_gram23_run0 :=
  box27929_11_gram23_run0_eq

def box27929_11_gram23 : Tree 12 := .close 24 0xa76575a4a574a7545471a751754154a8a596a196957661b5a17475b3a7939783b6739573b1739173a362763232707130
private theorem box27929_11_gram23_checked : box27929_11_gram23.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram21_right = true :=
  Tree.checkToFrom_close_eq box27929_11_gram23_run (by decide +kernel)

def box27929_11_gram21 : Tree 12 := .split 11 0xa2912190a17454a8a796a59691739073763232707130 3 7 (41773738282197) box27929_11_gram22 box27929_11_gram23
private theorem box27929_11_gram21_checked : box27929_11_gram21.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram20_left = true :=
  Tree.checkToFrom_split_eq box27929_11_gram21_run box27929_11_gram21_left_eq box27929_11_gram21_right_eq box27929_11_gram22_checked box27929_11_gram23_checked

private def box27929_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram20_right.bind (run row27929Orientation.signs 10 0xa27654a885b7b087a796a5969576756376323270))).map Grid.toRows)
private def box27929_11_gram24_run0 : Option (Grid 12) := box27929_11_gram24_run0Rows.map Grid.ofRows
private theorem box27929_11_gram24_run0_eq : (box27929_11_gram20_right.bind (run row27929Orientation.signs 10 0xa27654a885b7b087a796a5969576756376323270)) = box27929_11_gram24_run0 := by decide +kernel

private theorem box27929_11_gram24_run : box27929_11_gram20_right.bind (run row27929Orientation.signs 10 0xa27654a885b7b087a796a5969576756376323270) = box27929_11_gram24_run0 :=
  box27929_11_gram24_run0_eq

private def box27929_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram24_run0 0 0 3 7 (41773738282197) false).map Grid.toRows)
private def box27929_11_gram24_left : Option (Grid 12) := box27929_11_gram24_leftRows.map Grid.ofRows
private theorem box27929_11_gram24_left_eq : splitChild? row27929Orientation.signs box27929_11_gram24_run0 0 0 3 7 (41773738282197) false = box27929_11_gram24_left := by decide +kernel

private def box27929_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram24_run0 0 0 3 7 (41773738282197) true).map Grid.toRows)
private def box27929_11_gram24_right : Option (Grid 12) := box27929_11_gram24_rightRows.map Grid.ofRows
private theorem box27929_11_gram24_right_eq : splitChild? row27929Orientation.signs box27929_11_gram24_run0 0 0 3 7 (41773738282197) true = box27929_11_gram24_right := by decide +kernel

private def box27929_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram24_left.bind (run row27929Orientation.signs 32 0x61a991a6a19661b5a174a793b67391737632b13232b0219063a961a9b387b087a375a174a75475b3a79397839083b2739173b073907380737563a3627632547132707130))).map Grid.toRows)
private def box27929_11_gram25_run0 : Option (Grid 12) := box27929_11_gram25_run0Rows.map Grid.ofRows
private theorem box27929_11_gram25_run0_eq : (box27929_11_gram24_left.bind (run row27929Orientation.signs 32 0x61a991a6a19661b5a174a793b67391737632b13232b0219063a961a9b387b087a375a174a75475b3a79397839083b2739173b073907380737563a3627632547132707130)) = box27929_11_gram25_run0 := by decide +kernel

private def box27929_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram25_run0.bind (run row27929Orientation.signs 2 0x61a991a6))).map Grid.toRows)
private def box27929_11_gram25_run32 : Option (Grid 12) := box27929_11_gram25_run32Rows.map Grid.ofRows
private theorem box27929_11_gram25_run32_eq : (box27929_11_gram25_run0.bind (run row27929Orientation.signs 2 0x61a991a6)) = box27929_11_gram25_run32 := by decide +kernel

private theorem box27929_11_gram25_run : box27929_11_gram24_left.bind (run row27929Orientation.signs 34 0x61a991a6a19661b5a174a793b67391737632b13232b0219063a961a9b387b087a375a174a75475b3a79397839083b2739173b073907380737563a3627632547132707130) = box27929_11_gram25_run32 :=
  run_from_eq row27929Orientation.signs 32 2 0x61a991a6a19661b5a174a793b67391737632b13232b0219063a961a9b387b087a375a174a75475b3a79397839083b2739173b073907380737563a3627632547132707130 box27929_11_gram25_run0_eq (box27929_11_gram25_run32_eq)

def box27929_11_gram25 : Tree 12 := .close 34 0x61a991a6a19661b5a174a793b67391737632b13232b0219063a961a9b387b087a375a174a75475b3a79397839083b2739173b073907380737563a3627632547132707130
private theorem box27929_11_gram25_checked : box27929_11_gram25.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box27929_11_gram25_run (by decide +kernel)

private def box27929_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram24_right.bind (run row27929Orientation.signs 18 0xa175a174a75475b375637632547163973297b387a796a596957697839573763232707130))).map Grid.toRows)
private def box27929_11_gram26_run0 : Option (Grid 12) := box27929_11_gram26_run0Rows.map Grid.ofRows
private theorem box27929_11_gram26_run0_eq : (box27929_11_gram24_right.bind (run row27929Orientation.signs 18 0xa175a174a75475b375637632547163973297b387a796a596957697839573763232707130)) = box27929_11_gram26_run0 := by decide +kernel

private theorem box27929_11_gram26_run : box27929_11_gram24_right.bind (run row27929Orientation.signs 18 0xa175a174a75475b375637632547163973297b387a796a596957697839573763232707130) = box27929_11_gram26_run0 :=
  box27929_11_gram26_run0_eq

def box27929_11_gram26 : Tree 12 := .close 18 0xa175a174a75475b375637632547163973297b387a796a596957697839573763232707130
private theorem box27929_11_gram26_checked : box27929_11_gram26.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box27929_11_gram26_run (by decide +kernel)

def box27929_11_gram24 : Tree 12 := .split 10 0xa27654a885b7b087a796a5969576756376323270 3 7 (41773738282197) box27929_11_gram25 box27929_11_gram26
private theorem box27929_11_gram24_checked : box27929_11_gram24.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box27929_11_gram24_run box27929_11_gram24_left_eq box27929_11_gram24_right_eq box27929_11_gram25_checked box27929_11_gram26_checked

def box27929_11_gram20 : Tree 12 := .split 3 0x9573857375b3 0 7 (108803588203953) box27929_11_gram21 box27929_11_gram24
private theorem box27929_11_gram20_checked : box27929_11_gram20.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram19_left = true :=
  Tree.checkToFrom_split_eq box27929_11_gram20_run box27929_11_gram20_left_eq box27929_11_gram20_right_eq box27929_11_gram21_checked box27929_11_gram24_checked

private def box27929_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram19_right.bind (run row27929Orientation.signs 6 0x75b395739073b38775b39783))).map Grid.toRows)
private def box27929_11_gram27_run0 : Option (Grid 12) := box27929_11_gram27_run0Rows.map Grid.ofRows
private theorem box27929_11_gram27_run0_eq : (box27929_11_gram19_right.bind (run row27929Orientation.signs 6 0x75b395739073b38775b39783)) = box27929_11_gram27_run0 := by decide +kernel

private theorem box27929_11_gram27_run : box27929_11_gram19_right.bind (run row27929Orientation.signs 6 0x75b395739073b38775b39783) = box27929_11_gram27_run0 :=
  box27929_11_gram27_run0_eq

private def box27929_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram27_run0 0 0 0 7 (108803588203953) false).map Grid.toRows)
private def box27929_11_gram27_left : Option (Grid 12) := box27929_11_gram27_leftRows.map Grid.ofRows
private theorem box27929_11_gram27_left_eq : splitChild? row27929Orientation.signs box27929_11_gram27_run0 0 0 0 7 (108803588203953) false = box27929_11_gram27_left := by decide +kernel

private def box27929_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram27_run0 0 0 0 7 (108803588203953) true).map Grid.toRows)
private def box27929_11_gram27_right : Option (Grid 12) := box27929_11_gram27_rightRows.map Grid.ofRows
private theorem box27929_11_gram27_right_eq : splitChild? row27929Orientation.signs box27929_11_gram27_run0 0 0 0 7 (108803588203953) true = box27929_11_gram27_right := by decide +kernel

private def box27929_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram27_left.bind (run row27929Orientation.signs 12 0x71a5a174a75454a8a796a596957676328571547132707130))).map Grid.toRows)
private def box27929_11_gram28_run0 : Option (Grid 12) := box27929_11_gram28_run0Rows.map Grid.ofRows
private theorem box27929_11_gram28_run0_eq : (box27929_11_gram27_left.bind (run row27929Orientation.signs 12 0x71a5a174a75454a8a796a596957676328571547132707130)) = box27929_11_gram28_run0 := by decide +kernel

private theorem box27929_11_gram28_run : box27929_11_gram27_left.bind (run row27929Orientation.signs 12 0x71a5a174a75454a8a796a596957676328571547132707130) = box27929_11_gram28_run0 :=
  box27929_11_gram28_run0_eq

def box27929_11_gram28 : Tree 12 := .close 12 0x71a5a174a75454a8a796a596957676328571547132707130
private theorem box27929_11_gram28_checked : box27929_11_gram28.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box27929_11_gram28_run (by decide +kernel)

private def box27929_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram27_right.bind (run row27929Orientation.signs 18 0x71a5a174a754753254a83297a796a5965296957695739273763285715471327071309720))).map Grid.toRows)
private def box27929_11_gram29_run0 : Option (Grid 12) := box27929_11_gram29_run0Rows.map Grid.ofRows
private theorem box27929_11_gram29_run0_eq : (box27929_11_gram27_right.bind (run row27929Orientation.signs 18 0x71a5a174a754753254a83297a796a5965296957695739273763285715471327071309720)) = box27929_11_gram29_run0 := by decide +kernel

private theorem box27929_11_gram29_run : box27929_11_gram27_right.bind (run row27929Orientation.signs 18 0x71a5a174a754753254a83297a796a5965296957695739273763285715471327071309720) = box27929_11_gram29_run0 :=
  box27929_11_gram29_run0_eq

def box27929_11_gram29 : Tree 12 := .close 18 0x71a5a174a754753254a83297a796a5965296957695739273763285715471327071309720
private theorem box27929_11_gram29_checked : box27929_11_gram29.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box27929_11_gram29_run (by decide +kernel)

def box27929_11_gram27 : Tree 12 := .split 6 0x75b395739073b38775b39783 0 7 (108803588203953) box27929_11_gram28 box27929_11_gram29
private theorem box27929_11_gram27_checked : box27929_11_gram27.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box27929_11_gram27_run box27929_11_gram27_left_eq box27929_11_gram27_right_eq box27929_11_gram28_checked box27929_11_gram29_checked

def box27929_11_gram19 : Tree 12 := .split 1 0x7681 3 7 (52894859058627) box27929_11_gram20 box27929_11_gram27
private theorem box27929_11_gram19_checked : box27929_11_gram19.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box27929_11_gram19_run box27929_11_gram19_left_eq box27929_11_gram19_right_eq box27929_11_gram20_checked box27929_11_gram27_checked

private def box27929_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram18_right.bind (run row27929Orientation.signs 1 0x7190))).map Grid.toRows)
private def box27929_11_gram30_run0 : Option (Grid 12) := box27929_11_gram30_run0Rows.map Grid.ofRows
private theorem box27929_11_gram30_run0_eq : (box27929_11_gram18_right.bind (run row27929Orientation.signs 1 0x7190)) = box27929_11_gram30_run0 := by decide +kernel

private theorem box27929_11_gram30_run : box27929_11_gram18_right.bind (run row27929Orientation.signs 1 0x7190) = box27929_11_gram30_run0 :=
  box27929_11_gram30_run0_eq

private def box27929_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram30_run0 0 0 3 7 (52894859058627) false).map Grid.toRows)
private def box27929_11_gram30_left : Option (Grid 12) := box27929_11_gram30_leftRows.map Grid.ofRows
private theorem box27929_11_gram30_left_eq : splitChild? row27929Orientation.signs box27929_11_gram30_run0 0 0 3 7 (52894859058627) false = box27929_11_gram30_left := by decide +kernel

private def box27929_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram30_run0 0 0 3 7 (52894859058627) true).map Grid.toRows)
private def box27929_11_gram30_right : Option (Grid 12) := box27929_11_gram30_rightRows.map Grid.ofRows
private theorem box27929_11_gram30_right_eq : splitChild? row27929Orientation.signs box27929_11_gram30_run0 0 0 3 7 (52894859058627) true = box27929_11_gram30_right := by decide +kernel

private def box27929_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram30_left.bind (run row27929Orientation.signs 4 0x2190b27391733270))).map Grid.toRows)
private def box27929_11_gram31_run0 : Option (Grid 12) := box27929_11_gram31_run0Rows.map Grid.ofRows
private theorem box27929_11_gram31_run0_eq : (box27929_11_gram30_left.bind (run row27929Orientation.signs 4 0x2190b27391733270)) = box27929_11_gram31_run0 := by decide +kernel

private theorem box27929_11_gram31_run : box27929_11_gram30_left.bind (run row27929Orientation.signs 4 0x2190b27391733270) = box27929_11_gram31_run0 :=
  box27929_11_gram31_run0_eq

private def box27929_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram31_run0 0 0 0 7 (138420894089531) false).map Grid.toRows)
private def box27929_11_gram31_left : Option (Grid 12) := box27929_11_gram31_leftRows.map Grid.ofRows
private theorem box27929_11_gram31_left_eq : splitChild? row27929Orientation.signs box27929_11_gram31_run0 0 0 0 7 (138420894089531) false = box27929_11_gram31_left := by decide +kernel

private def box27929_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram31_run0 0 0 0 7 (138420894089531) true).map Grid.toRows)
private def box27929_11_gram31_right : Option (Grid 12) := box27929_11_gram31_rightRows.map Grid.ofRows
private theorem box27929_11_gram31_right_eq : splitChild? row27929Orientation.signs box27929_11_gram31_run0 0 0 0 7 (138420894089531) true = box27929_11_gram31_right := by decide +kernel

private def box27929_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram31_left.bind (run row27929Orientation.signs 11 0xb398b273917397b8b932b398b932b273927032707130))).map Grid.toRows)
private def box27929_11_gram32_run0 : Option (Grid 12) := box27929_11_gram32_run0Rows.map Grid.ofRows
private theorem box27929_11_gram32_run0_eq : (box27929_11_gram31_left.bind (run row27929Orientation.signs 11 0xb398b273917397b8b932b398b932b273927032707130)) = box27929_11_gram32_run0 := by decide +kernel

private theorem box27929_11_gram32_run : box27929_11_gram31_left.bind (run row27929Orientation.signs 11 0xb398b273917397b8b932b398b932b273927032707130) = box27929_11_gram32_run0 :=
  box27929_11_gram32_run0_eq

private def box27929_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram32_run0 0 0 3 7 (41773738282197) false).map Grid.toRows)
private def box27929_11_gram32_left : Option (Grid 12) := box27929_11_gram32_leftRows.map Grid.ofRows
private theorem box27929_11_gram32_left_eq : splitChild? row27929Orientation.signs box27929_11_gram32_run0 0 0 3 7 (41773738282197) false = box27929_11_gram32_left := by decide +kernel

private def box27929_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram32_run0 0 0 3 7 (41773738282197) true).map Grid.toRows)
private def box27929_11_gram32_right : Option (Grid 12) := box27929_11_gram32_rightRows.map Grid.ofRows
private theorem box27929_11_gram32_right_eq : splitChild? row27929Orientation.signs box27929_11_gram32_run0 0 0 3 7 (41773738282197) true = box27929_11_gram32_right := by decide +kernel

private def box27929_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram32_left.bind (run row27929Orientation.signs 22 0xa196917661b571a4a174b673b17371636371b387a796a19661b5b6739173617397327632b132219032707130))).map Grid.toRows)
private def box27929_11_gram33_run0 : Option (Grid 12) := box27929_11_gram33_run0Rows.map Grid.ofRows
private theorem box27929_11_gram33_run0_eq : (box27929_11_gram32_left.bind (run row27929Orientation.signs 22 0xa196917661b571a4a174b673b17371636371b387a796a19661b5b6739173617397327632b132219032707130)) = box27929_11_gram33_run0 := by decide +kernel

private theorem box27929_11_gram33_run : box27929_11_gram32_left.bind (run row27929Orientation.signs 22 0xa196917661b571a4a174b673b17371636371b387a796a19661b5b6739173617397327632b132219032707130) = box27929_11_gram33_run0 :=
  box27929_11_gram33_run0_eq

def box27929_11_gram33 : Tree 12 := .close 22 0xa196917661b571a4a174b673b17371636371b387a796a19661b5b6739173617397327632b132219032707130
private theorem box27929_11_gram33_checked : box27929_11_gram33.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box27929_11_gram33_run (by decide +kernel)

private def box27929_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram32_right.bind (run row27929Orientation.signs 20 0xa17471637632637163973297a796a196917661b59783b6739173617397327632b132219032707130))).map Grid.toRows)
private def box27929_11_gram34_run0 : Option (Grid 12) := box27929_11_gram34_run0Rows.map Grid.ofRows
private theorem box27929_11_gram34_run0_eq : (box27929_11_gram32_right.bind (run row27929Orientation.signs 20 0xa17471637632637163973297a796a196917661b59783b6739173617397327632b132219032707130)) = box27929_11_gram34_run0 := by decide +kernel

private theorem box27929_11_gram34_run : box27929_11_gram32_right.bind (run row27929Orientation.signs 20 0xa17471637632637163973297a796a196917661b59783b6739173617397327632b132219032707130) = box27929_11_gram34_run0 :=
  box27929_11_gram34_run0_eq

def box27929_11_gram34 : Tree 12 := .close 20 0xa17471637632637163973297a796a196917661b59783b6739173617397327632b132219032707130
private theorem box27929_11_gram34_checked : box27929_11_gram34.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box27929_11_gram34_run (by decide +kernel)

def box27929_11_gram32 : Tree 12 := .split 11 0xb398b273917397b8b932b398b932b273927032707130 3 7 (41773738282197) box27929_11_gram33 box27929_11_gram34
private theorem box27929_11_gram32_checked : box27929_11_gram32.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram31_left = true :=
  Tree.checkToFrom_split_eq box27929_11_gram32_run box27929_11_gram32_left_eq box27929_11_gram32_right_eq box27929_11_gram33_checked box27929_11_gram34_checked

private def box27929_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram31_right.bind (run row27929Orientation.signs 12 0x10636072769163717190913061b5b67390727632b1323270))).map Grid.toRows)
private def box27929_11_gram35_run0 : Option (Grid 12) := box27929_11_gram35_run0Rows.map Grid.ofRows
private theorem box27929_11_gram35_run0_eq : (box27929_11_gram31_right.bind (run row27929Orientation.signs 12 0x10636072769163717190913061b5b67390727632b1323270)) = box27929_11_gram35_run0 := by decide +kernel

private theorem box27929_11_gram35_run : box27929_11_gram31_right.bind (run row27929Orientation.signs 12 0x10636072769163717190913061b5b67390727632b1323270) = box27929_11_gram35_run0 :=
  box27929_11_gram35_run0_eq

def box27929_11_gram35 : Tree 12 := .close 12 0x10636072769163717190913061b5b67390727632b1323270
private theorem box27929_11_gram35_checked : box27929_11_gram35.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box27929_11_gram35_run (by decide +kernel)

def box27929_11_gram31 : Tree 12 := .split 4 0x2190b27391733270 0 7 (138420894089531) box27929_11_gram32 box27929_11_gram35
private theorem box27929_11_gram31_checked : box27929_11_gram31.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram30_left = true :=
  Tree.checkToFrom_split_eq box27929_11_gram31_run box27929_11_gram31_left_eq box27929_11_gram31_right_eq box27929_11_gram32_checked box27929_11_gram35_checked

private def box27929_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram30_right.bind (run row27929Orientation.signs 7 0x9083807370929072978390838073))).map Grid.toRows)
private def box27929_11_gram36_run0 : Option (Grid 12) := box27929_11_gram36_run0Rows.map Grid.ofRows
private theorem box27929_11_gram36_run0_eq : (box27929_11_gram30_right.bind (run row27929Orientation.signs 7 0x9083807370929072978390838073)) = box27929_11_gram36_run0 := by decide +kernel

private theorem box27929_11_gram36_run : box27929_11_gram30_right.bind (run row27929Orientation.signs 7 0x9083807370929072978390838073) = box27929_11_gram36_run0 :=
  box27929_11_gram36_run0_eq

def box27929_11_gram36 : Tree 12 := .close 7 0x9083807370929072978390838073
private theorem box27929_11_gram36_checked : box27929_11_gram36.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram30_right = true :=
  Tree.checkToFrom_close_eq box27929_11_gram36_run (by decide +kernel)

def box27929_11_gram30 : Tree 12 := .split 1 0x7190 3 7 (52894859058627) box27929_11_gram31 box27929_11_gram36
private theorem box27929_11_gram30_checked : box27929_11_gram30.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram18_right = true :=
  Tree.checkToFrom_split_eq box27929_11_gram30_run box27929_11_gram30_left_eq box27929_11_gram30_right_eq box27929_11_gram31_checked box27929_11_gram36_checked

def box27929_11_gram18 : Tree 12 := .split 4 0x91759573213075b3 0 7 (123612241146742) box27929_11_gram19 box27929_11_gram30
private theorem box27929_11_gram18_checked : box27929_11_gram18.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram17_left = true :=
  Tree.checkToFrom_split_eq box27929_11_gram18_run box27929_11_gram18_left_eq box27929_11_gram18_right_eq box27929_11_gram19_checked box27929_11_gram30_checked

private def box27929_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram17_right.bind (run row27929Orientation.signs 2 0xb3879783))).map Grid.toRows)
private def box27929_11_gram37_run0 : Option (Grid 12) := box27929_11_gram37_run0Rows.map Grid.ofRows
private theorem box27929_11_gram37_run0_eq : (box27929_11_gram17_right.bind (run row27929Orientation.signs 2 0xb3879783)) = box27929_11_gram37_run0 := by decide +kernel

private theorem box27929_11_gram37_run : box27929_11_gram17_right.bind (run row27929Orientation.signs 2 0xb3879783) = box27929_11_gram37_run0 :=
  box27929_11_gram37_run0_eq

private def box27929_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram37_run0 0 0 0 7 (116758621027125) false).map Grid.toRows)
private def box27929_11_gram37_left : Option (Grid 12) := box27929_11_gram37_leftRows.map Grid.ofRows
private theorem box27929_11_gram37_left_eq : splitChild? row27929Orientation.signs box27929_11_gram37_run0 0 0 0 7 (116758621027125) false = box27929_11_gram37_left := by decide +kernel

private def box27929_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram37_run0 0 0 0 7 (116758621027125) true).map Grid.toRows)
private def box27929_11_gram37_right : Option (Grid 12) := box27929_11_gram37_rightRows.map Grid.ofRows
private theorem box27929_11_gram37_right_eq : splitChild? row27929Orientation.signs box27929_11_gram37_run0 0 0 0 7 (116758621027125) true = box27929_11_gram37_right := by decide +kernel

private theorem box27929_11_gram38_run : box27929_11_gram37_left.bind (run row27929Orientation.signs 0 0x0) = box27929_11_gram37_left :=
  run_from_zero row27929Orientation.signs 0 box27929_11_gram37_left

private def box27929_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram37_left 0 0 3 7 (97379342164345) false).map Grid.toRows)
private def box27929_11_gram38_left : Option (Grid 12) := box27929_11_gram38_leftRows.map Grid.ofRows
private theorem box27929_11_gram38_left_eq : splitChild? row27929Orientation.signs box27929_11_gram37_left 0 0 3 7 (97379342164345) false = box27929_11_gram38_left := by decide +kernel

private def box27929_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram37_left 0 0 3 7 (97379342164345) true).map Grid.toRows)
private def box27929_11_gram38_right : Option (Grid 12) := box27929_11_gram38_rightRows.map Grid.ofRows
private theorem box27929_11_gram38_right_eq : splitChild? row27929Orientation.signs box27929_11_gram37_left 0 0 3 7 (97379342164345) true = box27929_11_gram38_right := by decide +kernel

private def box27929_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram38_left.bind (run row27929Orientation.signs 32 0x71a5a174a75475b354715321713054a885b7a796a596957675b352b395738573b273709276215321927021303297b387617575b352b39783b273617390737632768132707130))).map Grid.toRows)
private def box27929_11_gram39_run0 : Option (Grid 12) := box27929_11_gram39_run0Rows.map Grid.ofRows
private theorem box27929_11_gram39_run0_eq : (box27929_11_gram38_left.bind (run row27929Orientation.signs 32 0x71a5a174a75475b354715321713054a885b7a796a596957675b352b395738573b273709276215321927021303297b387617575b352b39783b273617390737632768132707130)) = box27929_11_gram39_run0 := by decide +kernel

private def box27929_11_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram39_run0.bind (run row27929Orientation.signs 3 0x71a5a174a754))).map Grid.toRows)
private def box27929_11_gram39_run32 : Option (Grid 12) := box27929_11_gram39_run32Rows.map Grid.ofRows
private theorem box27929_11_gram39_run32_eq : (box27929_11_gram39_run0.bind (run row27929Orientation.signs 3 0x71a5a174a754)) = box27929_11_gram39_run32 := by decide +kernel

private theorem box27929_11_gram39_run : box27929_11_gram38_left.bind (run row27929Orientation.signs 35 0x71a5a174a75475b354715321713054a885b7a796a596957675b352b395738573b273709276215321927021303297b387617575b352b39783b273617390737632768132707130) = box27929_11_gram39_run32 :=
  run_from_eq row27929Orientation.signs 32 3 0x71a5a174a75475b354715321713054a885b7a796a596957675b352b395738573b273709276215321927021303297b387617575b352b39783b273617390737632768132707130 box27929_11_gram39_run0_eq (box27929_11_gram39_run32_eq)

def box27929_11_gram39 : Tree 12 := .close 35 0x71a5a174a75475b354715321713054a885b7a796a596957675b352b395738573b273709276215321927021303297b387617575b352b39783b273617390737632768132707130
private theorem box27929_11_gram39_checked : box27929_11_gram39.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram38_left = true :=
  Tree.checkToFrom_close_eq box27929_11_gram39_run (by decide +kernel)

private def box27929_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram38_right.bind (run row27929Orientation.signs 32 0x209660b59283b67390735073b65370926092762182909270827071302130321063976097b087617575b380939073807370929072762121303297978361739073765332707130))).map Grid.toRows)
private def box27929_11_gram40_run0 : Option (Grid 12) := box27929_11_gram40_run0Rows.map Grid.ofRows
private theorem box27929_11_gram40_run0_eq : (box27929_11_gram38_right.bind (run row27929Orientation.signs 32 0x209660b59283b67390735073b65370926092762182909270827071302130321063976097b087617575b380939073807370929072762121303297978361739073765332707130)) = box27929_11_gram40_run0 := by decide +kernel

private def box27929_11_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram40_run0.bind (run row27929Orientation.signs 3 0x209660b59283))).map Grid.toRows)
private def box27929_11_gram40_run32 : Option (Grid 12) := box27929_11_gram40_run32Rows.map Grid.ofRows
private theorem box27929_11_gram40_run32_eq : (box27929_11_gram40_run0.bind (run row27929Orientation.signs 3 0x209660b59283)) = box27929_11_gram40_run32 := by decide +kernel

private theorem box27929_11_gram40_run : box27929_11_gram38_right.bind (run row27929Orientation.signs 35 0x209660b59283b67390735073b65370926092762182909270827071302130321063976097b087617575b380939073807370929072762121303297978361739073765332707130) = box27929_11_gram40_run32 :=
  run_from_eq row27929Orientation.signs 32 3 0x209660b59283b67390735073b65370926092762182909270827071302130321063976097b087617575b380939073807370929072762121303297978361739073765332707130 box27929_11_gram40_run0_eq (box27929_11_gram40_run32_eq)

def box27929_11_gram40 : Tree 12 := .close 35 0x209660b59283b67390735073b65370926092762182909270827071302130321063976097b087617575b380939073807370929072762121303297978361739073765332707130
private theorem box27929_11_gram40_checked : box27929_11_gram40.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram38_right = true :=
  Tree.checkToFrom_close_eq box27929_11_gram40_run (by decide +kernel)

def box27929_11_gram38 : Tree 12 := .split 0 0x0 3 7 (97379342164345) box27929_11_gram39 box27929_11_gram40
private theorem box27929_11_gram38_checked : box27929_11_gram38.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram37_left = true :=
  Tree.checkToFrom_split_eq box27929_11_gram38_run box27929_11_gram38_left_eq box27929_11_gram38_right_eq box27929_11_gram39_checked box27929_11_gram40_checked

private def box27929_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram37_right.bind (run row27929Orientation.signs 8 0x80938073709273909730907370929072))).map Grid.toRows)
private def box27929_11_gram41_run0 : Option (Grid 12) := box27929_11_gram41_run0Rows.map Grid.ofRows
private theorem box27929_11_gram41_run0_eq : (box27929_11_gram37_right.bind (run row27929Orientation.signs 8 0x80938073709273909730907370929072)) = box27929_11_gram41_run0 := by decide +kernel

private theorem box27929_11_gram41_run : box27929_11_gram37_right.bind (run row27929Orientation.signs 8 0x80938073709273909730907370929072) = box27929_11_gram41_run0 :=
  box27929_11_gram41_run0_eq

def box27929_11_gram41 : Tree 12 := .close 8 0x80938073709273909730907370929072
private theorem box27929_11_gram41_checked : box27929_11_gram41.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram37_right = true :=
  Tree.checkToFrom_close_eq box27929_11_gram41_run (by decide +kernel)

def box27929_11_gram37 : Tree 12 := .split 2 0xb3879783 0 7 (116758621027125) box27929_11_gram38 box27929_11_gram41
private theorem box27929_11_gram37_checked : box27929_11_gram37.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box27929_11_gram37_run box27929_11_gram37_left_eq box27929_11_gram37_right_eq box27929_11_gram38_checked box27929_11_gram41_checked

def box27929_11_gram17 : Tree 12 := .split 0 0x0 3 7 (75137100611486) box27929_11_gram18 box27929_11_gram37
private theorem box27929_11_gram17_checked : box27929_11_gram17.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box27929_11_gram17_run box27929_11_gram17_left_eq box27929_11_gram17_right_eq box27929_11_gram18_checked box27929_11_gram37_checked

def box27929_11_gram1 : Tree 12 := .split 0 0x0 0 7 (93994935261165) box27929_11_gram2 box27929_11_gram17
theorem box27929_11_gram1_checked : box27929_11_gram1.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27929_11_gram1_run box27929_11_gram1_left_eq box27929_11_gram1_right_eq box27929_11_gram2_checked box27929_11_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
