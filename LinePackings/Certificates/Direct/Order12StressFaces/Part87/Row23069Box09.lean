module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23069 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23069_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23069Pattern row23069Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box23069_9_start : Option (Grid 12) := box23069_9_startRows.map Grid.ofRows
private theorem box23069_9_start_eq : (some (angleStart row23069Pattern row23069Cuts (208590549928640, 208959985835573))) = box23069_9_start := by decide +kernel

private def box23069_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_start.bind (run row23069Orientation.signs 11 0x2153a9602130321095b742a6a064b273a2738273a073))).map Grid.toRows)
private def box23069_9_gram0_run0 : Option (Grid 12) := box23069_9_gram0_run0Rows.map Grid.ofRows
private theorem box23069_9_gram0_run0_eq : (box23069_9_start.bind (run row23069Orientation.signs 11 0x2153a9602130321095b742a6a064b273a2738273a073)) = box23069_9_gram0_run0 := by decide +kernel

private theorem box23069_9_gram0_run : box23069_9_start.bind (run row23069Orientation.signs 11 0x2153a9602130321095b742a6a064b273a2738273a073) = box23069_9_gram0_run0 :=
  box23069_9_gram0_run0_eq

private def box23069_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram0_run0 0 0 8 9 (115808682528918) false).map Grid.toRows)
private def box23069_9_gram0_left : Option (Grid 12) := box23069_9_gram0_leftRows.map Grid.ofRows
private theorem box23069_9_gram0_left_eq : splitChild? row23069Orientation.signs box23069_9_gram0_run0 0 0 8 9 (115808682528918) false = box23069_9_gram0_left := by decide +kernel

private def box23069_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram0_run0 0 0 8 9 (115808682528918) true).map Grid.toRows)
private def box23069_9_gram0_right : Option (Grid 12) := box23069_9_gram0_rightRows.map Grid.ofRows
private theorem box23069_9_gram0_right_eq : splitChild? row23069Orientation.signs box23069_9_gram0_run0 0 0 8 9 (115808682528918) true = box23069_9_gram0_right := by decide +kernel

private def box23069_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram0_left.bind (run row23069Orientation.signs 18 0x213032102153703221303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box23069_9_gram1_run0 : Option (Grid 12) := box23069_9_gram1_run0Rows.map Grid.ofRows
private theorem box23069_9_gram1_run0_eq : (box23069_9_gram0_left.bind (run row23069Orientation.signs 18 0x213032102153703221303210215321303210215321303210215321303210215321303210)) = box23069_9_gram1_run0 := by decide +kernel

private theorem box23069_9_gram1_run : box23069_9_gram0_left.bind (run row23069Orientation.signs 18 0x213032102153703221303210215321303210215321303210215321303210215321303210) = box23069_9_gram1_run0 :=
  box23069_9_gram1_run0_eq

private def box23069_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram1_run0 0 0 9 10 (98319708643846) false).map Grid.toRows)
private def box23069_9_gram1_left : Option (Grid 12) := box23069_9_gram1_leftRows.map Grid.ofRows
private theorem box23069_9_gram1_left_eq : splitChild? row23069Orientation.signs box23069_9_gram1_run0 0 0 9 10 (98319708643846) false = box23069_9_gram1_left := by decide +kernel

private def box23069_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram1_run0 0 0 9 10 (98319708643846) true).map Grid.toRows)
private def box23069_9_gram1_right : Option (Grid 12) := box23069_9_gram1_rightRows.map Grid.ofRows
private theorem box23069_9_gram1_right_eq : splitChild? row23069Orientation.signs box23069_9_gram1_run0 0 0 9 10 (98319708643846) true = box23069_9_gram1_right := by decide +kernel

private def box23069_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram1_left.bind (run row23069Orientation.signs 3 0x7120709474a9))).map Grid.toRows)
private def box23069_9_gram2_run0 : Option (Grid 12) := box23069_9_gram2_run0Rows.map Grid.ofRows
private theorem box23069_9_gram2_run0_eq : (box23069_9_gram1_left.bind (run row23069Orientation.signs 3 0x7120709474a9)) = box23069_9_gram2_run0 := by decide +kernel

private theorem box23069_9_gram2_run : box23069_9_gram1_left.bind (run row23069Orientation.signs 3 0x7120709474a9) = box23069_9_gram2_run0 :=
  box23069_9_gram2_run0_eq

private def box23069_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram2_run0 0 0 8 9 (73746222335493) false).map Grid.toRows)
private def box23069_9_gram2_left : Option (Grid 12) := box23069_9_gram2_leftRows.map Grid.ofRows
private theorem box23069_9_gram2_left_eq : splitChild? row23069Orientation.signs box23069_9_gram2_run0 0 0 8 9 (73746222335493) false = box23069_9_gram2_left := by decide +kernel

private def box23069_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram2_run0 0 0 8 9 (73746222335493) true).map Grid.toRows)
private def box23069_9_gram2_right : Option (Grid 12) := box23069_9_gram2_rightRows.map Grid.ofRows
private theorem box23069_9_gram2_right_eq : splitChild? row23069Orientation.signs box23069_9_gram2_run0 0 0 8 9 (73746222335493) true = box23069_9_gram2_right := by decide +kernel

private def box23069_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram2_left.bind (run row23069Orientation.signs 10 0x3271213071203210217321535371719491849183))).map Grid.toRows)
private def box23069_9_gram3_run0 : Option (Grid 12) := box23069_9_gram3_run0Rows.map Grid.ofRows
private theorem box23069_9_gram3_run0_eq : (box23069_9_gram2_left.bind (run row23069Orientation.signs 10 0x3271213071203210217321535371719491849183)) = box23069_9_gram3_run0 := by decide +kernel

private theorem box23069_9_gram3_run : box23069_9_gram2_left.bind (run row23069Orientation.signs 10 0x3271213071203210217321535371719491849183) = box23069_9_gram3_run0 :=
  box23069_9_gram3_run0_eq

def box23069_9_gram3 : Tree 12 := .close 10 0x3271213071203210217321535371719491849183
private theorem box23069_9_gram3_checked : box23069_9_gram3.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box23069_9_gram3_run (by decide +kernel)

private theorem box23069_9_gram4_run : box23069_9_gram2_right.bind (run row23069Orientation.signs 0 0x0) = box23069_9_gram2_right :=
  run_from_zero row23069Orientation.signs 0 box23069_9_gram2_right

private def box23069_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram2_right 0 0 9 10 (63001000373087) false).map Grid.toRows)
private def box23069_9_gram4_left : Option (Grid 12) := box23069_9_gram4_leftRows.map Grid.ofRows
private theorem box23069_9_gram4_left_eq : splitChild? row23069Orientation.signs box23069_9_gram2_right 0 0 9 10 (63001000373087) false = box23069_9_gram4_left := by decide +kernel

private def box23069_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram2_right 0 0 9 10 (63001000373087) true).map Grid.toRows)
private def box23069_9_gram4_right : Option (Grid 12) := box23069_9_gram4_rightRows.map Grid.ofRows
private theorem box23069_9_gram4_right_eq : splitChild? row23069Orientation.signs box23069_9_gram2_right 0 0 9 10 (63001000373087) true = box23069_9_gram4_right := by decide +kernel

private def box23069_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram4_left.bind (run row23069Orientation.signs 1 0xa794))).map Grid.toRows)
private def box23069_9_gram5_run0 : Option (Grid 12) := box23069_9_gram5_run0Rows.map Grid.ofRows
private theorem box23069_9_gram5_run0_eq : (box23069_9_gram4_left.bind (run row23069Orientation.signs 1 0xa794)) = box23069_9_gram5_run0 := by decide +kernel

private theorem box23069_9_gram5_run : box23069_9_gram4_left.bind (run row23069Orientation.signs 1 0xa794) = box23069_9_gram5_run0 :=
  box23069_9_gram5_run0_eq

def box23069_9_gram5 : Tree 12 := .close 1 0xa794
private theorem box23069_9_gram5_checked : box23069_9_gram5.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box23069_9_gram5_run (by decide +kernel)

private def box23069_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram4_right.bind (run row23069Orientation.signs 3 0x7120709474a9))).map Grid.toRows)
private def box23069_9_gram6_run0 : Option (Grid 12) := box23069_9_gram6_run0Rows.map Grid.ofRows
private theorem box23069_9_gram6_run0_eq : (box23069_9_gram4_right.bind (run row23069Orientation.signs 3 0x7120709474a9)) = box23069_9_gram6_run0 := by decide +kernel

private theorem box23069_9_gram6_run : box23069_9_gram4_right.bind (run row23069Orientation.signs 3 0x7120709474a9) = box23069_9_gram6_run0 :=
  box23069_9_gram6_run0_eq

private def box23069_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram6_run0 0 0 8 9 (94777452432205) false).map Grid.toRows)
private def box23069_9_gram6_left : Option (Grid 12) := box23069_9_gram6_leftRows.map Grid.ofRows
private theorem box23069_9_gram6_left_eq : splitChild? row23069Orientation.signs box23069_9_gram6_run0 0 0 8 9 (94777452432205) false = box23069_9_gram6_left := by decide +kernel

private def box23069_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram6_run0 0 0 8 9 (94777452432205) true).map Grid.toRows)
private def box23069_9_gram6_right : Option (Grid 12) := box23069_9_gram6_rightRows.map Grid.ofRows
private theorem box23069_9_gram6_right_eq : splitChild? row23069Orientation.signs box23069_9_gram6_run0 0 0 8 9 (94777452432205) true = box23069_9_gram6_right := by decide +kernel

private def box23069_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram6_left.bind (run row23069Orientation.signs 28 0x7321213032107194917491732173713273212130321021737132213032102173213032102173713232102173712032102173719491849183))).map Grid.toRows)
private def box23069_9_gram7_run0 : Option (Grid 12) := box23069_9_gram7_run0Rows.map Grid.ofRows
private theorem box23069_9_gram7_run0_eq : (box23069_9_gram6_left.bind (run row23069Orientation.signs 28 0x7321213032107194917491732173713273212130321021737132213032102173213032102173713232102173712032102173719491849183)) = box23069_9_gram7_run0 := by decide +kernel

private theorem box23069_9_gram7_run : box23069_9_gram6_left.bind (run row23069Orientation.signs 28 0x7321213032107194917491732173713273212130321021737132213032102173213032102173713232102173712032102173719491849183) = box23069_9_gram7_run0 :=
  box23069_9_gram7_run0_eq

def box23069_9_gram7 : Tree 12 := .close 28 0x7321213032107194917491732173713273212130321021737132213032102173213032102173713232102173712032102173719491849183
private theorem box23069_9_gram7_checked : box23069_9_gram7.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box23069_9_gram7_run (by decide +kernel)

private def box23069_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram6_right.bind (run row23069Orientation.signs 1 0x9583))).map Grid.toRows)
private def box23069_9_gram8_run0 : Option (Grid 12) := box23069_9_gram8_run0Rows.map Grid.ofRows
private theorem box23069_9_gram8_run0_eq : (box23069_9_gram6_right.bind (run row23069Orientation.signs 1 0x9583)) = box23069_9_gram8_run0 := by decide +kernel

private theorem box23069_9_gram8_run : box23069_9_gram6_right.bind (run row23069Orientation.signs 1 0x9583) = box23069_9_gram8_run0 :=
  box23069_9_gram8_run0_eq

private def box23069_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram8_run0 0 0 9 10 (80660354508466) false).map Grid.toRows)
private def box23069_9_gram8_left : Option (Grid 12) := box23069_9_gram8_leftRows.map Grid.ofRows
private theorem box23069_9_gram8_left_eq : splitChild? row23069Orientation.signs box23069_9_gram8_run0 0 0 9 10 (80660354508466) false = box23069_9_gram8_left := by decide +kernel

private def box23069_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram8_run0 0 0 9 10 (80660354508466) true).map Grid.toRows)
private def box23069_9_gram8_right : Option (Grid 12) := box23069_9_gram8_rightRows.map Grid.ofRows
private theorem box23069_9_gram8_right_eq : splitChild? row23069Orientation.signs box23069_9_gram8_run0 0 0 9 10 (80660354508466) true = box23069_9_gram8_right := by decide +kernel

private def box23069_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram8_left.bind (run row23069Orientation.signs 2 0x74a9b9a8))).map Grid.toRows)
private def box23069_9_gram9_run0 : Option (Grid 12) := box23069_9_gram9_run0Rows.map Grid.ofRows
private theorem box23069_9_gram9_run0_eq : (box23069_9_gram8_left.bind (run row23069Orientation.signs 2 0x74a9b9a8)) = box23069_9_gram9_run0 := by decide +kernel

private theorem box23069_9_gram9_run : box23069_9_gram8_left.bind (run row23069Orientation.signs 2 0x74a9b9a8) = box23069_9_gram9_run0 :=
  box23069_9_gram9_run0_eq

private def box23069_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram9_run0 0 0 8 9 (105293067480561) false).map Grid.toRows)
private def box23069_9_gram9_left : Option (Grid 12) := box23069_9_gram9_leftRows.map Grid.ofRows
private theorem box23069_9_gram9_left_eq : splitChild? row23069Orientation.signs box23069_9_gram9_run0 0 0 8 9 (105293067480561) false = box23069_9_gram9_left := by decide +kernel

private def box23069_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram9_run0 0 0 8 9 (105293067480561) true).map Grid.toRows)
private def box23069_9_gram9_right : Option (Grid 12) := box23069_9_gram9_rightRows.map Grid.ofRows
private theorem box23069_9_gram9_right_eq : splitChild? row23069Orientation.signs box23069_9_gram9_run0 0 0 8 9 (105293067480561) true = box23069_9_gram9_right := by decide +kernel

private def box23069_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram9_left.bind (run row23069Orientation.signs 30 0x7042429792a692a4a274703242312130321042a77094a2732173713240312130321043a943a7719491a3217373a9a398a3b8b398a194719491849183))).map Grid.toRows)
private def box23069_9_gram10_run0 : Option (Grid 12) := box23069_9_gram10_run0Rows.map Grid.ofRows
private theorem box23069_9_gram10_run0_eq : (box23069_9_gram9_left.bind (run row23069Orientation.signs 30 0x7042429792a692a4a274703242312130321042a77094a2732173713240312130321043a943a7719491a3217373a9a398a3b8b398a194719491849183)) = box23069_9_gram10_run0 := by decide +kernel

private theorem box23069_9_gram10_run : box23069_9_gram9_left.bind (run row23069Orientation.signs 30 0x7042429792a692a4a274703242312130321042a77094a2732173713240312130321043a943a7719491a3217373a9a398a3b8b398a194719491849183) = box23069_9_gram10_run0 :=
  box23069_9_gram10_run0_eq

def box23069_9_gram10 : Tree 12 := .close 30 0x7042429792a692a4a274703242312130321042a77094a2732173713240312130321043a943a7719491a3217373a9a398a3b8b398a194719491849183
private theorem box23069_9_gram10_checked : box23069_9_gram10.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box23069_9_gram10_run (by decide +kernel)

private def box23069_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram9_right.bind (run row23069Orientation.signs 5 0x65b2b253b398b9a89583))).map Grid.toRows)
private def box23069_9_gram11_run0 : Option (Grid 12) := box23069_9_gram11_run0Rows.map Grid.ofRows
private theorem box23069_9_gram11_run0_eq : (box23069_9_gram9_right.bind (run row23069Orientation.signs 5 0x65b2b253b398b9a89583)) = box23069_9_gram11_run0 := by decide +kernel

private theorem box23069_9_gram11_run : box23069_9_gram9_right.bind (run row23069Orientation.signs 5 0x65b2b253b398b9a89583) = box23069_9_gram11_run0 :=
  box23069_9_gram11_run0_eq

private def box23069_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram11_run0 0 0 9 10 (71830677440776) false).map Grid.toRows)
private def box23069_9_gram11_left : Option (Grid 12) := box23069_9_gram11_leftRows.map Grid.ofRows
private theorem box23069_9_gram11_left_eq : splitChild? row23069Orientation.signs box23069_9_gram11_run0 0 0 9 10 (71830677440776) false = box23069_9_gram11_left := by decide +kernel

private def box23069_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram11_run0 0 0 9 10 (71830677440776) true).map Grid.toRows)
private def box23069_9_gram11_right : Option (Grid 12) := box23069_9_gram11_rightRows.map Grid.ofRows
private theorem box23069_9_gram11_right_eq : splitChild? row23069Orientation.signs box23069_9_gram11_run0 0 0 9 10 (71830677440776) true = box23069_9_gram11_right := by decide +kernel

private def box23069_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram11_left.bind (run row23069Orientation.signs 2 0xa79474a9))).map Grid.toRows)
private def box23069_9_gram12_run0 : Option (Grid 12) := box23069_9_gram12_run0Rows.map Grid.ofRows
private theorem box23069_9_gram12_run0_eq : (box23069_9_gram11_left.bind (run row23069Orientation.signs 2 0xa79474a9)) = box23069_9_gram12_run0 := by decide +kernel

private theorem box23069_9_gram12_run : box23069_9_gram11_left.bind (run row23069Orientation.signs 2 0xa79474a9) = box23069_9_gram12_run0 :=
  box23069_9_gram12_run0_eq

def box23069_9_gram12 : Tree 12 := .close 2 0xa79474a9
private theorem box23069_9_gram12_checked : box23069_9_gram12.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box23069_9_gram12_run (by decide +kernel)

private def box23069_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram11_right.bind (run row23069Orientation.signs 32 0x43a9a3984287a385709421848264a5b38253403185ba84ba43a9a597b4874287a38543858264a5b395838253548185ba87a995a7a597548742878795a3858264a5b39583825385ba84baa597b48742878795a3858264958385baa597958385baa597958385baa597958385baa597958385ba95a7a597756282b96597a5b3a573b25376a9a3b8b398429795b676a487a986a9b4a974a964a9b9a892a7))).map Grid.toRows)
private def box23069_9_gram13_run0 : Option (Grid 12) := box23069_9_gram13_run0Rows.map Grid.ofRows
private theorem box23069_9_gram13_run0_eq : (box23069_9_gram11_right.bind (run row23069Orientation.signs 32 0x43a9a3984287a385709421848264a5b38253403185ba84ba43a9a597b4874287a38543858264a5b395838253548185ba87a995a7a597548742878795a3858264a5b39583825385ba84baa597b48742878795a3858264958385baa597958385baa597958385baa597958385baa597958385ba95a7a597756282b96597a5b3a573b25376a9a3b8b398429795b676a487a986a9b4a974a964a9b9a892a7)) = box23069_9_gram13_run0 := by decide +kernel

private def box23069_9_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram13_run0.bind (run row23069Orientation.signs 32 0x43a9a3984287a385709421848264a5b38253403185ba84ba43a9a597b4874287a38543858264a5b395838253548185ba87a995a7a597548742878795a3858264a5b39583825385ba84baa597b48742878795a3858264958385baa597))).map Grid.toRows)
private def box23069_9_gram13_run32 : Option (Grid 12) := box23069_9_gram13_run32Rows.map Grid.ofRows
private theorem box23069_9_gram13_run32_eq : (box23069_9_gram13_run0.bind (run row23069Orientation.signs 32 0x43a9a3984287a385709421848264a5b38253403185ba84ba43a9a597b4874287a38543858264a5b395838253548185ba87a995a7a597548742878795a3858264a5b39583825385ba84baa597b48742878795a3858264958385baa597)) = box23069_9_gram13_run32 := by decide +kernel

private def box23069_9_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram13_run32.bind (run row23069Orientation.signs 14 0x43a9a3984287a385709421848264a5b38253403185ba84ba43a9a597))).map Grid.toRows)
private def box23069_9_gram13_run64 : Option (Grid 12) := box23069_9_gram13_run64Rows.map Grid.ofRows
private theorem box23069_9_gram13_run64_eq : (box23069_9_gram13_run32.bind (run row23069Orientation.signs 14 0x43a9a3984287a385709421848264a5b38253403185ba84ba43a9a597)) = box23069_9_gram13_run64 := by decide +kernel

private theorem box23069_9_gram13_run : box23069_9_gram11_right.bind (run row23069Orientation.signs 78 0x43a9a3984287a385709421848264a5b38253403185ba84ba43a9a597b4874287a38543858264a5b395838253548185ba87a995a7a597548742878795a3858264a5b39583825385ba84baa597b48742878795a3858264958385baa597958385baa597958385baa597958385baa597958385ba95a7a597756282b96597a5b3a573b25376a9a3b8b398429795b676a487a986a9b4a974a964a9b9a892a7) = box23069_9_gram13_run64 :=
  run_from_eq row23069Orientation.signs 32 46 0x43a9a3984287a385709421848264a5b38253403185ba84ba43a9a597b4874287a38543858264a5b395838253548185ba87a995a7a597548742878795a3858264a5b39583825385ba84baa597b48742878795a3858264958385baa597958385baa597958385baa597958385baa597958385ba95a7a597756282b96597a5b3a573b25376a9a3b8b398429795b676a487a986a9b4a974a964a9b9a892a7 box23069_9_gram13_run0_eq (run_from_eq row23069Orientation.signs 32 14 0x43a9a3984287a385709421848264a5b38253403185ba84ba43a9a597b4874287a38543858264a5b395838253548185ba87a995a7a597548742878795a3858264a5b39583825385ba84baa597b48742878795a3858264958385baa597 box23069_9_gram13_run32_eq (box23069_9_gram13_run64_eq))

private def box23069_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram13_run64 0 0 8 9 (110550875004739) false).map Grid.toRows)
private def box23069_9_gram13_left : Option (Grid 12) := box23069_9_gram13_leftRows.map Grid.ofRows
private theorem box23069_9_gram13_left_eq : splitChild? row23069Orientation.signs box23069_9_gram13_run64 0 0 8 9 (110550875004739) false = box23069_9_gram13_left := by decide +kernel

private def box23069_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram13_run64 0 0 8 9 (110550875004739) true).map Grid.toRows)
private def box23069_9_gram13_right : Option (Grid 12) := box23069_9_gram13_rightRows.map Grid.ofRows
private theorem box23069_9_gram13_right_eq : splitChild? row23069Orientation.signs box23069_9_gram13_run64 0 0 8 9 (110550875004739) true = box23069_9_gram13_right := by decide +kernel

private def box23069_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram13_left.bind (run row23069Orientation.signs 12 0x706464726072407274627642704270324231403121303210))).map Grid.toRows)
private def box23069_9_gram14_run0 : Option (Grid 12) := box23069_9_gram14_run0Rows.map Grid.ofRows
private theorem box23069_9_gram14_run0_eq : (box23069_9_gram13_left.bind (run row23069Orientation.signs 12 0x706464726072407274627642704270324231403121303210)) = box23069_9_gram14_run0 := by decide +kernel

private theorem box23069_9_gram14_run : box23069_9_gram13_left.bind (run row23069Orientation.signs 12 0x706464726072407274627642704270324231403121303210) = box23069_9_gram14_run0 :=
  box23069_9_gram14_run0_eq

def box23069_9_gram14 : Tree 12 := .close 12 0x706464726072407274627642704270324231403121303210
private theorem box23069_9_gram14_checked : box23069_9_gram14.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box23069_9_gram14_run (by decide +kernel)

private def box23069_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram13_right.bind (run row23069Orientation.signs 12 0x706464726072407274627642704270324231403121303210))).map Grid.toRows)
private def box23069_9_gram15_run0 : Option (Grid 12) := box23069_9_gram15_run0Rows.map Grid.ofRows
private theorem box23069_9_gram15_run0_eq : (box23069_9_gram13_right.bind (run row23069Orientation.signs 12 0x706464726072407274627642704270324231403121303210)) = box23069_9_gram15_run0 := by decide +kernel

private theorem box23069_9_gram15_run : box23069_9_gram13_right.bind (run row23069Orientation.signs 12 0x706464726072407274627642704270324231403121303210) = box23069_9_gram15_run0 :=
  box23069_9_gram15_run0_eq

def box23069_9_gram15 : Tree 12 := .close 12 0x706464726072407274627642704270324231403121303210
private theorem box23069_9_gram15_checked : box23069_9_gram15.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box23069_9_gram15_run (by decide +kernel)

def box23069_9_gram13 : Tree 12 := .split 78 0x43a9a3984287a385709421848264a5b38253403185ba84ba43a9a597b4874287a38543858264a5b395838253548185ba87a995a7a597548742878795a3858264a5b39583825385ba84baa597b48742878795a3858264958385baa597958385baa597958385baa597958385baa597958385ba95a7a597756282b96597a5b3a573b25376a9a3b8b398429795b676a487a986a9b4a974a964a9b9a892a7 8 9 (110550875004739) box23069_9_gram14 box23069_9_gram15
private theorem box23069_9_gram13_checked : box23069_9_gram13.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box23069_9_gram13_run box23069_9_gram13_left_eq box23069_9_gram13_right_eq box23069_9_gram14_checked box23069_9_gram15_checked

def box23069_9_gram11 : Tree 12 := .split 5 0x65b2b253b398b9a89583 9 10 (71830677440776) box23069_9_gram12 box23069_9_gram13
private theorem box23069_9_gram11_checked : box23069_9_gram11.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram9_right = true :=
  Tree.checkToFrom_split_eq box23069_9_gram11_run box23069_9_gram11_left_eq box23069_9_gram11_right_eq box23069_9_gram12_checked box23069_9_gram13_checked

def box23069_9_gram9 : Tree 12 := .split 2 0x74a9b9a8 8 9 (105293067480561) box23069_9_gram10 box23069_9_gram11
private theorem box23069_9_gram9_checked : box23069_9_gram9.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box23069_9_gram9_run box23069_9_gram9_left_eq box23069_9_gram9_right_eq box23069_9_gram10_checked box23069_9_gram11_checked

private def box23069_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram8_right.bind (run row23069Orientation.signs 4 0x7632b9a892a792a6))).map Grid.toRows)
private def box23069_9_gram16_run0 : Option (Grid 12) := box23069_9_gram16_run0Rows.map Grid.ofRows
private theorem box23069_9_gram16_run0_eq : (box23069_9_gram8_right.bind (run row23069Orientation.signs 4 0x7632b9a892a792a6)) = box23069_9_gram16_run0 := by decide +kernel

private theorem box23069_9_gram16_run : box23069_9_gram8_right.bind (run row23069Orientation.signs 4 0x7632b9a892a792a6) = box23069_9_gram16_run0 :=
  box23069_9_gram16_run0_eq

private def box23069_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram16_run0 0 0 8 9 (105293067480561) false).map Grid.toRows)
private def box23069_9_gram16_left : Option (Grid 12) := box23069_9_gram16_leftRows.map Grid.ofRows
private theorem box23069_9_gram16_left_eq : splitChild? row23069Orientation.signs box23069_9_gram16_run0 0 0 8 9 (105293067480561) false = box23069_9_gram16_left := by decide +kernel

private def box23069_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram16_run0 0 0 8 9 (105293067480561) true).map Grid.toRows)
private def box23069_9_gram16_right : Option (Grid 12) := box23069_9_gram16_rightRows.map Grid.ofRows
private theorem box23069_9_gram16_right_eq : splitChild? row23069Orientation.signs box23069_9_gram16_run0 0 0 8 9 (105293067480561) true = box23069_9_gram16_right := by decide +kernel

private def box23069_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram16_left.bind (run row23069Orientation.signs 9 0x4281825365b282b9b253b398b9a891849183))).map Grid.toRows)
private def box23069_9_gram17_run0 : Option (Grid 12) := box23069_9_gram17_run0Rows.map Grid.ofRows
private theorem box23069_9_gram17_run0_eq : (box23069_9_gram16_left.bind (run row23069Orientation.signs 9 0x4281825365b282b9b253b398b9a891849183)) = box23069_9_gram17_run0 := by decide +kernel

private theorem box23069_9_gram17_run : box23069_9_gram16_left.bind (run row23069Orientation.signs 9 0x4281825365b282b9b253b398b9a891849183) = box23069_9_gram17_run0 :=
  box23069_9_gram17_run0_eq

private def box23069_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram17_run0 0 0 9 10 (89490031576156) false).map Grid.toRows)
private def box23069_9_gram17_left : Option (Grid 12) := box23069_9_gram17_leftRows.map Grid.ofRows
private theorem box23069_9_gram17_left_eq : splitChild? row23069Orientation.signs box23069_9_gram17_run0 0 0 9 10 (89490031576156) false = box23069_9_gram17_left := by decide +kernel

private def box23069_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram17_run0 0 0 9 10 (89490031576156) true).map Grid.toRows)
private def box23069_9_gram17_right : Option (Grid 12) := box23069_9_gram17_rightRows.map Grid.ofRows
private theorem box23069_9_gram17_right_eq : splitChild? row23069Orientation.signs box23069_9_gram17_run0 0 0 9 10 (89490031576156) true = box23069_9_gram17_right := by decide +kernel

private def box23069_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram17_left.bind (run row23069Orientation.signs 20 0x70424231703140312130321073a943a9a39843a72173712073a9a3b8b39842977194709474a9b9a8))).map Grid.toRows)
private def box23069_9_gram18_run0 : Option (Grid 12) := box23069_9_gram18_run0Rows.map Grid.ofRows
private theorem box23069_9_gram18_run0_eq : (box23069_9_gram17_left.bind (run row23069Orientation.signs 20 0x70424231703140312130321073a943a9a39843a72173712073a9a3b8b39842977194709474a9b9a8)) = box23069_9_gram18_run0 := by decide +kernel

private theorem box23069_9_gram18_run : box23069_9_gram17_left.bind (run row23069Orientation.signs 20 0x70424231703140312130321073a943a9a39843a72173712073a9a3b8b39842977194709474a9b9a8) = box23069_9_gram18_run0 :=
  box23069_9_gram18_run0_eq

def box23069_9_gram18 : Tree 12 := .close 20 0x70424231703140312130321073a943a9a39843a72173712073a9a3b8b39842977194709474a9b9a8
private theorem box23069_9_gram18_checked : box23069_9_gram18.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box23069_9_gram18_run (by decide +kernel)

private def box23069_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram17_right.bind (run row23069Orientation.signs 32 0xa1b8b1a8b1758175a1947194918481939143438275624281824143212130321084ba76a94297b487218782968795719495627562764087a986a976a9b4a974a964a943a9b9a892a792a6))).map Grid.toRows)
private def box23069_9_gram19_run0 : Option (Grid 12) := box23069_9_gram19_run0Rows.map Grid.ofRows
private theorem box23069_9_gram19_run0_eq : (box23069_9_gram17_right.bind (run row23069Orientation.signs 32 0xa1b8b1a8b1758175a1947194918481939143438275624281824143212130321084ba76a94297b487218782968795719495627562764087a986a976a9b4a974a964a943a9b9a892a792a6)) = box23069_9_gram19_run0 := by decide +kernel

private def box23069_9_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram19_run0.bind (run row23069Orientation.signs 5 0xa1b8b1a8b1758175a194))).map Grid.toRows)
private def box23069_9_gram19_run32 : Option (Grid 12) := box23069_9_gram19_run32Rows.map Grid.ofRows
private theorem box23069_9_gram19_run32_eq : (box23069_9_gram19_run0.bind (run row23069Orientation.signs 5 0xa1b8b1a8b1758175a194)) = box23069_9_gram19_run32 := by decide +kernel

private theorem box23069_9_gram19_run : box23069_9_gram17_right.bind (run row23069Orientation.signs 37 0xa1b8b1a8b1758175a1947194918481939143438275624281824143212130321084ba76a94297b487218782968795719495627562764087a986a976a9b4a974a964a943a9b9a892a792a6) = box23069_9_gram19_run32 :=
  run_from_eq row23069Orientation.signs 32 5 0xa1b8b1a8b1758175a1947194918481939143438275624281824143212130321084ba76a94297b487218782968795719495627562764087a986a976a9b4a974a964a943a9b9a892a792a6 box23069_9_gram19_run0_eq (box23069_9_gram19_run32_eq)

def box23069_9_gram19 : Tree 12 := .close 37 0xa1b8b1a8b1758175a1947194918481939143438275624281824143212130321084ba76a94297b487218782968795719495627562764087a986a976a9b4a974a964a943a9b9a892a792a6
private theorem box23069_9_gram19_checked : box23069_9_gram19.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box23069_9_gram19_run (by decide +kernel)

def box23069_9_gram17 : Tree 12 := .split 9 0x4281825365b282b9b253b398b9a891849183 9 10 (89490031576156) box23069_9_gram18 box23069_9_gram19
private theorem box23069_9_gram17_checked : box23069_9_gram17.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box23069_9_gram17_run box23069_9_gram17_left_eq box23069_9_gram17_right_eq box23069_9_gram18_checked box23069_9_gram19_checked

private def box23069_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram16_right.bind (run row23069Orientation.signs 19 0x95a7a5b3a385a5b3a59765b29562b25365b282b9b398b487b25387a9b9a8a598b398a3989583))).map Grid.toRows)
private def box23069_9_gram20_run0 : Option (Grid 12) := box23069_9_gram20_run0Rows.map Grid.ofRows
private theorem box23069_9_gram20_run0_eq : (box23069_9_gram16_right.bind (run row23069Orientation.signs 19 0x95a7a5b3a385a5b3a59765b29562b25365b282b9b398b487b25387a9b9a8a598b398a3989583)) = box23069_9_gram20_run0 := by decide +kernel

private theorem box23069_9_gram20_run : box23069_9_gram16_right.bind (run row23069Orientation.signs 19 0x95a7a5b3a385a5b3a59765b29562b25365b282b9b398b487b25387a9b9a8a598b398a3989583) = box23069_9_gram20_run0 :=
  box23069_9_gram20_run0_eq

private def box23069_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram20_run0 0 0 9 10 (89490031576156) false).map Grid.toRows)
private def box23069_9_gram20_left : Option (Grid 12) := box23069_9_gram20_leftRows.map Grid.ofRows
private theorem box23069_9_gram20_left_eq : splitChild? row23069Orientation.signs box23069_9_gram20_run0 0 0 9 10 (89490031576156) false = box23069_9_gram20_left := by decide +kernel

private def box23069_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram20_run0 0 0 9 10 (89490031576156) true).map Grid.toRows)
private def box23069_9_gram20_right : Option (Grid 12) := box23069_9_gram20_rightRows.map Grid.ofRows
private theorem box23069_9_gram20_right_eq : splitChild? row23069Orientation.signs box23069_9_gram20_run0 0 0 9 10 (89490031576156) true = box23069_9_gram20_right := by decide +kernel

private def box23069_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram20_left.bind (run row23069Orientation.signs 9 0xa8b5859385ba95a7a597756276a9763263a9))).map Grid.toRows)
private def box23069_9_gram21_run0 : Option (Grid 12) := box23069_9_gram21_run0Rows.map Grid.ofRows
private theorem box23069_9_gram21_run0_eq : (box23069_9_gram20_left.bind (run row23069Orientation.signs 9 0xa8b5859385ba95a7a597756276a9763263a9)) = box23069_9_gram21_run0 := by decide +kernel

private theorem box23069_9_gram21_run : box23069_9_gram20_left.bind (run row23069Orientation.signs 9 0xa8b5859385ba95a7a597756276a9763263a9) = box23069_9_gram21_run0 :=
  box23069_9_gram21_run0_eq

def box23069_9_gram21 : Tree 12 := .close 9 0xa8b5859385ba95a7a597756276a9763263a9
private theorem box23069_9_gram21_checked : box23069_9_gram21.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box23069_9_gram21_run (by decide +kernel)

private def box23069_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram20_right.bind (run row23069Orientation.signs 25 0xb2a882a7a29792b6b275827575848754825375625481764085ba84ba54baa5b9b7a987a976a9b4a974a964a9b9a895a7a597))).map Grid.toRows)
private def box23069_9_gram22_run0 : Option (Grid 12) := box23069_9_gram22_run0Rows.map Grid.ofRows
private theorem box23069_9_gram22_run0_eq : (box23069_9_gram20_right.bind (run row23069Orientation.signs 25 0xb2a882a7a29792b6b275827575848754825375625481764085ba84ba54baa5b9b7a987a976a9b4a974a964a9b9a895a7a597)) = box23069_9_gram22_run0 := by decide +kernel

private theorem box23069_9_gram22_run : box23069_9_gram20_right.bind (run row23069Orientation.signs 25 0xb2a882a7a29792b6b275827575848754825375625481764085ba84ba54baa5b9b7a987a976a9b4a974a964a9b9a895a7a597) = box23069_9_gram22_run0 :=
  box23069_9_gram22_run0_eq

def box23069_9_gram22 : Tree 12 := .close 25 0xb2a882a7a29792b6b275827575848754825375625481764085ba84ba54baa5b9b7a987a976a9b4a974a964a9b9a895a7a597
private theorem box23069_9_gram22_checked : box23069_9_gram22.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram20_right = true :=
  Tree.checkToFrom_close_eq box23069_9_gram22_run (by decide +kernel)

def box23069_9_gram20 : Tree 12 := .split 19 0x95a7a5b3a385a5b3a59765b29562b25365b282b9b398b487b25387a9b9a8a598b398a3989583 9 10 (89490031576156) box23069_9_gram21 box23069_9_gram22
private theorem box23069_9_gram20_checked : box23069_9_gram20.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box23069_9_gram20_run box23069_9_gram20_left_eq box23069_9_gram20_right_eq box23069_9_gram21_checked box23069_9_gram22_checked

def box23069_9_gram16 : Tree 12 := .split 4 0x7632b9a892a792a6 8 9 (105293067480561) box23069_9_gram17 box23069_9_gram20
private theorem box23069_9_gram16_checked : box23069_9_gram16.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box23069_9_gram16_run box23069_9_gram16_left_eq box23069_9_gram16_right_eq box23069_9_gram17_checked box23069_9_gram20_checked

def box23069_9_gram8 : Tree 12 := .split 1 0x9583 9 10 (80660354508466) box23069_9_gram9 box23069_9_gram16
private theorem box23069_9_gram8_checked : box23069_9_gram8.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box23069_9_gram8_run box23069_9_gram8_left_eq box23069_9_gram8_right_eq box23069_9_gram9_checked box23069_9_gram16_checked

def box23069_9_gram6 : Tree 12 := .split 3 0x7120709474a9 8 9 (94777452432205) box23069_9_gram7 box23069_9_gram8
private theorem box23069_9_gram6_checked : box23069_9_gram6.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box23069_9_gram6_run box23069_9_gram6_left_eq box23069_9_gram6_right_eq box23069_9_gram7_checked box23069_9_gram8_checked

def box23069_9_gram4 : Tree 12 := .split 0 0x0 9 10 (63001000373087) box23069_9_gram5 box23069_9_gram6
private theorem box23069_9_gram4_checked : box23069_9_gram4.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box23069_9_gram4_run box23069_9_gram4_left_eq box23069_9_gram4_right_eq box23069_9_gram5_checked box23069_9_gram6_checked

def box23069_9_gram2 : Tree 12 := .split 3 0x7120709474a9 8 9 (73746222335493) box23069_9_gram3 box23069_9_gram4
private theorem box23069_9_gram2_checked : box23069_9_gram2.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box23069_9_gram2_run box23069_9_gram2_left_eq box23069_9_gram2_right_eq box23069_9_gram3_checked box23069_9_gram4_checked

private def box23069_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram1_right.bind (run row23069Orientation.signs 32 0x21baa1b8b1a8a29792b6b1a581a5a194a5b3a2b3b9a3b2a3b253914343a2a532a13243212130321043a9a3b8b3a821848253428182a0a960a32082b9b3a9a3b8b3a8a297429792a6a094b9a3a273b253a690a32074a9b3a9b3a892a790a7a29792a6a385a573a27370a2a372a072a960a320a29792a6a094))).map Grid.toRows)
private def box23069_9_gram23_run0 : Option (Grid 12) := box23069_9_gram23_run0Rows.map Grid.ofRows
private theorem box23069_9_gram23_run0_eq : (box23069_9_gram1_right.bind (run row23069Orientation.signs 32 0x21baa1b8b1a8a29792b6b1a581a5a194a5b3a2b3b9a3b2a3b253914343a2a532a13243212130321043a9a3b8b3a821848253428182a0a960a32082b9b3a9a3b8b3a8a297429792a6a094b9a3a273b253a690a32074a9b3a9b3a892a790a7a29792a6a385a573a27370a2a372a072a960a320a29792a6a094)) = box23069_9_gram23_run0 := by decide +kernel

private def box23069_9_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram23_run0.bind (run row23069Orientation.signs 28 0x21baa1b8b1a8a29792b6b1a581a5a194a5b3a2b3b9a3b2a3b253914343a2a532a13243212130321043a9a3b8b3a821848253428182a0a960))).map Grid.toRows)
private def box23069_9_gram23_run32 : Option (Grid 12) := box23069_9_gram23_run32Rows.map Grid.ofRows
private theorem box23069_9_gram23_run32_eq : (box23069_9_gram23_run0.bind (run row23069Orientation.signs 28 0x21baa1b8b1a8a29792b6b1a581a5a194a5b3a2b3b9a3b2a3b253914343a2a532a13243212130321043a9a3b8b3a821848253428182a0a960)) = box23069_9_gram23_run32 := by decide +kernel

private theorem box23069_9_gram23_run : box23069_9_gram1_right.bind (run row23069Orientation.signs 60 0x21baa1b8b1a8a29792b6b1a581a5a194a5b3a2b3b9a3b2a3b253914343a2a532a13243212130321043a9a3b8b3a821848253428182a0a960a32082b9b3a9a3b8b3a8a297429792a6a094b9a3a273b253a690a32074a9b3a9b3a892a790a7a29792a6a385a573a27370a2a372a072a960a320a29792a6a094) = box23069_9_gram23_run32 :=
  run_from_eq row23069Orientation.signs 32 28 0x21baa1b8b1a8a29792b6b1a581a5a194a5b3a2b3b9a3b2a3b253914343a2a532a13243212130321043a9a3b8b3a821848253428182a0a960a32082b9b3a9a3b8b3a8a297429792a6a094b9a3a273b253a690a32074a9b3a9b3a892a790a7a29792a6a385a573a27370a2a372a072a960a320a29792a6a094 box23069_9_gram23_run0_eq (box23069_9_gram23_run32_eq)

def box23069_9_gram23 : Tree 12 := .close 60 0x21baa1b8b1a8a29792b6b1a581a5a194a5b3a2b3b9a3b2a3b253914343a2a532a13243212130321043a9a3b8b3a821848253428182a0a960a32082b9b3a9a3b8b3a8a297429792a6a094b9a3a273b253a690a32074a9b3a9b3a892a790a7a29792a6a385a573a27370a2a372a072a960a320a29792a6a094
private theorem box23069_9_gram23_checked : box23069_9_gram23.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box23069_9_gram23_run (by decide +kernel)

def box23069_9_gram1 : Tree 12 := .split 18 0x213032102153703221303210215321303210215321303210215321303210215321303210 9 10 (98319708643846) box23069_9_gram2 box23069_9_gram23
private theorem box23069_9_gram1_checked : box23069_9_gram1.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box23069_9_gram1_run box23069_9_gram1_left_eq box23069_9_gram1_right_eq box23069_9_gram2_checked box23069_9_gram23_checked

private def box23069_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram0_right.bind (run row23069Orientation.signs 16 0x2130321021532130321021532130321021532130321021532130321021303210))).map Grid.toRows)
private def box23069_9_gram24_run0 : Option (Grid 12) := box23069_9_gram24_run0Rows.map Grid.ofRows
private theorem box23069_9_gram24_run0_eq : (box23069_9_gram0_right.bind (run row23069Orientation.signs 16 0x2130321021532130321021532130321021532130321021532130321021303210)) = box23069_9_gram24_run0 := by decide +kernel

private theorem box23069_9_gram24_run : box23069_9_gram0_right.bind (run row23069Orientation.signs 16 0x2130321021532130321021532130321021532130321021532130321021303210) = box23069_9_gram24_run0 :=
  box23069_9_gram24_run0_eq

private def box23069_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram24_run0 0 0 9 10 (75363831826668) false).map Grid.toRows)
private def box23069_9_gram24_left : Option (Grid 12) := box23069_9_gram24_leftRows.map Grid.ofRows
private theorem box23069_9_gram24_left_eq : splitChild? row23069Orientation.signs box23069_9_gram24_run0 0 0 9 10 (75363831826668) false = box23069_9_gram24_left := by decide +kernel

private def box23069_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram24_run0 0 0 9 10 (75363831826668) true).map Grid.toRows)
private def box23069_9_gram24_right : Option (Grid 12) := box23069_9_gram24_rightRows.map Grid.ofRows
private theorem box23069_9_gram24_right_eq : splitChild? row23069Orientation.signs box23069_9_gram24_run0 0 0 9 10 (75363831826668) true = box23069_9_gram24_right := by decide +kernel

private def box23069_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram24_left.bind (run row23069Orientation.signs 5 0x958374a9a974987474a9))).map Grid.toRows)
private def box23069_9_gram25_run0 : Option (Grid 12) := box23069_9_gram25_run0Rows.map Grid.ofRows
private theorem box23069_9_gram25_run0_eq : (box23069_9_gram24_left.bind (run row23069Orientation.signs 5 0x958374a9a974987474a9)) = box23069_9_gram25_run0 := by decide +kernel

private theorem box23069_9_gram25_run : box23069_9_gram24_left.bind (run row23069Orientation.signs 5 0x958374a9a974987474a9) = box23069_9_gram25_run0 :=
  box23069_9_gram25_run0_eq

private def box23069_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram25_run0 0 0 8 9 (146137016960750) false).map Grid.toRows)
private def box23069_9_gram25_left : Option (Grid 12) := box23069_9_gram25_leftRows.map Grid.ofRows
private theorem box23069_9_gram25_left_eq : splitChild? row23069Orientation.signs box23069_9_gram25_run0 0 0 8 9 (146137016960750) false = box23069_9_gram25_left := by decide +kernel

private def box23069_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram25_run0 0 0 8 9 (146137016960750) true).map Grid.toRows)
private def box23069_9_gram25_right : Option (Grid 12) := box23069_9_gram25_rightRows.map Grid.ofRows
private theorem box23069_9_gram25_right_eq : splitChild? row23069Orientation.signs box23069_9_gram25_run0 0 0 8 9 (146137016960750) true = box23069_9_gram25_right := by decide +kernel

private def box23069_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram25_left.bind (run row23069Orientation.signs 14 0x76a4a97474a963a943a9a97474a9a97474a95487a97487a974a9a974))).map Grid.toRows)
private def box23069_9_gram26_run0 : Option (Grid 12) := box23069_9_gram26_run0Rows.map Grid.ofRows
private theorem box23069_9_gram26_run0_eq : (box23069_9_gram25_left.bind (run row23069Orientation.signs 14 0x76a4a97474a963a943a9a97474a9a97474a95487a97487a974a9a974)) = box23069_9_gram26_run0 := by decide +kernel

private theorem box23069_9_gram26_run : box23069_9_gram25_left.bind (run row23069Orientation.signs 14 0x76a4a97474a963a943a9a97474a9a97474a95487a97487a974a9a974) = box23069_9_gram26_run0 :=
  box23069_9_gram26_run0_eq

private def box23069_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram26_run0 0 0 8 9 (130972849744834) false).map Grid.toRows)
private def box23069_9_gram26_left : Option (Grid 12) := box23069_9_gram26_leftRows.map Grid.ofRows
private theorem box23069_9_gram26_left_eq : splitChild? row23069Orientation.signs box23069_9_gram26_run0 0 0 8 9 (130972849744834) false = box23069_9_gram26_left := by decide +kernel

private def box23069_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram26_run0 0 0 8 9 (130972849744834) true).map Grid.toRows)
private def box23069_9_gram26_right : Option (Grid 12) := box23069_9_gram26_rightRows.map Grid.ofRows
private theorem box23069_9_gram26_right_eq : splitChild? row23069Orientation.signs box23069_9_gram26_run0 0 0 8 9 (130972849744834) true = box23069_9_gram26_right := by decide +kernel

private def box23069_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram26_left.bind (run row23069Orientation.signs 4 0x65b2b253b398b9a8))).map Grid.toRows)
private def box23069_9_gram27_run0 : Option (Grid 12) := box23069_9_gram27_run0Rows.map Grid.ofRows
private theorem box23069_9_gram27_run0_eq : (box23069_9_gram26_left.bind (run row23069Orientation.signs 4 0x65b2b253b398b9a8)) = box23069_9_gram27_run0 := by decide +kernel

private theorem box23069_9_gram27_run : box23069_9_gram26_left.bind (run row23069Orientation.signs 4 0x65b2b253b398b9a8) = box23069_9_gram27_run0 :=
  box23069_9_gram27_run0_eq

private def box23069_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram27_run0 0 0 8 9 (123390766136876) false).map Grid.toRows)
private def box23069_9_gram27_left : Option (Grid 12) := box23069_9_gram27_leftRows.map Grid.ofRows
private theorem box23069_9_gram27_left_eq : splitChild? row23069Orientation.signs box23069_9_gram27_run0 0 0 8 9 (123390766136876) false = box23069_9_gram27_left := by decide +kernel

private def box23069_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram27_run0 0 0 8 9 (123390766136876) true).map Grid.toRows)
private def box23069_9_gram27_right : Option (Grid 12) := box23069_9_gram27_rightRows.map Grid.ofRows
private theorem box23069_9_gram27_right_eq : splitChild? row23069Orientation.signs box23069_9_gram27_run0 0 0 8 9 (123390766136876) true = box23069_9_gram27_right := by decide +kernel

private def box23069_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram27_left.bind (run row23069Orientation.signs 11 0xa5b38193b487a3859184a5b3a3b8b39895b6b9a8a598))).map Grid.toRows)
private def box23069_9_gram28_run0 : Option (Grid 12) := box23069_9_gram28_run0Rows.map Grid.ofRows
private theorem box23069_9_gram28_run0_eq : (box23069_9_gram27_left.bind (run row23069Orientation.signs 11 0xa5b38193b487a3859184a5b3a3b8b39895b6b9a8a598)) = box23069_9_gram28_run0 := by decide +kernel

private theorem box23069_9_gram28_run : box23069_9_gram27_left.bind (run row23069Orientation.signs 11 0xa5b38193b487a3859184a5b3a3b8b39895b6b9a8a598) = box23069_9_gram28_run0 :=
  box23069_9_gram28_run0_eq

private def box23069_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram28_run0 0 0 9 10 (68903211050850) false).map Grid.toRows)
private def box23069_9_gram28_left : Option (Grid 12) := box23069_9_gram28_leftRows.map Grid.ofRows
private theorem box23069_9_gram28_left_eq : splitChild? row23069Orientation.signs box23069_9_gram28_run0 0 0 9 10 (68903211050850) false = box23069_9_gram28_left := by decide +kernel

private def box23069_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram28_run0 0 0 9 10 (68903211050850) true).map Grid.toRows)
private def box23069_9_gram28_right : Option (Grid 12) := box23069_9_gram28_rightRows.map Grid.ofRows
private theorem box23069_9_gram28_right_eq : splitChild? row23069Orientation.signs box23069_9_gram28_run0 0 0 9 10 (68903211050850) true = box23069_9_gram28_right := by decide +kernel

private def box23069_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram28_left.bind (run row23069Orientation.signs 1 0xa794))).map Grid.toRows)
private def box23069_9_gram29_run0 : Option (Grid 12) := box23069_9_gram29_run0Rows.map Grid.ofRows
private theorem box23069_9_gram29_run0_eq : (box23069_9_gram28_left.bind (run row23069Orientation.signs 1 0xa794)) = box23069_9_gram29_run0 := by decide +kernel

private theorem box23069_9_gram29_run : box23069_9_gram28_left.bind (run row23069Orientation.signs 1 0xa794) = box23069_9_gram29_run0 :=
  box23069_9_gram29_run0_eq

def box23069_9_gram29 : Tree 12 := .close 1 0xa794
private theorem box23069_9_gram29_checked : box23069_9_gram29.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram28_left = true :=
  Tree.checkToFrom_close_eq box23069_9_gram29_run (by decide +kernel)

private def box23069_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram28_right.bind (run row23069Orientation.signs 20 0xa475a5b3548185ba84ba53baa3b8b398a597b48795b68795b375756284ba87a976a9b4a974a9b9a8))).map Grid.toRows)
private def box23069_9_gram30_run0 : Option (Grid 12) := box23069_9_gram30_run0Rows.map Grid.ofRows
private theorem box23069_9_gram30_run0_eq : (box23069_9_gram28_right.bind (run row23069Orientation.signs 20 0xa475a5b3548185ba84ba53baa3b8b398a597b48795b68795b375756284ba87a976a9b4a974a9b9a8)) = box23069_9_gram30_run0 := by decide +kernel

private theorem box23069_9_gram30_run : box23069_9_gram28_right.bind (run row23069Orientation.signs 20 0xa475a5b3548185ba84ba53baa3b8b398a597b48795b68795b375756284ba87a976a9b4a974a9b9a8) = box23069_9_gram30_run0 :=
  box23069_9_gram30_run0_eq

def box23069_9_gram30 : Tree 12 := .close 20 0xa475a5b3548185ba84ba53baa3b8b398a597b48795b68795b375756284ba87a976a9b4a974a9b9a8
private theorem box23069_9_gram30_checked : box23069_9_gram30.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram28_right = true :=
  Tree.checkToFrom_close_eq box23069_9_gram30_run (by decide +kernel)

def box23069_9_gram28 : Tree 12 := .split 11 0xa5b38193b487a3859184a5b3a3b8b39895b6b9a8a598 9 10 (68903211050850) box23069_9_gram29 box23069_9_gram30
private theorem box23069_9_gram28_checked : box23069_9_gram28.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram27_left = true :=
  Tree.checkToFrom_split_eq box23069_9_gram28_run box23069_9_gram28_left_eq box23069_9_gram28_right_eq box23069_9_gram29_checked box23069_9_gram30_checked

private def box23069_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram27_right.bind (run row23069Orientation.signs 32 0x84212130321084ba82ba42a7a2972184a2b381939283b253825391434382b432428182715341824143212130321084bab487428721878296a385a5b386939283b2538253635254812130321084ba82b992a7a597b48795a68296a385a5b3a2b3869381932173b25365b2635221303210a59792b695a6a3857194918421732130321084baa597b487719495849184a5b32173b25384bab398b48754877194915387a9b4a9b9a8a598a39891849583))).map Grid.toRows)
private def box23069_9_gram31_run0 : Option (Grid 12) := box23069_9_gram31_run0Rows.map Grid.ofRows
private theorem box23069_9_gram31_run0_eq : (box23069_9_gram27_right.bind (run row23069Orientation.signs 32 0x84212130321084ba82ba42a7a2972184a2b381939283b253825391434382b432428182715341824143212130321084bab487428721878296a385a5b386939283b2538253635254812130321084ba82b992a7a597b48795a68296a385a5b3a2b3869381932173b25365b2635221303210a59792b695a6a3857194918421732130321084baa597b487719495849184a5b32173b25384bab398b48754877194915387a9b4a9b9a8a598a39891849583)) = box23069_9_gram31_run0 := by decide +kernel

private def box23069_9_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram31_run0.bind (run row23069Orientation.signs 32 0x84212130321084ba82ba42a7a2972184a2b381939283b253825391434382b432428182715341824143212130321084bab487428721878296a385a5b386939283b2538253635254812130321084ba82b992a7a597b48795a68296a385a5b3a2b3869381932173b25365b263522130))).map Grid.toRows)
private def box23069_9_gram31_run32 : Option (Grid 12) := box23069_9_gram31_run32Rows.map Grid.ofRows
private theorem box23069_9_gram31_run32_eq : (box23069_9_gram31_run0.bind (run row23069Orientation.signs 32 0x84212130321084ba82ba42a7a2972184a2b381939283b253825391434382b432428182715341824143212130321084bab487428721878296a385a5b386939283b2538253635254812130321084ba82b992a7a597b48795a68296a385a5b3a2b3869381932173b25365b263522130)) = box23069_9_gram31_run32 := by decide +kernel

private def box23069_9_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram31_run32.bind (run row23069Orientation.signs 23 0x84212130321084ba82ba42a7a2972184a2b381939283b253825391434382b4324281827153418241432121303210))).map Grid.toRows)
private def box23069_9_gram31_run64 : Option (Grid 12) := box23069_9_gram31_run64Rows.map Grid.ofRows
private theorem box23069_9_gram31_run64_eq : (box23069_9_gram31_run32.bind (run row23069Orientation.signs 23 0x84212130321084ba82ba42a7a2972184a2b381939283b253825391434382b4324281827153418241432121303210)) = box23069_9_gram31_run64 := by decide +kernel

private theorem box23069_9_gram31_run : box23069_9_gram27_right.bind (run row23069Orientation.signs 87 0x84212130321084ba82ba42a7a2972184a2b381939283b253825391434382b432428182715341824143212130321084bab487428721878296a385a5b386939283b2538253635254812130321084ba82b992a7a597b48795a68296a385a5b3a2b3869381932173b25365b2635221303210a59792b695a6a3857194918421732130321084baa597b487719495849184a5b32173b25384bab398b48754877194915387a9b4a9b9a8a598a39891849583) = box23069_9_gram31_run64 :=
  run_from_eq row23069Orientation.signs 32 55 0x84212130321084ba82ba42a7a2972184a2b381939283b253825391434382b432428182715341824143212130321084bab487428721878296a385a5b386939283b2538253635254812130321084ba82b992a7a597b48795a68296a385a5b3a2b3869381932173b25365b2635221303210a59792b695a6a3857194918421732130321084baa597b487719495849184a5b32173b25384bab398b48754877194915387a9b4a9b9a8a598a39891849583 box23069_9_gram31_run0_eq (run_from_eq row23069Orientation.signs 32 23 0x84212130321084ba82ba42a7a2972184a2b381939283b253825391434382b432428182715341824143212130321084bab487428721878296a385a5b386939283b2538253635254812130321084ba82b992a7a597b48795a68296a385a5b3a2b3869381932173b25365b263522130 box23069_9_gram31_run32_eq (box23069_9_gram31_run64_eq))

def box23069_9_gram31 : Tree 12 := .close 87 0x84212130321084ba82ba42a7a2972184a2b381939283b253825391434382b432428182715341824143212130321084bab487428721878296a385a5b386939283b2538253635254812130321084ba82b992a7a597b48795a68296a385a5b3a2b3869381932173b25365b2635221303210a59792b695a6a3857194918421732130321084baa597b487719495849184a5b32173b25384bab398b48754877194915387a9b4a9b9a8a598a39891849583
private theorem box23069_9_gram31_checked : box23069_9_gram31.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram27_right = true :=
  Tree.checkToFrom_close_eq box23069_9_gram31_run (by decide +kernel)

def box23069_9_gram27 : Tree 12 := .split 4 0x65b2b253b398b9a8 8 9 (123390766136876) box23069_9_gram28 box23069_9_gram31
private theorem box23069_9_gram27_checked : box23069_9_gram27.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram26_left = true :=
  Tree.checkToFrom_split_eq box23069_9_gram27_run box23069_9_gram27_left_eq box23069_9_gram27_right_eq box23069_9_gram28_checked box23069_9_gram31_checked

private def box23069_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram26_right.bind (run row23069Orientation.signs 28 0x50a9a5b8a09795a690838053507270527581508185718051803170315021718571948193915387a965a9a5986598a5979584918486939583))).map Grid.toRows)
private def box23069_9_gram32_run0 : Option (Grid 12) := box23069_9_gram32_run0Rows.map Grid.ofRows
private theorem box23069_9_gram32_run0_eq : (box23069_9_gram26_right.bind (run row23069Orientation.signs 28 0x50a9a5b8a09795a690838053507270527581508185718051803170315021718571948193915387a965a9a5986598a5979584918486939583)) = box23069_9_gram32_run0 := by decide +kernel

private theorem box23069_9_gram32_run : box23069_9_gram26_right.bind (run row23069Orientation.signs 28 0x50a9a5b8a09795a690838053507270527581508185718051803170315021718571948193915387a965a9a5986598a5979584918486939583) = box23069_9_gram32_run0 :=
  box23069_9_gram32_run0_eq

def box23069_9_gram32 : Tree 12 := .close 28 0x50a9a5b8a09795a690838053507270527581508185718051803170315021718571948193915387a965a9a5986598a5979584918486939583
private theorem box23069_9_gram32_checked : box23069_9_gram32.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box23069_9_gram32_run (by decide +kernel)

def box23069_9_gram26 : Tree 12 := .split 14 0x76a4a97474a963a943a9a97474a9a97474a95487a97487a974a9a974 8 9 (130972849744834) box23069_9_gram27 box23069_9_gram32
private theorem box23069_9_gram26_checked : box23069_9_gram26.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram25_left = true :=
  Tree.checkToFrom_split_eq box23069_9_gram26_run box23069_9_gram26_left_eq box23069_9_gram26_right_eq box23069_9_gram27_checked box23069_9_gram32_checked

private def box23069_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram25_right.bind (run row23069Orientation.signs 2 0xa098a974))).map Grid.toRows)
private def box23069_9_gram33_run0 : Option (Grid 12) := box23069_9_gram33_run0Rows.map Grid.ofRows
private theorem box23069_9_gram33_run0_eq : (box23069_9_gram25_right.bind (run row23069Orientation.signs 2 0xa098a974)) = box23069_9_gram33_run0 := by decide +kernel

private theorem box23069_9_gram33_run : box23069_9_gram25_right.bind (run row23069Orientation.signs 2 0xa098a974) = box23069_9_gram33_run0 :=
  box23069_9_gram33_run0_eq

def box23069_9_gram33 : Tree 12 := .close 2 0xa098a974
private theorem box23069_9_gram33_checked : box23069_9_gram33.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box23069_9_gram33_run (by decide +kernel)

def box23069_9_gram25 : Tree 12 := .split 5 0x958374a9a974987474a9 8 9 (146137016960750) box23069_9_gram26 box23069_9_gram33
private theorem box23069_9_gram25_checked : box23069_9_gram25.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram24_left = true :=
  Tree.checkToFrom_split_eq box23069_9_gram25_run box23069_9_gram25_left_eq box23069_9_gram25_right_eq box23069_9_gram26_checked box23069_9_gram33_checked

private def box23069_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram24_right.bind (run row23069Orientation.signs 6 0x958398ba86a9a9b8b9a892a7))).map Grid.toRows)
private def box23069_9_gram34_run0 : Option (Grid 12) := box23069_9_gram34_run0Rows.map Grid.ofRows
private theorem box23069_9_gram34_run0_eq : (box23069_9_gram24_right.bind (run row23069Orientation.signs 6 0x958398ba86a9a9b8b9a892a7)) = box23069_9_gram34_run0 := by decide +kernel

private theorem box23069_9_gram34_run : box23069_9_gram24_right.bind (run row23069Orientation.signs 6 0x958398ba86a9a9b8b9a892a7) = box23069_9_gram34_run0 :=
  box23069_9_gram34_run0_eq

private def box23069_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram34_run0 0 0 8 9 (148603884835187) false).map Grid.toRows)
private def box23069_9_gram34_left : Option (Grid 12) := box23069_9_gram34_leftRows.map Grid.ofRows
private theorem box23069_9_gram34_left_eq : splitChild? row23069Orientation.signs box23069_9_gram34_run0 0 0 8 9 (148603884835187) false = box23069_9_gram34_left := by decide +kernel

private def box23069_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram34_run0 0 0 8 9 (148603884835187) true).map Grid.toRows)
private def box23069_9_gram34_right : Option (Grid 12) := box23069_9_gram34_rightRows.map Grid.ofRows
private theorem box23069_9_gram34_right_eq : splitChild? row23069Orientation.signs box23069_9_gram34_run0 0 0 8 9 (148603884835187) true = box23069_9_gram34_right := by decide +kernel

private def box23069_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram34_left.bind (run row23069Orientation.signs 5 0x65b2b253b398b9a8a398))).map Grid.toRows)
private def box23069_9_gram35_run0 : Option (Grid 12) := box23069_9_gram35_run0Rows.map Grid.ofRows
private theorem box23069_9_gram35_run0_eq : (box23069_9_gram34_left.bind (run row23069Orientation.signs 5 0x65b2b253b398b9a8a398)) = box23069_9_gram35_run0 := by decide +kernel

private theorem box23069_9_gram35_run : box23069_9_gram34_left.bind (run row23069Orientation.signs 5 0x65b2b253b398b9a8a398) = box23069_9_gram35_run0 :=
  box23069_9_gram35_run0_eq

private def box23069_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram35_run0 0 0 8 9 (132206283682052) false).map Grid.toRows)
private def box23069_9_gram35_left : Option (Grid 12) := box23069_9_gram35_leftRows.map Grid.ofRows
private theorem box23069_9_gram35_left_eq : splitChild? row23069Orientation.signs box23069_9_gram35_run0 0 0 8 9 (132206283682052) false = box23069_9_gram35_left := by decide +kernel

private def box23069_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram35_run0 0 0 8 9 (132206283682052) true).map Grid.toRows)
private def box23069_9_gram35_right : Option (Grid 12) := box23069_9_gram35_rightRows.map Grid.ofRows
private theorem box23069_9_gram35_right_eq : splitChild? row23069Orientation.signs box23069_9_gram35_run0 0 0 8 9 (132206283682052) true = box23069_9_gram35_right := by decide +kernel

private def box23069_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram35_left.bind (run row23069Orientation.signs 7 0x92b6b2539562b39892b6b9a8a598))).map Grid.toRows)
private def box23069_9_gram36_run0 : Option (Grid 12) := box23069_9_gram36_run0Rows.map Grid.ofRows
private theorem box23069_9_gram36_run0_eq : (box23069_9_gram35_left.bind (run row23069Orientation.signs 7 0x92b6b2539562b39892b6b9a8a598)) = box23069_9_gram36_run0 := by decide +kernel

private theorem box23069_9_gram36_run : box23069_9_gram35_left.bind (run row23069Orientation.signs 7 0x92b6b2539562b39892b6b9a8a598) = box23069_9_gram36_run0 :=
  box23069_9_gram36_run0_eq

private def box23069_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram36_run0 0 0 9 10 (88384026634604) false).map Grid.toRows)
private def box23069_9_gram36_left : Option (Grid 12) := box23069_9_gram36_leftRows.map Grid.ofRows
private theorem box23069_9_gram36_left_eq : splitChild? row23069Orientation.signs box23069_9_gram36_run0 0 0 9 10 (88384026634604) false = box23069_9_gram36_left := by decide +kernel

private def box23069_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram36_run0 0 0 9 10 (88384026634604) true).map Grid.toRows)
private def box23069_9_gram36_right : Option (Grid 12) := box23069_9_gram36_rightRows.map Grid.ofRows
private theorem box23069_9_gram36_right_eq : splitChild? row23069Orientation.signs box23069_9_gram36_run0 0 0 9 10 (88384026634604) true = box23069_9_gram36_right := by decide +kernel

private def box23069_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram36_left.bind (run row23069Orientation.signs 21 0x8193a59795a6a3859184a5b384baa597b48784ba4297b48795a6a38587a9b4a974a943a9a597a5b365b2))).map Grid.toRows)
private def box23069_9_gram37_run0 : Option (Grid 12) := box23069_9_gram37_run0Rows.map Grid.ofRows
private theorem box23069_9_gram37_run0_eq : (box23069_9_gram36_left.bind (run row23069Orientation.signs 21 0x8193a59795a6a3859184a5b384baa597b48784ba4297b48795a6a38587a9b4a974a943a9a597a5b365b2)) = box23069_9_gram37_run0 := by decide +kernel

private theorem box23069_9_gram37_run : box23069_9_gram36_left.bind (run row23069Orientation.signs 21 0x8193a59795a6a3859184a5b384baa597b48784ba4297b48795a6a38587a9b4a974a943a9a597a5b365b2) = box23069_9_gram37_run0 :=
  box23069_9_gram37_run0_eq

private def box23069_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram37_run0 0 0 8 9 (124007483105485) false).map Grid.toRows)
private def box23069_9_gram37_left : Option (Grid 12) := box23069_9_gram37_leftRows.map Grid.ofRows
private theorem box23069_9_gram37_left_eq : splitChild? row23069Orientation.signs box23069_9_gram37_run0 0 0 8 9 (124007483105485) false = box23069_9_gram37_left := by decide +kernel

private def box23069_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_9_gram37_run0 0 0 8 9 (124007483105485) true).map Grid.toRows)
private def box23069_9_gram37_right : Option (Grid 12) := box23069_9_gram37_rightRows.map Grid.ofRows
private theorem box23069_9_gram37_right_eq : splitChild? row23069Orientation.signs box23069_9_gram37_run0 0 0 8 9 (124007483105485) true = box23069_9_gram37_right := by decide +kernel

private def box23069_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram37_left.bind (run row23069Orientation.signs 32 0xa243a3b2b3a24382a34284324281824143212130321082ba42a7a29792b62184a2b38193b253825321303210b3984287a38591842184a5b3825384ba82b987a9b4a9b9a8b3988296))).map Grid.toRows)
private def box23069_9_gram38_run0 : Option (Grid 12) := box23069_9_gram38_run0Rows.map Grid.ofRows
private theorem box23069_9_gram38_run0_eq : (box23069_9_gram37_left.bind (run row23069Orientation.signs 32 0xa243a3b2b3a24382a34284324281824143212130321082ba42a7a29792b62184a2b38193b253825321303210b3984287a38591842184a5b3825384ba82b987a9b4a9b9a8b3988296)) = box23069_9_gram38_run0 := by decide +kernel

private def box23069_9_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram38_run0.bind (run row23069Orientation.signs 4 0xa243a3b2b3a24382))).map Grid.toRows)
private def box23069_9_gram38_run32 : Option (Grid 12) := box23069_9_gram38_run32Rows.map Grid.ofRows
private theorem box23069_9_gram38_run32_eq : (box23069_9_gram38_run0.bind (run row23069Orientation.signs 4 0xa243a3b2b3a24382)) = box23069_9_gram38_run32 := by decide +kernel

private theorem box23069_9_gram38_run : box23069_9_gram37_left.bind (run row23069Orientation.signs 36 0xa243a3b2b3a24382a34284324281824143212130321082ba42a7a29792b62184a2b38193b253825321303210b3984287a38591842184a5b3825384ba82b987a9b4a9b9a8b3988296) = box23069_9_gram38_run32 :=
  run_from_eq row23069Orientation.signs 32 4 0xa243a3b2b3a24382a34284324281824143212130321082ba42a7a29792b62184a2b38193b253825321303210b3984287a38591842184a5b3825384ba82b987a9b4a9b9a8b3988296 box23069_9_gram38_run0_eq (box23069_9_gram38_run32_eq)

def box23069_9_gram38 : Tree 12 := .close 36 0xa243a3b2b3a24382a34284324281824143212130321082ba42a7a29792b62184a2b38193b253825321303210b3984287a38591842184a5b3825384ba82b987a9b4a9b9a8b3988296
private theorem box23069_9_gram38_checked : box23069_9_gram38.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram37_left = true :=
  Tree.checkToFrom_close_eq box23069_9_gram38_run (by decide +kernel)

private def box23069_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram37_right.bind (run row23069Orientation.signs 6 0x85baa5b985a9b9a8a5979583))).map Grid.toRows)
private def box23069_9_gram39_run0 : Option (Grid 12) := box23069_9_gram39_run0Rows.map Grid.ofRows
private theorem box23069_9_gram39_run0_eq : (box23069_9_gram37_right.bind (run row23069Orientation.signs 6 0x85baa5b985a9b9a8a5979583)) = box23069_9_gram39_run0 := by decide +kernel

private theorem box23069_9_gram39_run : box23069_9_gram37_right.bind (run row23069Orientation.signs 6 0x85baa5b985a9b9a8a5979583) = box23069_9_gram39_run0 :=
  box23069_9_gram39_run0_eq

def box23069_9_gram39 : Tree 12 := .close 6 0x85baa5b985a9b9a8a5979583
private theorem box23069_9_gram39_checked : box23069_9_gram39.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram37_right = true :=
  Tree.checkToFrom_close_eq box23069_9_gram39_run (by decide +kernel)

def box23069_9_gram37 : Tree 12 := .split 21 0x8193a59795a6a3859184a5b384baa597b48784ba4297b48795a6a38587a9b4a974a943a9a597a5b365b2 8 9 (124007483105485) box23069_9_gram38 box23069_9_gram39
private theorem box23069_9_gram37_checked : box23069_9_gram37.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram36_left = true :=
  Tree.checkToFrom_split_eq box23069_9_gram37_run box23069_9_gram37_left_eq box23069_9_gram37_right_eq box23069_9_gram38_checked box23069_9_gram39_checked

private def box23069_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram36_right.bind (run row23069Orientation.signs 1 0xa098))).map Grid.toRows)
private def box23069_9_gram40_run0 : Option (Grid 12) := box23069_9_gram40_run0Rows.map Grid.ofRows
private theorem box23069_9_gram40_run0_eq : (box23069_9_gram36_right.bind (run row23069Orientation.signs 1 0xa098)) = box23069_9_gram40_run0 := by decide +kernel

private theorem box23069_9_gram40_run : box23069_9_gram36_right.bind (run row23069Orientation.signs 1 0xa098) = box23069_9_gram40_run0 :=
  box23069_9_gram40_run0_eq

def box23069_9_gram40 : Tree 12 := .close 1 0xa098
private theorem box23069_9_gram40_checked : box23069_9_gram40.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram36_right = true :=
  Tree.checkToFrom_close_eq box23069_9_gram40_run (by decide +kernel)

def box23069_9_gram36 : Tree 12 := .split 7 0x92b6b2539562b39892b6b9a8a598 9 10 (88384026634604) box23069_9_gram37 box23069_9_gram40
private theorem box23069_9_gram36_checked : box23069_9_gram36.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram35_left = true :=
  Tree.checkToFrom_split_eq box23069_9_gram36_run box23069_9_gram36_left_eq box23069_9_gram36_right_eq box23069_9_gram37_checked box23069_9_gram40_checked

private def box23069_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram35_right.bind (run row23069Orientation.signs 1 0xa098))).map Grid.toRows)
private def box23069_9_gram41_run0 : Option (Grid 12) := box23069_9_gram41_run0Rows.map Grid.ofRows
private theorem box23069_9_gram41_run0_eq : (box23069_9_gram35_right.bind (run row23069Orientation.signs 1 0xa098)) = box23069_9_gram41_run0 := by decide +kernel

private theorem box23069_9_gram41_run : box23069_9_gram35_right.bind (run row23069Orientation.signs 1 0xa098) = box23069_9_gram41_run0 :=
  box23069_9_gram41_run0_eq

def box23069_9_gram41 : Tree 12 := .close 1 0xa098
private theorem box23069_9_gram41_checked : box23069_9_gram41.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram35_right = true :=
  Tree.checkToFrom_close_eq box23069_9_gram41_run (by decide +kernel)

def box23069_9_gram35 : Tree 12 := .split 5 0x65b2b253b398b9a8a398 8 9 (132206283682052) box23069_9_gram36 box23069_9_gram41
private theorem box23069_9_gram35_checked : box23069_9_gram35.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram34_left = true :=
  Tree.checkToFrom_split_eq box23069_9_gram35_run box23069_9_gram35_left_eq box23069_9_gram35_right_eq box23069_9_gram36_checked box23069_9_gram41_checked

private def box23069_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_9_gram34_right.bind (run row23069Orientation.signs 1 0xa098))).map Grid.toRows)
private def box23069_9_gram42_run0 : Option (Grid 12) := box23069_9_gram42_run0Rows.map Grid.ofRows
private theorem box23069_9_gram42_run0_eq : (box23069_9_gram34_right.bind (run row23069Orientation.signs 1 0xa098)) = box23069_9_gram42_run0 := by decide +kernel

private theorem box23069_9_gram42_run : box23069_9_gram34_right.bind (run row23069Orientation.signs 1 0xa098) = box23069_9_gram42_run0 :=
  box23069_9_gram42_run0_eq

def box23069_9_gram42 : Tree 12 := .close 1 0xa098
private theorem box23069_9_gram42_checked : box23069_9_gram42.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram34_right = true :=
  Tree.checkToFrom_close_eq box23069_9_gram42_run (by decide +kernel)

def box23069_9_gram34 : Tree 12 := .split 6 0x958398ba86a9a9b8b9a892a7 8 9 (148603884835187) box23069_9_gram35 box23069_9_gram42
private theorem box23069_9_gram34_checked : box23069_9_gram34.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram24_right = true :=
  Tree.checkToFrom_split_eq box23069_9_gram34_run box23069_9_gram34_left_eq box23069_9_gram34_right_eq box23069_9_gram35_checked box23069_9_gram42_checked

def box23069_9_gram24 : Tree 12 := .split 16 0x2130321021532130321021532130321021532130321021532130321021303210 9 10 (75363831826668) box23069_9_gram25 box23069_9_gram34
private theorem box23069_9_gram24_checked : box23069_9_gram24.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box23069_9_gram24_run box23069_9_gram24_left_eq box23069_9_gram24_right_eq box23069_9_gram25_checked box23069_9_gram34_checked

def box23069_9_gram0 : Tree 12 := .split 11 0x2153a9602130321095b742a6a064b273a2738273a073 8 9 (115808682528918) box23069_9_gram1 box23069_9_gram24
private theorem box23069_9_gram0_checked : box23069_9_gram0.checkToFrom row23069Orientation.signs (fun _ => false) box23069_9_start = true :=
  Tree.checkToFrom_split_eq box23069_9_gram0_run box23069_9_gram0_left_eq box23069_9_gram0_right_eq box23069_9_gram1_checked box23069_9_gram24_checked

def box23069_9 : CoherenceTree 12 := .box box23069_9_gram0

theorem box23069_9_checked : box23069_9.withAngles row23069Pattern row23069Orientation.signs row23069Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23069Pattern) (s := row23069Orientation.signs) (cuts := row23069Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box23069_9_gram0)
    box23069_9_start_eq box23069_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
