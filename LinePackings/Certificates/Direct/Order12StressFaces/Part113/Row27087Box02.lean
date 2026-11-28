module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27087Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27087Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27087 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27087_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27087Pattern row27087Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27087_2_start : Option (Grid 12) := box27087_2_startRows.map Grid.ofRows
private theorem box27087_2_start_eq : (some (angleStart row27087Pattern row27087Cuts (204526754952379, 204896190859312))) = box27087_2_start := by decide +kernel

private def box27087_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_2_start.bind (run row27087Orientation.signs 7 0xa25342103210a043615290412150))).map Grid.toRows)
private def box27087_2_gram0_run0 : Option (Grid 12) := box27087_2_gram0_run0Rows.map Grid.ofRows
private theorem box27087_2_gram0_run0_eq : (box27087_2_start.bind (run row27087Orientation.signs 7 0xa25342103210a043615290412150)) = box27087_2_gram0_run0 := by decide +kernel

private theorem box27087_2_gram0_run : box27087_2_start.bind (run row27087Orientation.signs 7 0xa25342103210a043615290412150) = box27087_2_gram0_run0 :=
  box27087_2_gram0_run0_eq

private def box27087_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_2_gram0_run0 0 0 3 7 (110324860391599) false).map Grid.toRows)
private def box27087_2_gram0_left : Option (Grid 12) := box27087_2_gram0_leftRows.map Grid.ofRows
private theorem box27087_2_gram0_left_eq : splitChild? row27087Orientation.signs box27087_2_gram0_run0 0 0 3 7 (110324860391599) false = box27087_2_gram0_left := by decide +kernel

private def box27087_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_2_gram0_run0 0 0 3 7 (110324860391599) true).map Grid.toRows)
private def box27087_2_gram0_right : Option (Grid 12) := box27087_2_gram0_rightRows.map Grid.ofRows
private theorem box27087_2_gram0_right_eq : splitChild? row27087Orientation.signs box27087_2_gram0_run0 0 0 3 7 (110324860391599) true = box27087_2_gram0_right := by decide +kernel

private theorem box27087_2_gram1_run : box27087_2_gram0_left.bind (run row27087Orientation.signs 0 0x0) = box27087_2_gram0_left :=
  run_from_zero row27087Orientation.signs 0 box27087_2_gram0_left

private def box27087_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_2_gram0_left 0 0 0 7 (109196706361210) false).map Grid.toRows)
private def box27087_2_gram1_left : Option (Grid 12) := box27087_2_gram1_leftRows.map Grid.ofRows
private theorem box27087_2_gram1_left_eq : splitChild? row27087Orientation.signs box27087_2_gram0_left 0 0 0 7 (109196706361210) false = box27087_2_gram1_left := by decide +kernel

private def box27087_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_2_gram0_left 0 0 0 7 (109196706361210) true).map Grid.toRows)
private def box27087_2_gram1_right : Option (Grid 12) := box27087_2_gram1_rightRows.map Grid.ofRows
private theorem box27087_2_gram1_right_eq : splitChild? row27087Orientation.signs box27087_2_gram0_left 0 0 0 7 (109196706361210) true = box27087_2_gram1_right := by decide +kernel

private theorem box27087_2_gram2_run : box27087_2_gram1_left.bind (run row27087Orientation.signs 0 0x0) = box27087_2_gram1_left :=
  run_from_zero row27087Orientation.signs 0 box27087_2_gram1_left

private def box27087_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_2_gram1_left 0 0 3 7 (63039195157742) false).map Grid.toRows)
private def box27087_2_gram2_left : Option (Grid 12) := box27087_2_gram2_leftRows.map Grid.ofRows
private theorem box27087_2_gram2_left_eq : splitChild? row27087Orientation.signs box27087_2_gram1_left 0 0 3 7 (63039195157742) false = box27087_2_gram2_left := by decide +kernel

private def box27087_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_2_gram1_left 0 0 3 7 (63039195157742) true).map Grid.toRows)
private def box27087_2_gram2_right : Option (Grid 12) := box27087_2_gram2_rightRows.map Grid.ofRows
private theorem box27087_2_gram2_right_eq : splitChild? row27087Orientation.signs box27087_2_gram1_left 0 0 3 7 (63039195157742) true = box27087_2_gram2_right := by decide +kernel

private def box27087_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_2_gram2_left.bind (run row27087Orientation.signs 2 0x312032a7))).map Grid.toRows)
private def box27087_2_gram3_run0 : Option (Grid 12) := box27087_2_gram3_run0Rows.map Grid.ofRows
private theorem box27087_2_gram3_run0_eq : (box27087_2_gram2_left.bind (run row27087Orientation.signs 2 0x312032a7)) = box27087_2_gram3_run0 := by decide +kernel

private theorem box27087_2_gram3_run : box27087_2_gram2_left.bind (run row27087Orientation.signs 2 0x312032a7) = box27087_2_gram3_run0 :=
  box27087_2_gram3_run0_eq

def box27087_2_gram3 : Tree 12 := .close 2 0x312032a7
private theorem box27087_2_gram3_checked : box27087_2_gram3.checkToFrom row27087Orientation.signs (fun _ => false) box27087_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box27087_2_gram3_run (by decide +kernel)

private theorem box27087_2_gram4_run : box27087_2_gram2_right.bind (run row27087Orientation.signs 0 0x0) = box27087_2_gram2_right :=
  run_from_zero row27087Orientation.signs 0 box27087_2_gram2_right

private def box27087_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_2_gram2_right 0 0 0 7 (62475118142548) false).map Grid.toRows)
private def box27087_2_gram4_left : Option (Grid 12) := box27087_2_gram4_leftRows.map Grid.ofRows
private theorem box27087_2_gram4_left_eq : splitChild? row27087Orientation.signs box27087_2_gram2_right 0 0 0 7 (62475118142548) false = box27087_2_gram4_left := by decide +kernel

private def box27087_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_2_gram2_right 0 0 0 7 (62475118142548) true).map Grid.toRows)
private def box27087_2_gram4_right : Option (Grid 12) := box27087_2_gram4_rightRows.map Grid.ofRows
private theorem box27087_2_gram4_right_eq : splitChild? row27087Orientation.signs box27087_2_gram2_right 0 0 0 7 (62475118142548) true = box27087_2_gram4_right := by decide +kernel

private def box27087_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_2_gram4_left.bind (run row27087Orientation.signs 9 0xa073a043a372a07270327320321021303270))).map Grid.toRows)
private def box27087_2_gram5_run0 : Option (Grid 12) := box27087_2_gram5_run0Rows.map Grid.ofRows
private theorem box27087_2_gram5_run0_eq : (box27087_2_gram4_left.bind (run row27087Orientation.signs 9 0xa073a043a372a07270327320321021303270)) = box27087_2_gram5_run0 := by decide +kernel

private theorem box27087_2_gram5_run : box27087_2_gram4_left.bind (run row27087Orientation.signs 9 0xa073a043a372a07270327320321021303270) = box27087_2_gram5_run0 :=
  box27087_2_gram5_run0_eq

def box27087_2_gram5 : Tree 12 := .close 9 0xa073a043a372a07270327320321021303270
private theorem box27087_2_gram5_checked : box27087_2_gram5.checkToFrom row27087Orientation.signs (fun _ => false) box27087_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box27087_2_gram5_run (by decide +kernel)

private def box27087_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_2_gram4_right.bind (run row27087Orientation.signs 9 0xa07474a0743070a3a073704374a0a0727430))).map Grid.toRows)
private def box27087_2_gram6_run0 : Option (Grid 12) := box27087_2_gram6_run0Rows.map Grid.ofRows
private theorem box27087_2_gram6_run0_eq : (box27087_2_gram4_right.bind (run row27087Orientation.signs 9 0xa07474a0743070a3a073704374a0a0727430)) = box27087_2_gram6_run0 := by decide +kernel

private theorem box27087_2_gram6_run : box27087_2_gram4_right.bind (run row27087Orientation.signs 9 0xa07474a0743070a3a073704374a0a0727430) = box27087_2_gram6_run0 :=
  box27087_2_gram6_run0_eq

def box27087_2_gram6 : Tree 12 := .close 9 0xa07474a0743070a3a073704374a0a0727430
private theorem box27087_2_gram6_checked : box27087_2_gram6.checkToFrom row27087Orientation.signs (fun _ => false) box27087_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box27087_2_gram6_run (by decide +kernel)

def box27087_2_gram4 : Tree 12 := .split 0 0x0 0 7 (62475118142548) box27087_2_gram5 box27087_2_gram6
private theorem box27087_2_gram4_checked : box27087_2_gram4.checkToFrom row27087Orientation.signs (fun _ => false) box27087_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box27087_2_gram4_run box27087_2_gram4_left_eq box27087_2_gram4_right_eq box27087_2_gram5_checked box27087_2_gram6_checked

def box27087_2_gram2 : Tree 12 := .split 0 0x0 3 7 (63039195157742) box27087_2_gram3 box27087_2_gram4
private theorem box27087_2_gram2_checked : box27087_2_gram2.checkToFrom row27087Orientation.signs (fun _ => false) box27087_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box27087_2_gram2_run box27087_2_gram2_left_eq box27087_2_gram2_right_eq box27087_2_gram3_checked box27087_2_gram4_checked

private def box27087_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_2_gram1_right.bind (run row27087Orientation.signs 32 0xa083a0738073a372a07270323270732032a77083a2538043a53284a073803270708380738043a07284a0738080a38073a253a0723270708380a3a072708380a3a072709197407130))).map Grid.toRows)
private def box27087_2_gram7_run0 : Option (Grid 12) := box27087_2_gram7_run0Rows.map Grid.ofRows
private theorem box27087_2_gram7_run0_eq : (box27087_2_gram1_right.bind (run row27087Orientation.signs 32 0xa083a0738073a372a07270323270732032a77083a2538043a53284a073803270708380738043a07284a0738080a38073a253a0723270708380a3a072708380a3a072709197407130)) = box27087_2_gram7_run0 := by decide +kernel

private def box27087_2_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_2_gram7_run0.bind (run row27087Orientation.signs 4 0xa083a0738073a372))).map Grid.toRows)
private def box27087_2_gram7_run32 : Option (Grid 12) := box27087_2_gram7_run32Rows.map Grid.ofRows
private theorem box27087_2_gram7_run32_eq : (box27087_2_gram7_run0.bind (run row27087Orientation.signs 4 0xa083a0738073a372)) = box27087_2_gram7_run32 := by decide +kernel

private theorem box27087_2_gram7_run : box27087_2_gram1_right.bind (run row27087Orientation.signs 36 0xa083a0738073a372a07270323270732032a77083a2538043a53284a073803270708380738043a07284a0738080a38073a253a0723270708380a3a072708380a3a072709197407130) = box27087_2_gram7_run32 :=
  run_from_eq row27087Orientation.signs 32 4 0xa083a0738073a372a07270323270732032a77083a2538043a53284a073803270708380738043a07284a0738080a38073a253a0723270708380a3a072708380a3a072709197407130 box27087_2_gram7_run0_eq (box27087_2_gram7_run32_eq)

def box27087_2_gram7 : Tree 12 := .close 36 0xa083a0738073a372a07270323270732032a77083a2538043a53284a073803270708380738043a07284a0738080a38073a253a0723270708380a3a072708380a3a072709197407130
private theorem box27087_2_gram7_checked : box27087_2_gram7.checkToFrom row27087Orientation.signs (fun _ => false) box27087_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box27087_2_gram7_run (by decide +kernel)

def box27087_2_gram1 : Tree 12 := .split 0 0x0 0 7 (109196706361210) box27087_2_gram2 box27087_2_gram7
private theorem box27087_2_gram1_checked : box27087_2_gram1.checkToFrom row27087Orientation.signs (fun _ => false) box27087_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27087_2_gram1_run box27087_2_gram1_left_eq box27087_2_gram1_right_eq box27087_2_gram2_checked box27087_2_gram7_checked

private theorem box27087_2_gram8_run : box27087_2_gram0_right.bind (run row27087Orientation.signs 0 0x0) = box27087_2_gram0_right :=
  run_from_zero row27087Orientation.signs 0 box27087_2_gram0_right

private def box27087_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_2_gram0_right 0 0 0 7 (113880082123841) false).map Grid.toRows)
private def box27087_2_gram8_left : Option (Grid 12) := box27087_2_gram8_leftRows.map Grid.ofRows
private theorem box27087_2_gram8_left_eq : splitChild? row27087Orientation.signs box27087_2_gram0_right 0 0 0 7 (113880082123841) false = box27087_2_gram8_left := by decide +kernel

private def box27087_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_2_gram0_right 0 0 0 7 (113880082123841) true).map Grid.toRows)
private def box27087_2_gram8_right : Option (Grid 12) := box27087_2_gram8_rightRows.map Grid.ofRows
private theorem box27087_2_gram8_right_eq : splitChild? row27087Orientation.signs box27087_2_gram0_right 0 0 0 7 (113880082123841) true = box27087_2_gram8_right := by decide +kernel

private def box27087_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_2_gram8_left.bind (run row27087Orientation.signs 12 0x7430a130a072703232109241423121303210213032709740))).map Grid.toRows)
private def box27087_2_gram9_run0 : Option (Grid 12) := box27087_2_gram9_run0Rows.map Grid.ofRows
private theorem box27087_2_gram9_run0_eq : (box27087_2_gram8_left.bind (run row27087Orientation.signs 12 0x7430a130a072703232109241423121303210213032709740)) = box27087_2_gram9_run0 := by decide +kernel

private theorem box27087_2_gram9_run : box27087_2_gram8_left.bind (run row27087Orientation.signs 12 0x7430a130a072703232109241423121303210213032709740) = box27087_2_gram9_run0 :=
  box27087_2_gram9_run0_eq

private def box27087_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_2_gram9_run0 0 0 0 7 (80276210487849) false).map Grid.toRows)
private def box27087_2_gram9_left : Option (Grid 12) := box27087_2_gram9_leftRows.map Grid.ofRows
private theorem box27087_2_gram9_left_eq : splitChild? row27087Orientation.signs box27087_2_gram9_run0 0 0 0 7 (80276210487849) false = box27087_2_gram9_left := by decide +kernel

private def box27087_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_2_gram9_run0 0 0 0 7 (80276210487849) true).map Grid.toRows)
private def box27087_2_gram9_right : Option (Grid 12) := box27087_2_gram9_rightRows.map Grid.ofRows
private theorem box27087_2_gram9_right_eq : splitChild? row27087Orientation.signs box27087_2_gram9_run0 0 0 0 7 (80276210487849) true = box27087_2_gram9_right := by decide +kernel

private def box27087_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_2_gram9_left.bind (run row27087Orientation.signs 4 0x7320321021303270))).map Grid.toRows)
private def box27087_2_gram10_run0 : Option (Grid 12) := box27087_2_gram10_run0Rows.map Grid.ofRows
private theorem box27087_2_gram10_run0_eq : (box27087_2_gram9_left.bind (run row27087Orientation.signs 4 0x7320321021303270)) = box27087_2_gram10_run0 := by decide +kernel

private theorem box27087_2_gram10_run : box27087_2_gram9_left.bind (run row27087Orientation.signs 4 0x7320321021303270) = box27087_2_gram10_run0 :=
  box27087_2_gram10_run0_eq

def box27087_2_gram10 : Tree 12 := .close 4 0x7320321021303270
private theorem box27087_2_gram10_checked : box27087_2_gram10.checkToFrom row27087Orientation.signs (fun _ => false) box27087_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box27087_2_gram10_run (by decide +kernel)

private def box27087_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_2_gram9_right.bind (run row27087Orientation.signs 32 0x926196216197617461a3645263527642978192819671647142317621542153212130321065a361a3814376a26352978153218470a5402130321065a3a253814380436352532184a054a08470827032407140a5304230213063205410321042a780436052502184a074a08470a340a1402130321080a350a3a072327071302130))).map Grid.toRows)
private def box27087_2_gram11_run0 : Option (Grid 12) := box27087_2_gram11_run0Rows.map Grid.ofRows
private theorem box27087_2_gram11_run0_eq : (box27087_2_gram9_right.bind (run row27087Orientation.signs 32 0x926196216197617461a3645263527642978192819671647142317621542153212130321065a361a3814376a26352978153218470a5402130321065a3a253814380436352532184a054a08470827032407140a5304230213063205410321042a780436052502184a074a08470a340a1402130321080a350a3a072327071302130)) = box27087_2_gram11_run0 := by decide +kernel

private def box27087_2_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_2_gram11_run0.bind (run row27087Orientation.signs 32 0x926196216197617461a3645263527642978192819671647142317621542153212130321065a361a3814376a26352978153218470a5402130321065a3a2538143))).map Grid.toRows)
private def box27087_2_gram11_run32 : Option (Grid 12) := box27087_2_gram11_run32Rows.map Grid.ofRows
private theorem box27087_2_gram11_run32_eq : (box27087_2_gram11_run0.bind (run row27087Orientation.signs 32 0x926196216197617461a3645263527642978192819671647142317621542153212130321065a361a3814376a26352978153218470a5402130321065a3a2538143)) = box27087_2_gram11_run32 := by decide +kernel

private theorem box27087_2_gram11_run : box27087_2_gram9_right.bind (run row27087Orientation.signs 64 0x926196216197617461a3645263527642978192819671647142317621542153212130321065a361a3814376a26352978153218470a5402130321065a3a253814380436352532184a054a08470827032407140a5304230213063205410321042a780436052502184a074a08470a340a1402130321080a350a3a072327071302130) = box27087_2_gram11_run32 :=
  run_from_eq row27087Orientation.signs 32 32 0x926196216197617461a3645263527642978192819671647142317621542153212130321065a361a3814376a26352978153218470a5402130321065a3a253814380436352532184a054a08470827032407140a5304230213063205410321042a780436052502184a074a08470a340a1402130321080a350a3a072327071302130 box27087_2_gram11_run0_eq (box27087_2_gram11_run32_eq)

def box27087_2_gram11 : Tree 12 := .close 64 0x926196216197617461a3645263527642978192819671647142317621542153212130321065a361a3814376a26352978153218470a5402130321065a3a253814380436352532184a054a08470827032407140a5304230213063205410321042a780436052502184a074a08470a340a1402130321080a350a3a072327071302130
private theorem box27087_2_gram11_checked : box27087_2_gram11.checkToFrom row27087Orientation.signs (fun _ => false) box27087_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box27087_2_gram11_run (by decide +kernel)

def box27087_2_gram9 : Tree 12 := .split 12 0x7430a130a072703232109241423121303210213032709740 0 7 (80276210487849) box27087_2_gram10 box27087_2_gram11
private theorem box27087_2_gram9_checked : box27087_2_gram9.checkToFrom row27087Orientation.signs (fun _ => false) box27087_2_gram8_left = true :=
  Tree.checkToFrom_split_eq box27087_2_gram9_run box27087_2_gram9_left_eq box27087_2_gram9_right_eq box27087_2_gram10_checked box27087_2_gram11_checked

private def box27087_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_2_gram8_right.bind (run row27087Orientation.signs 8 0x84a080a3a07260727091978197407130))).map Grid.toRows)
private def box27087_2_gram12_run0 : Option (Grid 12) := box27087_2_gram12_run0Rows.map Grid.ofRows
private theorem box27087_2_gram12_run0_eq : (box27087_2_gram8_right.bind (run row27087Orientation.signs 8 0x84a080a3a07260727091978197407130)) = box27087_2_gram12_run0 := by decide +kernel

private theorem box27087_2_gram12_run : box27087_2_gram8_right.bind (run row27087Orientation.signs 8 0x84a080a3a07260727091978197407130) = box27087_2_gram12_run0 :=
  box27087_2_gram12_run0_eq

private def box27087_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_2_gram12_run0 0 0 0 7 (155049128715298) false).map Grid.toRows)
private def box27087_2_gram12_left : Option (Grid 12) := box27087_2_gram12_leftRows.map Grid.ofRows
private theorem box27087_2_gram12_left_eq : splitChild? row27087Orientation.signs box27087_2_gram12_run0 0 0 0 7 (155049128715298) false = box27087_2_gram12_left := by decide +kernel

private def box27087_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_2_gram12_run0 0 0 0 7 (155049128715298) true).map Grid.toRows)
private def box27087_2_gram12_right : Option (Grid 12) := box27087_2_gram12_rightRows.map Grid.ofRows
private theorem box27087_2_gram12_right_eq : splitChild? row27087Orientation.signs box27087_2_gram12_run0 0 0 0 7 (155049128715298) true = box27087_2_gram12_right := by decide +kernel

private def box27087_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_2_gram12_left.bind (run row27087Orientation.signs 32 0x61a88043a07284a0a1408620a25380436052a04184a0218082703210a17450a38043a07284a074a02180a2538043a04184a0a340a530a13032109287508780a3a0722180827074307130))).map Grid.toRows)
private def box27087_2_gram13_run0 : Option (Grid 12) := box27087_2_gram13_run0Rows.map Grid.ofRows
private theorem box27087_2_gram13_run0_eq : (box27087_2_gram12_left.bind (run row27087Orientation.signs 32 0x61a88043a07284a0a1408620a25380436052a04184a0218082703210a17450a38043a07284a074a02180a2538043a04184a0a340a530a13032109287508780a3a0722180827074307130)) = box27087_2_gram13_run0 := by decide +kernel

private def box27087_2_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_2_gram13_run0.bind (run row27087Orientation.signs 5 0x61a88043a07284a0a140))).map Grid.toRows)
private def box27087_2_gram13_run32 : Option (Grid 12) := box27087_2_gram13_run32Rows.map Grid.ofRows
private theorem box27087_2_gram13_run32_eq : (box27087_2_gram13_run0.bind (run row27087Orientation.signs 5 0x61a88043a07284a0a140)) = box27087_2_gram13_run32 := by decide +kernel

private theorem box27087_2_gram13_run : box27087_2_gram12_left.bind (run row27087Orientation.signs 37 0x61a88043a07284a0a1408620a25380436052a04184a0218082703210a17450a38043a07284a074a02180a2538043a04184a0a340a530a13032109287508780a3a0722180827074307130) = box27087_2_gram13_run32 :=
  run_from_eq row27087Orientation.signs 32 5 0x61a88043a07284a0a1408620a25380436052a04184a0218082703210a17450a38043a07284a074a02180a2538043a04184a0a340a530a13032109287508780a3a0722180827074307130 box27087_2_gram13_run0_eq (box27087_2_gram13_run32_eq)

private def box27087_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_2_gram13_run32 0 0 3 7 (146544843911920) false).map Grid.toRows)
private def box27087_2_gram13_left : Option (Grid 12) := box27087_2_gram13_leftRows.map Grid.ofRows
private theorem box27087_2_gram13_left_eq : splitChild? row27087Orientation.signs box27087_2_gram13_run32 0 0 3 7 (146544843911920) false = box27087_2_gram13_left := by decide +kernel

private def box27087_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_2_gram13_run32 0 0 3 7 (146544843911920) true).map Grid.toRows)
private def box27087_2_gram13_right : Option (Grid 12) := box27087_2_gram13_rightRows.map Grid.ofRows
private theorem box27087_2_gram13_right_eq : splitChild? row27087Orientation.signs box27087_2_gram13_run32 0 0 3 7 (146544843911920) true = box27087_2_gram13_right := by decide +kernel

private def box27087_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_2_gram13_left.bind (run row27087Orientation.signs 6 0x8270a1748073804384a074a0))).map Grid.toRows)
private def box27087_2_gram14_run0 : Option (Grid 12) := box27087_2_gram14_run0Rows.map Grid.ofRows
private theorem box27087_2_gram14_run0_eq : (box27087_2_gram13_left.bind (run row27087Orientation.signs 6 0x8270a1748073804384a074a0)) = box27087_2_gram14_run0 := by decide +kernel

private theorem box27087_2_gram14_run : box27087_2_gram13_left.bind (run row27087Orientation.signs 6 0x8270a1748073804384a074a0) = box27087_2_gram14_run0 :=
  box27087_2_gram14_run0_eq

private def box27087_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_2_gram14_run0 0 0 0 7 (134464605419569) false).map Grid.toRows)
private def box27087_2_gram14_left : Option (Grid 12) := box27087_2_gram14_leftRows.map Grid.ofRows
private theorem box27087_2_gram14_left_eq : splitChild? row27087Orientation.signs box27087_2_gram14_run0 0 0 0 7 (134464605419569) false = box27087_2_gram14_left := by decide +kernel

private def box27087_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_2_gram14_run0 0 0 0 7 (134464605419569) true).map Grid.toRows)
private def box27087_2_gram14_right : Option (Grid 12) := box27087_2_gram14_rightRows.map Grid.ofRows
private theorem box27087_2_gram14_right_eq : splitChild? row27087Orientation.signs box27087_2_gram14_run0 0 0 0 7 (134464605419569) true = box27087_2_gram14_right := by decide +kernel

private def box27087_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_2_gram14_left.bind (run row27087Orientation.signs 32 0x7642769197819671762174a064a042706450714061a842a771a49174507465a350a3a253814363726072605276919781a04150418621532184a074a054a0218084708270a340a1407140a5308620541061a85087a1748143804376a2a0726352a04184a074a08470a27082703270a14071308620))).map Grid.toRows)
private def box27087_2_gram15_run0 : Option (Grid 12) := box27087_2_gram15_run0Rows.map Grid.ofRows
private theorem box27087_2_gram15_run0_eq : (box27087_2_gram14_left.bind (run row27087Orientation.signs 32 0x7642769197819671762174a064a042706450714061a842a771a49174507465a350a3a253814363726072605276919781a04150418621532184a074a054a0218084708270a340a1407140a5308620541061a85087a1748143804376a2a0726352a04184a074a08470a27082703270a14071308620)) = box27087_2_gram15_run0 := by decide +kernel

private def box27087_2_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_2_gram15_run0.bind (run row27087Orientation.signs 26 0x7642769197819671762174a064a042706450714061a842a771a49174507465a350a3a253814363726072605276919781a0415041))).map Grid.toRows)
private def box27087_2_gram15_run32 : Option (Grid 12) := box27087_2_gram15_run32Rows.map Grid.ofRows
private theorem box27087_2_gram15_run32_eq : (box27087_2_gram15_run0.bind (run row27087Orientation.signs 26 0x7642769197819671762174a064a042706450714061a842a771a49174507465a350a3a253814363726072605276919781a0415041)) = box27087_2_gram15_run32 := by decide +kernel

private theorem box27087_2_gram15_run : box27087_2_gram14_left.bind (run row27087Orientation.signs 58 0x7642769197819671762174a064a042706450714061a842a771a49174507465a350a3a253814363726072605276919781a04150418621532184a074a054a0218084708270a340a1407140a5308620541061a85087a1748143804376a2a0726352a04184a074a08470a27082703270a14071308620) = box27087_2_gram15_run32 :=
  run_from_eq row27087Orientation.signs 32 26 0x7642769197819671762174a064a042706450714061a842a771a49174507465a350a3a253814363726072605276919781a04150418621532184a074a054a0218084708270a340a1407140a5308620541061a85087a1748143804376a2a0726352a04184a074a08470a27082703270a14071308620 box27087_2_gram15_run0_eq (box27087_2_gram15_run32_eq)

def box27087_2_gram15 : Tree 12 := .close 58 0x7642769197819671762174a064a042706450714061a842a771a49174507465a350a3a253814363726072605276919781a04150418621532184a074a054a0218084708270a340a1407140a5308620541061a85087a1748143804376a2a0726352a04184a074a08470a27082703270a14071308620
private theorem box27087_2_gram15_checked : box27087_2_gram15.checkToFrom row27087Orientation.signs (fun _ => false) box27087_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box27087_2_gram15_run (by decide +kernel)

private def box27087_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_2_gram14_right.bind (run row27087Orientation.signs 4 0x108771a4a1747430))).map Grid.toRows)
private def box27087_2_gram16_run0 : Option (Grid 12) := box27087_2_gram16_run0Rows.map Grid.ofRows
private theorem box27087_2_gram16_run0_eq : (box27087_2_gram14_right.bind (run row27087Orientation.signs 4 0x108771a4a1747430)) = box27087_2_gram16_run0 := by decide +kernel

private theorem box27087_2_gram16_run : box27087_2_gram14_right.bind (run row27087Orientation.signs 4 0x108771a4a1747430) = box27087_2_gram16_run0 :=
  box27087_2_gram16_run0_eq

def box27087_2_gram16 : Tree 12 := .close 4 0x108771a4a1747430
private theorem box27087_2_gram16_checked : box27087_2_gram16.checkToFrom row27087Orientation.signs (fun _ => false) box27087_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box27087_2_gram16_run (by decide +kernel)

def box27087_2_gram14 : Tree 12 := .split 6 0x8270a1748073804384a074a0 0 7 (134464605419569) box27087_2_gram15 box27087_2_gram16
private theorem box27087_2_gram14_checked : box27087_2_gram14.checkToFrom row27087Orientation.signs (fun _ => false) box27087_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box27087_2_gram14_run box27087_2_gram14_left_eq box27087_2_gram14_right_eq box27087_2_gram15_checked box27087_2_gram16_checked

private def box27087_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_2_gram13_right.bind (run row27087Orientation.signs 32 0x92719261962196502130321061a792b632756175b2659174907465a37483a573527376536372537260726352769197819281957182713271734184a021808270a14071303210))).map Grid.toRows)
private def box27087_2_gram17_run0 : Option (Grid 12) := box27087_2_gram17_run0Rows.map Grid.ofRows
private theorem box27087_2_gram17_run0_eq : (box27087_2_gram13_right.bind (run row27087Orientation.signs 32 0x92719261962196502130321061a792b632756175b2659174907465a37483a573527376536372537260726352769197819281957182713271734184a021808270a14071303210)) = box27087_2_gram17_run0 := by decide +kernel

private def box27087_2_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_2_gram17_run0.bind (run row27087Orientation.signs 3 0x927192619621))).map Grid.toRows)
private def box27087_2_gram17_run32 : Option (Grid 12) := box27087_2_gram17_run32Rows.map Grid.ofRows
private theorem box27087_2_gram17_run32_eq : (box27087_2_gram17_run0.bind (run row27087Orientation.signs 3 0x927192619621)) = box27087_2_gram17_run32 := by decide +kernel

private theorem box27087_2_gram17_run : box27087_2_gram13_right.bind (run row27087Orientation.signs 35 0x92719261962196502130321061a792b632756175b2659174907465a37483a573527376536372537260726352769197819281957182713271734184a021808270a14071303210) = box27087_2_gram17_run32 :=
  run_from_eq row27087Orientation.signs 32 3 0x92719261962196502130321061a792b632756175b2659174907465a37483a573527376536372537260726352769197819281957182713271734184a021808270a14071303210 box27087_2_gram17_run0_eq (box27087_2_gram17_run32_eq)

def box27087_2_gram17 : Tree 12 := .close 35 0x92719261962196502130321061a792b632756175b2659174907465a37483a573527376536372537260726352769197819281957182713271734184a021808270a14071303210
private theorem box27087_2_gram17_checked : box27087_2_gram17.checkToFrom row27087Orientation.signs (fun _ => false) box27087_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box27087_2_gram17_run (by decide +kernel)

def box27087_2_gram13 : Tree 12 := .split 37 0x61a88043a07284a0a1408620a25380436052a04184a0218082703210a17450a38043a07284a074a02180a2538043a04184a0a340a530a13032109287508780a3a0722180827074307130 3 7 (146544843911920) box27087_2_gram14 box27087_2_gram17
private theorem box27087_2_gram13_checked : box27087_2_gram13.checkToFrom row27087Orientation.signs (fun _ => false) box27087_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box27087_2_gram13_run box27087_2_gram13_left_eq box27087_2_gram13_right_eq box27087_2_gram14_checked box27087_2_gram17_checked

private def box27087_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_2_gram12_right.bind (run row27087Orientation.signs 26 0x5042423154214280218082703250824084305420541042a780a34283a07270919781847180715071743182703270713074107310))).map Grid.toRows)
private def box27087_2_gram18_run0 : Option (Grid 12) := box27087_2_gram18_run0Rows.map Grid.ofRows
private theorem box27087_2_gram18_run0_eq : (box27087_2_gram12_right.bind (run row27087Orientation.signs 26 0x5042423154214280218082703250824084305420541042a780a34283a07270919781847180715071743182703270713074107310)) = box27087_2_gram18_run0 := by decide +kernel

private theorem box27087_2_gram18_run : box27087_2_gram12_right.bind (run row27087Orientation.signs 26 0x5042423154214280218082703250824084305420541042a780a34283a07270919781847180715071743182703270713074107310) = box27087_2_gram18_run0 :=
  box27087_2_gram18_run0_eq

def box27087_2_gram18 : Tree 12 := .close 26 0x5042423154214280218082703250824084305420541042a780a34283a07270919781847180715071743182703270713074107310
private theorem box27087_2_gram18_checked : box27087_2_gram18.checkToFrom row27087Orientation.signs (fun _ => false) box27087_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box27087_2_gram18_run (by decide +kernel)

def box27087_2_gram12 : Tree 12 := .split 8 0x84a080a3a07260727091978197407130 0 7 (155049128715298) box27087_2_gram13 box27087_2_gram18
private theorem box27087_2_gram12_checked : box27087_2_gram12.checkToFrom row27087Orientation.signs (fun _ => false) box27087_2_gram8_right = true :=
  Tree.checkToFrom_split_eq box27087_2_gram12_run box27087_2_gram12_left_eq box27087_2_gram12_right_eq box27087_2_gram13_checked box27087_2_gram18_checked

def box27087_2_gram8 : Tree 12 := .split 0 0x0 0 7 (113880082123841) box27087_2_gram9 box27087_2_gram12
private theorem box27087_2_gram8_checked : box27087_2_gram8.checkToFrom row27087Orientation.signs (fun _ => false) box27087_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27087_2_gram8_run box27087_2_gram8_left_eq box27087_2_gram8_right_eq box27087_2_gram9_checked box27087_2_gram12_checked

def box27087_2_gram0 : Tree 12 := .split 7 0xa25342103210a043615290412150 3 7 (110324860391599) box27087_2_gram1 box27087_2_gram8
private theorem box27087_2_gram0_checked : box27087_2_gram0.checkToFrom row27087Orientation.signs (fun _ => false) box27087_2_start = true :=
  Tree.checkToFrom_split_eq box27087_2_gram0_run box27087_2_gram0_left_eq box27087_2_gram0_right_eq box27087_2_gram1_checked box27087_2_gram8_checked

def box27087_2 : CoherenceTree 12 := .box box27087_2_gram0

theorem box27087_2_checked : box27087_2.withAngles row27087Pattern row27087Orientation.signs row27087Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27087Pattern) (s := row27087Orientation.signs) (cuts := row27087Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27087_2_gram0)
    box27087_2_start_eq box27087_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
