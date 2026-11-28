module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12431Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12431Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12431 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12431_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12431Pattern row12431Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box12431_7_start : Option (Grid 12) := box12431_7_startRows.map Grid.ofRows
private theorem box12431_7_start_eq : (some (angleStart row12431Pattern row12431Cuts (208221114021707, 208590549928640))) = box12431_7_start := by decide +kernel

private def box12431_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_7_start.bind (run row12431Orientation.signs 3 0x61a4a5642130))).map Grid.toRows)
private def box12431_7_gram0_run0 : Option (Grid 12) := box12431_7_gram0_run0Rows.map Grid.ofRows
private theorem box12431_7_gram0_run0_eq : (box12431_7_start.bind (run row12431Orientation.signs 3 0x61a4a5642130)) = box12431_7_gram0_run0 := by decide +kernel

private theorem box12431_7_gram0_run : box12431_7_start.bind (run row12431Orientation.signs 3 0x61a4a5642130) = box12431_7_gram0_run0 :=
  box12431_7_gram0_run0_eq

private def box12431_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_7_gram0_run0 0 0 5 10 (112531539799783) false).map Grid.toRows)
private def box12431_7_gram0_left : Option (Grid 12) := box12431_7_gram0_leftRows.map Grid.ofRows
private theorem box12431_7_gram0_left_eq : splitChild? row12431Orientation.signs box12431_7_gram0_run0 0 0 5 10 (112531539799783) false = box12431_7_gram0_left := by decide +kernel

private def box12431_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_7_gram0_run0 0 0 5 10 (112531539799783) true).map Grid.toRows)
private def box12431_7_gram0_right : Option (Grid 12) := box12431_7_gram0_rightRows.map Grid.ofRows
private theorem box12431_7_gram0_right_eq : splitChild? row12431Orientation.signs box12431_7_gram0_run0 0 0 5 10 (112531539799783) true = box12431_7_gram0_right := by decide +kernel

private def box12431_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_7_gram0_left.bind (run row12431Orientation.signs 13 0x53a993b8b39893a5b975b37595a4a354a57153a7b3a551a4a354))).map Grid.toRows)
private def box12431_7_gram1_run0 : Option (Grid 12) := box12431_7_gram1_run0Rows.map Grid.ofRows
private theorem box12431_7_gram1_run0_eq : (box12431_7_gram0_left.bind (run row12431Orientation.signs 13 0x53a993b8b39893a5b975b37595a4a354a57153a7b3a551a4a354)) = box12431_7_gram1_run0 := by decide +kernel

private theorem box12431_7_gram1_run : box12431_7_gram0_left.bind (run row12431Orientation.signs 13 0x53a993b8b39893a5b975b37595a4a354a57153a7b3a551a4a354) = box12431_7_gram1_run0 :=
  box12431_7_gram1_run0_eq

def box12431_7_gram1 : Tree 12 := .close 13 0x53a993b8b39893a5b975b37595a4a354a57153a7b3a551a4a354
private theorem box12431_7_gram1_checked : box12431_7_gram1.checkToFrom row12431Orientation.signs (fun _ => false) box12431_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box12431_7_gram1_run (by decide +kernel)

private theorem box12431_7_gram2_run : box12431_7_gram0_right.bind (run row12431Orientation.signs 0 0x0) = box12431_7_gram0_right :=
  run_from_zero row12431Orientation.signs 0 box12431_7_gram0_right

private def box12431_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_7_gram0_right 0 0 5 10 (141172672540706) false).map Grid.toRows)
private def box12431_7_gram2_left : Option (Grid 12) := box12431_7_gram2_leftRows.map Grid.ofRows
private theorem box12431_7_gram2_left_eq : splitChild? row12431Orientation.signs box12431_7_gram0_right 0 0 5 10 (141172672540706) false = box12431_7_gram2_left := by decide +kernel

private def box12431_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_7_gram0_right 0 0 5 10 (141172672540706) true).map Grid.toRows)
private def box12431_7_gram2_right : Option (Grid 12) := box12431_7_gram2_rightRows.map Grid.ofRows
private theorem box12431_7_gram2_right_eq : splitChild? row12431Orientation.signs box12431_7_gram0_right 0 0 5 10 (141172672540706) true = box12431_7_gram2_right := by decide +kernel

private def box12431_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_7_gram2_left.bind (run row12431Orientation.signs 32 0x312021a8a286869582953295a194819491649143615282712130321085ba84ba93b821a853b7b38787b5a2b581a5a89587954395b2958295b9859385b475915485ba85b9b39851a774a5ba75b975926595a465a451a4))).map Grid.toRows)
private def box12431_7_gram3_run0 : Option (Grid 12) := box12431_7_gram3_run0Rows.map Grid.ofRows
private theorem box12431_7_gram3_run0_eq : (box12431_7_gram2_left.bind (run row12431Orientation.signs 32 0x312021a8a286869582953295a194819491649143615282712130321085ba84ba93b821a853b7b38787b5a2b581a5a89587954395b2958295b9859385b475915485ba85b9b39851a774a5ba75b975926595a465a451a4)) = box12431_7_gram3_run0 := by decide +kernel

private def box12431_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_7_gram3_run0.bind (run row12431Orientation.signs 11 0x312021a8a286869582953295a1948194916491436152))).map Grid.toRows)
private def box12431_7_gram3_run32 : Option (Grid 12) := box12431_7_gram3_run32Rows.map Grid.ofRows
private theorem box12431_7_gram3_run32_eq : (box12431_7_gram3_run0.bind (run row12431Orientation.signs 11 0x312021a8a286869582953295a1948194916491436152)) = box12431_7_gram3_run32 := by decide +kernel

private theorem box12431_7_gram3_run : box12431_7_gram2_left.bind (run row12431Orientation.signs 43 0x312021a8a286869582953295a194819491649143615282712130321085ba84ba93b821a853b7b38787b5a2b581a5a89587954395b2958295b9859385b475915485ba85b9b39851a774a5ba75b975926595a465a451a4) = box12431_7_gram3_run32 :=
  run_from_eq row12431Orientation.signs 32 11 0x312021a8a286869582953295a194819491649143615282712130321085ba84ba93b821a853b7b38787b5a2b581a5a89587954395b2958295b9859385b475915485ba85b9b39851a774a5ba75b975926595a465a451a4 box12431_7_gram3_run0_eq (box12431_7_gram3_run32_eq)

def box12431_7_gram3 : Tree 12 := .close 43 0x312021a8a286869582953295a194819491649143615282712130321085ba84ba93b821a853b7b38787b5a2b581a5a89587954395b2958295b9859385b475915485ba85b9b39851a774a5ba75b975926595a465a451a4
private theorem box12431_7_gram3_checked : box12431_7_gram3.checkToFrom row12431Orientation.signs (fun _ => false) box12431_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box12431_7_gram3_run (by decide +kernel)

private def box12431_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_7_gram2_right.bind (run row12431Orientation.signs 32 0x827687b572b586957695b295b98576a465828672b2a182a121303210a8b976a974a995b821a8b19885b792a6a28697b587b586b574a5ba95a895879586958295b985ba75b97597a4b6a476a491a4a594a154518381a282a12130321095b821a885b7539792a6a28687b58795b695869574958295b975b47597a4a154518382a195b893b885b753b7b38792a6a28687b58795869574958295b975819395b893b8b39885b7b38792a687b58795b9a482a1213085b787b58795b47597a485b787b587957495327095b885b787b58795b9a485b787b58795b47597a4915485ba85b951a7a2b582b574a5b2a57495ba75b97595a465a4))).map Grid.toRows)
private def box12431_7_gram4_run0 : Option (Grid 12) := box12431_7_gram4_run0Rows.map Grid.ofRows
private theorem box12431_7_gram4_run0_eq : (box12431_7_gram2_right.bind (run row12431Orientation.signs 32 0x827687b572b586957695b295b98576a465828672b2a182a121303210a8b976a974a995b821a8b19885b792a6a28697b587b586b574a5ba95a895879586958295b985ba75b97597a4b6a476a491a4a594a154518381a282a12130321095b821a885b7539792a6a28687b58795b695869574958295b975b47597a4a154518382a195b893b885b753b7b38792a6a28687b58795869574958295b975819395b893b8b39885b7b38792a687b58795b9a482a1213085b787b58795b47597a485b787b587957495327095b885b787b58795b9a485b787b58795b47597a4915485ba85b951a7a2b582b574a5b2a57495ba75b97595a465a4)) = box12431_7_gram4_run0 := by decide +kernel

private def box12431_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_7_gram4_run0.bind (run row12431Orientation.signs 32 0x827687b572b586957695b295b98576a465828672b2a182a121303210a8b976a974a995b821a8b19885b792a6a28697b587b586b574a5ba95a895879586958295b985ba75b97597a4b6a476a491a4a594a154518381a282a12130321095b821a885b7539792a6a28687b58795b695869574958295b975b47597a4a154518382a195b893b885b753b7b38792a6a28687b58795869574958295b975819395b893b8b39885b7b38792a687b58795b9a482a1213085b7))).map Grid.toRows)
private def box12431_7_gram4_run32 : Option (Grid 12) := box12431_7_gram4_run32Rows.map Grid.ofRows
private theorem box12431_7_gram4_run32_eq : (box12431_7_gram4_run0.bind (run row12431Orientation.signs 32 0x827687b572b586957695b295b98576a465828672b2a182a121303210a8b976a974a995b821a8b19885b792a6a28697b587b586b574a5ba95a895879586958295b985ba75b97597a4b6a476a491a4a594a154518381a282a12130321095b821a885b7539792a6a28687b58795b695869574958295b975b47597a4a154518382a195b893b885b753b7b38792a6a28687b58795869574958295b975819395b893b8b39885b7b38792a687b58795b9a482a1213085b7)) = box12431_7_gram4_run32 := by decide +kernel

private def box12431_7_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_7_gram4_run32.bind (run row12431Orientation.signs 32 0x827687b572b586957695b295b98576a465828672b2a182a121303210a8b976a974a995b821a8b19885b792a6a28697b587b586b574a5ba95a895879586958295b985ba75b97597a4b6a476a491a4a594a154518381a282a12130321095b821a885b7539792a6a28687b58795b695869574958295))).map Grid.toRows)
private def box12431_7_gram4_run64 : Option (Grid 12) := box12431_7_gram4_run64Rows.map Grid.ofRows
private theorem box12431_7_gram4_run64_eq : (box12431_7_gram4_run32.bind (run row12431Orientation.signs 32 0x827687b572b586957695b295b98576a465828672b2a182a121303210a8b976a974a995b821a8b19885b792a6a28697b587b586b574a5ba95a895879586958295b985ba75b97597a4b6a476a491a4a594a154518381a282a12130321095b821a885b7539792a6a28687b58795b695869574958295)) = box12431_7_gram4_run64 := by decide +kernel

private def box12431_7_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_7_gram4_run64.bind (run row12431Orientation.signs 26 0x827687b572b586957695b295b98576a465828672b2a182a121303210a8b976a974a995b821a8b19885b792a6a28697b587b586b5))).map Grid.toRows)
private def box12431_7_gram4_run96 : Option (Grid 12) := box12431_7_gram4_run96Rows.map Grid.ofRows
private theorem box12431_7_gram4_run96_eq : (box12431_7_gram4_run64.bind (run row12431Orientation.signs 26 0x827687b572b586957695b295b98576a465828672b2a182a121303210a8b976a974a995b821a8b19885b792a6a28697b587b586b5)) = box12431_7_gram4_run96 := by decide +kernel

private theorem box12431_7_gram4_run : box12431_7_gram2_right.bind (run row12431Orientation.signs 122 0x827687b572b586957695b295b98576a465828672b2a182a121303210a8b976a974a995b821a8b19885b792a6a28697b587b586b574a5ba95a895879586958295b985ba75b97597a4b6a476a491a4a594a154518381a282a12130321095b821a885b7539792a6a28687b58795b695869574958295b975b47597a4a154518382a195b893b885b753b7b38792a6a28687b58795869574958295b975819395b893b8b39885b7b38792a687b58795b9a482a1213085b787b58795b47597a485b787b587957495327095b885b787b58795b9a485b787b58795b47597a4915485ba85b951a7a2b582b574a5b2a57495ba75b97595a465a4) = box12431_7_gram4_run96 :=
  run_from_eq row12431Orientation.signs 32 90 0x827687b572b586957695b295b98576a465828672b2a182a121303210a8b976a974a995b821a8b19885b792a6a28697b587b586b574a5ba95a895879586958295b985ba75b97597a4b6a476a491a4a594a154518381a282a12130321095b821a885b7539792a6a28687b58795b695869574958295b975b47597a4a154518382a195b893b885b753b7b38792a6a28687b58795869574958295b975819395b893b8b39885b7b38792a687b58795b9a482a1213085b787b58795b47597a485b787b587957495327095b885b787b58795b9a485b787b58795b47597a4915485ba85b951a7a2b582b574a5b2a57495ba75b97595a465a4 box12431_7_gram4_run0_eq (run_from_eq row12431Orientation.signs 32 58 0x827687b572b586957695b295b98576a465828672b2a182a121303210a8b976a974a995b821a8b19885b792a6a28697b587b586b574a5ba95a895879586958295b985ba75b97597a4b6a476a491a4a594a154518381a282a12130321095b821a885b7539792a6a28687b58795b695869574958295b975b47597a4a154518382a195b893b885b753b7b38792a6a28687b58795869574958295b975819395b893b8b39885b7b38792a687b58795b9a482a1213085b7 box12431_7_gram4_run32_eq (run_from_eq row12431Orientation.signs 32 26 0x827687b572b586957695b295b98576a465828672b2a182a121303210a8b976a974a995b821a8b19885b792a6a28697b587b586b574a5ba95a895879586958295b985ba75b97597a4b6a476a491a4a594a154518381a282a12130321095b821a885b7539792a6a28687b58795b695869574958295 box12431_7_gram4_run64_eq (box12431_7_gram4_run96_eq)))

def box12431_7_gram4 : Tree 12 := .close 122 0x827687b572b586957695b295b98576a465828672b2a182a121303210a8b976a974a995b821a8b19885b792a6a28697b587b586b574a5ba95a895879586958295b985ba75b97597a4b6a476a491a4a594a154518381a282a12130321095b821a885b7539792a6a28687b58795b695869574958295b975b47597a4a154518382a195b893b885b753b7b38792a6a28687b58795869574958295b975819395b893b8b39885b7b38792a687b58795b9a482a1213085b787b58795b47597a485b787b587957495327095b885b787b58795b9a485b787b58795b47597a4915485ba85b951a7a2b582b574a5b2a57495ba75b97595a465a4
private theorem box12431_7_gram4_checked : box12431_7_gram4.checkToFrom row12431Orientation.signs (fun _ => false) box12431_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box12431_7_gram4_run (by decide +kernel)

def box12431_7_gram2 : Tree 12 := .split 0 0x0 5 10 (141172672540706) box12431_7_gram3 box12431_7_gram4
private theorem box12431_7_gram2_checked : box12431_7_gram2.checkToFrom row12431Orientation.signs (fun _ => false) box12431_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box12431_7_gram2_run box12431_7_gram2_left_eq box12431_7_gram2_right_eq box12431_7_gram3_checked box12431_7_gram4_checked

def box12431_7_gram0 : Tree 12 := .split 3 0x61a4a5642130 5 10 (112531539799783) box12431_7_gram1 box12431_7_gram2
private theorem box12431_7_gram0_checked : box12431_7_gram0.checkToFrom row12431Orientation.signs (fun _ => false) box12431_7_start = true :=
  Tree.checkToFrom_split_eq box12431_7_gram0_run box12431_7_gram0_left_eq box12431_7_gram0_right_eq box12431_7_gram1_checked box12431_7_gram2_checked

def box12431_7 : CoherenceTree 12 := .box box12431_7_gram0

theorem box12431_7_checked : box12431_7.withAngles row12431Pattern row12431Orientation.signs row12431Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12431Pattern) (s := row12431Orientation.signs) (cuts := row12431Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box12431_7_gram0)
    box12431_7_start_eq box12431_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
