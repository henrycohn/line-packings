module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box02.Bounds

/-! # Gram checks for row 23830 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23830_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram0_right.bind (run row23830Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box23830_2_gram20_run0 : Option (Grid 12) := box23830_2_gram20_run0Rows.map Grid.ofRows
private theorem box23830_2_gram20_run0_eq : (box23830_2_gram0_right.bind (run row23830Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210)) = box23830_2_gram20_run0 := by decide +kernel

private theorem box23830_2_gram20_run : box23830_2_gram0_right.bind (run row23830Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210) = box23830_2_gram20_run0 :=
  box23830_2_gram20_run0_eq

private def box23830_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_2_gram20_run0 0 0 1 11 (157610525625455) false).map Grid.toRows)
private def box23830_2_gram20_left : Option (Grid 12) := box23830_2_gram20_leftRows.map Grid.ofRows
private theorem box23830_2_gram20_left_eq : splitChild? row23830Orientation.signs box23830_2_gram20_run0 0 0 1 11 (157610525625455) false = box23830_2_gram20_left := by decide +kernel

private def box23830_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_2_gram20_run0 0 0 1 11 (157610525625455) true).map Grid.toRows)
private def box23830_2_gram20_right : Option (Grid 12) := box23830_2_gram20_rightRows.map Grid.ofRows
private theorem box23830_2_gram20_right_eq : splitChild? row23830Orientation.signs box23830_2_gram20_run0 0 0 1 11 (157610525625455) true = box23830_2_gram20_right := by decide +kernel

private def box23830_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram20_left.bind (run row23830Orientation.signs 4 0x439191b054b1b051))).map Grid.toRows)
private def box23830_2_gram21_run0 : Option (Grid 12) := box23830_2_gram21_run0Rows.map Grid.ofRows
private theorem box23830_2_gram21_run0_eq : (box23830_2_gram20_left.bind (run row23830Orientation.signs 4 0x439191b054b1b051)) = box23830_2_gram21_run0 := by decide +kernel

private theorem box23830_2_gram21_run : box23830_2_gram20_left.bind (run row23830Orientation.signs 4 0x439191b054b1b051) = box23830_2_gram21_run0 :=
  box23830_2_gram21_run0_eq

private def box23830_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_2_gram21_run0 0 0 0 5 (161737369898638) false).map Grid.toRows)
private def box23830_2_gram21_left : Option (Grid 12) := box23830_2_gram21_leftRows.map Grid.ofRows
private theorem box23830_2_gram21_left_eq : splitChild? row23830Orientation.signs box23830_2_gram21_run0 0 0 0 5 (161737369898638) false = box23830_2_gram21_left := by decide +kernel

private def box23830_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_2_gram21_run0 0 0 0 5 (161737369898638) true).map Grid.toRows)
private def box23830_2_gram21_right : Option (Grid 12) := box23830_2_gram21_rightRows.map Grid.ofRows
private theorem box23830_2_gram21_right_eq : splitChild? row23830Orientation.signs box23830_2_gram21_run0 0 0 0 5 (161737369898638) true = box23830_2_gram21_right := by decide +kernel

private def box23830_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram21_left.bind (run row23830Orientation.signs 32 0x7143437273427132437174514351425132515421215021305320321042a774a6a27676857385867576a48693715365b263b286726572635275327132745185315431b3215321502164b02150213053203210738576a498b37453b2538253715365727652753271324251b051405185315431b321502164b0b690b39021502130532053103210738576a4745365b2753243914351b251b051405185315431502164b091b0b6902150213053103210738575324391b05140515431502191b0215021305320321073857532b051502121505310))).map Grid.toRows)
private def box23830_2_gram22_run0 : Option (Grid 12) := box23830_2_gram22_run0Rows.map Grid.ofRows
private theorem box23830_2_gram22_run0_eq : (box23830_2_gram21_left.bind (run row23830Orientation.signs 32 0x7143437273427132437174514351425132515421215021305320321042a774a6a27676857385867576a48693715365b263b286726572635275327132745185315431b3215321502164b02150213053203210738576a498b37453b2538253715365727652753271324251b051405185315431b321502164b0b690b39021502130532053103210738576a4745365b2753243914351b251b051405185315431502164b091b0b6902150213053103210738575324391b05140515431502191b0215021305320321073857532b051502121505310)) = box23830_2_gram22_run0 := by decide +kernel

private def box23830_2_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram22_run0.bind (run row23830Orientation.signs 32 0x7143437273427132437174514351425132515421215021305320321042a774a6a27676857385867576a48693715365b263b286726572635275327132745185315431b3215321502164b02150213053203210738576a498b37453b2538253715365727652753271324251b051405185315431b321502164b0b690b39021502130532053103210738576a4745365b275324391))).map Grid.toRows)
private def box23830_2_gram22_run32 : Option (Grid 12) := box23830_2_gram22_run32Rows.map Grid.ofRows
private theorem box23830_2_gram22_run32_eq : (box23830_2_gram22_run0.bind (run row23830Orientation.signs 32 0x7143437273427132437174514351425132515421215021305320321042a774a6a27676857385867576a48693715365b263b286726572635275327132745185315431b3215321502164b02150213053203210738576a498b37453b2538253715365727652753271324251b051405185315431b321502164b0b690b39021502130532053103210738576a4745365b275324391)) = box23830_2_gram22_run32 := by decide +kernel

private def box23830_2_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram22_run32.bind (run row23830Orientation.signs 32 0x7143437273427132437174514351425132515421215021305320321042a774a6a27676857385867576a48693715365b263b286726572635275327132745185315431b3215321502164b02150213053203210))).map Grid.toRows)
private def box23830_2_gram22_run64 : Option (Grid 12) := box23830_2_gram22_run64Rows.map Grid.ofRows
private theorem box23830_2_gram22_run64_eq : (box23830_2_gram22_run32.bind (run row23830Orientation.signs 32 0x7143437273427132437174514351425132515421215021305320321042a774a6a27676857385867576a48693715365b263b286726572635275327132745185315431b3215321502164b02150213053203210)) = box23830_2_gram22_run64 := by decide +kernel

private def box23830_2_gram22_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram22_run64.bind (run row23830Orientation.signs 9 0x714343727342713243717451435142513251))).map Grid.toRows)
private def box23830_2_gram22_run96 : Option (Grid 12) := box23830_2_gram22_run96Rows.map Grid.ofRows
private theorem box23830_2_gram22_run96_eq : (box23830_2_gram22_run64.bind (run row23830Orientation.signs 9 0x714343727342713243717451435142513251)) = box23830_2_gram22_run96 := by decide +kernel

private theorem box23830_2_gram22_run : box23830_2_gram21_left.bind (run row23830Orientation.signs 105 0x7143437273427132437174514351425132515421215021305320321042a774a6a27676857385867576a48693715365b263b286726572635275327132745185315431b3215321502164b02150213053203210738576a498b37453b2538253715365727652753271324251b051405185315431b321502164b0b690b39021502130532053103210738576a4745365b2753243914351b251b051405185315431502164b091b0b6902150213053103210738575324391b05140515431502191b0215021305320321073857532b051502121505310) = box23830_2_gram22_run96 :=
  run_from_eq row23830Orientation.signs 32 73 0x7143437273427132437174514351425132515421215021305320321042a774a6a27676857385867576a48693715365b263b286726572635275327132745185315431b3215321502164b02150213053203210738576a498b37453b2538253715365727652753271324251b051405185315431b321502164b0b690b39021502130532053103210738576a4745365b2753243914351b251b051405185315431502164b091b0b6902150213053103210738575324391b05140515431502191b0215021305320321073857532b051502121505310 box23830_2_gram22_run0_eq (run_from_eq row23830Orientation.signs 32 41 0x7143437273427132437174514351425132515421215021305320321042a774a6a27676857385867576a48693715365b263b286726572635275327132745185315431b3215321502164b02150213053203210738576a498b37453b2538253715365727652753271324251b051405185315431b321502164b0b690b39021502130532053103210738576a4745365b275324391 box23830_2_gram22_run32_eq (run_from_eq row23830Orientation.signs 32 9 0x7143437273427132437174514351425132515421215021305320321042a774a6a27676857385867576a48693715365b263b286726572635275327132745185315431b3215321502164b02150213053203210 box23830_2_gram22_run64_eq (box23830_2_gram22_run96_eq)))

def box23830_2_gram22 : Tree 12 := .close 105 0x7143437273427132437174514351425132515421215021305320321042a774a6a27676857385867576a48693715365b263b286726572635275327132745185315431b3215321502164b02150213053203210738576a498b37453b2538253715365727652753271324251b051405185315431b321502164b0b690b39021502130532053103210738576a4745365b2753243914351b251b051405185315431502164b091b0b6902150213053103210738575324391b05140515431502191b0215021305320321073857532b051502121505310
private theorem box23830_2_gram22_checked : box23830_2_gram22.checkToFrom row23830Orientation.signs (fun _ => false) box23830_2_gram21_left = true :=
  Tree.checkToFrom_close_eq box23830_2_gram22_run (by decide +kernel)

private theorem box23830_2_gram23_run : box23830_2_gram21_right.bind (run row23830Orientation.signs 0 0x0) = box23830_2_gram21_right :=
  run_from_zero row23830Orientation.signs 0 box23830_2_gram21_right

private def box23830_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_2_gram21_right 0 0 1 11 (133967693008527) false).map Grid.toRows)
private def box23830_2_gram23_left : Option (Grid 12) := box23830_2_gram23_leftRows.map Grid.ofRows
private theorem box23830_2_gram23_left_eq : splitChild? row23830Orientation.signs box23830_2_gram21_right 0 0 1 11 (133967693008527) false = box23830_2_gram23_left := by decide +kernel

private def box23830_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_2_gram21_right 0 0 1 11 (133967693008527) true).map Grid.toRows)
private def box23830_2_gram23_right : Option (Grid 12) := box23830_2_gram23_rightRows.map Grid.ofRows
private theorem box23830_2_gram23_right_eq : splitChild? row23830Orientation.signs box23830_2_gram21_right 0 0 1 11 (133967693008527) true = box23830_2_gram23_right := by decide +kernel

private def box23830_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram23_left.bind (run row23830Orientation.signs 2 0x405154b1))).map Grid.toRows)
private def box23830_2_gram24_run0 : Option (Grid 12) := box23830_2_gram24_run0Rows.map Grid.ofRows
private theorem box23830_2_gram24_run0_eq : (box23830_2_gram23_left.bind (run row23830Orientation.signs 2 0x405154b1)) = box23830_2_gram24_run0 := by decide +kernel

private theorem box23830_2_gram24_run : box23830_2_gram23_left.bind (run row23830Orientation.signs 2 0x405154b1) = box23830_2_gram24_run0 :=
  box23830_2_gram24_run0_eq

private def box23830_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_2_gram24_run0 0 0 0 5 (183316780378975) false).map Grid.toRows)
private def box23830_2_gram24_left : Option (Grid 12) := box23830_2_gram24_leftRows.map Grid.ofRows
private theorem box23830_2_gram24_left_eq : splitChild? row23830Orientation.signs box23830_2_gram24_run0 0 0 0 5 (183316780378975) false = box23830_2_gram24_left := by decide +kernel

private def box23830_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_2_gram24_run0 0 0 0 5 (183316780378975) true).map Grid.toRows)
private def box23830_2_gram24_right : Option (Grid 12) := box23830_2_gram24_rightRows.map Grid.ofRows
private theorem box23830_2_gram24_right_eq : splitChild? row23830Orientation.signs box23830_2_gram24_run0 0 0 0 5 (183316780378975) true = box23830_2_gram24_right := by decide +kernel

private def box23830_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram24_left.bind (run row23830Orientation.signs 19 0x94a6a940a072a27676a474537053753294b064b0b6904390321073857532b051405121505310))).map Grid.toRows)
private def box23830_2_gram25_run0 : Option (Grid 12) := box23830_2_gram25_run0Rows.map Grid.ofRows
private theorem box23830_2_gram25_run0_eq : (box23830_2_gram24_left.bind (run row23830Orientation.signs 19 0x94a6a940a072a27676a474537053753294b064b0b6904390321073857532b051405121505310)) = box23830_2_gram25_run0 := by decide +kernel

private theorem box23830_2_gram25_run : box23830_2_gram24_left.bind (run row23830Orientation.signs 19 0x94a6a940a072a27676a474537053753294b064b0b6904390321073857532b051405121505310) = box23830_2_gram25_run0 :=
  box23830_2_gram25_run0_eq

def box23830_2_gram25 : Tree 12 := .close 19 0x94a6a940a072a27676a474537053753294b064b0b6904390321073857532b051405121505310
private theorem box23830_2_gram25_checked : box23830_2_gram25.checkToFrom row23830Orientation.signs (fun _ => false) box23830_2_gram24_left = true :=
  Tree.checkToFrom_close_eq box23830_2_gram25_run (by decide +kernel)

private def box23830_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram24_right.bind (run row23830Orientation.signs 21 0x7385753232107385215375327385753264903210738521537532703294b0321021534351b05121505310))).map Grid.toRows)
private def box23830_2_gram26_run0 : Option (Grid 12) := box23830_2_gram26_run0Rows.map Grid.ofRows
private theorem box23830_2_gram26_run0_eq : (box23830_2_gram24_right.bind (run row23830Orientation.signs 21 0x7385753232107385215375327385753264903210738521537532703294b0321021534351b05121505310)) = box23830_2_gram26_run0 := by decide +kernel

private theorem box23830_2_gram26_run : box23830_2_gram24_right.bind (run row23830Orientation.signs 21 0x7385753232107385215375327385753264903210738521537532703294b0321021534351b05121505310) = box23830_2_gram26_run0 :=
  box23830_2_gram26_run0_eq

private def box23830_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_2_gram26_run0 0 0 1 11 (122146276700063) false).map Grid.toRows)
private def box23830_2_gram26_left : Option (Grid 12) := box23830_2_gram26_leftRows.map Grid.ofRows
private theorem box23830_2_gram26_left_eq : splitChild? row23830Orientation.signs box23830_2_gram26_run0 0 0 1 11 (122146276700063) false = box23830_2_gram26_left := by decide +kernel

private def box23830_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_2_gram26_run0 0 0 1 11 (122146276700063) true).map Grid.toRows)
private def box23830_2_gram26_right : Option (Grid 12) := box23830_2_gram26_rightRows.map Grid.ofRows
private theorem box23830_2_gram26_right_eq : splitChild? row23830Orientation.signs box23830_2_gram26_run0 0 0 1 11 (122146276700063) true = box23830_2_gram26_right := by decide +kernel

private def box23830_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram26_left.bind (run row23830Orientation.signs 23 0x42a6a296a94092404253a072a04194b0324042a6a27676a4a1647453425370534351405164b061b0b69054b1b051))).map Grid.toRows)
private def box23830_2_gram27_run0 : Option (Grid 12) := box23830_2_gram27_run0Rows.map Grid.ofRows
private theorem box23830_2_gram27_run0_eq : (box23830_2_gram26_left.bind (run row23830Orientation.signs 23 0x42a6a296a94092404253a072a04194b0324042a6a27676a4a1647453425370534351405164b061b0b69054b1b051)) = box23830_2_gram27_run0 := by decide +kernel

private theorem box23830_2_gram27_run : box23830_2_gram26_left.bind (run row23830Orientation.signs 23 0x42a6a296a94092404253a072a04194b0324042a6a27676a4a1647453425370534351405164b061b0b69054b1b051) = box23830_2_gram27_run0 :=
  box23830_2_gram27_run0_eq

def box23830_2_gram27 : Tree 12 := .close 23 0x42a6a296a94092404253a072a04194b0324042a6a27676a4a1647453425370534351405164b061b0b69054b1b051
private theorem box23830_2_gram27_checked : box23830_2_gram27.checkToFrom row23830Orientation.signs (fun _ => false) box23830_2_gram26_left = true :=
  Tree.checkToFrom_close_eq box23830_2_gram27_run (by decide +kernel)

private def box23830_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram26_right.bind (run row23830Orientation.signs 16 0x94a664b0a940a0724051a04194b0b690a276a1b476a474537053753254b1b051))).map Grid.toRows)
private def box23830_2_gram28_run0 : Option (Grid 12) := box23830_2_gram28_run0Rows.map Grid.ofRows
private theorem box23830_2_gram28_run0_eq : (box23830_2_gram26_right.bind (run row23830Orientation.signs 16 0x94a664b0a940a0724051a04194b0b690a276a1b476a474537053753254b1b051)) = box23830_2_gram28_run0 := by decide +kernel

private theorem box23830_2_gram28_run : box23830_2_gram26_right.bind (run row23830Orientation.signs 16 0x94a664b0a940a0724051a04194b0b690a276a1b476a474537053753254b1b051) = box23830_2_gram28_run0 :=
  box23830_2_gram28_run0_eq

def box23830_2_gram28 : Tree 12 := .close 16 0x94a664b0a940a0724051a04194b0b690a276a1b476a474537053753254b1b051
private theorem box23830_2_gram28_checked : box23830_2_gram28.checkToFrom row23830Orientation.signs (fun _ => false) box23830_2_gram26_right = true :=
  Tree.checkToFrom_close_eq box23830_2_gram28_run (by decide +kernel)

def box23830_2_gram26 : Tree 12 := .split 21 0x7385753232107385215375327385753264903210738521537532703294b0321021534351b05121505310 1 11 (122146276700063) box23830_2_gram27 box23830_2_gram28
private theorem box23830_2_gram26_checked : box23830_2_gram26.checkToFrom row23830Orientation.signs (fun _ => false) box23830_2_gram24_right = true :=
  Tree.checkToFrom_split_eq box23830_2_gram26_run box23830_2_gram26_left_eq box23830_2_gram26_right_eq box23830_2_gram27_checked box23830_2_gram28_checked

def box23830_2_gram24 : Tree 12 := .split 2 0x405154b1 0 5 (183316780378975) box23830_2_gram25 box23830_2_gram26
private theorem box23830_2_gram24_checked : box23830_2_gram24.checkToFrom row23830Orientation.signs (fun _ => false) box23830_2_gram23_left = true :=
  Tree.checkToFrom_split_eq box23830_2_gram24_run box23830_2_gram24_left_eq box23830_2_gram24_right_eq box23830_2_gram25_checked box23830_2_gram26_checked

private def box23830_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram23_right.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_2_gram29_run0 : Option (Grid 12) := box23830_2_gram29_run0Rows.map Grid.ofRows
private theorem box23830_2_gram29_run0_eq : (box23830_2_gram23_right.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_2_gram29_run0 := by decide +kernel

private theorem box23830_2_gram29_run : box23830_2_gram23_right.bind (run row23830Orientation.signs 1 0x54b1) = box23830_2_gram29_run0 :=
  box23830_2_gram29_run0_eq

private def box23830_2_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_2_gram29_run0 0 0 0 5 (183316780378975) false).map Grid.toRows)
private def box23830_2_gram29_left : Option (Grid 12) := box23830_2_gram29_leftRows.map Grid.ofRows
private theorem box23830_2_gram29_left_eq : splitChild? row23830Orientation.signs box23830_2_gram29_run0 0 0 0 5 (183316780378975) false = box23830_2_gram29_left := by decide +kernel

private def box23830_2_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_2_gram29_run0 0 0 0 5 (183316780378975) true).map Grid.toRows)
private def box23830_2_gram29_right : Option (Grid 12) := box23830_2_gram29_rightRows.map Grid.ofRows
private theorem box23830_2_gram29_right_eq : splitChild? row23830Orientation.signs box23830_2_gram29_run0 0 0 0 5 (183316780378975) true = box23830_2_gram29_right := by decide +kernel

private def box23830_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram29_left.bind (run row23830Orientation.signs 32 0x60a4a072a091a961a0416190a27691b576a4a16474537532439164b0705360b261b0b69061909540321091b57385b2537532b351b05140513250215095405310))).map Grid.toRows)
private def box23830_2_gram30_run0 : Option (Grid 12) := box23830_2_gram30_run0Rows.map Grid.ofRows
private theorem box23830_2_gram30_run0_eq : (box23830_2_gram29_left.bind (run row23830Orientation.signs 32 0x60a4a072a091a961a0416190a27691b576a4a16474537532439164b0705360b261b0b69061909540321091b57385b2537532b351b05140513250215095405310)) = box23830_2_gram30_run0 := by decide +kernel

private theorem box23830_2_gram30_run : box23830_2_gram29_left.bind (run row23830Orientation.signs 32 0x60a4a072a091a961a0416190a27691b576a4a16474537532439164b0705360b261b0b69061909540321091b57385b2537532b351b05140513250215095405310) = box23830_2_gram30_run0 :=
  box23830_2_gram30_run0_eq

def box23830_2_gram30 : Tree 12 := .close 32 0x60a4a072a091a961a0416190a27691b576a4a16474537532439164b0705360b261b0b69061909540321091b57385b2537532b351b05140513250215095405310
private theorem box23830_2_gram30_checked : box23830_2_gram30.checkToFrom row23830Orientation.signs (fun _ => false) box23830_2_gram29_left = true :=
  Tree.checkToFrom_close_eq box23830_2_gram30_run (by decide +kernel)

private def box23830_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram29_right.bind (run row23830Orientation.signs 19 0xb69032107385215360b2753264b0b690321021537385b25375323210b351b051405121505310))).map Grid.toRows)
private def box23830_2_gram31_run0 : Option (Grid 12) := box23830_2_gram31_run0Rows.map Grid.ofRows
private theorem box23830_2_gram31_run0_eq : (box23830_2_gram29_right.bind (run row23830Orientation.signs 19 0xb69032107385215360b2753264b0b690321021537385b25375323210b351b051405121505310)) = box23830_2_gram31_run0 := by decide +kernel

private theorem box23830_2_gram31_run : box23830_2_gram29_right.bind (run row23830Orientation.signs 19 0xb69032107385215360b2753264b0b690321021537385b25375323210b351b051405121505310) = box23830_2_gram31_run0 :=
  box23830_2_gram31_run0_eq

private def box23830_2_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_2_gram31_run0 0 0 1 11 (145789109316991) false).map Grid.toRows)
private def box23830_2_gram31_left : Option (Grid 12) := box23830_2_gram31_leftRows.map Grid.ofRows
private theorem box23830_2_gram31_left_eq : splitChild? row23830Orientation.signs box23830_2_gram31_run0 0 0 1 11 (145789109316991) false = box23830_2_gram31_left := by decide +kernel

private def box23830_2_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_2_gram31_run0 0 0 1 11 (145789109316991) true).map Grid.toRows)
private def box23830_2_gram31_right : Option (Grid 12) := box23830_2_gram31_rightRows.map Grid.ofRows
private theorem box23830_2_gram31_right_eq : splitChild? row23830Orientation.signs box23830_2_gram31_run0 0 0 1 11 (145789109316991) true = box23830_2_gram31_right := by decide +kernel

private def box23830_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram31_left.bind (run row23830Orientation.signs 32 0x50424051542042a774a6a27676a44253764264b0b6903240742042a6a27676a470947453425360b275324351405194b064b0b69097b842a6a276738576a498b37453b25360b2b732753254b1b351b051))).map Grid.toRows)
private def box23830_2_gram32_run0 : Option (Grid 12) := box23830_2_gram32_run0Rows.map Grid.ofRows
private theorem box23830_2_gram32_run0_eq : (box23830_2_gram31_left.bind (run row23830Orientation.signs 32 0x50424051542042a774a6a27676a44253764264b0b6903240742042a6a27676a470947453425360b275324351405194b064b0b69097b842a6a276738576a498b37453b25360b2b732753254b1b351b051)) = box23830_2_gram32_run0 := by decide +kernel

private def box23830_2_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram32_run0.bind (run row23830Orientation.signs 8 0x50424051542042a774a6a27676a44253))).map Grid.toRows)
private def box23830_2_gram32_run32 : Option (Grid 12) := box23830_2_gram32_run32Rows.map Grid.ofRows
private theorem box23830_2_gram32_run32_eq : (box23830_2_gram32_run0.bind (run row23830Orientation.signs 8 0x50424051542042a774a6a27676a44253)) = box23830_2_gram32_run32 := by decide +kernel

private theorem box23830_2_gram32_run : box23830_2_gram31_left.bind (run row23830Orientation.signs 40 0x50424051542042a774a6a27676a44253764264b0b6903240742042a6a27676a470947453425360b275324351405194b064b0b69097b842a6a276738576a498b37453b25360b2b732753254b1b351b051) = box23830_2_gram32_run32 :=
  run_from_eq row23830Orientation.signs 32 8 0x50424051542042a774a6a27676a44253764264b0b6903240742042a6a27676a470947453425360b275324351405194b064b0b69097b842a6a276738576a498b37453b25360b2b732753254b1b351b051 box23830_2_gram32_run0_eq (box23830_2_gram32_run32_eq)

def box23830_2_gram32 : Tree 12 := .close 40 0x50424051542042a774a6a27676a44253764264b0b6903240742042a6a27676a470947453425360b275324351405194b064b0b69097b842a6a276738576a498b37453b25360b2b732753254b1b351b051
private theorem box23830_2_gram32_checked : box23830_2_gram32.checkToFrom row23830Orientation.signs (fun _ => false) box23830_2_gram31_left = true :=
  Tree.checkToFrom_close_eq box23830_2_gram32_run (by decide +kernel)

private def box23830_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram31_right.bind (run row23830Orientation.signs 25 0x60a4a072a091a04164b0a27676a470947453a9614351405194b064b061b0b690619097b891b5a1b49583b75398b154b1b051))).map Grid.toRows)
private def box23830_2_gram33_run0 : Option (Grid 12) := box23830_2_gram33_run0Rows.map Grid.ofRows
private theorem box23830_2_gram33_run0_eq : (box23830_2_gram31_right.bind (run row23830Orientation.signs 25 0x60a4a072a091a04164b0a27676a470947453a9614351405194b064b061b0b690619097b891b5a1b49583b75398b154b1b051)) = box23830_2_gram33_run0 := by decide +kernel

private theorem box23830_2_gram33_run : box23830_2_gram31_right.bind (run row23830Orientation.signs 25 0x60a4a072a091a04164b0a27676a470947453a9614351405194b064b061b0b690619097b891b5a1b49583b75398b154b1b051) = box23830_2_gram33_run0 :=
  box23830_2_gram33_run0_eq

def box23830_2_gram33 : Tree 12 := .close 25 0x60a4a072a091a04164b0a27676a470947453a9614351405194b064b061b0b690619097b891b5a1b49583b75398b154b1b051
private theorem box23830_2_gram33_checked : box23830_2_gram33.checkToFrom row23830Orientation.signs (fun _ => false) box23830_2_gram31_right = true :=
  Tree.checkToFrom_close_eq box23830_2_gram33_run (by decide +kernel)

def box23830_2_gram31 : Tree 12 := .split 19 0xb69032107385215360b2753264b0b690321021537385b25375323210b351b051405121505310 1 11 (145789109316991) box23830_2_gram32 box23830_2_gram33
private theorem box23830_2_gram31_checked : box23830_2_gram31.checkToFrom row23830Orientation.signs (fun _ => false) box23830_2_gram29_right = true :=
  Tree.checkToFrom_split_eq box23830_2_gram31_run box23830_2_gram31_left_eq box23830_2_gram31_right_eq box23830_2_gram32_checked box23830_2_gram33_checked

def box23830_2_gram29 : Tree 12 := .split 1 0x54b1 0 5 (183316780378975) box23830_2_gram30 box23830_2_gram31
private theorem box23830_2_gram29_checked : box23830_2_gram29.checkToFrom row23830Orientation.signs (fun _ => false) box23830_2_gram23_right = true :=
  Tree.checkToFrom_split_eq box23830_2_gram29_run box23830_2_gram29_left_eq box23830_2_gram29_right_eq box23830_2_gram30_checked box23830_2_gram31_checked

def box23830_2_gram23 : Tree 12 := .split 0 0x0 1 11 (133967693008527) box23830_2_gram24 box23830_2_gram29
private theorem box23830_2_gram23_checked : box23830_2_gram23.checkToFrom row23830Orientation.signs (fun _ => false) box23830_2_gram21_right = true :=
  Tree.checkToFrom_split_eq box23830_2_gram23_run box23830_2_gram23_left_eq box23830_2_gram23_right_eq box23830_2_gram24_checked box23830_2_gram29_checked

def box23830_2_gram21 : Tree 12 := .split 4 0x439191b054b1b051 0 5 (161737369898638) box23830_2_gram22 box23830_2_gram23
private theorem box23830_2_gram21_checked : box23830_2_gram21.checkToFrom row23830Orientation.signs (fun _ => false) box23830_2_gram20_left = true :=
  Tree.checkToFrom_split_eq box23830_2_gram21_run box23830_2_gram21_left_eq box23830_2_gram21_right_eq box23830_2_gram22_checked box23830_2_gram23_checked

private def box23830_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_gram20_right.bind (run row23830Orientation.signs 3 0xb031b39898b1))).map Grid.toRows)
private def box23830_2_gram34_run0 : Option (Grid 12) := box23830_2_gram34_run0Rows.map Grid.ofRows
private theorem box23830_2_gram34_run0_eq : (box23830_2_gram20_right.bind (run row23830Orientation.signs 3 0xb031b39898b1)) = box23830_2_gram34_run0 := by decide +kernel

private theorem box23830_2_gram34_run : box23830_2_gram20_right.bind (run row23830Orientation.signs 3 0xb031b39898b1) = box23830_2_gram34_run0 :=
  box23830_2_gram34_run0_eq

def box23830_2_gram34 : Tree 12 := .close 3 0xb031b39898b1
private theorem box23830_2_gram34_checked : box23830_2_gram34.checkToFrom row23830Orientation.signs (fun _ => false) box23830_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box23830_2_gram34_run (by decide +kernel)

def box23830_2_gram20 : Tree 12 := .split 15 0x502121303210215321303210215321303210215321303210215321303210 1 11 (157610525625455) box23830_2_gram21 box23830_2_gram34
theorem box23830_2_gram20_checked : box23830_2_gram20.checkToFrom row23830Orientation.signs (fun _ => false) box23830_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box23830_2_gram20_run box23830_2_gram20_left_eq box23830_2_gram20_right_eq box23830_2_gram21_checked box23830_2_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
