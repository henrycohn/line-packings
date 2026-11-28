module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box01.Bounds

/-! # Gram checks for row 23830 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23830_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram0_right.bind (run row23830Orientation.signs 20 0x73855021213032102153753232107385213032102153753221303210215321303210215321303210))).map Grid.toRows)
private def box23830_1_gram16_run0 : Option (Grid 12) := box23830_1_gram16_run0Rows.map Grid.ofRows
private theorem box23830_1_gram16_run0_eq : (box23830_1_gram0_right.bind (run row23830Orientation.signs 20 0x73855021213032102153753232107385213032102153753221303210215321303210215321303210)) = box23830_1_gram16_run0 := by decide +kernel

private theorem box23830_1_gram16_run : box23830_1_gram0_right.bind (run row23830Orientation.signs 20 0x73855021213032102153753232107385213032102153753221303210215321303210215321303210) = box23830_1_gram16_run0 :=
  box23830_1_gram16_run0_eq

private def box23830_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_1_gram16_run0 0 0 1 11 (157065249771694) false).map Grid.toRows)
private def box23830_1_gram16_left : Option (Grid 12) := box23830_1_gram16_leftRows.map Grid.ofRows
private theorem box23830_1_gram16_left_eq : splitChild? row23830Orientation.signs box23830_1_gram16_run0 0 0 1 11 (157065249771694) false = box23830_1_gram16_left := by decide +kernel

private def box23830_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_1_gram16_run0 0 0 1 11 (157065249771694) true).map Grid.toRows)
private def box23830_1_gram16_right : Option (Grid 12) := box23830_1_gram16_rightRows.map Grid.ofRows
private theorem box23830_1_gram16_right_eq : splitChild? row23830Orientation.signs box23830_1_gram16_run0 0 0 1 11 (157065249771694) true = box23830_1_gram16_right := by decide +kernel

private def box23830_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram16_left.bind (run row23830Orientation.signs 5 0x439191b0b69054b1b051))).map Grid.toRows)
private def box23830_1_gram17_run0 : Option (Grid 12) := box23830_1_gram17_run0Rows.map Grid.ofRows
private theorem box23830_1_gram17_run0_eq : (box23830_1_gram16_left.bind (run row23830Orientation.signs 5 0x439191b0b69054b1b051)) = box23830_1_gram17_run0 := by decide +kernel

private theorem box23830_1_gram17_run : box23830_1_gram16_left.bind (run row23830Orientation.signs 5 0x439191b0b69054b1b051) = box23830_1_gram17_run0 :=
  box23830_1_gram17_run0_eq

private def box23830_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_1_gram17_run0 0 0 0 5 (161330786046403) false).map Grid.toRows)
private def box23830_1_gram17_left : Option (Grid 12) := box23830_1_gram17_leftRows.map Grid.ofRows
private theorem box23830_1_gram17_left_eq : splitChild? row23830Orientation.signs box23830_1_gram17_run0 0 0 0 5 (161330786046403) false = box23830_1_gram17_left := by decide +kernel

private def box23830_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_1_gram17_run0 0 0 0 5 (161330786046403) true).map Grid.toRows)
private def box23830_1_gram17_right : Option (Grid 12) := box23830_1_gram17_rightRows.map Grid.ofRows
private theorem box23830_1_gram17_right_eq : splitChild? row23830Orientation.signs box23830_1_gram17_run0 0 0 0 5 (161330786046403) true = box23830_1_gram17_right := by decide +kernel

private def box23830_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram17_left.bind (run row23830Orientation.signs 32 0x742042a774a6a296a2767685867576a4869365b263b286726572635275327032745142514051853154317621b32164b0b690215021305320531092103210738576a498b37453b253825371536572753271324391b05140515431b321502164b091b0b690b39021502130532053103210738576a47453753243914351b251b051405185315431502164b091b0b6902150213053103210738575324391b05140515431502191b02150213053203210738561b27532b251b051502121505310))).map Grid.toRows)
private def box23830_1_gram18_run0 : Option (Grid 12) := box23830_1_gram18_run0Rows.map Grid.ofRows
private theorem box23830_1_gram18_run0_eq : (box23830_1_gram17_left.bind (run row23830Orientation.signs 32 0x742042a774a6a296a2767685867576a4869365b263b286726572635275327032745142514051853154317621b32164b0b690215021305320531092103210738576a498b37453b253825371536572753271324391b05140515431b321502164b091b0b690b39021502130532053103210738576a47453753243914351b251b051405185315431502164b091b0b6902150213053103210738575324391b05140515431502191b02150213053203210738561b27532b251b051502121505310)) = box23830_1_gram18_run0 := by decide +kernel

private def box23830_1_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram18_run0.bind (run row23830Orientation.signs 32 0x742042a774a6a296a2767685867576a4869365b263b286726572635275327032745142514051853154317621b32164b0b690215021305320531092103210738576a498b37453b253825371536572753271324391b05140515431b321502164b091b0b690b39021502130532053103210738576a47453753243914351b251))).map Grid.toRows)
private def box23830_1_gram18_run32 : Option (Grid 12) := box23830_1_gram18_run32Rows.map Grid.ofRows
private theorem box23830_1_gram18_run32_eq : (box23830_1_gram18_run0.bind (run row23830Orientation.signs 32 0x742042a774a6a296a2767685867576a4869365b263b286726572635275327032745142514051853154317621b32164b0b690215021305320531092103210738576a498b37453b253825371536572753271324391b05140515431b321502164b091b0b690b39021502130532053103210738576a47453753243914351b251)) = box23830_1_gram18_run32 := by decide +kernel

private def box23830_1_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram18_run32.bind (run row23830Orientation.signs 31 0x742042a774a6a296a2767685867576a4869365b263b286726572635275327032745142514051853154317621b32164b0b690215021305320531092103210))).map Grid.toRows)
private def box23830_1_gram18_run64 : Option (Grid 12) := box23830_1_gram18_run64Rows.map Grid.ofRows
private theorem box23830_1_gram18_run64_eq : (box23830_1_gram18_run32.bind (run row23830Orientation.signs 31 0x742042a774a6a296a2767685867576a4869365b263b286726572635275327032745142514051853154317621b32164b0b690215021305320531092103210)) = box23830_1_gram18_run64 := by decide +kernel

private theorem box23830_1_gram18_run : box23830_1_gram17_left.bind (run row23830Orientation.signs 95 0x742042a774a6a296a2767685867576a4869365b263b286726572635275327032745142514051853154317621b32164b0b690215021305320531092103210738576a498b37453b253825371536572753271324391b05140515431b321502164b091b0b690b39021502130532053103210738576a47453753243914351b251b051405185315431502164b091b0b6902150213053103210738575324391b05140515431502191b02150213053203210738561b27532b251b051502121505310) = box23830_1_gram18_run64 :=
  run_from_eq row23830Orientation.signs 32 63 0x742042a774a6a296a2767685867576a4869365b263b286726572635275327032745142514051853154317621b32164b0b690215021305320531092103210738576a498b37453b253825371536572753271324391b05140515431b321502164b091b0b690b39021502130532053103210738576a47453753243914351b251b051405185315431502164b091b0b6902150213053103210738575324391b05140515431502191b02150213053203210738561b27532b251b051502121505310 box23830_1_gram18_run0_eq (run_from_eq row23830Orientation.signs 32 31 0x742042a774a6a296a2767685867576a4869365b263b286726572635275327032745142514051853154317621b32164b0b690215021305320531092103210738576a498b37453b253825371536572753271324391b05140515431b321502164b091b0b690b39021502130532053103210738576a47453753243914351b251 box23830_1_gram18_run32_eq (box23830_1_gram18_run64_eq))

def box23830_1_gram18 : Tree 12 := .close 95 0x742042a774a6a296a2767685867576a4869365b263b286726572635275327032745142514051853154317621b32164b0b690215021305320531092103210738576a498b37453b253825371536572753271324391b05140515431b321502164b091b0b690b39021502130532053103210738576a47453753243914351b251b051405185315431502164b091b0b6902150213053103210738575324391b05140515431502191b02150213053203210738561b27532b251b051502121505310
private theorem box23830_1_gram18_checked : box23830_1_gram18.checkToFrom row23830Orientation.signs (fun _ => false) box23830_1_gram17_left = true :=
  Tree.checkToFrom_close_eq box23830_1_gram18_run (by decide +kernel)

private def box23830_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram17_right.bind (run row23830Orientation.signs 1 0x7032))).map Grid.toRows)
private def box23830_1_gram19_run0 : Option (Grid 12) := box23830_1_gram19_run0Rows.map Grid.ofRows
private theorem box23830_1_gram19_run0_eq : (box23830_1_gram17_right.bind (run row23830Orientation.signs 1 0x7032)) = box23830_1_gram19_run0 := by decide +kernel

private theorem box23830_1_gram19_run : box23830_1_gram17_right.bind (run row23830Orientation.signs 1 0x7032) = box23830_1_gram19_run0 :=
  box23830_1_gram19_run0_eq

private def box23830_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_1_gram19_run0 0 0 1 11 (133334497181351) false).map Grid.toRows)
private def box23830_1_gram19_left : Option (Grid 12) := box23830_1_gram19_leftRows.map Grid.ofRows
private theorem box23830_1_gram19_left_eq : splitChild? row23830Orientation.signs box23830_1_gram19_run0 0 0 1 11 (133334497181351) false = box23830_1_gram19_left := by decide +kernel

private def box23830_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_1_gram19_run0 0 0 1 11 (133334497181351) true).map Grid.toRows)
private def box23830_1_gram19_right : Option (Grid 12) := box23830_1_gram19_rightRows.map Grid.ofRows
private theorem box23830_1_gram19_right_eq : splitChild? row23830Orientation.signs box23830_1_gram19_run0 0 0 1 11 (133334497181351) true = box23830_1_gram19_right := by decide +kernel

private def box23830_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram19_left.bind (run row23830Orientation.signs 3 0x4251405154b1))).map Grid.toRows)
private def box23830_1_gram20_run0 : Option (Grid 12) := box23830_1_gram20_run0Rows.map Grid.ofRows
private theorem box23830_1_gram20_run0_eq : (box23830_1_gram19_left.bind (run row23830Orientation.signs 3 0x4251405154b1)) = box23830_1_gram20_run0 := by decide +kernel

private theorem box23830_1_gram20_run : box23830_1_gram19_left.bind (run row23830Orientation.signs 3 0x4251405154b1) = box23830_1_gram20_run0 :=
  box23830_1_gram20_run0_eq

private def box23830_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_1_gram20_run0 0 0 0 5 (182928770499391) false).map Grid.toRows)
private def box23830_1_gram20_left : Option (Grid 12) := box23830_1_gram20_leftRows.map Grid.ofRows
private theorem box23830_1_gram20_left_eq : splitChild? row23830Orientation.signs box23830_1_gram20_run0 0 0 0 5 (182928770499391) false = box23830_1_gram20_left := by decide +kernel

private def box23830_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_1_gram20_run0 0 0 0 5 (182928770499391) true).map Grid.toRows)
private def box23830_1_gram20_right : Option (Grid 12) := box23830_1_gram20_rightRows.map Grid.ofRows
private theorem box23830_1_gram20_right_eq : splitChild? row23830Orientation.signs box23830_1_gram20_run0 0 0 0 5 (182928770499391) true = box23830_1_gram20_right := by decide +kernel

private def box23830_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram20_left.bind (run row23830Orientation.signs 29 0xa296a940924042a6a27676a4a07270326490742042a6a276738576a474537053753294b064b0b69043904250321073857532b051405121505310))).map Grid.toRows)
private def box23830_1_gram21_run0 : Option (Grid 12) := box23830_1_gram21_run0Rows.map Grid.ofRows
private theorem box23830_1_gram21_run0_eq : (box23830_1_gram20_left.bind (run row23830Orientation.signs 29 0xa296a940924042a6a27676a4a07270326490742042a6a276738576a474537053753294b064b0b69043904250321073857532b051405121505310)) = box23830_1_gram21_run0 := by decide +kernel

private theorem box23830_1_gram21_run : box23830_1_gram20_left.bind (run row23830Orientation.signs 29 0xa296a940924042a6a27676a4a07270326490742042a6a276738576a474537053753294b064b0b69043904250321073857532b051405121505310) = box23830_1_gram21_run0 :=
  box23830_1_gram21_run0_eq

def box23830_1_gram21 : Tree 12 := .close 29 0xa296a940924042a6a27676a4a07270326490742042a6a276738576a474537053753294b064b0b69043904250321073857532b051405121505310
private theorem box23830_1_gram21_checked : box23830_1_gram21.checkToFrom row23830Orientation.signs (fun _ => false) box23830_1_gram20_left = true :=
  Tree.checkToFrom_close_eq box23830_1_gram21_run (by decide +kernel)

private def box23830_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram20_right.bind (run row23830Orientation.signs 10 0x64907385753294b0321021534351b05121505310))).map Grid.toRows)
private def box23830_1_gram22_run0 : Option (Grid 12) := box23830_1_gram22_run0Rows.map Grid.ofRows
private theorem box23830_1_gram22_run0_eq : (box23830_1_gram20_right.bind (run row23830Orientation.signs 10 0x64907385753294b0321021534351b05121505310)) = box23830_1_gram22_run0 := by decide +kernel

private theorem box23830_1_gram22_run : box23830_1_gram20_right.bind (run row23830Orientation.signs 10 0x64907385753294b0321021534351b05121505310) = box23830_1_gram22_run0 :=
  box23830_1_gram22_run0_eq

private def box23830_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_1_gram22_run0 0 0 1 11 (121469120886180) false).map Grid.toRows)
private def box23830_1_gram22_left : Option (Grid 12) := box23830_1_gram22_leftRows.map Grid.ofRows
private theorem box23830_1_gram22_left_eq : splitChild? row23830Orientation.signs box23830_1_gram22_run0 0 0 1 11 (121469120886180) false = box23830_1_gram22_left := by decide +kernel

private def box23830_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_1_gram22_run0 0 0 1 11 (121469120886180) true).map Grid.toRows)
private def box23830_1_gram22_right : Option (Grid 12) := box23830_1_gram22_rightRows.map Grid.ofRows
private theorem box23830_1_gram22_right_eq : splitChild? row23830Orientation.signs box23830_1_gram22_run0 0 0 1 11 (121469120886180) true = box23830_1_gram22_right := by decide +kernel

private def box23830_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram22_left.bind (run row23830Orientation.signs 21 0x42a6a296a940924042a6a276a07676a474534253a0724351405164b0b690a27676a47453705354b1b051))).map Grid.toRows)
private def box23830_1_gram23_run0 : Option (Grid 12) := box23830_1_gram23_run0Rows.map Grid.ofRows
private theorem box23830_1_gram23_run0_eq : (box23830_1_gram22_left.bind (run row23830Orientation.signs 21 0x42a6a296a940924042a6a276a07676a474534253a0724351405164b0b690a27676a47453705354b1b051)) = box23830_1_gram23_run0 := by decide +kernel

private theorem box23830_1_gram23_run : box23830_1_gram22_left.bind (run row23830Orientation.signs 21 0x42a6a296a940924042a6a276a07676a474534253a0724351405164b0b690a27676a47453705354b1b051) = box23830_1_gram23_run0 :=
  box23830_1_gram23_run0_eq

def box23830_1_gram23 : Tree 12 := .close 21 0x42a6a296a940924042a6a276a07676a474534253a0724351405164b0b690a27676a47453705354b1b051
private theorem box23830_1_gram23_checked : box23830_1_gram23.checkToFrom row23830Orientation.signs (fun _ => false) box23830_1_gram22_left = true :=
  Tree.checkToFrom_close_eq box23830_1_gram23_run (by decide +kernel)

private def box23830_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram22_right.bind (run row23830Orientation.signs 25 0xa296a27676a4764264b0a940924042a6a27676a47453a07243514051a04194b064b0b690a276a1b476a47453705354b1b051))).map Grid.toRows)
private def box23830_1_gram24_run0 : Option (Grid 12) := box23830_1_gram24_run0Rows.map Grid.ofRows
private theorem box23830_1_gram24_run0_eq : (box23830_1_gram22_right.bind (run row23830Orientation.signs 25 0xa296a27676a4764264b0a940924042a6a27676a47453a07243514051a04194b064b0b690a276a1b476a47453705354b1b051)) = box23830_1_gram24_run0 := by decide +kernel

private theorem box23830_1_gram24_run : box23830_1_gram22_right.bind (run row23830Orientation.signs 25 0xa296a27676a4764264b0a940924042a6a27676a47453a07243514051a04194b064b0b690a276a1b476a47453705354b1b051) = box23830_1_gram24_run0 :=
  box23830_1_gram24_run0_eq

def box23830_1_gram24 : Tree 12 := .close 25 0xa296a27676a4764264b0a940924042a6a27676a47453a07243514051a04194b064b0b690a276a1b476a47453705354b1b051
private theorem box23830_1_gram24_checked : box23830_1_gram24.checkToFrom row23830Orientation.signs (fun _ => false) box23830_1_gram22_right = true :=
  Tree.checkToFrom_close_eq box23830_1_gram24_run (by decide +kernel)

def box23830_1_gram22 : Tree 12 := .split 10 0x64907385753294b0321021534351b05121505310 1 11 (121469120886180) box23830_1_gram23 box23830_1_gram24
private theorem box23830_1_gram22_checked : box23830_1_gram22.checkToFrom row23830Orientation.signs (fun _ => false) box23830_1_gram20_right = true :=
  Tree.checkToFrom_split_eq box23830_1_gram22_run box23830_1_gram22_left_eq box23830_1_gram22_right_eq box23830_1_gram23_checked box23830_1_gram24_checked

def box23830_1_gram20 : Tree 12 := .split 3 0x4251405154b1 0 5 (182928770499391) box23830_1_gram21 box23830_1_gram22
private theorem box23830_1_gram20_checked : box23830_1_gram20.checkToFrom row23830Orientation.signs (fun _ => false) box23830_1_gram19_left = true :=
  Tree.checkToFrom_split_eq box23830_1_gram20_run box23830_1_gram20_left_eq box23830_1_gram20_right_eq box23830_1_gram21_checked box23830_1_gram22_checked

private def box23830_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram19_right.bind (run row23830Orientation.signs 3 0x435154b1b251))).map Grid.toRows)
private def box23830_1_gram25_run0 : Option (Grid 12) := box23830_1_gram25_run0Rows.map Grid.ofRows
private theorem box23830_1_gram25_run0_eq : (box23830_1_gram19_right.bind (run row23830Orientation.signs 3 0x435154b1b251)) = box23830_1_gram25_run0 := by decide +kernel

private theorem box23830_1_gram25_run : box23830_1_gram19_right.bind (run row23830Orientation.signs 3 0x435154b1b251) = box23830_1_gram25_run0 :=
  box23830_1_gram25_run0_eq

private def box23830_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_1_gram25_run0 0 0 0 5 (182928770499391) false).map Grid.toRows)
private def box23830_1_gram25_left : Option (Grid 12) := box23830_1_gram25_leftRows.map Grid.ofRows
private theorem box23830_1_gram25_left_eq : splitChild? row23830Orientation.signs box23830_1_gram25_run0 0 0 0 5 (182928770499391) false = box23830_1_gram25_left := by decide +kernel

private def box23830_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_1_gram25_run0 0 0 0 5 (182928770499391) true).map Grid.toRows)
private def box23830_1_gram25_right : Option (Grid 12) := box23830_1_gram25_rightRows.map Grid.ofRows
private theorem box23830_1_gram25_right_eq : splitChild? row23830Orientation.signs box23830_1_gram25_run0 0 0 0 5 (182928770499391) true = box23830_1_gram25_right := by decide +kernel

private def box23830_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram25_left.bind (run row23830Orientation.signs 23 0x60a4a072a091a961a041a27676a4a194a16474537053753294b064b061b0b690619091b57385b051405195405310))).map Grid.toRows)
private def box23830_1_gram26_run0 : Option (Grid 12) := box23830_1_gram26_run0Rows.map Grid.ofRows
private theorem box23830_1_gram26_run0_eq : (box23830_1_gram25_left.bind (run row23830Orientation.signs 23 0x60a4a072a091a961a041a27676a4a194a16474537053753294b064b061b0b690619091b57385b051405195405310)) = box23830_1_gram26_run0 := by decide +kernel

private theorem box23830_1_gram26_run : box23830_1_gram25_left.bind (run row23830Orientation.signs 23 0x60a4a072a091a961a041a27676a4a194a16474537053753294b064b061b0b690619091b57385b051405195405310) = box23830_1_gram26_run0 :=
  box23830_1_gram26_run0_eq

def box23830_1_gram26 : Tree 12 := .close 23 0x60a4a072a091a961a041a27676a4a194a16474537053753294b064b061b0b690619091b57385b051405195405310
private theorem box23830_1_gram26_checked : box23830_1_gram26.checkToFrom row23830Orientation.signs (fun _ => false) box23830_1_gram25_left = true :=
  Tree.checkToFrom_close_eq box23830_1_gram26_run (by decide +kernel)

private def box23830_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram25_right.bind (run row23830Orientation.signs 32 0x94a6a940a072a27676a4709474537532439164b0b69097b891b5738560b2b7327532b690954032107385b253215360b2753294b0321098b3b2532153b351b051405121505310))).map Grid.toRows)
private def box23830_1_gram27_run0 : Option (Grid 12) := box23830_1_gram27_run0Rows.map Grid.ofRows
private theorem box23830_1_gram27_run0_eq : (box23830_1_gram25_right.bind (run row23830Orientation.signs 32 0x94a6a940a072a27676a4709474537532439164b0b69097b891b5738560b2b7327532b690954032107385b253215360b2753294b0321098b3b2532153b351b051405121505310)) = box23830_1_gram27_run0 := by decide +kernel

private def box23830_1_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram27_run0.bind (run row23830Orientation.signs 3 0x94a6a940a072))).map Grid.toRows)
private def box23830_1_gram27_run32 : Option (Grid 12) := box23830_1_gram27_run32Rows.map Grid.ofRows
private theorem box23830_1_gram27_run32_eq : (box23830_1_gram27_run0.bind (run row23830Orientation.signs 3 0x94a6a940a072)) = box23830_1_gram27_run32 := by decide +kernel

private theorem box23830_1_gram27_run : box23830_1_gram25_right.bind (run row23830Orientation.signs 35 0x94a6a940a072a27676a4709474537532439164b0b69097b891b5738560b2b7327532b690954032107385b253215360b2753294b0321098b3b2532153b351b051405121505310) = box23830_1_gram27_run32 :=
  run_from_eq row23830Orientation.signs 32 3 0x94a6a940a072a27676a4709474537532439164b0b69097b891b5738560b2b7327532b690954032107385b253215360b2753294b0321098b3b2532153b351b051405121505310 box23830_1_gram27_run0_eq (box23830_1_gram27_run32_eq)

def box23830_1_gram27 : Tree 12 := .close 35 0x94a6a940a072a27676a4709474537532439164b0b69097b891b5738560b2b7327532b690954032107385b253215360b2753294b0321098b3b2532153b351b051405121505310
private theorem box23830_1_gram27_checked : box23830_1_gram27.checkToFrom row23830Orientation.signs (fun _ => false) box23830_1_gram25_right = true :=
  Tree.checkToFrom_close_eq box23830_1_gram27_run (by decide +kernel)

def box23830_1_gram25 : Tree 12 := .split 3 0x435154b1b251 0 5 (182928770499391) box23830_1_gram26 box23830_1_gram27
private theorem box23830_1_gram25_checked : box23830_1_gram25.checkToFrom row23830Orientation.signs (fun _ => false) box23830_1_gram19_right = true :=
  Tree.checkToFrom_split_eq box23830_1_gram25_run box23830_1_gram25_left_eq box23830_1_gram25_right_eq box23830_1_gram26_checked box23830_1_gram27_checked

def box23830_1_gram19 : Tree 12 := .split 1 0x7032 1 11 (133334497181351) box23830_1_gram20 box23830_1_gram25
private theorem box23830_1_gram19_checked : box23830_1_gram19.checkToFrom row23830Orientation.signs (fun _ => false) box23830_1_gram17_right = true :=
  Tree.checkToFrom_split_eq box23830_1_gram19_run box23830_1_gram19_left_eq box23830_1_gram19_right_eq box23830_1_gram20_checked box23830_1_gram25_checked

def box23830_1_gram17 : Tree 12 := .split 5 0x439191b0b69054b1b051 0 5 (161330786046403) box23830_1_gram18 box23830_1_gram19
private theorem box23830_1_gram17_checked : box23830_1_gram17.checkToFrom row23830Orientation.signs (fun _ => false) box23830_1_gram16_left = true :=
  Tree.checkToFrom_split_eq box23830_1_gram17_run box23830_1_gram17_left_eq box23830_1_gram17_right_eq box23830_1_gram18_checked box23830_1_gram19_checked

private def box23830_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram16_right.bind (run row23830Orientation.signs 2 0xb39898b1))).map Grid.toRows)
private def box23830_1_gram28_run0 : Option (Grid 12) := box23830_1_gram28_run0Rows.map Grid.ofRows
private theorem box23830_1_gram28_run0_eq : (box23830_1_gram16_right.bind (run row23830Orientation.signs 2 0xb39898b1)) = box23830_1_gram28_run0 := by decide +kernel

private theorem box23830_1_gram28_run : box23830_1_gram16_right.bind (run row23830Orientation.signs 2 0xb39898b1) = box23830_1_gram28_run0 :=
  box23830_1_gram28_run0_eq

private def box23830_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_1_gram28_run0 0 0 0 5 (161516945631298) false).map Grid.toRows)
private def box23830_1_gram28_left : Option (Grid 12) := box23830_1_gram28_leftRows.map Grid.ofRows
private theorem box23830_1_gram28_left_eq : splitChild? row23830Orientation.signs box23830_1_gram28_run0 0 0 0 5 (161516945631298) false = box23830_1_gram28_left := by decide +kernel

private def box23830_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_1_gram28_run0 0 0 0 5 (161516945631298) true).map Grid.toRows)
private def box23830_1_gram28_right : Option (Grid 12) := box23830_1_gram28_rightRows.map Grid.ofRows
private theorem box23830_1_gram28_right_eq : splitChild? row23830Orientation.signs box23830_1_gram28_run0 0 0 0 5 (161516945631298) true = box23830_1_gram28_right := by decide +kernel

private def box23830_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram28_left.bind (run row23830Orientation.signs 2 0xb5315310))).map Grid.toRows)
private def box23830_1_gram29_run0 : Option (Grid 12) := box23830_1_gram29_run0Rows.map Grid.ofRows
private theorem box23830_1_gram29_run0_eq : (box23830_1_gram28_left.bind (run row23830Orientation.signs 2 0xb5315310)) = box23830_1_gram29_run0 := by decide +kernel

private theorem box23830_1_gram29_run : box23830_1_gram28_left.bind (run row23830Orientation.signs 2 0xb5315310) = box23830_1_gram29_run0 :=
  box23830_1_gram29_run0_eq

def box23830_1_gram29 : Tree 12 := .close 2 0xb5315310
private theorem box23830_1_gram29_checked : box23830_1_gram29.checkToFrom row23830Orientation.signs (fun _ => false) box23830_1_gram28_left = true :=
  Tree.checkToFrom_close_eq box23830_1_gram29_run (by decide +kernel)

private theorem box23830_1_gram30_run : box23830_1_gram28_right.bind (run row23830Orientation.signs 0 0x0) = box23830_1_gram28_right :=
  run_from_zero row23830Orientation.signs 0 box23830_1_gram28_right

private def box23830_1_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_1_gram28_right 0 0 0 5 (183021850291838) false).map Grid.toRows)
private def box23830_1_gram30_left : Option (Grid 12) := box23830_1_gram30_leftRows.map Grid.ofRows
private theorem box23830_1_gram30_left_eq : splitChild? row23830Orientation.signs box23830_1_gram28_right 0 0 0 5 (183021850291838) false = box23830_1_gram30_left := by decide +kernel

private def box23830_1_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_1_gram28_right 0 0 0 5 (183021850291838) true).map Grid.toRows)
private def box23830_1_gram30_right : Option (Grid 12) := box23830_1_gram30_rightRows.map Grid.ofRows
private theorem box23830_1_gram30_right_eq : splitChild? row23830Orientation.signs box23830_1_gram28_right 0 0 0 5 (183021850291838) true = box23830_1_gram30_right := by decide +kernel

private def box23830_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram30_left.bind (run row23830Orientation.signs 5 0xb531b39898b3b3515310))).map Grid.toRows)
private def box23830_1_gram31_run0 : Option (Grid 12) := box23830_1_gram31_run0Rows.map Grid.ofRows
private theorem box23830_1_gram31_run0_eq : (box23830_1_gram30_left.bind (run row23830Orientation.signs 5 0xb531b39898b3b3515310)) = box23830_1_gram31_run0 := by decide +kernel

private theorem box23830_1_gram31_run : box23830_1_gram30_left.bind (run row23830Orientation.signs 5 0xb531b39898b3b3515310) = box23830_1_gram31_run0 :=
  box23830_1_gram31_run0_eq

def box23830_1_gram31 : Tree 12 := .close 5 0xb531b39898b3b3515310
private theorem box23830_1_gram31_checked : box23830_1_gram31.checkToFrom row23830Orientation.signs (fun _ => false) box23830_1_gram30_left = true :=
  Tree.checkToFrom_close_eq box23830_1_gram31_run (by decide +kernel)

private def box23830_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram30_right.bind (run row23830Orientation.signs 5 0xb031b39898b3b3515310))).map Grid.toRows)
private def box23830_1_gram32_run0 : Option (Grid 12) := box23830_1_gram32_run0Rows.map Grid.ofRows
private theorem box23830_1_gram32_run0_eq : (box23830_1_gram30_right.bind (run row23830Orientation.signs 5 0xb031b39898b3b3515310)) = box23830_1_gram32_run0 := by decide +kernel

private theorem box23830_1_gram32_run : box23830_1_gram30_right.bind (run row23830Orientation.signs 5 0xb031b39898b3b3515310) = box23830_1_gram32_run0 :=
  box23830_1_gram32_run0_eq

def box23830_1_gram32 : Tree 12 := .close 5 0xb031b39898b3b3515310
private theorem box23830_1_gram32_checked : box23830_1_gram32.checkToFrom row23830Orientation.signs (fun _ => false) box23830_1_gram30_right = true :=
  Tree.checkToFrom_close_eq box23830_1_gram32_run (by decide +kernel)

def box23830_1_gram30 : Tree 12 := .split 0 0x0 0 5 (183021850291838) box23830_1_gram31 box23830_1_gram32
private theorem box23830_1_gram30_checked : box23830_1_gram30.checkToFrom row23830Orientation.signs (fun _ => false) box23830_1_gram28_right = true :=
  Tree.checkToFrom_split_eq box23830_1_gram30_run box23830_1_gram30_left_eq box23830_1_gram30_right_eq box23830_1_gram31_checked box23830_1_gram32_checked

def box23830_1_gram28 : Tree 12 := .split 2 0xb39898b1 0 5 (161516945631298) box23830_1_gram29 box23830_1_gram30
private theorem box23830_1_gram28_checked : box23830_1_gram28.checkToFrom row23830Orientation.signs (fun _ => false) box23830_1_gram16_right = true :=
  Tree.checkToFrom_split_eq box23830_1_gram28_run box23830_1_gram28_left_eq box23830_1_gram28_right_eq box23830_1_gram29_checked box23830_1_gram30_checked

def box23830_1_gram16 : Tree 12 := .split 20 0x73855021213032102153753232107385213032102153753221303210215321303210215321303210 1 11 (157065249771694) box23830_1_gram17 box23830_1_gram28
theorem box23830_1_gram16_checked : box23830_1_gram16.checkToFrom row23830Orientation.signs (fun _ => false) box23830_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box23830_1_gram16_run box23830_1_gram16_left_eq box23830_1_gram16_right_eq box23830_1_gram17_checked box23830_1_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
