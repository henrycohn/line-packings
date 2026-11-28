module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

/-! # Gram checks for row 30328 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_25_gram390_run : box30328_25_gram389_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram389_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram389_left

private def box30328_25_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram389_left 0 0 5 7 (-147067109458813) false).map Grid.toRows)
private def box30328_25_gram390_left : Option (Grid 12) := box30328_25_gram390_leftRows.map Grid.ofRows
private theorem box30328_25_gram390_left_eq : splitChild? row30328Orientation.signs box30328_25_gram389_left 0 0 5 7 (-147067109458813) false = box30328_25_gram390_left := by decide +kernel

private def box30328_25_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram389_left 0 0 5 7 (-147067109458813) true).map Grid.toRows)
private def box30328_25_gram390_right : Option (Grid 12) := box30328_25_gram390_rightRows.map Grid.ofRows
private theorem box30328_25_gram390_right_eq : splitChild? row30328Orientation.signs box30328_25_gram389_left 0 0 5 7 (-147067109458813) true = box30328_25_gram390_right := by decide +kernel

private def box30328_25_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram390_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_25_gram391_run0 : Option (Grid 12) := box30328_25_gram391_run0Rows.map Grid.ofRows
private theorem box30328_25_gram391_run0_eq : (box30328_25_gram390_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_25_gram391_run0 := by decide +kernel

private theorem box30328_25_gram391_run : box30328_25_gram390_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_25_gram391_run0 :=
  box30328_25_gram391_run0_eq

private def box30328_25_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram391_run0 0 0 0 5 (197249577080042) false).map Grid.toRows)
private def box30328_25_gram391_left : Option (Grid 12) := box30328_25_gram391_leftRows.map Grid.ofRows
private theorem box30328_25_gram391_left_eq : splitChild? row30328Orientation.signs box30328_25_gram391_run0 0 0 0 5 (197249577080042) false = box30328_25_gram391_left := by decide +kernel

private def box30328_25_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram391_run0 0 0 0 5 (197249577080042) true).map Grid.toRows)
private def box30328_25_gram391_right : Option (Grid 12) := box30328_25_gram391_rightRows.map Grid.ofRows
private theorem box30328_25_gram391_right_eq : splitChild? row30328Orientation.signs box30328_25_gram391_run0 0 0 0 5 (197249577080042) true = box30328_25_gram391_right := by decide +kernel

private def box30328_25_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram391_left.bind (run row30328Orientation.signs 32 0x61949172617264a172a1a451a6b076b0a1b071b061b0ba7097a26172a0726072b052b271b071a051ba2171b0b1702170721092a6a2b572b571a5b275a175a672a172b052b271b0717120721072b571a5b0a5a152b2512150))).map Grid.toRows)
private def box30328_25_gram392_run0 : Option (Grid 12) := box30328_25_gram392_run0Rows.map Grid.ofRows
private theorem box30328_25_gram392_run0_eq : (box30328_25_gram391_left.bind (run row30328Orientation.signs 32 0x61949172617264a172a1a451a6b076b0a1b071b061b0ba7097a26172a0726072b052b271b071a051ba2171b0b1702170721092a6a2b572b571a5b275a175a672a172b052b271b0717120721072b571a5b0a5a152b2512150)) = box30328_25_gram392_run0 := by decide +kernel

private def box30328_25_gram392_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram392_run0.bind (run row30328Orientation.signs 12 0x61949172617264a172a1a451a6b076b0a1b071b061b0ba70))).map Grid.toRows)
private def box30328_25_gram392_run32 : Option (Grid 12) := box30328_25_gram392_run32Rows.map Grid.ofRows
private theorem box30328_25_gram392_run32_eq : (box30328_25_gram392_run0.bind (run row30328Orientation.signs 12 0x61949172617264a172a1a451a6b076b0a1b071b061b0ba70)) = box30328_25_gram392_run32 := by decide +kernel

private theorem box30328_25_gram392_run : box30328_25_gram391_left.bind (run row30328Orientation.signs 44 0x61949172617264a172a1a451a6b076b0a1b071b061b0ba7097a26172a0726072b052b271b071a051ba2171b0b1702170721092a6a2b572b571a5b275a175a672a172b052b271b0717120721072b571a5b0a5a152b2512150) = box30328_25_gram392_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x61949172617264a172a1a451a6b076b0a1b071b061b0ba7097a26172a0726072b052b271b071a051ba2171b0b1702170721092a6a2b572b571a5b275a175a672a172b052b271b0717120721072b571a5b0a5a152b2512150 box30328_25_gram392_run0_eq (box30328_25_gram392_run32_eq)

def box30328_25_gram392 : Tree 12 := .close 44 0x61949172617264a172a1a451a6b076b0a1b071b061b0ba7097a26172a0726072b052b271b071a051ba2171b0b1702170721092a6a2b572b571a5b275a175a672a172b052b271b0717120721072b571a5b0a5a152b2512150
private theorem box30328_25_gram392_checked : box30328_25_gram392.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram391_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram392_run (by decide +kernel)

private def box30328_25_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram391_right.bind (run row30328Orientation.signs 32 0x706260717261762161a9a672a1729172617271b072a0a6706072b052b271b071a051a1b071b061b072a0a2b5b1a597a2a0726072b052b271b071a051ba21a1b071b072a092a6a2b5b1a5a672a172a072b052b271b071a051217071207210a2b572b5b1a571a5a172b052b2717120721072b571a5a152b2512150))).map Grid.toRows)
private def box30328_25_gram393_run0 : Option (Grid 12) := box30328_25_gram393_run0Rows.map Grid.ofRows
private theorem box30328_25_gram393_run0_eq : (box30328_25_gram391_right.bind (run row30328Orientation.signs 32 0x706260717261762161a9a672a1729172617271b072a0a6706072b052b271b071a051a1b071b061b072a0a2b5b1a597a2a0726072b052b271b071a051ba21a1b071b072a092a6a2b5b1a5a672a172a072b052b271b071a051217071207210a2b572b5b1a571a5a172b052b2717120721072b571a5a152b2512150)) = box30328_25_gram393_run0 := by decide +kernel

private def box30328_25_gram393_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram393_run0.bind (run row30328Orientation.signs 29 0x706260717261762161a9a672a1729172617271b072a0a6706072b052b271b071a051a1b071b061b072a0a2b5b1a597a2a0726072b052b271b071))).map Grid.toRows)
private def box30328_25_gram393_run32 : Option (Grid 12) := box30328_25_gram393_run32Rows.map Grid.ofRows
private theorem box30328_25_gram393_run32_eq : (box30328_25_gram393_run0.bind (run row30328Orientation.signs 29 0x706260717261762161a9a672a1729172617271b072a0a6706072b052b271b071a051a1b071b061b072a0a2b5b1a597a2a0726072b052b271b071)) = box30328_25_gram393_run32 := by decide +kernel

private theorem box30328_25_gram393_run : box30328_25_gram391_right.bind (run row30328Orientation.signs 61 0x706260717261762161a9a672a1729172617271b072a0a6706072b052b271b071a051a1b071b061b072a0a2b5b1a597a2a0726072b052b271b071a051ba21a1b071b072a092a6a2b5b1a5a672a172a072b052b271b071a051217071207210a2b572b5b1a571a5a172b052b2717120721072b571a5a152b2512150) = box30328_25_gram393_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x706260717261762161a9a672a1729172617271b072a0a6706072b052b271b071a051a1b071b061b072a0a2b5b1a597a2a0726072b052b271b071a051ba21a1b071b072a092a6a2b5b1a5a672a172a072b052b271b071a051217071207210a2b572b5b1a571a5a172b052b2717120721072b571a5a152b2512150 box30328_25_gram393_run0_eq (box30328_25_gram393_run32_eq)

def box30328_25_gram393 : Tree 12 := .close 61 0x706260717261762161a9a672a1729172617271b072a0a6706072b052b271b071a051a1b071b061b072a0a2b5b1a597a2a0726072b052b271b071a051ba21a1b071b072a092a6a2b5b1a5a672a172a072b052b271b071a051217071207210a2b572b5b1a571a5a172b052b2717120721072b571a5a152b2512150
private theorem box30328_25_gram393_checked : box30328_25_gram393.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram391_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram393_run (by decide +kernel)

def box30328_25_gram391 : Tree 12 := .split 1 0xba75 0 5 (197249577080042) box30328_25_gram392 box30328_25_gram393
private theorem box30328_25_gram391_checked : box30328_25_gram391.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram390_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram391_run box30328_25_gram391_left_eq box30328_25_gram391_right_eq box30328_25_gram392_checked box30328_25_gram393_checked

private def box30328_25_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram390_right.bind (run row30328Orientation.signs 7 0x712072b5b2a672a6a6b771a5ba75))).map Grid.toRows)
private def box30328_25_gram394_run0 : Option (Grid 12) := box30328_25_gram394_run0Rows.map Grid.ofRows
private theorem box30328_25_gram394_run0_eq : (box30328_25_gram390_right.bind (run row30328Orientation.signs 7 0x712072b5b2a672a6a6b771a5ba75)) = box30328_25_gram394_run0 := by decide +kernel

private theorem box30328_25_gram394_run : box30328_25_gram390_right.bind (run row30328Orientation.signs 7 0x712072b5b2a672a6a6b771a5ba75) = box30328_25_gram394_run0 :=
  box30328_25_gram394_run0_eq

private def box30328_25_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram394_run0 0 0 0 5 (197249577080042) false).map Grid.toRows)
private def box30328_25_gram394_left : Option (Grid 12) := box30328_25_gram394_leftRows.map Grid.ofRows
private theorem box30328_25_gram394_left_eq : splitChild? row30328Orientation.signs box30328_25_gram394_run0 0 0 0 5 (197249577080042) false = box30328_25_gram394_left := by decide +kernel

private def box30328_25_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram394_run0 0 0 0 5 (197249577080042) true).map Grid.toRows)
private def box30328_25_gram394_right : Option (Grid 12) := box30328_25_gram394_rightRows.map Grid.ofRows
private theorem box30328_25_gram394_right_eq : splitChild? row30328Orientation.signs box30328_25_gram394_run0 0 0 0 5 (197249577080042) true = box30328_25_gram394_right := by decide +kernel

private def box30328_25_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram394_left.bind (run row30328Orientation.signs 11 0x10b7b1a571a5a175b075a1527152b052b25121707250))).map Grid.toRows)
private def box30328_25_gram395_run0 : Option (Grid 12) := box30328_25_gram395_run0Rows.map Grid.ofRows
private theorem box30328_25_gram395_run0_eq : (box30328_25_gram394_left.bind (run row30328Orientation.signs 11 0x10b7b1a571a5a175b075a1527152b052b25121707250)) = box30328_25_gram395_run0 := by decide +kernel

private theorem box30328_25_gram395_run : box30328_25_gram394_left.bind (run row30328Orientation.signs 11 0x10b7b1a571a5a175b075a1527152b052b25121707250) = box30328_25_gram395_run0 :=
  box30328_25_gram395_run0_eq

def box30328_25_gram395 : Tree 12 := .close 11 0x10b7b1a571a5a175b075a1527152b052b25121707250
private theorem box30328_25_gram395_checked : box30328_25_gram395.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram394_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram395_run (by decide +kernel)

private def box30328_25_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram394_right.bind (run row30328Orientation.signs 32 0x726172a0217061a9a17291726172a0517051a1b071b061b072a0ba70a67097a692a6a2b5a672a0726072b052b271b071a05121707120721072b5b1a571a5a175b052b27172512170712072b571a5a152b2512150))).map Grid.toRows)
private def box30328_25_gram396_run0 : Option (Grid 12) := box30328_25_gram396_run0Rows.map Grid.ofRows
private theorem box30328_25_gram396_run0_eq : (box30328_25_gram394_right.bind (run row30328Orientation.signs 32 0x726172a0217061a9a17291726172a0517051a1b071b061b072a0ba70a67097a692a6a2b5a672a0726072b052b271b071a05121707120721072b5b1a571a5a175b052b27172512170712072b571a5a152b2512150)) = box30328_25_gram396_run0 := by decide +kernel

private def box30328_25_gram396_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram396_run0.bind (run row30328Orientation.signs 10 0x726172a0217061a9a17291726172a0517051a1b0))).map Grid.toRows)
private def box30328_25_gram396_run32 : Option (Grid 12) := box30328_25_gram396_run32Rows.map Grid.ofRows
private theorem box30328_25_gram396_run32_eq : (box30328_25_gram396_run0.bind (run row30328Orientation.signs 10 0x726172a0217061a9a17291726172a0517051a1b0)) = box30328_25_gram396_run32 := by decide +kernel

private theorem box30328_25_gram396_run : box30328_25_gram394_right.bind (run row30328Orientation.signs 42 0x726172a0217061a9a17291726172a0517051a1b071b061b072a0ba70a67097a692a6a2b5a672a0726072b052b271b071a05121707120721072b5b1a571a5a175b052b27172512170712072b571a5a152b2512150) = box30328_25_gram396_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x726172a0217061a9a17291726172a0517051a1b071b061b072a0ba70a67097a692a6a2b5a672a0726072b052b271b071a05121707120721072b5b1a571a5a175b052b27172512170712072b571a5a152b2512150 box30328_25_gram396_run0_eq (box30328_25_gram396_run32_eq)

def box30328_25_gram396 : Tree 12 := .close 42 0x726172a0217061a9a17291726172a0517051a1b071b061b072a0ba70a67097a692a6a2b5a672a0726072b052b271b071a05121707120721072b5b1a571a5a175b052b27172512170712072b571a5a152b2512150
private theorem box30328_25_gram396_checked : box30328_25_gram396.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram394_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram396_run (by decide +kernel)

def box30328_25_gram394 : Tree 12 := .split 7 0x712072b5b2a672a6a6b771a5ba75 0 5 (197249577080042) box30328_25_gram395 box30328_25_gram396
private theorem box30328_25_gram394_checked : box30328_25_gram394.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram390_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram394_run box30328_25_gram394_left_eq box30328_25_gram394_right_eq box30328_25_gram395_checked box30328_25_gram396_checked

def box30328_25_gram390 : Tree 12 := .split 0 0x0 5 7 (-147067109458813) box30328_25_gram391 box30328_25_gram394
theorem box30328_25_gram390_checked : box30328_25_gram390.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram389_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram390_run box30328_25_gram390_left_eq box30328_25_gram390_right_eq box30328_25_gram391_checked box30328_25_gram394_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
