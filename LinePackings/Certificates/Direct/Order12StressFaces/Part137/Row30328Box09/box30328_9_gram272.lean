module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.Bounds

/-! # Gram checks for row 30328 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_9_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram271_left.bind (run row30328Orientation.signs 2 0xa0b52150))).map Grid.toRows)
private def box30328_9_gram272_run0 : Option (Grid 12) := box30328_9_gram272_run0Rows.map Grid.ofRows
private theorem box30328_9_gram272_run0_eq : (box30328_9_gram271_left.bind (run row30328Orientation.signs 2 0xa0b52150)) = box30328_9_gram272_run0 := by decide +kernel

private theorem box30328_9_gram272_run : box30328_9_gram271_left.bind (run row30328Orientation.signs 2 0xa0b52150) = box30328_9_gram272_run0 :=
  box30328_9_gram272_run0_eq

private def box30328_9_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram272_run0 0 0 0 7 (135438415910916) false).map Grid.toRows)
private def box30328_9_gram272_left : Option (Grid 12) := box30328_9_gram272_leftRows.map Grid.ofRows
private theorem box30328_9_gram272_left_eq : splitChild? row30328Orientation.signs box30328_9_gram272_run0 0 0 0 7 (135438415910916) false = box30328_9_gram272_left := by decide +kernel

private def box30328_9_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram272_run0 0 0 0 7 (135438415910916) true).map Grid.toRows)
private def box30328_9_gram272_right : Option (Grid 12) := box30328_9_gram272_rightRows.map Grid.ofRows
private theorem box30328_9_gram272_right_eq : splitChild? row30328Orientation.signs box30328_9_gram272_run0 0 0 0 7 (135438415910916) true = box30328_9_gram272_right := by decide +kernel

private def box30328_9_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram272_left.bind (run row30328Orientation.signs 12 0xa07272a06372a07272a03270a07272a0a07272a0a07272a0))).map Grid.toRows)
private def box30328_9_gram273_run0 : Option (Grid 12) := box30328_9_gram273_run0Rows.map Grid.ofRows
private theorem box30328_9_gram273_run0_eq : (box30328_9_gram272_left.bind (run row30328Orientation.signs 12 0xa07272a06372a07272a03270a07272a0a07272a0a07272a0)) = box30328_9_gram273_run0 := by decide +kernel

private theorem box30328_9_gram273_run : box30328_9_gram272_left.bind (run row30328Orientation.signs 12 0xa07272a06372a07272a03270a07272a0a07272a0a07272a0) = box30328_9_gram273_run0 :=
  box30328_9_gram273_run0_eq

private def box30328_9_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram273_run0 0 0 5 7 (-138566248743382) false).map Grid.toRows)
private def box30328_9_gram273_left : Option (Grid 12) := box30328_9_gram273_leftRows.map Grid.ofRows
private theorem box30328_9_gram273_left_eq : splitChild? row30328Orientation.signs box30328_9_gram273_run0 0 0 5 7 (-138566248743382) false = box30328_9_gram273_left := by decide +kernel

private def box30328_9_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram273_run0 0 0 5 7 (-138566248743382) true).map Grid.toRows)
private def box30328_9_gram273_right : Option (Grid 12) := box30328_9_gram273_rightRows.map Grid.ofRows
private theorem box30328_9_gram273_right_eq : splitChild? row30328Orientation.signs box30328_9_gram273_run0 0 0 5 7 (-138566248743382) true = box30328_9_gram273_right := by decide +kernel

private def box30328_9_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram273_left.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_9_gram274_run0 : Option (Grid 12) := box30328_9_gram274_run0Rows.map Grid.ofRows
private theorem box30328_9_gram274_run0_eq : (box30328_9_gram273_left.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_9_gram274_run0 := by decide +kernel

private theorem box30328_9_gram274_run : box30328_9_gram273_left.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_9_gram274_run0 :=
  box30328_9_gram274_run0_eq

private def box30328_9_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram274_run0 0 0 0 5 (123738974783873) false).map Grid.toRows)
private def box30328_9_gram274_left : Option (Grid 12) := box30328_9_gram274_leftRows.map Grid.ofRows
private theorem box30328_9_gram274_left_eq : splitChild? row30328Orientation.signs box30328_9_gram274_run0 0 0 0 5 (123738974783873) false = box30328_9_gram274_left := by decide +kernel

private def box30328_9_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram274_run0 0 0 0 5 (123738974783873) true).map Grid.toRows)
private def box30328_9_gram274_right : Option (Grid 12) := box30328_9_gram274_rightRows.map Grid.ofRows
private theorem box30328_9_gram274_right_eq : splitChild? row30328Orientation.signs box30328_9_gram274_run0 0 0 0 5 (123738974783873) true = box30328_9_gram274_right := by decide +kernel

private def box30328_9_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram274_left.bind (run row30328Orientation.signs 30 0x82b68276867587538253532032103150823053b7b3a5a3723172b27153107210321053a771a5a372a17231723270721071a5a1b771a5712031202150))).map Grid.toRows)
private def box30328_9_gram275_run0 : Option (Grid 12) := box30328_9_gram275_run0Rows.map Grid.ofRows
private theorem box30328_9_gram275_run0_eq : (box30328_9_gram274_left.bind (run row30328Orientation.signs 30 0x82b68276867587538253532032103150823053b7b3a5a3723172b27153107210321053a771a5a372a17231723270721071a5a1b771a5712031202150)) = box30328_9_gram275_run0 := by decide +kernel

private theorem box30328_9_gram275_run : box30328_9_gram274_left.bind (run row30328Orientation.signs 30 0x82b68276867587538253532032103150823053b7b3a5a3723172b27153107210321053a771a5a372a17231723270721071a5a1b771a5712031202150) = box30328_9_gram275_run0 :=
  box30328_9_gram275_run0_eq

def box30328_9_gram275 : Tree 12 := .close 30 0x82b68276867587538253532032103150823053b7b3a5a3723172b27153107210321053a771a5a372a17231723270721071a5a1b771a5712031202150
private theorem box30328_9_gram275_checked : box30328_9_gram275.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram274_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram275_run (by decide +kernel)

private def box30328_9_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram274_right.bind (run row30328Orientation.signs 16 0x71a5a17271a5a17271a5a17272a0a0b571a5b05271203120b210b0a5b0522150))).map Grid.toRows)
private def box30328_9_gram276_run0 : Option (Grid 12) := box30328_9_gram276_run0Rows.map Grid.ofRows
private theorem box30328_9_gram276_run0_eq : (box30328_9_gram274_right.bind (run row30328Orientation.signs 16 0x71a5a17271a5a17271a5a17272a0a0b571a5b05271203120b210b0a5b0522150)) = box30328_9_gram276_run0 := by decide +kernel

private theorem box30328_9_gram276_run : box30328_9_gram274_right.bind (run row30328Orientation.signs 16 0x71a5a17271a5a17271a5a17272a0a0b571a5b05271203120b210b0a5b0522150) = box30328_9_gram276_run0 :=
  box30328_9_gram276_run0_eq

private def box30328_9_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram276_run0 0 0 0 7 (123738974783873) false).map Grid.toRows)
private def box30328_9_gram276_left : Option (Grid 12) := box30328_9_gram276_leftRows.map Grid.ofRows
private theorem box30328_9_gram276_left_eq : splitChild? row30328Orientation.signs box30328_9_gram276_run0 0 0 0 7 (123738974783873) false = box30328_9_gram276_left := by decide +kernel

private def box30328_9_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram276_run0 0 0 0 7 (123738974783873) true).map Grid.toRows)
private def box30328_9_gram276_right : Option (Grid 12) := box30328_9_gram276_rightRows.map Grid.ofRows
private theorem box30328_9_gram276_right_eq : splitChild? row30328Orientation.signs box30328_9_gram276_run0 0 0 0 7 (123738974783873) true = box30328_9_gram276_right := by decide +kernel

private def box30328_9_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram276_left.bind (run row30328Orientation.signs 32 0x875287607260865087307620652060b882b680b6867587b3b07382538053b352605265b0823053206510321053b7b07361726072b052b271b3a03170721031b7b1a571a5a175b073b3a2a372a172a072b052b27172a0327071207210))).map Grid.toRows)
private def box30328_9_gram277_run0 : Option (Grid 12) := box30328_9_gram277_run0Rows.map Grid.ofRows
private theorem box30328_9_gram277_run0_eq : (box30328_9_gram276_left.bind (run row30328Orientation.signs 32 0x875287607260865087307620652060b882b680b6867587b3b07382538053b352605265b0823053206510321053b7b07361726072b052b271b3a03170721031b7b1a571a5a175b073b3a2a372a172a072b052b27172a0327071207210)) = box30328_9_gram277_run0 := by decide +kernel

private def box30328_9_gram277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram277_run0.bind (run row30328Orientation.signs 14 0x875287607260865087307620652060b882b680b6867587b3b0738253))).map Grid.toRows)
private def box30328_9_gram277_run32 : Option (Grid 12) := box30328_9_gram277_run32Rows.map Grid.ofRows
private theorem box30328_9_gram277_run32_eq : (box30328_9_gram277_run0.bind (run row30328Orientation.signs 14 0x875287607260865087307620652060b882b680b6867587b3b0738253)) = box30328_9_gram277_run32 := by decide +kernel

private theorem box30328_9_gram277_run : box30328_9_gram276_left.bind (run row30328Orientation.signs 46 0x875287607260865087307620652060b882b680b6867587b3b07382538053b352605265b0823053206510321053b7b07361726072b052b271b3a03170721031b7b1a571a5a175b073b3a2a372a172a072b052b27172a0327071207210) = box30328_9_gram277_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x875287607260865087307620652060b882b680b6867587b3b07382538053b352605265b0823053206510321053b7b07361726072b052b271b3a03170721031b7b1a571a5a175b073b3a2a372a172a072b052b27172a0327071207210 box30328_9_gram277_run0_eq (box30328_9_gram277_run32_eq)

def box30328_9_gram277 : Tree 12 := .close 46 0x875287607260865087307620652060b882b680b6867587b3b07382538053b352605265b0823053206510321053b7b07361726072b052b271b3a03170721031b7b1a571a5a175b073b3a2a372a172a072b052b27172a0327071207210
private theorem box30328_9_gram277_checked : box30328_9_gram277.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram276_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram277_run (by decide +kernel)

private def box30328_9_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram276_right.bind (run row30328Orientation.signs 32 0x8563865363727632653272a05310321063b853b731708650b31071a5b073a1723172a0726072b052b271b3a072a032a071a5a07380736572a372a172a07232707230))).map Grid.toRows)
private def box30328_9_gram278_run0 : Option (Grid 12) := box30328_9_gram278_run0Rows.map Grid.ofRows
private theorem box30328_9_gram278_run0_eq : (box30328_9_gram276_right.bind (run row30328Orientation.signs 32 0x8563865363727632653272a05310321063b853b731708650b31071a5b073a1723172a0726072b052b271b3a072a032a071a5a07380736572a372a172a07232707230)) = box30328_9_gram278_run0 := by decide +kernel

private def box30328_9_gram278_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram278_run0.bind (run row30328Orientation.signs 1 0x8563))).map Grid.toRows)
private def box30328_9_gram278_run32 : Option (Grid 12) := box30328_9_gram278_run32Rows.map Grid.ofRows
private theorem box30328_9_gram278_run32_eq : (box30328_9_gram278_run0.bind (run row30328Orientation.signs 1 0x8563)) = box30328_9_gram278_run32 := by decide +kernel

private theorem box30328_9_gram278_run : box30328_9_gram276_right.bind (run row30328Orientation.signs 33 0x8563865363727632653272a05310321063b853b731708650b31071a5b073a1723172a0726072b052b271b3a072a032a071a5a07380736572a372a172a07232707230) = box30328_9_gram278_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x8563865363727632653272a05310321063b853b731708650b31071a5b073a1723172a0726072b052b271b3a072a032a071a5a07380736572a372a172a07232707230 box30328_9_gram278_run0_eq (box30328_9_gram278_run32_eq)

def box30328_9_gram278 : Tree 12 := .close 33 0x8563865363727632653272a05310321063b853b731708650b31071a5b073a1723172a0726072b052b271b3a072a032a071a5a07380736572a372a172a07232707230
private theorem box30328_9_gram278_checked : box30328_9_gram278.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram276_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram278_run (by decide +kernel)

def box30328_9_gram276 : Tree 12 := .split 16 0x71a5a17271a5a17271a5a17272a0a0b571a5b05271203120b210b0a5b0522150 0 7 (123738974783873) box30328_9_gram277 box30328_9_gram278
private theorem box30328_9_gram276_checked : box30328_9_gram276.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram274_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram276_run box30328_9_gram276_left_eq box30328_9_gram276_right_eq box30328_9_gram277_checked box30328_9_gram278_checked

def box30328_9_gram274 : Tree 12 := .split 2 0xa1b5ba75 0 5 (123738974783873) box30328_9_gram275 box30328_9_gram276
private theorem box30328_9_gram274_checked : box30328_9_gram274.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram273_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram274_run box30328_9_gram274_left_eq box30328_9_gram274_right_eq box30328_9_gram275_checked box30328_9_gram276_checked

private def box30328_9_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram273_right.bind (run row30328Orientation.signs 32 0x827672b58765b26565838753865382536372653265b072a032a05320321063b8a3b753b731b7a0b7a2b572b5b1a571a5b0736072b052a05171b0b3a072a0a120b210a3b7a0b782b6a2b572b5b073b052b3a086508230b210a3b7b0736072b3a0a0b7b376a372b05272a032a0b210a0b7b0a78073a372b052a05172a063703270b21065b7a1b765a7b3a7b0a787b5ba75a072607272a07120))).map Grid.toRows)
private def box30328_9_gram279_run0 : Option (Grid 12) := box30328_9_gram279_run0Rows.map Grid.ofRows
private theorem box30328_9_gram279_run0_eq : (box30328_9_gram273_right.bind (run row30328Orientation.signs 32 0x827672b58765b26565838753865382536372653265b072a032a05320321063b8a3b753b731b7a0b7a2b572b5b1a571a5b0736072b052a05171b0b3a072a0a120b210a3b7a0b782b6a2b572b5b073b052b3a086508230b210a3b7b0736072b3a0a0b7b376a372b05272a032a0b210a0b7b0a78073a372b052a05172a063703270b21065b7a1b765a7b3a7b0a787b5ba75a072607272a07120)) = box30328_9_gram279_run0 := by decide +kernel

private def box30328_9_gram279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram279_run0.bind (run row30328Orientation.signs 32 0x827672b58765b26565838753865382536372653265b072a032a05320321063b8a3b753b731b7a0b7a2b572b5b1a571a5b0736072b052a05171b0b3a072a0a120b210a3b7a0b782b6a2b572b5b073b052b3a086508230b210))).map Grid.toRows)
private def box30328_9_gram279_run32 : Option (Grid 12) := box30328_9_gram279_run32Rows.map Grid.ofRows
private theorem box30328_9_gram279_run32_eq : (box30328_9_gram279_run0.bind (run row30328Orientation.signs 32 0x827672b58765b26565838753865382536372653265b072a032a05320321063b8a3b753b731b7a0b7a2b572b5b1a571a5b0736072b052a05171b0b3a072a0a120b210a3b7a0b782b6a2b572b5b073b052b3a086508230b210)) = box30328_9_gram279_run32 := by decide +kernel

private def box30328_9_gram279_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram279_run32.bind (run row30328Orientation.signs 12 0x827672b58765b26565838753865382536372653265b072a0))).map Grid.toRows)
private def box30328_9_gram279_run64 : Option (Grid 12) := box30328_9_gram279_run64Rows.map Grid.ofRows
private theorem box30328_9_gram279_run64_eq : (box30328_9_gram279_run32.bind (run row30328Orientation.signs 12 0x827672b58765b26565838753865382536372653265b072a0)) = box30328_9_gram279_run64 := by decide +kernel

private theorem box30328_9_gram279_run : box30328_9_gram273_right.bind (run row30328Orientation.signs 76 0x827672b58765b26565838753865382536372653265b072a032a05320321063b8a3b753b731b7a0b7a2b572b5b1a571a5b0736072b052a05171b0b3a072a0a120b210a3b7a0b782b6a2b572b5b073b052b3a086508230b210a3b7b0736072b3a0a0b7b376a372b05272a032a0b210a0b7b0a78073a372b052a05172a063703270b21065b7a1b765a7b3a7b0a787b5ba75a072607272a07120) = box30328_9_gram279_run64 :=
  run_from_eq row30328Orientation.signs 32 44 0x827672b58765b26565838753865382536372653265b072a032a05320321063b8a3b753b731b7a0b7a2b572b5b1a571a5b0736072b052a05171b0b3a072a0a120b210a3b7a0b782b6a2b572b5b073b052b3a086508230b210a3b7b0736072b3a0a0b7b376a372b05272a032a0b210a0b7b0a78073a372b052a05172a063703270b21065b7a1b765a7b3a7b0a787b5ba75a072607272a07120 box30328_9_gram279_run0_eq (run_from_eq row30328Orientation.signs 32 12 0x827672b58765b26565838753865382536372653265b072a032a05320321063b8a3b753b731b7a0b7a2b572b5b1a571a5b0736072b052a05171b0b3a072a0a120b210a3b7a0b782b6a2b572b5b073b052b3a086508230b210 box30328_9_gram279_run32_eq (box30328_9_gram279_run64_eq))

def box30328_9_gram279 : Tree 12 := .close 76 0x827672b58765b26565838753865382536372653265b072a032a05320321063b8a3b753b731b7a0b7a2b572b5b1a571a5b0736072b052a05171b0b3a072a0a120b210a3b7a0b782b6a2b572b5b073b052b3a086508230b210a3b7b0736072b3a0a0b7b376a372b05272a032a0b210a0b7b0a78073a372b052a05172a063703270b21065b7a1b765a7b3a7b0a787b5ba75a072607272a07120
private theorem box30328_9_gram279_checked : box30328_9_gram279.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram273_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram279_run (by decide +kernel)

def box30328_9_gram273 : Tree 12 := .split 12 0xa07272a06372a07272a03270a07272a0a07272a0a07272a0 5 7 (-138566248743382) box30328_9_gram274 box30328_9_gram279
private theorem box30328_9_gram273_checked : box30328_9_gram273.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram272_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram273_run box30328_9_gram273_left_eq box30328_9_gram273_right_eq box30328_9_gram274_checked box30328_9_gram279_checked

private def box30328_9_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram272_right.bind (run row30328Orientation.signs 24 0x53a76572a072607272a0a07272a0a07272a03270a07272a0a07272a0a07272a0a3726372a07272a03270a07380737230))).map Grid.toRows)
private def box30328_9_gram280_run0 : Option (Grid 12) := box30328_9_gram280_run0Rows.map Grid.ofRows
private theorem box30328_9_gram280_run0_eq : (box30328_9_gram272_right.bind (run row30328Orientation.signs 24 0x53a76572a072607272a0a07272a0a07272a03270a07272a0a07272a0a07272a0a3726372a07272a03270a07380737230)) = box30328_9_gram280_run0 := by decide +kernel

private theorem box30328_9_gram280_run : box30328_9_gram272_right.bind (run row30328Orientation.signs 24 0x53a76572a072607272a0a07272a0a07272a03270a07272a0a07272a0a07272a0a3726372a07272a03270a07380737230) = box30328_9_gram280_run0 :=
  box30328_9_gram280_run0_eq

private def box30328_9_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram280_run0 0 0 5 7 (-138566248743382) false).map Grid.toRows)
private def box30328_9_gram280_left : Option (Grid 12) := box30328_9_gram280_leftRows.map Grid.ofRows
private theorem box30328_9_gram280_left_eq : splitChild? row30328Orientation.signs box30328_9_gram280_run0 0 0 5 7 (-138566248743382) false = box30328_9_gram280_left := by decide +kernel

private def box30328_9_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram280_run0 0 0 5 7 (-138566248743382) true).map Grid.toRows)
private def box30328_9_gram280_right : Option (Grid 12) := box30328_9_gram280_rightRows.map Grid.ofRows
private theorem box30328_9_gram280_right_eq : splitChild? row30328Orientation.signs box30328_9_gram280_run0 0 0 5 7 (-138566248743382) true = box30328_9_gram280_right := by decide +kernel

private def box30328_9_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram280_left.bind (run row30328Orientation.signs 32 0x5320321053b7b38732878276317671a58675876565838763726371633152a1b061b063703270536072608250873076306520612063b853b780b671a5b07360738653b052b3a06370865065205320b21063b853b7b0736073b052b3a08650b21063b8b073b3a2a372a072b0526052637032708650b2a7a1b5b2a5ba756572607272a0))).map Grid.toRows)
private def box30328_9_gram281_run0 : Option (Grid 12) := box30328_9_gram281_run0Rows.map Grid.ofRows
private theorem box30328_9_gram281_run0_eq : (box30328_9_gram280_left.bind (run row30328Orientation.signs 32 0x5320321053b7b38732878276317671a58675876565838763726371633152a1b061b063703270536072608250873076306520612063b853b780b671a5b07360738653b052b3a06370865065205320b21063b853b7b0736073b052b3a08650b21063b8b073b3a2a372a072b0526052637032708650b2a7a1b5b2a5ba756572607272a0)) = box30328_9_gram281_run0 := by decide +kernel

private def box30328_9_gram281_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram281_run0.bind (run row30328Orientation.signs 32 0x5320321053b7b38732878276317671a58675876565838763726371633152a1b061b063703270536072608250873076306520612063b853b780b671a5b07360738653))).map Grid.toRows)
private def box30328_9_gram281_run32 : Option (Grid 12) := box30328_9_gram281_run32Rows.map Grid.ofRows
private theorem box30328_9_gram281_run32_eq : (box30328_9_gram281_run0.bind (run row30328Orientation.signs 32 0x5320321053b7b38732878276317671a58675876565838763726371633152a1b061b063703270536072608250873076306520612063b853b780b671a5b07360738653)) = box30328_9_gram281_run32 := by decide +kernel

private def box30328_9_gram281_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram281_run32.bind (run row30328Orientation.signs 1 0x5320))).map Grid.toRows)
private def box30328_9_gram281_run64 : Option (Grid 12) := box30328_9_gram281_run64Rows.map Grid.ofRows
private theorem box30328_9_gram281_run64_eq : (box30328_9_gram281_run32.bind (run row30328Orientation.signs 1 0x5320)) = box30328_9_gram281_run64 := by decide +kernel

private theorem box30328_9_gram281_run : box30328_9_gram280_left.bind (run row30328Orientation.signs 65 0x5320321053b7b38732878276317671a58675876565838763726371633152a1b061b063703270536072608250873076306520612063b853b780b671a5b07360738653b052b3a06370865065205320b21063b853b7b0736073b052b3a08650b21063b8b073b3a2a372a072b0526052637032708650b2a7a1b5b2a5ba756572607272a0) = box30328_9_gram281_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x5320321053b7b38732878276317671a58675876565838763726371633152a1b061b063703270536072608250873076306520612063b853b780b671a5b07360738653b052b3a06370865065205320b21063b853b7b0736073b052b3a08650b21063b8b073b3a2a372a072b0526052637032708650b2a7a1b5b2a5ba756572607272a0 box30328_9_gram281_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x5320321053b7b38732878276317671a58675876565838763726371633152a1b061b063703270536072608250873076306520612063b853b780b671a5b07360738653 box30328_9_gram281_run32_eq (box30328_9_gram281_run64_eq))

def box30328_9_gram281 : Tree 12 := .close 65 0x5320321053b7b38732878276317671a58675876565838763726371633152a1b061b063703270536072608250873076306520612063b853b780b671a5b07360738653b052b3a06370865065205320b21063b853b7b0736073b052b3a08650b21063b8b073b3a2a372a072b0526052637032708650b2a7a1b5b2a5ba756572607272a0
private theorem box30328_9_gram281_checked : box30328_9_gram281.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram280_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram281_run (by decide +kernel)

private def box30328_9_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram280_right.bind (run row30328Orientation.signs 25 0x763063b8b3a586b086506520a3b7b3a5b07360738053b05263705320b21063b853b7b3a7b0a7b3a5ba75a372327086505320))).map Grid.toRows)
private def box30328_9_gram282_run0 : Option (Grid 12) := box30328_9_gram282_run0Rows.map Grid.ofRows
private theorem box30328_9_gram282_run0_eq : (box30328_9_gram280_right.bind (run row30328Orientation.signs 25 0x763063b8b3a586b086506520a3b7b3a5b07360738053b05263705320b21063b853b7b3a7b0a7b3a5ba75a372327086505320)) = box30328_9_gram282_run0 := by decide +kernel

private theorem box30328_9_gram282_run : box30328_9_gram280_right.bind (run row30328Orientation.signs 25 0x763063b8b3a586b086506520a3b7b3a5b07360738053b05263705320b21063b853b7b3a7b0a7b3a5ba75a372327086505320) = box30328_9_gram282_run0 :=
  box30328_9_gram282_run0_eq

def box30328_9_gram282 : Tree 12 := .close 25 0x763063b8b3a586b086506520a3b7b3a5b07360738053b05263705320b21063b853b7b3a7b0a7b3a5ba75a372327086505320
private theorem box30328_9_gram282_checked : box30328_9_gram282.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram280_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram282_run (by decide +kernel)

def box30328_9_gram280 : Tree 12 := .split 24 0x53a76572a072607272a0a07272a0a07272a03270a07272a0a07272a0a07272a0a3726372a07272a03270a07380737230 5 7 (-138566248743382) box30328_9_gram281 box30328_9_gram282
private theorem box30328_9_gram280_checked : box30328_9_gram280.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram272_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram280_run box30328_9_gram280_left_eq box30328_9_gram280_right_eq box30328_9_gram281_checked box30328_9_gram282_checked

def box30328_9_gram272 : Tree 12 := .split 2 0xa0b52150 0 7 (135438415910916) box30328_9_gram273 box30328_9_gram280
theorem box30328_9_gram272_checked : box30328_9_gram272.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram271_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram272_run box30328_9_gram272_left_eq box30328_9_gram272_right_eq box30328_9_gram273_checked box30328_9_gram280_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
