module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00.Bounds

/-! # Gram checks for row 30328 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_0_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram181_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_0_gram195_run0 : Option (Grid 12) := box30328_0_gram195_run0Rows.map Grid.ofRows
private theorem box30328_0_gram195_run0_eq : (box30328_0_gram181_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_0_gram195_run0 := by decide +kernel

private theorem box30328_0_gram195_run : box30328_0_gram181_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_0_gram195_run0 :=
  box30328_0_gram195_run0_eq

private def box30328_0_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram195_run0 0 0 0 5 (132586579960203) false).map Grid.toRows)
private def box30328_0_gram195_left : Option (Grid 12) := box30328_0_gram195_leftRows.map Grid.ofRows
private theorem box30328_0_gram195_left_eq : splitChild? row30328Orientation.signs box30328_0_gram195_run0 0 0 0 5 (132586579960203) false = box30328_0_gram195_left := by decide +kernel

private def box30328_0_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram195_run0 0 0 0 5 (132586579960203) true).map Grid.toRows)
private def box30328_0_gram195_right : Option (Grid 12) := box30328_0_gram195_rightRows.map Grid.ofRows
private theorem box30328_0_gram195_right_eq : splitChild? row30328Orientation.signs box30328_0_gram195_run0 0 0 0 5 (132586579960203) true = box30328_0_gram195_right := by decide +kernel

private def box30328_0_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram195_left.bind (run row30328Orientation.signs 5 0x72a03120a0b5b0522150))).map Grid.toRows)
private def box30328_0_gram196_run0 : Option (Grid 12) := box30328_0_gram196_run0Rows.map Grid.ofRows
private theorem box30328_0_gram196_run0_eq : (box30328_0_gram195_left.bind (run row30328Orientation.signs 5 0x72a03120a0b5b0522150)) = box30328_0_gram196_run0 := by decide +kernel

private theorem box30328_0_gram196_run : box30328_0_gram195_left.bind (run row30328Orientation.signs 5 0x72a03120a0b5b0522150) = box30328_0_gram196_run0 :=
  box30328_0_gram196_run0_eq

private def box30328_0_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram196_run0 0 0 0 7 (132586579960203) false).map Grid.toRows)
private def box30328_0_gram196_left : Option (Grid 12) := box30328_0_gram196_leftRows.map Grid.ofRows
private theorem box30328_0_gram196_left_eq : splitChild? row30328Orientation.signs box30328_0_gram196_run0 0 0 0 7 (132586579960203) false = box30328_0_gram196_left := by decide +kernel

private def box30328_0_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram196_run0 0 0 0 7 (132586579960203) true).map Grid.toRows)
private def box30328_0_gram196_right : Option (Grid 12) := box30328_0_gram196_rightRows.map Grid.ofRows
private theorem box30328_0_gram196_right_eq : splitChild? row30328Orientation.signs box30328_0_gram196_run0 0 0 0 7 (132586579960203) true = box30328_0_gram196_right := by decide +kernel

private def box30328_0_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram196_left.bind (run row30328Orientation.signs 22 0xa07272a0a120b073a07272a0b376a07272a063706372a072607272a03270a07272a0a07272a0a07272a07120))).map Grid.toRows)
private def box30328_0_gram197_run0 : Option (Grid 12) := box30328_0_gram197_run0Rows.map Grid.ofRows
private theorem box30328_0_gram197_run0_eq : (box30328_0_gram196_left.bind (run row30328Orientation.signs 22 0xa07272a0a120b073a07272a0b376a07272a063706372a072607272a03270a07272a0a07272a0a07272a07120)) = box30328_0_gram197_run0 := by decide +kernel

private theorem box30328_0_gram197_run : box30328_0_gram196_left.bind (run row30328Orientation.signs 22 0xa07272a0a120b073a07272a0b376a07272a063706372a072607272a03270a07272a0a07272a0a07272a07120) = box30328_0_gram197_run0 :=
  box30328_0_gram197_run0_eq

private def box30328_0_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram197_run0 0 0 5 7 (-134414407414795) false).map Grid.toRows)
private def box30328_0_gram197_left : Option (Grid 12) := box30328_0_gram197_leftRows.map Grid.ofRows
private theorem box30328_0_gram197_left_eq : splitChild? row30328Orientation.signs box30328_0_gram197_run0 0 0 5 7 (-134414407414795) false = box30328_0_gram197_left := by decide +kernel

private def box30328_0_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram197_run0 0 0 5 7 (-134414407414795) true).map Grid.toRows)
private def box30328_0_gram197_right : Option (Grid 12) := box30328_0_gram197_rightRows.map Grid.ofRows
private theorem box30328_0_gram197_right_eq : splitChild? row30328Orientation.signs box30328_0_gram197_run0 0 0 5 7 (-134414407414795) true = box30328_0_gram197_right := by decide +kernel

private def box30328_0_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram197_left.bind (run row30328Orientation.signs 32 0x8760865087307620652060b880b660858675876587a3a85380536572a372607265b072a05320321053b731b7b1a571a5a175b0736072a051a1b071b072a0b370b31031b7a0b772b571a5b073b052a051a1b071b0b3a0b210a0b7b073a372b052a051a1b0b3a072a032a0b210a0b7b073a372b052b3a072a0b210a0b7b073b052b3a0b210b073b3a2a372b05272a03270b210b073b3a2a372a07272a03270a8b7b2a5ba75a07272a0))).map Grid.toRows)
private def box30328_0_gram198_run0 : Option (Grid 12) := box30328_0_gram198_run0Rows.map Grid.ofRows
private theorem box30328_0_gram198_run0_eq : (box30328_0_gram197_left.bind (run row30328Orientation.signs 32 0x8760865087307620652060b880b660858675876587a3a85380536572a372607265b072a05320321053b731b7b1a571a5a175b0736072a051a1b071b072a0b370b31031b7a0b772b571a5b073b052a051a1b071b0b3a0b210a0b7b073a372b052a051a1b0b3a072a032a0b210a0b7b073a372b052b3a072a0b210a0b7b073b052b3a0b210b073b3a2a372b05272a03270b210b073b3a2a372a07272a03270a8b7b2a5ba75a07272a0)) = box30328_0_gram198_run0 := by decide +kernel

private def box30328_0_gram198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram198_run0.bind (run row30328Orientation.signs 32 0x8760865087307620652060b880b660858675876587a3a85380536572a372607265b072a05320321053b731b7b1a571a5a175b0736072a051a1b071b072a0b370b31031b7a0b772b571a5b073b052a051a1b071b0b3a0b210a0b7b073a372b052a051a1b0b3a072a0))).map Grid.toRows)
private def box30328_0_gram198_run32 : Option (Grid 12) := box30328_0_gram198_run32Rows.map Grid.ofRows
private theorem box30328_0_gram198_run32_eq : (box30328_0_gram198_run0.bind (run row30328Orientation.signs 32 0x8760865087307620652060b880b660858675876587a3a85380536572a372607265b072a05320321053b731b7b1a571a5a175b0736072a051a1b071b072a0b370b31031b7a0b772b571a5b073b052a051a1b071b0b3a0b210a0b7b073a372b052a051a1b0b3a072a0)) = box30328_0_gram198_run32 := by decide +kernel

private def box30328_0_gram198_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram198_run32.bind (run row30328Orientation.signs 20 0x8760865087307620652060b880b660858675876587a3a85380536572a372607265b072a053203210))).map Grid.toRows)
private def box30328_0_gram198_run64 : Option (Grid 12) := box30328_0_gram198_run64Rows.map Grid.ofRows
private theorem box30328_0_gram198_run64_eq : (box30328_0_gram198_run32.bind (run row30328Orientation.signs 20 0x8760865087307620652060b880b660858675876587a3a85380536572a372607265b072a053203210)) = box30328_0_gram198_run64 := by decide +kernel

private theorem box30328_0_gram198_run : box30328_0_gram197_left.bind (run row30328Orientation.signs 84 0x8760865087307620652060b880b660858675876587a3a85380536572a372607265b072a05320321053b731b7b1a571a5a175b0736072a051a1b071b072a0b370b31031b7a0b772b571a5b073b052a051a1b071b0b3a0b210a0b7b073a372b052a051a1b0b3a072a032a0b210a0b7b073a372b052b3a072a0b210a0b7b073b052b3a0b210b073b3a2a372b05272a03270b210b073b3a2a372a07272a03270a8b7b2a5ba75a07272a0) = box30328_0_gram198_run64 :=
  run_from_eq row30328Orientation.signs 32 52 0x8760865087307620652060b880b660858675876587a3a85380536572a372607265b072a05320321053b731b7b1a571a5a175b0736072a051a1b071b072a0b370b31031b7a0b772b571a5b073b052a051a1b071b0b3a0b210a0b7b073a372b052a051a1b0b3a072a032a0b210a0b7b073a372b052b3a072a0b210a0b7b073b052b3a0b210b073b3a2a372b05272a03270b210b073b3a2a372a07272a03270a8b7b2a5ba75a07272a0 box30328_0_gram198_run0_eq (run_from_eq row30328Orientation.signs 32 20 0x8760865087307620652060b880b660858675876587a3a85380536572a372607265b072a05320321053b731b7b1a571a5a175b0736072a051a1b071b072a0b370b31031b7a0b772b571a5b073b052a051a1b071b0b3a0b210a0b7b073a372b052a051a1b0b3a072a0 box30328_0_gram198_run32_eq (box30328_0_gram198_run64_eq))

def box30328_0_gram198 : Tree 12 := .close 84 0x8760865087307620652060b880b660858675876587a3a85380536572a372607265b072a05320321053b731b7b1a571a5a175b0736072a051a1b071b072a0b370b31031b7a0b772b571a5b073b052a051a1b071b0b3a0b210a0b7b073a372b052a051a1b0b3a072a032a0b210a0b7b073a372b052b3a072a0b210a0b7b073b052b3a0b210b073b3a2a372b05272a03270b210b073b3a2a372a07272a03270a8b7b2a5ba75a07272a0
private theorem box30328_0_gram198_checked : box30328_0_gram198.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram197_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram198_run (by decide +kernel)

private def box30328_0_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram197_right.bind (run row30328Orientation.signs 32 0x706565838653657263725372607286a053a072a032a0a370a85063b8a0b753a7b376a2b572b586758073a672a372b052a05163705320b210a8b765b7a1b765a7b3a7b0a7a8b587b571a5ba756072b05272a0b210))).map Grid.toRows)
private def box30328_0_gram199_run0 : Option (Grid 12) := box30328_0_gram199_run0Rows.map Grid.ofRows
private theorem box30328_0_gram199_run0_eq : (box30328_0_gram197_right.bind (run row30328Orientation.signs 32 0x706565838653657263725372607286a053a072a032a0a370a85063b8a0b753a7b376a2b572b586758073a672a372b052a05163705320b210a8b765b7a1b765a7b3a7b0a7a8b587b571a5ba756072b05272a0b210)) = box30328_0_gram199_run0 := by decide +kernel

private def box30328_0_gram199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram199_run0.bind (run row30328Orientation.signs 10 0x706565838653657263725372607286a053a072a0))).map Grid.toRows)
private def box30328_0_gram199_run32 : Option (Grid 12) := box30328_0_gram199_run32Rows.map Grid.ofRows
private theorem box30328_0_gram199_run32_eq : (box30328_0_gram199_run0.bind (run row30328Orientation.signs 10 0x706565838653657263725372607286a053a072a0)) = box30328_0_gram199_run32 := by decide +kernel

private theorem box30328_0_gram199_run : box30328_0_gram197_right.bind (run row30328Orientation.signs 42 0x706565838653657263725372607286a053a072a032a0a370a85063b8a0b753a7b376a2b572b586758073a672a372b052a05163705320b210a8b765b7a1b765a7b3a7b0a7a8b587b571a5ba756072b05272a0b210) = box30328_0_gram199_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x706565838653657263725372607286a053a072a032a0a370a85063b8a0b753a7b376a2b572b586758073a672a372b052a05163705320b210a8b765b7a1b765a7b3a7b0a7a8b587b571a5ba756072b05272a0b210 box30328_0_gram199_run0_eq (box30328_0_gram199_run32_eq)

def box30328_0_gram199 : Tree 12 := .close 42 0x706565838653657263725372607286a053a072a032a0a370a85063b8a0b753a7b376a2b572b586758073a672a372b052a05163705320b210a8b765b7a1b765a7b3a7b0a7a8b587b571a5ba756072b05272a0b210
private theorem box30328_0_gram199_checked : box30328_0_gram199.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram197_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram199_run (by decide +kernel)

def box30328_0_gram197 : Tree 12 := .split 22 0xa07272a0a120b073a07272a0b376a07272a063706372a072607272a03270a07272a0a07272a0a07272a07120 5 7 (-134414407414795) box30328_0_gram198 box30328_0_gram199
private theorem box30328_0_gram197_checked : box30328_0_gram197.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram196_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram197_run box30328_0_gram197_left_eq box30328_0_gram197_right_eq box30328_0_gram198_checked box30328_0_gram199_checked

private def box30328_0_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram196_right.bind (run row30328Orientation.signs 32 0x763063b8b387607386538732873063b882b680b6b0736073865363726072b052b3a072a032a086506520b21063b8b376b07360738253b052865065205320b21063b853a7b376b0736073a3726372a072607272a032a086508250823063b8b3766572a372a072607272a032a06370865063b8b3766572a372a072607272a06370327086506572a072607272a0a07272a06372a07272a0a0b5b0a5a073807332707230))).map Grid.toRows)
private def box30328_0_gram200_run0 : Option (Grid 12) := box30328_0_gram200_run0Rows.map Grid.ofRows
private theorem box30328_0_gram200_run0_eq : (box30328_0_gram196_right.bind (run row30328Orientation.signs 32 0x763063b8b387607386538732873063b882b680b6b0736073865363726072b052b3a072a032a086506520b21063b8b376b07360738253b052865065205320b21063b853a7b376b0736073a3726372a072607272a032a086508250823063b8b3766572a372a072607272a032a06370865063b8b3766572a372a072607272a06370327086506572a072607272a0a07272a06372a07272a0a0b5b0a5a073807332707230)) = box30328_0_gram200_run0 := by decide +kernel

private def box30328_0_gram200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram200_run0.bind (run row30328Orientation.signs 32 0x763063b8b387607386538732873063b882b680b6b0736073865363726072b052b3a072a032a086506520b21063b8b376b07360738253b052865065205320b21063b853a7b376b0736073a3726372a072607272a032a086508250823063b8b3766572))).map Grid.toRows)
private def box30328_0_gram200_run32 : Option (Grid 12) := box30328_0_gram200_run32Rows.map Grid.ofRows
private theorem box30328_0_gram200_run32_eq : (box30328_0_gram200_run0.bind (run row30328Orientation.signs 32 0x763063b8b387607386538732873063b882b680b6b0736073865363726072b052b3a072a032a086506520b21063b8b376b07360738253b052865065205320b21063b853a7b376b0736073a3726372a072607272a032a086508250823063b8b3766572)) = box30328_0_gram200_run32 := by decide +kernel

private def box30328_0_gram200_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram200_run32.bind (run row30328Orientation.signs 17 0x763063b8b387607386538732873063b882b680b6b0736073865363726072b052b3a0))).map Grid.toRows)
private def box30328_0_gram200_run64 : Option (Grid 12) := box30328_0_gram200_run64Rows.map Grid.ofRows
private theorem box30328_0_gram200_run64_eq : (box30328_0_gram200_run32.bind (run row30328Orientation.signs 17 0x763063b8b387607386538732873063b882b680b6b0736073865363726072b052b3a0)) = box30328_0_gram200_run64 := by decide +kernel

private theorem box30328_0_gram200_run : box30328_0_gram196_right.bind (run row30328Orientation.signs 81 0x763063b8b387607386538732873063b882b680b6b0736073865363726072b052b3a072a032a086506520b21063b8b376b07360738253b052865065205320b21063b853a7b376b0736073a3726372a072607272a032a086508250823063b8b3766572a372a072607272a032a06370865063b8b3766572a372a072607272a06370327086506572a072607272a0a07272a06372a07272a0a0b5b0a5a073807332707230) = box30328_0_gram200_run64 :=
  run_from_eq row30328Orientation.signs 32 49 0x763063b8b387607386538732873063b882b680b6b0736073865363726072b052b3a072a032a086506520b21063b8b376b07360738253b052865065205320b21063b853a7b376b0736073a3726372a072607272a032a086508250823063b8b3766572a372a072607272a032a06370865063b8b3766572a372a072607272a06370327086506572a072607272a0a07272a06372a07272a0a0b5b0a5a073807332707230 box30328_0_gram200_run0_eq (run_from_eq row30328Orientation.signs 32 17 0x763063b8b387607386538732873063b882b680b6b0736073865363726072b052b3a072a032a086506520b21063b8b376b07360738253b052865065205320b21063b853a7b376b0736073a3726372a072607272a032a086508250823063b8b3766572 box30328_0_gram200_run32_eq (box30328_0_gram200_run64_eq))

def box30328_0_gram200 : Tree 12 := .close 81 0x763063b8b387607386538732873063b882b680b6b0736073865363726072b052b3a072a032a086506520b21063b8b376b07360738253b052865065205320b21063b853a7b376b0736073a3726372a072607272a032a086508250823063b8b3766572a372a072607272a032a06370865063b8b3766572a372a072607272a06370327086506572a072607272a0a07272a06372a07272a0a0b5b0a5a073807332707230
private theorem box30328_0_gram200_checked : box30328_0_gram200.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram196_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram200_run (by decide +kernel)

def box30328_0_gram196 : Tree 12 := .split 5 0x72a03120a0b5b0522150 0 7 (132586579960203) box30328_0_gram197 box30328_0_gram200
private theorem box30328_0_gram196_checked : box30328_0_gram196.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram195_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram196_run box30328_0_gram196_left_eq box30328_0_gram196_right_eq box30328_0_gram197_checked box30328_0_gram200_checked

private def box30328_0_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram195_right.bind (run row30328Orientation.signs 4 0xb052a052b2512150))).map Grid.toRows)
private def box30328_0_gram201_run0 : Option (Grid 12) := box30328_0_gram201_run0Rows.map Grid.ofRows
private theorem box30328_0_gram201_run0_eq : (box30328_0_gram195_right.bind (run row30328Orientation.signs 4 0xb052a052b2512150)) = box30328_0_gram201_run0 := by decide +kernel

private theorem box30328_0_gram201_run : box30328_0_gram195_right.bind (run row30328Orientation.signs 4 0xb052a052b2512150) = box30328_0_gram201_run0 :=
  box30328_0_gram201_run0_eq

private def box30328_0_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram201_run0 0 0 0 7 (132586579960203) false).map Grid.toRows)
private def box30328_0_gram201_left : Option (Grid 12) := box30328_0_gram201_leftRows.map Grid.ofRows
private theorem box30328_0_gram201_left_eq : splitChild? row30328Orientation.signs box30328_0_gram201_run0 0 0 0 7 (132586579960203) false = box30328_0_gram201_left := by decide +kernel

private def box30328_0_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram201_run0 0 0 0 7 (132586579960203) true).map Grid.toRows)
private def box30328_0_gram201_right : Option (Grid 12) := box30328_0_gram201_rightRows.map Grid.ofRows
private theorem box30328_0_gram201_right_eq : splitChild? row30328Orientation.signs box30328_0_gram201_run0 0 0 0 7 (132586579960203) true = box30328_0_gram201_right := by decide +kernel

private def box30328_0_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram201_left.bind (run row30328Orientation.signs 10 0xa07272a0a07272a06372a07272a03270a07272a0))).map Grid.toRows)
private def box30328_0_gram202_run0 : Option (Grid 12) := box30328_0_gram202_run0Rows.map Grid.ofRows
private theorem box30328_0_gram202_run0_eq : (box30328_0_gram201_left.bind (run row30328Orientation.signs 10 0xa07272a0a07272a06372a07272a03270a07272a0)) = box30328_0_gram202_run0 := by decide +kernel

private theorem box30328_0_gram202_run : box30328_0_gram201_left.bind (run row30328Orientation.signs 10 0xa07272a0a07272a06372a07272a03270a07272a0) = box30328_0_gram202_run0 :=
  box30328_0_gram202_run0_eq

private def box30328_0_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram202_run0 0 0 5 7 (-134414407414795) false).map Grid.toRows)
private def box30328_0_gram202_left : Option (Grid 12) := box30328_0_gram202_leftRows.map Grid.ofRows
private theorem box30328_0_gram202_left_eq : splitChild? row30328Orientation.signs box30328_0_gram202_run0 0 0 5 7 (-134414407414795) false = box30328_0_gram202_left := by decide +kernel

private def box30328_0_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram202_run0 0 0 5 7 (-134414407414795) true).map Grid.toRows)
private def box30328_0_gram202_right : Option (Grid 12) := box30328_0_gram202_rightRows.map Grid.ofRows
private theorem box30328_0_gram202_right_eq : splitChild? row30328Orientation.signs box30328_0_gram202_run0 0 0 5 7 (-134414407414795) true = box30328_0_gram202_right := by decide +kernel

private def box30328_0_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram202_left.bind (run row30328Orientation.signs 32 0x876376828672637287628732763272a032a063b882b6a2538253a372a07286a072a032a08073a8538753a253a672a372a0726072a05172a03210a8b753b7a1758753a253a37272a0b3703170823071305310321053b771a5b073a072a051a1b0b3a072a03170713072b5a0b571a5a3723172b052a051a1b071b0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b073a372b052b3a0b2a072a032a0a0b5b073b3a2a372b052a1b0b2a072a032a0a0b5b073b3a2a372b052b2a072a032a03120a0b5a372b05272a03270a0b5b2a5b0a5ba7572a0))).map Grid.toRows)
private def box30328_0_gram203_run0 : Option (Grid 12) := box30328_0_gram203_run0Rows.map Grid.ofRows
private theorem box30328_0_gram203_run0_eq : (box30328_0_gram202_left.bind (run row30328Orientation.signs 32 0x876376828672637287628732763272a032a063b882b6a2538253a372a07286a072a032a08073a8538753a253a672a372a0726072a05172a03210a8b753b7a1758753a253a37272a0b3703170823071305310321053b771a5b073a072a051a1b0b3a072a03170713072b5a0b571a5a3723172b052a051a1b071b0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b073a372b052b3a0b2a072a032a0a0b5b073b3a2a372b052a1b0b2a072a032a0a0b5b073b3a2a372b052b2a072a032a03120a0b5a372b05272a03270a0b5b2a5b0a5ba7572a0)) = box30328_0_gram203_run0 := by decide +kernel

private def box30328_0_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram203_run0.bind (run row30328Orientation.signs 32 0x876376828672637287628732763272a032a063b882b6a2538253a372a07286a072a032a08073a8538753a253a672a372a0726072a05172a03210a8b753b7a1758753a253a37272a0b3703170823071305310321053b771a5b073a072a051a1b0b3a072a03170713072b5a0b571a5a3723172b052a051a1b071b0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b073a372b052))).map Grid.toRows)
private def box30328_0_gram203_run32 : Option (Grid 12) := box30328_0_gram203_run32Rows.map Grid.ofRows
private theorem box30328_0_gram203_run32_eq : (box30328_0_gram203_run0.bind (run row30328Orientation.signs 32 0x876376828672637287628732763272a032a063b882b6a2538253a372a07286a072a032a08073a8538753a253a672a372a0726072a05172a03210a8b753b7a1758753a253a37272a0b3703170823071305310321053b771a5b073a072a051a1b0b3a072a03170713072b5a0b571a5a3723172b052a051a1b071b0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b073a372b052)) = box30328_0_gram203_run32 := by decide +kernel

private def box30328_0_gram203_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram203_run32.bind (run row30328Orientation.signs 32 0x876376828672637287628732763272a032a063b882b6a2538253a372a07286a072a032a08073a8538753a253a672a372a0726072a05172a03210a8b753b7a1758753a253a37272a0b3703170823071305310321053b771a5b073a072a051a1b0b3a072a03170))).map Grid.toRows)
private def box30328_0_gram203_run64 : Option (Grid 12) := box30328_0_gram203_run64Rows.map Grid.ofRows
private theorem box30328_0_gram203_run64_eq : (box30328_0_gram203_run32.bind (run row30328Orientation.signs 32 0x876376828672637287628732763272a032a063b882b6a2538253a372a07286a072a032a08073a8538753a253a672a372a0726072a05172a03210a8b753b7a1758753a253a37272a0b3703170823071305310321053b771a5b073a072a051a1b0b3a072a03170)) = box30328_0_gram203_run64 := by decide +kernel

private def box30328_0_gram203_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram203_run64.bind (run row30328Orientation.signs 19 0x876376828672637287628732763272a032a063b882b6a2538253a372a07286a072a032a08073))).map Grid.toRows)
private def box30328_0_gram203_run96 : Option (Grid 12) := box30328_0_gram203_run96Rows.map Grid.ofRows
private theorem box30328_0_gram203_run96_eq : (box30328_0_gram203_run64.bind (run row30328Orientation.signs 19 0x876376828672637287628732763272a032a063b882b6a2538253a372a07286a072a032a08073)) = box30328_0_gram203_run96 := by decide +kernel

private theorem box30328_0_gram203_run : box30328_0_gram202_left.bind (run row30328Orientation.signs 115 0x876376828672637287628732763272a032a063b882b6a2538253a372a07286a072a032a08073a8538753a253a672a372a0726072a05172a03210a8b753b7a1758753a253a37272a0b3703170823071305310321053b771a5b073a072a051a1b0b3a072a03170713072b5a0b571a5a3723172b052a051a1b071b0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b073a372b052b3a0b2a072a032a0a0b5b073b3a2a372b052a1b0b2a072a032a0a0b5b073b3a2a372b052b2a072a032a03120a0b5a372b05272a03270a0b5b2a5b0a5ba7572a0) = box30328_0_gram203_run96 :=
  run_from_eq row30328Orientation.signs 32 83 0x876376828672637287628732763272a032a063b882b6a2538253a372a07286a072a032a08073a8538753a253a672a372a0726072a05172a03210a8b753b7a1758753a253a37272a0b3703170823071305310321053b771a5b073a072a051a1b0b3a072a03170713072b5a0b571a5a3723172b052a051a1b071b0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b073a372b052b3a0b2a072a032a0a0b5b073b3a2a372b052a1b0b2a072a032a0a0b5b073b3a2a372b052b2a072a032a03120a0b5a372b05272a03270a0b5b2a5b0a5ba7572a0 box30328_0_gram203_run0_eq (run_from_eq row30328Orientation.signs 32 51 0x876376828672637287628732763272a032a063b882b6a2538253a372a07286a072a032a08073a8538753a253a672a372a0726072a05172a03210a8b753b7a1758753a253a37272a0b3703170823071305310321053b771a5b073a072a051a1b0b3a072a03170713072b5a0b571a5a3723172b052a051a1b071b0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b073a372b052 box30328_0_gram203_run32_eq (run_from_eq row30328Orientation.signs 32 19 0x876376828672637287628732763272a032a063b882b6a2538253a372a07286a072a032a08073a8538753a253a672a372a0726072a05172a03210a8b753b7a1758753a253a37272a0b3703170823071305310321053b771a5b073a072a051a1b0b3a072a03170 box30328_0_gram203_run64_eq (box30328_0_gram203_run96_eq)))

def box30328_0_gram203 : Tree 12 := .close 115 0x876376828672637287628732763272a032a063b882b6a2538253a372a07286a072a032a08073a8538753a253a672a372a0726072a05172a03210a8b753b7a1758753a253a37272a0b3703170823071305310321053b771a5b073a072a051a1b0b3a072a03170713072b5a0b571a5a3723172b052a051a1b071b0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b073a372b052b3a0b2a072a032a0a0b5b073b3a2a372b052a1b0b2a072a032a0a0b5b073b3a2a372b052b2a072a032a03120a0b5a372b05272a03270a0b5b2a5b0a5ba7572a0
private theorem box30328_0_gram203_checked : box30328_0_gram203.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram202_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram203_run (by decide +kernel)

private def box30328_0_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram202_right.bind (run row30328Orientation.signs 32 0x852082b68675b26580738052825087306520876560738052652063b882b6b37686736073873063b8b37686738052823063b882b6b37686706370b2a78073605272a0327065b7b3a787b5ba75))).map Grid.toRows)
private def box30328_0_gram204_run0 : Option (Grid 12) := box30328_0_gram204_run0Rows.map Grid.ofRows
private theorem box30328_0_gram204_run0_eq : (box30328_0_gram202_right.bind (run row30328Orientation.signs 32 0x852082b68675b26580738052825087306520876560738052652063b882b6b37686736073873063b8b37686738052823063b882b6b37686706370b2a78073605272a0327065b7b3a787b5ba75)) = box30328_0_gram204_run0 := by decide +kernel

private def box30328_0_gram204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram204_run0.bind (run row30328Orientation.signs 6 0x852082b68675b26580738052))).map Grid.toRows)
private def box30328_0_gram204_run32 : Option (Grid 12) := box30328_0_gram204_run32Rows.map Grid.ofRows
private theorem box30328_0_gram204_run32_eq : (box30328_0_gram204_run0.bind (run row30328Orientation.signs 6 0x852082b68675b26580738052)) = box30328_0_gram204_run32 := by decide +kernel

private theorem box30328_0_gram204_run : box30328_0_gram202_right.bind (run row30328Orientation.signs 38 0x852082b68675b26580738052825087306520876560738052652063b882b6b37686736073873063b8b37686738052823063b882b6b37686706370b2a78073605272a0327065b7b3a787b5ba75) = box30328_0_gram204_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x852082b68675b26580738052825087306520876560738052652063b882b6b37686736073873063b8b37686738052823063b882b6b37686706370b2a78073605272a0327065b7b3a787b5ba75 box30328_0_gram204_run0_eq (box30328_0_gram204_run32_eq)

def box30328_0_gram204 : Tree 12 := .close 38 0x852082b68675b26580738052825087306520876560738052652063b882b6b37686736073873063b8b37686738052823063b882b6b37686706370b2a78073605272a0327065b7b3a787b5ba75
private theorem box30328_0_gram204_checked : box30328_0_gram204.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram202_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram204_run (by decide +kernel)

def box30328_0_gram202 : Tree 12 := .split 10 0xa07272a0a07272a06372a07272a03270a07272a0 5 7 (-134414407414795) box30328_0_gram203 box30328_0_gram204
private theorem box30328_0_gram202_checked : box30328_0_gram202.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram201_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram202_run box30328_0_gram202_left_eq box30328_0_gram202_right_eq box30328_0_gram203_checked box30328_0_gram204_checked

private def box30328_0_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram201_right.bind (run row30328Orientation.signs 32 0x3172a07272a032a071a5a372a172a07272a032a0713071a5a1723172a07271a5a372a17272a032a0713071a5a372a1723172a07272a032a07130a3723172a07272a0a07272a032707120a07272a0a120a0b5b0a5a07380737230))).map Grid.toRows)
private def box30328_0_gram205_run0 : Option (Grid 12) := box30328_0_gram205_run0Rows.map Grid.ofRows
private theorem box30328_0_gram205_run0_eq : (box30328_0_gram201_right.bind (run row30328Orientation.signs 32 0x3172a07272a032a071a5a372a172a07272a032a0713071a5a1723172a07271a5a372a17272a032a0713071a5a372a1723172a07272a032a07130a3723172a07272a0a07272a032707120a07272a0a120a0b5b0a5a07380737230)) = box30328_0_gram205_run0 := by decide +kernel

private def box30328_0_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram205_run0.bind (run row30328Orientation.signs 13 0x3172a07272a032a071a5a372a172a07272a032a0713071a5a172))).map Grid.toRows)
private def box30328_0_gram205_run32 : Option (Grid 12) := box30328_0_gram205_run32Rows.map Grid.ofRows
private theorem box30328_0_gram205_run32_eq : (box30328_0_gram205_run0.bind (run row30328Orientation.signs 13 0x3172a07272a032a071a5a372a172a07272a032a0713071a5a172)) = box30328_0_gram205_run32 := by decide +kernel

private theorem box30328_0_gram205_run : box30328_0_gram201_right.bind (run row30328Orientation.signs 45 0x3172a07272a032a071a5a372a172a07272a032a0713071a5a1723172a07271a5a372a17272a032a0713071a5a372a1723172a07272a032a07130a3723172a07272a0a07272a032707120a07272a0a120a0b5b0a5a07380737230) = box30328_0_gram205_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x3172a07272a032a071a5a372a172a07272a032a0713071a5a1723172a07271a5a372a17272a032a0713071a5a372a1723172a07272a032a07130a3723172a07272a0a07272a032707120a07272a0a120a0b5b0a5a07380737230 box30328_0_gram205_run0_eq (box30328_0_gram205_run32_eq)

private def box30328_0_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram205_run32 0 0 5 7 (-134414407414795) false).map Grid.toRows)
private def box30328_0_gram205_left : Option (Grid 12) := box30328_0_gram205_leftRows.map Grid.ofRows
private theorem box30328_0_gram205_left_eq : splitChild? row30328Orientation.signs box30328_0_gram205_run32 0 0 5 7 (-134414407414795) false = box30328_0_gram205_left := by decide +kernel

private def box30328_0_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram205_run32 0 0 5 7 (-134414407414795) true).map Grid.toRows)
private def box30328_0_gram205_right : Option (Grid 12) := box30328_0_gram205_rightRows.map Grid.ofRows
private theorem box30328_0_gram205_right_eq : splitChild? row30328Orientation.signs box30328_0_gram205_run32 0 0 5 7 (-134414407414795) true = box30328_0_gram205_right := by decide +kernel

private def box30328_0_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram205_left.bind (run row30328Orientation.signs 26 0x763063b8605286a0b3a0a0b5a853a6726572a372b0526052a8b0b2a072a032a05310a8b753a7b2a7a0b5b0a5ba756572b052b271))).map Grid.toRows)
private def box30328_0_gram206_run0 : Option (Grid 12) := box30328_0_gram206_run0Rows.map Grid.ofRows
private theorem box30328_0_gram206_run0_eq : (box30328_0_gram205_left.bind (run row30328Orientation.signs 26 0x763063b8605286a0b3a0a0b5a853a6726572a372b0526052a8b0b2a072a032a05310a8b753a7b2a7a0b5b0a5ba756572b052b271)) = box30328_0_gram206_run0 := by decide +kernel

private theorem box30328_0_gram206_run : box30328_0_gram205_left.bind (run row30328Orientation.signs 26 0x763063b8605286a0b3a0a0b5a853a6726572a372b0526052a8b0b2a072a032a05310a8b753a7b2a7a0b5b0a5ba756572b052b271) = box30328_0_gram206_run0 :=
  box30328_0_gram206_run0_eq

def box30328_0_gram206 : Tree 12 := .close 26 0x763063b8605286a0b3a0a0b5a853a6726572a372b0526052a8b0b2a072a032a05310a8b753a7b2a7a0b5b0a5ba756572b052b271
private theorem box30328_0_gram206_checked : box30328_0_gram206.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram205_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram206_run (by decide +kernel)

private def box30328_0_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram205_right.bind (run row30328Orientation.signs 32 0x652060b8658780b6867565a365838673b0738753805363726072b052b27171305310321063b8a3b753b731b7b3a787b5b3a5b1a571a5ba758675a1756572a372a17272a032a071305310))).map Grid.toRows)
private def box30328_0_gram207_run0 : Option (Grid 12) := box30328_0_gram207_run0Rows.map Grid.ofRows
private theorem box30328_0_gram207_run0_eq : (box30328_0_gram205_right.bind (run row30328Orientation.signs 32 0x652060b8658780b6867565a365838673b0738753805363726072b052b27171305310321063b8a3b753b731b7b3a787b5b3a5b1a571a5ba758675a1756572a372a17272a032a071305310)) = box30328_0_gram207_run0 := by decide +kernel

private def box30328_0_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram207_run0.bind (run row30328Orientation.signs 5 0x652060b8658780b68675))).map Grid.toRows)
private def box30328_0_gram207_run32 : Option (Grid 12) := box30328_0_gram207_run32Rows.map Grid.ofRows
private theorem box30328_0_gram207_run32_eq : (box30328_0_gram207_run0.bind (run row30328Orientation.signs 5 0x652060b8658780b68675)) = box30328_0_gram207_run32 := by decide +kernel

private theorem box30328_0_gram207_run : box30328_0_gram205_right.bind (run row30328Orientation.signs 37 0x652060b8658780b6867565a365838673b0738753805363726072b052b27171305310321063b8a3b753b731b7b3a787b5b3a5b1a571a5ba758675a1756572a372a17272a032a071305310) = box30328_0_gram207_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x652060b8658780b6867565a365838673b0738753805363726072b052b27171305310321063b8a3b753b731b7b3a787b5b3a5b1a571a5ba758675a1756572a372a17272a032a071305310 box30328_0_gram207_run0_eq (box30328_0_gram207_run32_eq)

def box30328_0_gram207 : Tree 12 := .close 37 0x652060b8658780b6867565a365838673b0738753805363726072b052b27171305310321063b8a3b753b731b7b3a787b5b3a5b1a571a5ba758675a1756572a372a17272a032a071305310
private theorem box30328_0_gram207_checked : box30328_0_gram207.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram205_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram207_run (by decide +kernel)

def box30328_0_gram205 : Tree 12 := .split 45 0x3172a07272a032a071a5a372a172a07272a032a0713071a5a1723172a07271a5a372a17272a032a0713071a5a372a1723172a07272a032a07130a3723172a07272a0a07272a032707120a07272a0a120a0b5b0a5a07380737230 5 7 (-134414407414795) box30328_0_gram206 box30328_0_gram207
private theorem box30328_0_gram205_checked : box30328_0_gram205.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram201_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram205_run box30328_0_gram205_left_eq box30328_0_gram205_right_eq box30328_0_gram206_checked box30328_0_gram207_checked

def box30328_0_gram201 : Tree 12 := .split 4 0xb052a052b2512150 0 7 (132586579960203) box30328_0_gram202 box30328_0_gram205
private theorem box30328_0_gram201_checked : box30328_0_gram201.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram195_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram201_run box30328_0_gram201_left_eq box30328_0_gram201_right_eq box30328_0_gram202_checked box30328_0_gram205_checked

def box30328_0_gram195 : Tree 12 := .split 1 0xba75 0 5 (132586579960203) box30328_0_gram196 box30328_0_gram201
theorem box30328_0_gram195_checked : box30328_0_gram195.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram181_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram195_run box30328_0_gram195_left_eq box30328_0_gram195_right_eq box30328_0_gram196_checked box30328_0_gram201_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
