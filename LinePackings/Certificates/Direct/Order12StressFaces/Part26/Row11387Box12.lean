module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11387Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11387Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11387 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11387_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11387Pattern row11387Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box11387_12_start : Option (Grid 12) := box11387_12_startRows.map Grid.ofRows
private theorem box11387_12_start_eq : (some (angleStart row11387Pattern row11387Cuts (208221114021707, 208590549928640))) = box11387_12_start := by decide +kernel

private def box11387_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_12_start.bind (run row11387Orientation.signs 32 0x70816031403161a8a1864381816381437632613260325032617021303276618387636372a172a1527632513270326032438170816130213064a83276a18472638143a7527632603243813270))).map Grid.toRows)
private def box11387_12_gram0_run0 : Option (Grid 12) := box11387_12_gram0_run0Rows.map Grid.ofRows
private theorem box11387_12_gram0_run0_eq : (box11387_12_start.bind (run row11387Orientation.signs 32 0x70816031403161a8a1864381816381437632613260325032617021303276618387636372a172a1527632513270326032438170816130213064a83276a18472638143a7527632603243813270)) = box11387_12_gram0_run0 := by decide +kernel

private def box11387_12_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_12_gram0_run0.bind (run row11387Orientation.signs 6 0x70816031403161a8a1864381))).map Grid.toRows)
private def box11387_12_gram0_run32 : Option (Grid 12) := box11387_12_gram0_run32Rows.map Grid.ofRows
private theorem box11387_12_gram0_run32_eq : (box11387_12_gram0_run0.bind (run row11387Orientation.signs 6 0x70816031403161a8a1864381)) = box11387_12_gram0_run32 := by decide +kernel

private theorem box11387_12_gram0_run : box11387_12_start.bind (run row11387Orientation.signs 38 0x70816031403161a8a1864381816381437632613260325032617021303276618387636372a172a1527632513270326032438170816130213064a83276a18472638143a7527632603243813270) = box11387_12_gram0_run32 :=
  run_from_eq row11387Orientation.signs 32 6 0x70816031403161a8a1864381816381437632613260325032617021303276618387636372a172a1527632513270326032438170816130213064a83276a18472638143a7527632603243813270 box11387_12_gram0_run0_eq (box11387_12_gram0_run32_eq)

private def box11387_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_12_gram0_run32 0 0 0 5 (103731221300513) false).map Grid.toRows)
private def box11387_12_gram0_left : Option (Grid 12) := box11387_12_gram0_leftRows.map Grid.ofRows
private theorem box11387_12_gram0_left_eq : splitChild? row11387Orientation.signs box11387_12_gram0_run32 0 0 0 5 (103731221300513) false = box11387_12_gram0_left := by decide +kernel

private def box11387_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_12_gram0_run32 0 0 0 5 (103731221300513) true).map Grid.toRows)
private def box11387_12_gram0_right : Option (Grid 12) := box11387_12_gram0_rightRows.map Grid.ofRows
private theorem box11387_12_gram0_right_eq : splitChild? row11387Orientation.signs box11387_12_gram0_run32 0 0 0 5 (103731221300513) true = box11387_12_gram0_right := by decide +kernel

private theorem box11387_12_gram1_run : box11387_12_gram0_left.bind (run row11387Orientation.signs 0 0x0) = box11387_12_gram0_left :=
  run_from_zero row11387Orientation.signs 0 box11387_12_gram0_left

private def box11387_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_12_gram0_left 0 0 3 5 (-113400362544283) false).map Grid.toRows)
private def box11387_12_gram1_left : Option (Grid 12) := box11387_12_gram1_leftRows.map Grid.ofRows
private theorem box11387_12_gram1_left_eq : splitChild? row11387Orientation.signs box11387_12_gram0_left 0 0 3 5 (-113400362544283) false = box11387_12_gram1_left := by decide +kernel

private def box11387_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_12_gram0_left 0 0 3 5 (-113400362544283) true).map Grid.toRows)
private def box11387_12_gram1_right : Option (Grid 12) := box11387_12_gram1_rightRows.map Grid.ofRows
private theorem box11387_12_gram1_right_eq : splitChild? row11387Orientation.signs box11387_12_gram0_left 0 0 3 5 (-113400362544283) true = box11387_12_gram1_right := by decide +kernel

private def box11387_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_12_gram1_left.bind (run row11387Orientation.signs 32 0x61a881a68163613232412130432061a8638481638143a15264326132513232414031214021304320421032414031213043206452324140314320425340314350))).map Grid.toRows)
private def box11387_12_gram2_run0 : Option (Grid 12) := box11387_12_gram2_run0Rows.map Grid.ofRows
private theorem box11387_12_gram2_run0_eq : (box11387_12_gram1_left.bind (run row11387Orientation.signs 32 0x61a881a68163613232412130432061a8638481638143a15264326132513232414031214021304320421032414031213043206452324140314320425340314350)) = box11387_12_gram2_run0 := by decide +kernel

private theorem box11387_12_gram2_run : box11387_12_gram1_left.bind (run row11387Orientation.signs 32 0x61a881a68163613232412130432061a8638481638143a15264326132513232414031214021304320421032414031213043206452324140314320425340314350) = box11387_12_gram2_run0 :=
  box11387_12_gram2_run0_eq

def box11387_12_gram2 : Tree 12 := .close 32 0x61a881a68163613232412130432061a8638481638143a15264326132513232414031214021304320421032414031213043206452324140314320425340314350
private theorem box11387_12_gram2_checked : box11387_12_gram2.checkToFrom row11387Orientation.signs (fun _ => false) box11387_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box11387_12_gram2_run (by decide +kernel)

private def box11387_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_12_gram1_right.bind (run row11387Orientation.signs 32 0x728565738273876363724031728582738763637243815376728565838273876381636372728582738763814363725376728565838273876363726452613243817285657382738763816342536372728582738763637272855376827665838753))).map Grid.toRows)
private def box11387_12_gram3_run0 : Option (Grid 12) := box11387_12_gram3_run0Rows.map Grid.ofRows
private theorem box11387_12_gram3_run0_eq : (box11387_12_gram1_right.bind (run row11387Orientation.signs 32 0x728565738273876363724031728582738763637243815376728565838273876381636372728582738763814363725376728565838273876363726452613243817285657382738763816342536372728582738763637272855376827665838753)) = box11387_12_gram3_run0 := by decide +kernel

private def box11387_12_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_12_gram3_run0.bind (run row11387Orientation.signs 16 0x7285657382738763637240317285827387636372438153767285658382738763))).map Grid.toRows)
private def box11387_12_gram3_run32 : Option (Grid 12) := box11387_12_gram3_run32Rows.map Grid.ofRows
private theorem box11387_12_gram3_run32_eq : (box11387_12_gram3_run0.bind (run row11387Orientation.signs 16 0x7285657382738763637240317285827387636372438153767285658382738763)) = box11387_12_gram3_run32 := by decide +kernel

private theorem box11387_12_gram3_run : box11387_12_gram1_right.bind (run row11387Orientation.signs 48 0x728565738273876363724031728582738763637243815376728565838273876381636372728582738763814363725376728565838273876363726452613243817285657382738763816342536372728582738763637272855376827665838753) = box11387_12_gram3_run32 :=
  run_from_eq row11387Orientation.signs 32 16 0x728565738273876363724031728582738763637243815376728565838273876381636372728582738763814363725376728565838273876363726452613243817285657382738763816342536372728582738763637272855376827665838753 box11387_12_gram3_run0_eq (box11387_12_gram3_run32_eq)

private def box11387_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_12_gram3_run32 0 0 0 5 (65159691392485) false).map Grid.toRows)
private def box11387_12_gram3_left : Option (Grid 12) := box11387_12_gram3_leftRows.map Grid.ofRows
private theorem box11387_12_gram3_left_eq : splitChild? row11387Orientation.signs box11387_12_gram3_run32 0 0 0 5 (65159691392485) false = box11387_12_gram3_left := by decide +kernel

private def box11387_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_12_gram3_run32 0 0 0 5 (65159691392485) true).map Grid.toRows)
private def box11387_12_gram3_right : Option (Grid 12) := box11387_12_gram3_rightRows.map Grid.ofRows
private theorem box11387_12_gram3_right_eq : splitChild? row11387Orientation.signs box11387_12_gram3_run32 0 0 0 5 (65159691392485) true = box11387_12_gram3_right := by decide +kernel

private def box11387_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_12_gram3_left.bind (run row11387Orientation.signs 32 0x61a881a68163a152613263212130321061a863848163814363726432613243612150513021304210321061a872858273876381634253814363725062653264326132603260314031432121505130213053204210321061a87285827387638163425381436372506261326032403143212150513021305310421032108276728565738273876387534253637250626052403143212150513051204210))).map Grid.toRows)
private def box11387_12_gram4_run0 : Option (Grid 12) := box11387_12_gram4_run0Rows.map Grid.ofRows
private theorem box11387_12_gram4_run0_eq : (box11387_12_gram3_left.bind (run row11387Orientation.signs 32 0x61a881a68163a152613263212130321061a863848163814363726432613243612150513021304210321061a872858273876381634253814363725062653264326132603260314031432121505130213053204210321061a87285827387638163425381436372506261326032403143212150513021305310421032108276728565738273876387534253637250626052403143212150513051204210)) = box11387_12_gram4_run0 := by decide +kernel

private def box11387_12_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_12_gram4_run0.bind (run row11387Orientation.signs 32 0x61a881a68163a152613263212130321061a863848163814363726432613243612150513021304210321061a872858273876381634253814363725062653264326132603260314031432121505130213053204210321061a872858273))).map Grid.toRows)
private def box11387_12_gram4_run32 : Option (Grid 12) := box11387_12_gram4_run32Rows.map Grid.ofRows
private theorem box11387_12_gram4_run32_eq : (box11387_12_gram4_run0.bind (run row11387Orientation.signs 32 0x61a881a68163a152613263212130321061a863848163814363726432613243612150513021304210321061a872858273876381634253814363725062653264326132603260314031432121505130213053204210321061a872858273)) = box11387_12_gram4_run32 := by decide +kernel

private def box11387_12_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_12_gram4_run32.bind (run row11387Orientation.signs 14 0x61a881a68163a152613263212130321061a863848163814363726432))).map Grid.toRows)
private def box11387_12_gram4_run64 : Option (Grid 12) := box11387_12_gram4_run64Rows.map Grid.ofRows
private theorem box11387_12_gram4_run64_eq : (box11387_12_gram4_run32.bind (run row11387Orientation.signs 14 0x61a881a68163a152613263212130321061a863848163814363726432)) = box11387_12_gram4_run64 := by decide +kernel

private theorem box11387_12_gram4_run : box11387_12_gram3_left.bind (run row11387Orientation.signs 78 0x61a881a68163a152613263212130321061a863848163814363726432613243612150513021304210321061a872858273876381634253814363725062653264326132603260314031432121505130213053204210321061a87285827387638163425381436372506261326032403143212150513021305310421032108276728565738273876387534253637250626052403143212150513051204210) = box11387_12_gram4_run64 :=
  run_from_eq row11387Orientation.signs 32 46 0x61a881a68163a152613263212130321061a863848163814363726432613243612150513021304210321061a872858273876381634253814363725062653264326132603260314031432121505130213053204210321061a87285827387638163425381436372506261326032403143212150513021305310421032108276728565738273876387534253637250626052403143212150513051204210 box11387_12_gram4_run0_eq (run_from_eq row11387Orientation.signs 32 14 0x61a881a68163a152613263212130321061a863848163814363726432613243612150513021304210321061a872858273876381634253814363725062653264326132603260314031432121505130213053204210321061a872858273 box11387_12_gram4_run32_eq (box11387_12_gram4_run64_eq))

def box11387_12_gram4 : Tree 12 := .close 78 0x61a881a68163a152613263212130321061a863848163814363726432613243612150513021304210321061a872858273876381634253814363725062653264326132603260314031432121505130213053204210321061a87285827387638163425381436372506261326032403143212150513021305310421032108276728565738273876387534253637250626052403143212150513051204210
private theorem box11387_12_gram4_checked : box11387_12_gram4.checkToFrom row11387Orientation.signs (fun _ => false) box11387_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box11387_12_gram4_run (by decide +kernel)

private def box11387_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_12_gram3_right.bind (run row11387Orientation.signs 5 0xa762a052a031a286a365))).map Grid.toRows)
private def box11387_12_gram5_run0 : Option (Grid 12) := box11387_12_gram5_run0Rows.map Grid.ofRows
private theorem box11387_12_gram5_run0_eq : (box11387_12_gram3_right.bind (run row11387Orientation.signs 5 0xa762a052a031a286a365)) = box11387_12_gram5_run0 := by decide +kernel

private theorem box11387_12_gram5_run : box11387_12_gram3_right.bind (run row11387Orientation.signs 5 0xa762a052a031a286a365) = box11387_12_gram5_run0 :=
  box11387_12_gram5_run0_eq

private def box11387_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_12_gram5_run0 0 0 3 5 (-86843550385260) false).map Grid.toRows)
private def box11387_12_gram5_left : Option (Grid 12) := box11387_12_gram5_leftRows.map Grid.ofRows
private theorem box11387_12_gram5_left_eq : splitChild? row11387Orientation.signs box11387_12_gram5_run0 0 0 3 5 (-86843550385260) false = box11387_12_gram5_left := by decide +kernel

private def box11387_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_12_gram5_run0 0 0 3 5 (-86843550385260) true).map Grid.toRows)
private def box11387_12_gram5_right : Option (Grid 12) := box11387_12_gram5_rightRows.map Grid.ofRows
private theorem box11387_12_gram5_right_eq : splitChild? row11387Orientation.signs box11387_12_gram5_run0 0 0 3 5 (-86843550385260) true = box11387_12_gram5_right := by decide +kernel

private def box11387_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_12_gram5_left.bind (run row11387Orientation.signs 5 0xa031a172a78682768753))).map Grid.toRows)
private def box11387_12_gram6_run0 : Option (Grid 12) := box11387_12_gram6_run0Rows.map Grid.ofRows
private theorem box11387_12_gram6_run0_eq : (box11387_12_gram5_left.bind (run row11387Orientation.signs 5 0xa031a172a78682768753)) = box11387_12_gram6_run0 := by decide +kernel

private theorem box11387_12_gram6_run : box11387_12_gram5_left.bind (run row11387Orientation.signs 5 0xa031a172a78682768753) = box11387_12_gram6_run0 :=
  box11387_12_gram6_run0_eq

private def box11387_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_12_gram6_run0 0 0 0 5 (84445456346499) false).map Grid.toRows)
private def box11387_12_gram6_left : Option (Grid 12) := box11387_12_gram6_leftRows.map Grid.ofRows
private theorem box11387_12_gram6_left_eq : splitChild? row11387Orientation.signs box11387_12_gram6_run0 0 0 0 5 (84445456346499) false = box11387_12_gram6_left := by decide +kernel

private def box11387_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_12_gram6_run0 0 0 0 5 (84445456346499) true).map Grid.toRows)
private def box11387_12_gram6_right : Option (Grid 12) := box11387_12_gram6_rightRows.map Grid.ofRows
private theorem box11387_12_gram6_right_eq : splitChild? row11387Orientation.signs box11387_12_gram6_run0 0 0 0 5 (84445456346499) true = box11387_12_gram6_right := by decide +kernel

private def box11387_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_12_gram6_left.bind (run row11387Orientation.signs 28 0xa3656580603161a8728565738763816381436372436164326132425061a872858763816381436372a05240314350a2867285403143508250))).map Grid.toRows)
private def box11387_12_gram7_run0 : Option (Grid 12) := box11387_12_gram7_run0Rows.map Grid.ofRows
private theorem box11387_12_gram7_run0_eq : (box11387_12_gram6_left.bind (run row11387Orientation.signs 28 0xa3656580603161a8728565738763816381436372436164326132425061a872858763816381436372a05240314350a2867285403143508250)) = box11387_12_gram7_run0 := by decide +kernel

private theorem box11387_12_gram7_run : box11387_12_gram6_left.bind (run row11387Orientation.signs 28 0xa3656580603161a8728565738763816381436372436164326132425061a872858763816381436372a05240314350a2867285403143508250) = box11387_12_gram7_run0 :=
  box11387_12_gram7_run0_eq

private def box11387_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_12_gram7_run0 0 0 3 5 (-100121956464772) false).map Grid.toRows)
private def box11387_12_gram7_left : Option (Grid 12) := box11387_12_gram7_leftRows.map Grid.ofRows
private theorem box11387_12_gram7_left_eq : splitChild? row11387Orientation.signs box11387_12_gram7_run0 0 0 3 5 (-100121956464772) false = box11387_12_gram7_left := by decide +kernel

private def box11387_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_12_gram7_run0 0 0 3 5 (-100121956464772) true).map Grid.toRows)
private def box11387_12_gram7_right : Option (Grid 12) := box11387_12_gram7_rightRows.map Grid.ofRows
private theorem box11387_12_gram7_right_eq : splitChild? row11387Orientation.signs box11387_12_gram7_run0 0 0 3 5 (-100121956464772) true = box11387_12_gram7_right := by decide +kernel

private def box11387_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_12_gram7_left.bind (run row11387Orientation.signs 19 0xa73232a1a231a721a321a1502130a310321021a7a786a2867285a78382738753a051a1505130))).map Grid.toRows)
private def box11387_12_gram8_run0 : Option (Grid 12) := box11387_12_gram8_run0Rows.map Grid.ofRows
private theorem box11387_12_gram8_run0_eq : (box11387_12_gram7_left.bind (run row11387Orientation.signs 19 0xa73232a1a231a721a321a1502130a310321021a7a786a2867285a78382738753a051a1505130)) = box11387_12_gram8_run0 := by decide +kernel

private theorem box11387_12_gram8_run : box11387_12_gram7_left.bind (run row11387Orientation.signs 19 0xa73232a1a231a721a321a1502130a310321021a7a786a2867285a78382738753a051a1505130) = box11387_12_gram8_run0 :=
  box11387_12_gram8_run0_eq

def box11387_12_gram8 : Tree 12 := .close 19 0xa73232a1a231a721a321a1502130a310321021a7a786a2867285a78382738753a051a1505130
private theorem box11387_12_gram8_checked : box11387_12_gram8.checkToFrom row11387Orientation.signs (fun _ => false) box11387_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box11387_12_gram8_run (by decide +kernel)

private def box11387_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_12_gram7_right.bind (run row11387Orientation.signs 3 0x812082768753))).map Grid.toRows)
private def box11387_12_gram9_run0 : Option (Grid 12) := box11387_12_gram9_run0Rows.map Grid.ofRows
private theorem box11387_12_gram9_run0_eq : (box11387_12_gram7_right.bind (run row11387Orientation.signs 3 0x812082768753)) = box11387_12_gram9_run0 := by decide +kernel

private theorem box11387_12_gram9_run : box11387_12_gram7_right.bind (run row11387Orientation.signs 3 0x812082768753) = box11387_12_gram9_run0 :=
  box11387_12_gram9_run0_eq

def box11387_12_gram9 : Tree 12 := .close 3 0x812082768753
private theorem box11387_12_gram9_checked : box11387_12_gram9.checkToFrom row11387Orientation.signs (fun _ => false) box11387_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box11387_12_gram9_run (by decide +kernel)

def box11387_12_gram7 : Tree 12 := .split 28 0xa3656580603161a8728565738763816381436372436164326132425061a872858763816381436372a05240314350a2867285403143508250 3 5 (-100121956464772) box11387_12_gram8 box11387_12_gram9
private theorem box11387_12_gram7_checked : box11387_12_gram7.checkToFrom row11387Orientation.signs (fun _ => false) box11387_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box11387_12_gram7_run box11387_12_gram7_left_eq box11387_12_gram7_right_eq box11387_12_gram8_checked box11387_12_gram9_checked

private def box11387_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_12_gram6_right.bind (run row11387Orientation.signs 15 0xa520a51050a2a052a03151a0a130a510a310a286a052a0318250a1505130))).map Grid.toRows)
private def box11387_12_gram10_run0 : Option (Grid 12) := box11387_12_gram10_run0Rows.map Grid.ofRows
private theorem box11387_12_gram10_run0_eq : (box11387_12_gram6_right.bind (run row11387Orientation.signs 15 0xa520a51050a2a052a03151a0a130a510a310a286a052a0318250a1505130)) = box11387_12_gram10_run0 := by decide +kernel

private theorem box11387_12_gram10_run : box11387_12_gram6_right.bind (run row11387Orientation.signs 15 0xa520a51050a2a052a03151a0a130a510a310a286a052a0318250a1505130) = box11387_12_gram10_run0 :=
  box11387_12_gram10_run0_eq

def box11387_12_gram10 : Tree 12 := .close 15 0xa520a51050a2a052a03151a0a130a510a310a286a052a0318250a1505130
private theorem box11387_12_gram10_checked : box11387_12_gram10.checkToFrom row11387Orientation.signs (fun _ => false) box11387_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box11387_12_gram10_run (by decide +kernel)

def box11387_12_gram6 : Tree 12 := .split 5 0xa031a172a78682768753 0 5 (84445456346499) box11387_12_gram7 box11387_12_gram10
private theorem box11387_12_gram6_checked : box11387_12_gram6.checkToFrom row11387Orientation.signs (fun _ => false) box11387_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box11387_12_gram6_run box11387_12_gram6_left_eq box11387_12_gram6_right_eq box11387_12_gram7_checked box11387_12_gram10_checked

private def box11387_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_12_gram5_right.bind (run row11387Orientation.signs 4 0x6385637565836573))).map Grid.toRows)
private def box11387_12_gram11_run0 : Option (Grid 12) := box11387_12_gram11_run0Rows.map Grid.ofRows
private theorem box11387_12_gram11_run0_eq : (box11387_12_gram5_right.bind (run row11387Orientation.signs 4 0x6385637565836573)) = box11387_12_gram11_run0 := by decide +kernel

private theorem box11387_12_gram11_run : box11387_12_gram5_right.bind (run row11387Orientation.signs 4 0x6385637565836573) = box11387_12_gram11_run0 :=
  box11387_12_gram11_run0_eq

def box11387_12_gram11 : Tree 12 := .close 4 0x6385637565836573
private theorem box11387_12_gram11_checked : box11387_12_gram11.checkToFrom row11387Orientation.signs (fun _ => false) box11387_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box11387_12_gram11_run (by decide +kernel)

def box11387_12_gram5 : Tree 12 := .split 5 0xa762a052a031a286a365 3 5 (-86843550385260) box11387_12_gram6 box11387_12_gram11
private theorem box11387_12_gram5_checked : box11387_12_gram5.checkToFrom row11387Orientation.signs (fun _ => false) box11387_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box11387_12_gram5_run box11387_12_gram5_left_eq box11387_12_gram5_right_eq box11387_12_gram6_checked box11387_12_gram11_checked

def box11387_12_gram3 : Tree 12 := .split 48 0x728565738273876363724031728582738763637243815376728565838273876381636372728582738763814363725376728565838273876363726452613243817285657382738763816342536372728582738763637272855376827665838753 0 5 (65159691392485) box11387_12_gram4 box11387_12_gram5
private theorem box11387_12_gram3_checked : box11387_12_gram3.checkToFrom row11387Orientation.signs (fun _ => false) box11387_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box11387_12_gram3_run box11387_12_gram3_left_eq box11387_12_gram3_right_eq box11387_12_gram4_checked box11387_12_gram5_checked

def box11387_12_gram1 : Tree 12 := .split 0 0x0 3 5 (-113400362544283) box11387_12_gram2 box11387_12_gram3
private theorem box11387_12_gram1_checked : box11387_12_gram1.checkToFrom row11387Orientation.signs (fun _ => false) box11387_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box11387_12_gram1_run box11387_12_gram1_left_eq box11387_12_gram1_right_eq box11387_12_gram2_checked box11387_12_gram3_checked

private def box11387_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_12_gram0_right.bind (run row11387Orientation.signs 4 0x7610706260526580))).map Grid.toRows)
private def box11387_12_gram12_run0 : Option (Grid 12) := box11387_12_gram12_run0Rows.map Grid.ofRows
private theorem box11387_12_gram12_run0_eq : (box11387_12_gram0_right.bind (run row11387Orientation.signs 4 0x7610706260526580)) = box11387_12_gram12_run0 := by decide +kernel

private theorem box11387_12_gram12_run : box11387_12_gram0_right.bind (run row11387Orientation.signs 4 0x7610706260526580) = box11387_12_gram12_run0 :=
  box11387_12_gram12_run0_eq

def box11387_12_gram12 : Tree 12 := .close 4 0x7610706260526580
private theorem box11387_12_gram12_checked : box11387_12_gram12.checkToFrom row11387Orientation.signs (fun _ => false) box11387_12_gram0_right = true :=
  Tree.checkToFrom_close_eq box11387_12_gram12_run (by decide +kernel)

def box11387_12_gram0 : Tree 12 := .split 38 0x70816031403161a8a1864381816381437632613260325032617021303276618387636372a172a1527632513270326032438170816130213064a83276a18472638143a7527632603243813270 0 5 (103731221300513) box11387_12_gram1 box11387_12_gram12
private theorem box11387_12_gram0_checked : box11387_12_gram0.checkToFrom row11387Orientation.signs (fun _ => false) box11387_12_start = true :=
  Tree.checkToFrom_split_eq box11387_12_gram0_run box11387_12_gram0_left_eq box11387_12_gram0_right_eq box11387_12_gram1_checked box11387_12_gram12_checked

def box11387_12 : CoherenceTree 12 := .box box11387_12_gram0

theorem box11387_12_checked : box11387_12.withAngles row11387Pattern row11387Orientation.signs row11387Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11387Pattern) (s := row11387Orientation.signs) (cuts := row11387Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box11387_12_gram0)
    box11387_12_start_eq box11387_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
