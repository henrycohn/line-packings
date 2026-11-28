module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11387Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11387Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11387 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11387_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11387Pattern row11387Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box11387_8_start : Option (Grid 12) := box11387_8_startRows.map Grid.ofRows
private theorem box11387_8_start_eq : (some (angleStart row11387Pattern row11387Cuts (206743370393976, 207112806300908))) = box11387_8_start := by decide +kernel

private def box11387_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_8_start.bind (run row11387Orientation.signs 21 0x96b821303276b263b3727632327661727632703260324381213064a83276a1846173b263a76276323270))).map Grid.toRows)
private def box11387_8_gram0_run0 : Option (Grid 12) := box11387_8_gram0_run0Rows.map Grid.ofRows
private theorem box11387_8_gram0_run0_eq : (box11387_8_start.bind (run row11387Orientation.signs 21 0x96b821303276b263b3727632327661727632703260324381213064a83276a1846173b263a76276323270)) = box11387_8_gram0_run0 := by decide +kernel

private theorem box11387_8_gram0_run : box11387_8_start.bind (run row11387Orientation.signs 21 0x96b821303276b263b3727632327661727632703260324381213064a83276a1846173b263a76276323270) = box11387_8_gram0_run0 :=
  box11387_8_gram0_run0_eq

private def box11387_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_8_gram0_run0 0 0 0 5 (110451879839956) false).map Grid.toRows)
private def box11387_8_gram0_left : Option (Grid 12) := box11387_8_gram0_leftRows.map Grid.ofRows
private theorem box11387_8_gram0_left_eq : splitChild? row11387Orientation.signs box11387_8_gram0_run0 0 0 0 5 (110451879839956) false = box11387_8_gram0_left := by decide +kernel

private def box11387_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_8_gram0_run0 0 0 0 5 (110451879839956) true).map Grid.toRows)
private def box11387_8_gram0_right : Option (Grid 12) := box11387_8_gram0_rightRows.map Grid.ofRows
private theorem box11387_8_gram0_right_eq : splitChild? row11387Orientation.signs box11387_8_gram0_run0 0 0 0 5 (110451879839956) true = box11387_8_gram0_right := by decide +kernel

private def box11387_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_8_gram0_left.bind (run row11387Orientation.signs 11 0x98a696b898a696b898a696b898a696b898a696b898a6))).map Grid.toRows)
private def box11387_8_gram1_run0 : Option (Grid 12) := box11387_8_gram1_run0Rows.map Grid.ofRows
private theorem box11387_8_gram1_run0_eq : (box11387_8_gram0_left.bind (run row11387Orientation.signs 11 0x98a696b898a696b898a696b898a696b898a696b898a6)) = box11387_8_gram1_run0 := by decide +kernel

private theorem box11387_8_gram1_run : box11387_8_gram0_left.bind (run row11387Orientation.signs 11 0x98a696b898a696b898a696b898a696b898a696b898a6) = box11387_8_gram1_run0 :=
  box11387_8_gram1_run0_eq

private def box11387_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_8_gram1_run0 0 0 3 5 (-112592349309193) false).map Grid.toRows)
private def box11387_8_gram1_left : Option (Grid 12) := box11387_8_gram1_leftRows.map Grid.ofRows
private theorem box11387_8_gram1_left_eq : splitChild? row11387Orientation.signs box11387_8_gram1_run0 0 0 3 5 (-112592349309193) false = box11387_8_gram1_left := by decide +kernel

private def box11387_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_8_gram1_run0 0 0 3 5 (-112592349309193) true).map Grid.toRows)
private def box11387_8_gram1_right : Option (Grid 12) := box11387_8_gram1_rightRows.map Grid.ofRows
private theorem box11387_8_gram1_right_eq : splitChild? row11387Orientation.signs box11387_8_gram1_run0 0 0 3 5 (-112592349309193) true = box11387_8_gram1_right := by decide +kernel

private def box11387_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_8_gram1_left.bind (run row11387Orientation.signs 32 0x81638143a15261325132a381403121402130432032108143a152403140212140213043203210402121402130321040314021214021304320321040314021214021304320324140314021214021304320324140314021213043203241403121304320324140316170213043205132703232414031432040314253))).map Grid.toRows)
private def box11387_8_gram2_run0 : Option (Grid 12) := box11387_8_gram2_run0Rows.map Grid.ofRows
private theorem box11387_8_gram2_run0_eq : (box11387_8_gram1_left.bind (run row11387Orientation.signs 32 0x81638143a15261325132a381403121402130432032108143a152403140212140213043203210402121402130321040314021214021304320321040314021214021304320324140314021214021304320324140314021213043203241403121304320324140316170213043205132703232414031432040314253)) = box11387_8_gram2_run0 := by decide +kernel

private def box11387_8_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_8_gram2_run0.bind (run row11387Orientation.signs 29 0x81638143a15261325132a381403121402130432032108143a1524031402121402130432032104021214021303210403140212140213043203210))).map Grid.toRows)
private def box11387_8_gram2_run32 : Option (Grid 12) := box11387_8_gram2_run32Rows.map Grid.ofRows
private theorem box11387_8_gram2_run32_eq : (box11387_8_gram2_run0.bind (run row11387Orientation.signs 29 0x81638143a15261325132a381403121402130432032108143a1524031402121402130432032104021214021303210403140212140213043203210)) = box11387_8_gram2_run32 := by decide +kernel

private theorem box11387_8_gram2_run : box11387_8_gram1_left.bind (run row11387Orientation.signs 61 0x81638143a15261325132a381403121402130432032108143a152403140212140213043203210402121402130321040314021214021304320321040314021214021304320324140314021214021304320324140314021213043203241403121304320324140316170213043205132703232414031432040314253) = box11387_8_gram2_run32 :=
  run_from_eq row11387Orientation.signs 32 29 0x81638143a15261325132a381403121402130432032108143a152403140212140213043203210402121402130321040314021214021304320321040314021214021304320324140314021214021304320324140314021213043203241403121304320324140316170213043205132703232414031432040314253 box11387_8_gram2_run0_eq (box11387_8_gram2_run32_eq)

private def box11387_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_8_gram2_run32 0 0 0 5 (66066155607651) false).map Grid.toRows)
private def box11387_8_gram2_left : Option (Grid 12) := box11387_8_gram2_leftRows.map Grid.ofRows
private theorem box11387_8_gram2_left_eq : splitChild? row11387Orientation.signs box11387_8_gram2_run32 0 0 0 5 (66066155607651) false = box11387_8_gram2_left := by decide +kernel

private def box11387_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_8_gram2_run32 0 0 0 5 (66066155607651) true).map Grid.toRows)
private def box11387_8_gram2_right : Option (Grid 12) := box11387_8_gram2_rightRows.map Grid.ofRows
private theorem box11387_8_gram2_right_eq : splitChild? row11387Orientation.signs box11387_8_gram2_run32 0 0 0 5 (66066155607651) true = box11387_8_gram2_right := by decide +kernel

private def box11387_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_8_gram2_left.bind (run row11387Orientation.signs 5 0x40312150213043203210))).map Grid.toRows)
private def box11387_8_gram3_run0 : Option (Grid 12) := box11387_8_gram3_run0Rows.map Grid.ofRows
private theorem box11387_8_gram3_run0_eq : (box11387_8_gram2_left.bind (run row11387Orientation.signs 5 0x40312150213043203210)) = box11387_8_gram3_run0 := by decide +kernel

private theorem box11387_8_gram3_run : box11387_8_gram2_left.bind (run row11387Orientation.signs 5 0x40312150213043203210) = box11387_8_gram3_run0 :=
  box11387_8_gram3_run0_eq

private def box11387_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_8_gram3_run0 0 0 3 5 (-140577481074911) false).map Grid.toRows)
private def box11387_8_gram3_left : Option (Grid 12) := box11387_8_gram3_leftRows.map Grid.ofRows
private theorem box11387_8_gram3_left_eq : splitChild? row11387Orientation.signs box11387_8_gram3_run0 0 0 3 5 (-140577481074911) false = box11387_8_gram3_left := by decide +kernel

private def box11387_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_8_gram3_run0 0 0 3 5 (-140577481074911) true).map Grid.toRows)
private def box11387_8_gram3_right : Option (Grid 12) := box11387_8_gram3_rightRows.map Grid.ofRows
private theorem box11387_8_gram3_right_eq : splitChild? row11387Orientation.signs box11387_8_gram3_run0 0 0 3 5 (-140577481074911) true = box11387_8_gram3_right := by decide +kernel

private def box11387_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_8_gram3_left.bind (run row11387Orientation.signs 2 0x42534210))).map Grid.toRows)
private def box11387_8_gram4_run0 : Option (Grid 12) := box11387_8_gram4_run0Rows.map Grid.ofRows
private theorem box11387_8_gram4_run0_eq : (box11387_8_gram3_left.bind (run row11387Orientation.signs 2 0x42534210)) = box11387_8_gram4_run0 := by decide +kernel

private theorem box11387_8_gram4_run : box11387_8_gram3_left.bind (run row11387Orientation.signs 2 0x42534210) = box11387_8_gram4_run0 :=
  box11387_8_gram4_run0_eq

def box11387_8_gram4 : Tree 12 := .close 2 0x42534210
private theorem box11387_8_gram4_checked : box11387_8_gram4.checkToFrom row11387Orientation.signs (fun _ => false) box11387_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box11387_8_gram4_run (by decide +kernel)

private def box11387_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_8_gram3_right.bind (run row11387Orientation.signs 32 0xa1838143a15251324361a3212130321064a861a8a286847582732163a372a152643261328271a7217480817021304210321064a861a8728521638143a452713270328271817021304320321061a8a2867285827370327081827140318170213043203210a783875381437032a38170814031213043203210))).map Grid.toRows)
private def box11387_8_gram5_run0 : Option (Grid 12) := box11387_8_gram5_run0Rows.map Grid.ofRows
private theorem box11387_8_gram5_run0_eq : (box11387_8_gram3_right.bind (run row11387Orientation.signs 32 0xa1838143a15251324361a3212130321064a861a8a286847582732163a372a152643261328271a7217480817021304210321064a861a8728521638143a452713270328271817021304320321061a8a2867285827370327081827140318170213043203210a783875381437032a38170814031213043203210)) = box11387_8_gram5_run0 := by decide +kernel

private def box11387_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_8_gram5_run0.bind (run row11387Orientation.signs 28 0xa1838143a15251324361a3212130321064a861a8a286847582732163a372a152643261328271a7217480817021304210321064a861a87285))).map Grid.toRows)
private def box11387_8_gram5_run32 : Option (Grid 12) := box11387_8_gram5_run32Rows.map Grid.ofRows
private theorem box11387_8_gram5_run32_eq : (box11387_8_gram5_run0.bind (run row11387Orientation.signs 28 0xa1838143a15251324361a3212130321064a861a8a286847582732163a372a152643261328271a7217480817021304210321064a861a87285)) = box11387_8_gram5_run32 := by decide +kernel

private theorem box11387_8_gram5_run : box11387_8_gram3_right.bind (run row11387Orientation.signs 60 0xa1838143a15251324361a3212130321064a861a8a286847582732163a372a152643261328271a7217480817021304210321064a861a8728521638143a452713270328271817021304320321061a8a2867285827370327081827140318170213043203210a783875381437032a38170814031213043203210) = box11387_8_gram5_run32 :=
  run_from_eq row11387Orientation.signs 32 28 0xa1838143a15251324361a3212130321064a861a8a286847582732163a372a152643261328271a7217480817021304210321064a861a8728521638143a452713270328271817021304320321061a8a2867285827370327081827140318170213043203210a783875381437032a38170814031213043203210 box11387_8_gram5_run0_eq (box11387_8_gram5_run32_eq)

def box11387_8_gram5 : Tree 12 := .close 60 0xa1838143a15251324361a3212130321064a861a8a286847582732163a372a152643261328271a7217480817021304210321064a861a8728521638143a452713270328271817021304320321061a8a2867285827370327081827140318170213043203210a783875381437032a38170814031213043203210
private theorem box11387_8_gram5_checked : box11387_8_gram5.checkToFrom row11387Orientation.signs (fun _ => false) box11387_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box11387_8_gram5_run (by decide +kernel)

def box11387_8_gram3 : Tree 12 := .split 5 0x40312150213043203210 3 5 (-140577481074911) box11387_8_gram4 box11387_8_gram5
private theorem box11387_8_gram3_checked : box11387_8_gram3.checkToFrom row11387Orientation.signs (fun _ => false) box11387_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box11387_8_gram3_run box11387_8_gram3_left_eq box11387_8_gram3_right_eq box11387_8_gram4_checked box11387_8_gram5_checked

private def box11387_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_8_gram2_right.bind (run row11387Orientation.signs 30 0xa041a431a421a321a4504250a150324021402130a3104310a28682738753405382435043a0524052a381a0513241a031403143504250213053103210))).map Grid.toRows)
private def box11387_8_gram6_run0 : Option (Grid 12) := box11387_8_gram6_run0Rows.map Grid.ofRows
private theorem box11387_8_gram6_run0_eq : (box11387_8_gram2_right.bind (run row11387Orientation.signs 30 0xa041a431a421a321a4504250a150324021402130a3104310a28682738753405382435043a0524052a381a0513241a031403143504250213053103210)) = box11387_8_gram6_run0 := by decide +kernel

private theorem box11387_8_gram6_run : box11387_8_gram2_right.bind (run row11387Orientation.signs 30 0xa041a431a421a321a4504250a150324021402130a3104310a28682738753405382435043a0524052a381a0513241a031403143504250213053103210) = box11387_8_gram6_run0 :=
  box11387_8_gram6_run0_eq

def box11387_8_gram6 : Tree 12 := .close 30 0xa041a431a421a321a4504250a150324021402130a3104310a28682738753405382435043a0524052a381a0513241a031403143504250213053103210
private theorem box11387_8_gram6_checked : box11387_8_gram6.checkToFrom row11387Orientation.signs (fun _ => false) box11387_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box11387_8_gram6_run (by decide +kernel)

def box11387_8_gram2 : Tree 12 := .split 61 0x81638143a15261325132a381403121402130432032108143a152403140212140213043203210402121402130321040314021214021304320321040314021214021304320324140314021214021304320324140314021213043203241403121304320324140316170213043205132703232414031432040314253 0 5 (66066155607651) box11387_8_gram3 box11387_8_gram6
private theorem box11387_8_gram2_checked : box11387_8_gram2.checkToFrom row11387Orientation.signs (fun _ => false) box11387_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box11387_8_gram2_run box11387_8_gram2_left_eq box11387_8_gram2_right_eq box11387_8_gram3_checked box11387_8_gram6_checked

private def box11387_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_8_gram1_right.bind (run row11387Orientation.signs 3 0x425353766583))).map Grid.toRows)
private def box11387_8_gram7_run0 : Option (Grid 12) := box11387_8_gram7_run0Rows.map Grid.ofRows
private theorem box11387_8_gram7_run0_eq : (box11387_8_gram1_right.bind (run row11387Orientation.signs 3 0x425353766583)) = box11387_8_gram7_run0 := by decide +kernel

private theorem box11387_8_gram7_run : box11387_8_gram1_right.bind (run row11387Orientation.signs 3 0x425353766583) = box11387_8_gram7_run0 :=
  box11387_8_gram7_run0_eq

private def box11387_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_8_gram7_run0 0 0 0 5 (66341457119024) false).map Grid.toRows)
private def box11387_8_gram7_left : Option (Grid 12) := box11387_8_gram7_leftRows.map Grid.ofRows
private theorem box11387_8_gram7_left_eq : splitChild? row11387Orientation.signs box11387_8_gram7_run0 0 0 0 5 (66341457119024) false = box11387_8_gram7_left := by decide +kernel

private def box11387_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_8_gram7_run0 0 0 0 5 (66341457119024) true).map Grid.toRows)
private def box11387_8_gram7_right : Option (Grid 12) := box11387_8_gram7_rightRows.map Grid.ofRows
private theorem box11387_8_gram7_right_eq : splitChild? row11387Orientation.signs box11387_8_gram7_run0 0 0 0 5 (66341457119024) true = box11387_8_gram7_right := by decide +kernel

private def box11387_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_8_gram7_left.bind (run row11387Orientation.signs 32 0x654365a24362634264324361a231213053104210321064b942b896a8b49898a69643a362a152b432643293a14361a2314031215051302130512042103210b4a996a893a891a861a898a682a6b376b276638481634253964381435062a352a152763265326432613293a14361a431a2314031ba80215051302130512053104210321093a891a861a8816342538143b0625062a352a15265326432613260324361a231a03160314031215051302130512053104210321061a88163425381435062a352a15265326432613260324361a23140314321215051302130512053104210321061a88163425381435062a352a1526532643261326032a2314031432121505130213051205310421032108276425350626452a352a152653260326031403143212130532051204210321061a881638753425381436132403143216170213053203210a152215051305120))).map Grid.toRows)
private def box11387_8_gram8_run0 : Option (Grid 12) := box11387_8_gram8_run0Rows.map Grid.ofRows
private theorem box11387_8_gram8_run0_eq : (box11387_8_gram7_left.bind (run row11387Orientation.signs 32 0x654365a24362634264324361a231213053104210321064b942b896a8b49898a69643a362a152b432643293a14361a2314031215051302130512042103210b4a996a893a891a861a898a682a6b376b276638481634253964381435062a352a152763265326432613293a14361a431a2314031ba80215051302130512053104210321093a891a861a8816342538143b0625062a352a15265326432613260324361a231a03160314031215051302130512053104210321061a88163425381435062a352a15265326432613260324361a23140314321215051302130512053104210321061a88163425381435062a352a1526532643261326032a2314031432121505130213051205310421032108276425350626452a352a152653260326031403143212130532051204210321061a881638753425381436132403143216170213053203210a152215051305120)) = box11387_8_gram8_run0 := by decide +kernel

private def box11387_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_8_gram8_run0.bind (run row11387Orientation.signs 32 0x654365a24362634264324361a231213053104210321064b942b896a8b49898a69643a362a152b432643293a14361a2314031215051302130512042103210b4a996a893a891a861a898a682a6b376b276638481634253964381435062a352a152763265326432613293a14361a431a2314031ba80215051302130512053104210321093a891a861a8816342538143b0625062a352a15265326432613260324361a231a03160314031215051302130512053104210321061a88163425381435062a352a15265326432613260324361a23140314321215051302130512053104210321061a88163425381435062a352a1526532643261326032a231403143212150513021305120531042103210))).map Grid.toRows)
private def box11387_8_gram8_run32 : Option (Grid 12) := box11387_8_gram8_run32Rows.map Grid.ofRows
private theorem box11387_8_gram8_run32_eq : (box11387_8_gram8_run0.bind (run row11387Orientation.signs 32 0x654365a24362634264324361a231213053104210321064b942b896a8b49898a69643a362a152b432643293a14361a2314031215051302130512042103210b4a996a893a891a861a898a682a6b376b276638481634253964381435062a352a152763265326432613293a14361a431a2314031ba80215051302130512053104210321093a891a861a8816342538143b0625062a352a15265326432613260324361a231a03160314031215051302130512053104210321061a88163425381435062a352a15265326432613260324361a23140314321215051302130512053104210321061a88163425381435062a352a1526532643261326032a231403143212150513021305120531042103210)) = box11387_8_gram8_run32 := by decide +kernel

private def box11387_8_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_8_gram8_run32.bind (run row11387Orientation.signs 32 0x654365a24362634264324361a231213053104210321064b942b896a8b49898a69643a362a152b432643293a14361a2314031215051302130512042103210b4a996a893a891a861a898a682a6b376b276638481634253964381435062a352a152763265326432613293a14361a431a2314031ba80215051302130512053104210321093a891a861a8816342538143b0625062a352a15265326432613260324361a231a03160314031215051302130512053104210321061a88163425381435062a352a1526532643261326032))).map Grid.toRows)
private def box11387_8_gram8_run64 : Option (Grid 12) := box11387_8_gram8_run64Rows.map Grid.ofRows
private theorem box11387_8_gram8_run64_eq : (box11387_8_gram8_run32.bind (run row11387Orientation.signs 32 0x654365a24362634264324361a231213053104210321064b942b896a8b49898a69643a362a152b432643293a14361a2314031215051302130512042103210b4a996a893a891a861a898a682a6b376b276638481634253964381435062a352a152763265326432613293a14361a431a2314031ba80215051302130512053104210321093a891a861a8816342538143b0625062a352a15265326432613260324361a231a03160314031215051302130512053104210321061a88163425381435062a352a1526532643261326032)) = box11387_8_gram8_run64 := by decide +kernel

private def box11387_8_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_8_gram8_run64.bind (run row11387Orientation.signs 32 0x654365a24362634264324361a231213053104210321064b942b896a8b49898a69643a362a152b432643293a14361a2314031215051302130512042103210b4a996a893a891a861a898a682a6b376b276638481634253964381435062a352a152763265326432613293a14361a431a2314031ba80215051302130512053104210321093a891a861a881634253))).map Grid.toRows)
private def box11387_8_gram8_run96 : Option (Grid 12) := box11387_8_gram8_run96Rows.map Grid.ofRows
private theorem box11387_8_gram8_run96_eq : (box11387_8_gram8_run64.bind (run row11387Orientation.signs 32 0x654365a24362634264324361a231213053104210321064b942b896a8b49898a69643a362a152b432643293a14361a2314031215051302130512042103210b4a996a893a891a861a898a682a6b376b276638481634253964381435062a352a152763265326432613293a14361a431a2314031ba80215051302130512053104210321093a891a861a881634253)) = box11387_8_gram8_run96 := by decide +kernel

private def box11387_8_gram8_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_8_gram8_run96.bind (run row11387Orientation.signs 32 0x654365a24362634264324361a231213053104210321064b942b896a8b49898a69643a362a152b432643293a14361a2314031215051302130512042103210b4a996a893a891a861a898a682a6))).map Grid.toRows)
private def box11387_8_gram8_run128 : Option (Grid 12) := box11387_8_gram8_run128Rows.map Grid.ofRows
private theorem box11387_8_gram8_run128_eq : (box11387_8_gram8_run96.bind (run row11387Orientation.signs 32 0x654365a24362634264324361a231213053104210321064b942b896a8b49898a69643a362a152b432643293a14361a2314031215051302130512042103210b4a996a893a891a861a898a682a6)) = box11387_8_gram8_run128 := by decide +kernel

private def box11387_8_gram8_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_8_gram8_run128.bind (run row11387Orientation.signs 6 0x654365a24362634264324361))).map Grid.toRows)
private def box11387_8_gram8_run160 : Option (Grid 12) := box11387_8_gram8_run160Rows.map Grid.ofRows
private theorem box11387_8_gram8_run160_eq : (box11387_8_gram8_run128.bind (run row11387Orientation.signs 6 0x654365a24362634264324361)) = box11387_8_gram8_run160 := by decide +kernel

private theorem box11387_8_gram8_run : box11387_8_gram7_left.bind (run row11387Orientation.signs 166 0x654365a24362634264324361a231213053104210321064b942b896a8b49898a69643a362a152b432643293a14361a2314031215051302130512042103210b4a996a893a891a861a898a682a6b376b276638481634253964381435062a352a152763265326432613293a14361a431a2314031ba80215051302130512053104210321093a891a861a8816342538143b0625062a352a15265326432613260324361a231a03160314031215051302130512053104210321061a88163425381435062a352a15265326432613260324361a23140314321215051302130512053104210321061a88163425381435062a352a1526532643261326032a2314031432121505130213051205310421032108276425350626452a352a152653260326031403143212130532051204210321061a881638753425381436132403143216170213053203210a152215051305120) = box11387_8_gram8_run160 :=
  run_from_eq row11387Orientation.signs 32 134 0x654365a24362634264324361a231213053104210321064b942b896a8b49898a69643a362a152b432643293a14361a2314031215051302130512042103210b4a996a893a891a861a898a682a6b376b276638481634253964381435062a352a152763265326432613293a14361a431a2314031ba80215051302130512053104210321093a891a861a8816342538143b0625062a352a15265326432613260324361a231a03160314031215051302130512053104210321061a88163425381435062a352a15265326432613260324361a23140314321215051302130512053104210321061a88163425381435062a352a1526532643261326032a2314031432121505130213051205310421032108276425350626452a352a152653260326031403143212130532051204210321061a881638753425381436132403143216170213053203210a152215051305120 box11387_8_gram8_run0_eq (run_from_eq row11387Orientation.signs 32 102 0x654365a24362634264324361a231213053104210321064b942b896a8b49898a69643a362a152b432643293a14361a2314031215051302130512042103210b4a996a893a891a861a898a682a6b376b276638481634253964381435062a352a152763265326432613293a14361a431a2314031ba80215051302130512053104210321093a891a861a8816342538143b0625062a352a15265326432613260324361a231a03160314031215051302130512053104210321061a88163425381435062a352a15265326432613260324361a23140314321215051302130512053104210321061a88163425381435062a352a1526532643261326032a231403143212150513021305120531042103210 box11387_8_gram8_run32_eq (run_from_eq row11387Orientation.signs 32 70 0x654365a24362634264324361a231213053104210321064b942b896a8b49898a69643a362a152b432643293a14361a2314031215051302130512042103210b4a996a893a891a861a898a682a6b376b276638481634253964381435062a352a152763265326432613293a14361a431a2314031ba80215051302130512053104210321093a891a861a8816342538143b0625062a352a15265326432613260324361a231a03160314031215051302130512053104210321061a88163425381435062a352a1526532643261326032 box11387_8_gram8_run64_eq (run_from_eq row11387Orientation.signs 32 38 0x654365a24362634264324361a231213053104210321064b942b896a8b49898a69643a362a152b432643293a14361a2314031215051302130512042103210b4a996a893a891a861a898a682a6b376b276638481634253964381435062a352a152763265326432613293a14361a431a2314031ba80215051302130512053104210321093a891a861a881634253 box11387_8_gram8_run96_eq (run_from_eq row11387Orientation.signs 32 6 0x654365a24362634264324361a231213053104210321064b942b896a8b49898a69643a362a152b432643293a14361a2314031215051302130512042103210b4a996a893a891a861a898a682a6 box11387_8_gram8_run128_eq (box11387_8_gram8_run160_eq)))))

def box11387_8_gram8 : Tree 12 := .close 166 0x654365a24362634264324361a231213053104210321064b942b896a8b49898a69643a362a152b432643293a14361a2314031215051302130512042103210b4a996a893a891a861a898a682a6b376b276638481634253964381435062a352a152763265326432613293a14361a431a2314031ba80215051302130512053104210321093a891a861a8816342538143b0625062a352a15265326432613260324361a231a03160314031215051302130512053104210321061a88163425381435062a352a15265326432613260324361a23140314321215051302130512053104210321061a88163425381435062a352a1526532643261326032a2314031432121505130213051205310421032108276425350626452a352a152653260326031403143212130532051204210321061a881638753425381436132403143216170213053203210a152215051305120
private theorem box11387_8_gram8_checked : box11387_8_gram8.checkToFrom row11387Orientation.signs (fun _ => false) box11387_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box11387_8_gram8_run (by decide +kernel)

private theorem box11387_8_gram9_run : box11387_8_gram7_right.bind (run row11387Orientation.signs 0 0x0) = box11387_8_gram7_right :=
  run_from_zero row11387Orientation.signs 0 box11387_8_gram7_right

private def box11387_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_8_gram7_right 0 0 3 5 (-78610858629557) false).map Grid.toRows)
private def box11387_8_gram9_left : Option (Grid 12) := box11387_8_gram9_leftRows.map Grid.ofRows
private theorem box11387_8_gram9_left_eq : splitChild? row11387Orientation.signs box11387_8_gram7_right 0 0 3 5 (-78610858629557) false = box11387_8_gram9_left := by decide +kernel

private def box11387_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_8_gram7_right 0 0 3 5 (-78610858629557) true).map Grid.toRows)
private def box11387_8_gram9_right : Option (Grid 12) := box11387_8_gram9_rightRows.map Grid.ofRows
private theorem box11387_8_gram9_right_eq : splitChild? row11387Orientation.signs box11387_8_gram7_right 0 0 3 5 (-78610858629557) true = box11387_8_gram9_right := by decide +kernel

private def box11387_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_8_gram9_left.bind (run row11387Orientation.signs 5 0xa172a7868276a3858753))).map Grid.toRows)
private def box11387_8_gram10_run0 : Option (Grid 12) := box11387_8_gram10_run0Rows.map Grid.ofRows
private theorem box11387_8_gram10_run0_eq : (box11387_8_gram9_left.bind (run row11387Orientation.signs 5 0xa172a7868276a3858753)) = box11387_8_gram10_run0 := by decide +kernel

private theorem box11387_8_gram10_run : box11387_8_gram9_left.bind (run row11387Orientation.signs 5 0xa172a7868276a3858753) = box11387_8_gram10_run0 :=
  box11387_8_gram10_run0_eq

private def box11387_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_8_gram10_run0 0 0 0 5 (88396668479490) false).map Grid.toRows)
private def box11387_8_gram10_left : Option (Grid 12) := box11387_8_gram10_leftRows.map Grid.ofRows
private theorem box11387_8_gram10_left_eq : splitChild? row11387Orientation.signs box11387_8_gram10_run0 0 0 0 5 (88396668479490) false = box11387_8_gram10_left := by decide +kernel

private def box11387_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_8_gram10_run0 0 0 0 5 (88396668479490) true).map Grid.toRows)
private def box11387_8_gram10_right : Option (Grid 12) := box11387_8_gram10_rightRows.map Grid.ofRows
private theorem box11387_8_gram10_right_eq : splitChild? row11387Orientation.signs box11387_8_gram10_run0 0 0 0 5 (88396668479490) true = box11387_8_gram10_right := by decide +kernel

private def box11387_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_8_gram10_left.bind (run row11387Orientation.signs 2 0x40312150))).map Grid.toRows)
private def box11387_8_gram11_run0 : Option (Grid 12) := box11387_8_gram11_run0Rows.map Grid.ofRows
private theorem box11387_8_gram11_run0_eq : (box11387_8_gram10_left.bind (run row11387Orientation.signs 2 0x40312150)) = box11387_8_gram11_run0 := by decide +kernel

private theorem box11387_8_gram11_run : box11387_8_gram10_left.bind (run row11387Orientation.signs 2 0x40312150) = box11387_8_gram11_run0 :=
  box11387_8_gram11_run0_eq

private def box11387_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_8_gram11_run0 0 0 3 5 (-95601603969375) false).map Grid.toRows)
private def box11387_8_gram11_left : Option (Grid 12) := box11387_8_gram11_leftRows.map Grid.ofRows
private theorem box11387_8_gram11_left_eq : splitChild? row11387Orientation.signs box11387_8_gram11_run0 0 0 3 5 (-95601603969375) false = box11387_8_gram11_left := by decide +kernel

private def box11387_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_8_gram11_run0 0 0 3 5 (-95601603969375) true).map Grid.toRows)
private def box11387_8_gram11_right : Option (Grid 12) := box11387_8_gram11_rightRows.map Grid.ofRows
private theorem box11387_8_gram11_right_eq : splitChild? row11387Orientation.signs box11387_8_gram11_run0 0 0 3 5 (-95601603969375) true = box11387_8_gram11_right := by decide +kernel

private def box11387_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_8_gram11_left.bind (run row11387Orientation.signs 32 0x312021a7a2867285a7838250a31082738073a0527081a031a150a340a286728582738143a052a03140314310a28682767285827387534053a1524031435081505130))).map Grid.toRows)
private def box11387_8_gram12_run0 : Option (Grid 12) := box11387_8_gram12_run0Rows.map Grid.ofRows
private theorem box11387_8_gram12_run0_eq : (box11387_8_gram11_left.bind (run row11387Orientation.signs 32 0x312021a7a2867285a7838250a31082738073a0527081a031a150a340a286728582738143a052a03140314310a28682767285827387534053a1524031435081505130)) = box11387_8_gram12_run0 := by decide +kernel

private def box11387_8_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_8_gram12_run0.bind (run row11387Orientation.signs 1 0x3120))).map Grid.toRows)
private def box11387_8_gram12_run32 : Option (Grid 12) := box11387_8_gram12_run32Rows.map Grid.ofRows
private theorem box11387_8_gram12_run32_eq : (box11387_8_gram12_run0.bind (run row11387Orientation.signs 1 0x3120)) = box11387_8_gram12_run32 := by decide +kernel

private theorem box11387_8_gram12_run : box11387_8_gram11_left.bind (run row11387Orientation.signs 33 0x312021a7a2867285a7838250a31082738073a0527081a031a150a340a286728582738143a052a03140314310a28682767285827387534053a1524031435081505130) = box11387_8_gram12_run32 :=
  run_from_eq row11387Orientation.signs 32 1 0x312021a7a2867285a7838250a31082738073a0527081a031a150a340a286728582738143a052a03140314310a28682767285827387534053a1524031435081505130 box11387_8_gram12_run0_eq (box11387_8_gram12_run32_eq)

def box11387_8_gram12 : Tree 12 := .close 33 0x312021a7a2867285a7838250a31082738073a0527081a031a150a340a286728582738143a052a03140314310a28682767285827387534053a1524031435081505130
private theorem box11387_8_gram12_checked : box11387_8_gram12.checkToFrom row11387Orientation.signs (fun _ => false) box11387_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box11387_8_gram12_run (by decide +kernel)

private def box11387_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_8_gram11_right.bind (run row11387Orientation.signs 25 0xa72171302130a710321021a7a7837053a352a0527032a031325021303210a786768572857085658387538053a15221505130))).map Grid.toRows)
private def box11387_8_gram13_run0 : Option (Grid 12) := box11387_8_gram13_run0Rows.map Grid.ofRows
private theorem box11387_8_gram13_run0_eq : (box11387_8_gram11_right.bind (run row11387Orientation.signs 25 0xa72171302130a710321021a7a7837053a352a0527032a031325021303210a786768572857085658387538053a15221505130)) = box11387_8_gram13_run0 := by decide +kernel

private theorem box11387_8_gram13_run : box11387_8_gram11_right.bind (run row11387Orientation.signs 25 0xa72171302130a710321021a7a7837053a352a0527032a031325021303210a786768572857085658387538053a15221505130) = box11387_8_gram13_run0 :=
  box11387_8_gram13_run0_eq

def box11387_8_gram13 : Tree 12 := .close 25 0xa72171302130a710321021a7a7837053a352a0527032a031325021303210a786768572857085658387538053a15221505130
private theorem box11387_8_gram13_checked : box11387_8_gram13.checkToFrom row11387Orientation.signs (fun _ => false) box11387_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box11387_8_gram13_run (by decide +kernel)

def box11387_8_gram11 : Tree 12 := .split 2 0x40312150 3 5 (-95601603969375) box11387_8_gram12 box11387_8_gram13
private theorem box11387_8_gram11_checked : box11387_8_gram11.checkToFrom row11387Orientation.signs (fun _ => false) box11387_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box11387_8_gram11_run box11387_8_gram11_left_eq box11387_8_gram11_right_eq box11387_8_gram12_checked box11387_8_gram13_checked

private def box11387_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_8_gram10_right.bind (run row11387Orientation.signs 9 0xa031a130a310a031a380a150a052a0315130))).map Grid.toRows)
private def box11387_8_gram14_run0 : Option (Grid 12) := box11387_8_gram14_run0Rows.map Grid.ofRows
private theorem box11387_8_gram14_run0_eq : (box11387_8_gram10_right.bind (run row11387Orientation.signs 9 0xa031a130a310a031a380a150a052a0315130)) = box11387_8_gram14_run0 := by decide +kernel

private theorem box11387_8_gram14_run : box11387_8_gram10_right.bind (run row11387Orientation.signs 9 0xa031a130a310a031a380a150a052a0315130) = box11387_8_gram14_run0 :=
  box11387_8_gram14_run0_eq

def box11387_8_gram14 : Tree 12 := .close 9 0xa031a130a310a031a380a150a052a0315130
private theorem box11387_8_gram14_checked : box11387_8_gram14.checkToFrom row11387Orientation.signs (fun _ => false) box11387_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box11387_8_gram14_run (by decide +kernel)

def box11387_8_gram10 : Tree 12 := .split 5 0xa172a7868276a3858753 0 5 (88396668479490) box11387_8_gram11 box11387_8_gram14
private theorem box11387_8_gram10_checked : box11387_8_gram10.checkToFrom row11387Orientation.signs (fun _ => false) box11387_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box11387_8_gram10_run box11387_8_gram10_left_eq box11387_8_gram10_right_eq box11387_8_gram11_checked box11387_8_gram14_checked

private def box11387_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_8_gram9_right.bind (run row11387Orientation.signs 2 0x80768753))).map Grid.toRows)
private def box11387_8_gram15_run0 : Option (Grid 12) := box11387_8_gram15_run0Rows.map Grid.ofRows
private theorem box11387_8_gram15_run0_eq : (box11387_8_gram9_right.bind (run row11387Orientation.signs 2 0x80768753)) = box11387_8_gram15_run0 := by decide +kernel

private theorem box11387_8_gram15_run : box11387_8_gram9_right.bind (run row11387Orientation.signs 2 0x80768753) = box11387_8_gram15_run0 :=
  box11387_8_gram15_run0_eq

def box11387_8_gram15 : Tree 12 := .close 2 0x80768753
private theorem box11387_8_gram15_checked : box11387_8_gram15.checkToFrom row11387Orientation.signs (fun _ => false) box11387_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box11387_8_gram15_run (by decide +kernel)

def box11387_8_gram9 : Tree 12 := .split 0 0x0 3 5 (-78610858629557) box11387_8_gram10 box11387_8_gram15
private theorem box11387_8_gram9_checked : box11387_8_gram9.checkToFrom row11387Orientation.signs (fun _ => false) box11387_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box11387_8_gram9_run box11387_8_gram9_left_eq box11387_8_gram9_right_eq box11387_8_gram10_checked box11387_8_gram15_checked

def box11387_8_gram7 : Tree 12 := .split 3 0x425353766583 0 5 (66341457119024) box11387_8_gram8 box11387_8_gram9
private theorem box11387_8_gram7_checked : box11387_8_gram7.checkToFrom row11387Orientation.signs (fun _ => false) box11387_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box11387_8_gram7_run box11387_8_gram7_left_eq box11387_8_gram7_right_eq box11387_8_gram8_checked box11387_8_gram9_checked

def box11387_8_gram1 : Tree 12 := .split 11 0x98a696b898a696b898a696b898a696b898a696b898a6 3 5 (-112592349309193) box11387_8_gram2 box11387_8_gram7
private theorem box11387_8_gram1_checked : box11387_8_gram1.checkToFrom row11387Orientation.signs (fun _ => false) box11387_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box11387_8_gram1_run box11387_8_gram1_left_eq box11387_8_gram1_right_eq box11387_8_gram2_checked box11387_8_gram7_checked

private def box11387_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_8_gram0_right.bind (run row11387Orientation.signs 11 0x81a6a186618381638143a1726130a786605265808750))).map Grid.toRows)
private def box11387_8_gram16_run0 : Option (Grid 12) := box11387_8_gram16_run0Rows.map Grid.ofRows
private theorem box11387_8_gram16_run0_eq : (box11387_8_gram0_right.bind (run row11387Orientation.signs 11 0x81a6a186618381638143a1726130a786605265808750)) = box11387_8_gram16_run0 := by decide +kernel

private theorem box11387_8_gram16_run : box11387_8_gram0_right.bind (run row11387Orientation.signs 11 0x81a6a186618381638143a1726130a786605265808750) = box11387_8_gram16_run0 :=
  box11387_8_gram16_run0_eq

def box11387_8_gram16 : Tree 12 := .close 11 0x81a6a186618381638143a1726130a786605265808750
private theorem box11387_8_gram16_checked : box11387_8_gram16.checkToFrom row11387Orientation.signs (fun _ => false) box11387_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box11387_8_gram16_run (by decide +kernel)

def box11387_8_gram0 : Tree 12 := .split 21 0x96b821303276b263b3727632327661727632703260324381213064a83276a1846173b263a76276323270 0 5 (110451879839956) box11387_8_gram1 box11387_8_gram16
private theorem box11387_8_gram0_checked : box11387_8_gram0.checkToFrom row11387Orientation.signs (fun _ => false) box11387_8_start = true :=
  Tree.checkToFrom_split_eq box11387_8_gram0_run box11387_8_gram0_left_eq box11387_8_gram0_right_eq box11387_8_gram1_checked box11387_8_gram16_checked

def box11387_8 : CoherenceTree 12 := .box box11387_8_gram0

theorem box11387_8_checked : box11387_8.withAngles row11387Pattern row11387Orientation.signs row11387Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11387Pattern) (s := row11387Orientation.signs) (cuts := row11387Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box11387_8_gram0)
    box11387_8_start_eq box11387_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
