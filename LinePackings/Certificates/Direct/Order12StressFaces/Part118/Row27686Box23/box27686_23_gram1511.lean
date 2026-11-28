module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram1511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1510_left.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
private def box27686_23_gram1511_run0 : Option (Grid 12) := box27686_23_gram1511_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1511_run0_eq : (box27686_23_gram1510_left.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_23_gram1511_run0 := by decide +kernel

private theorem box27686_23_gram1511_run : box27686_23_gram1510_left.bind (run row27686Orientation.signs 2 0x92303270) = box27686_23_gram1511_run0 :=
  box27686_23_gram1511_run0_eq

private def box27686_23_gram1511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1511_run0 0 0 1 7 (-82972851789727) false).map Grid.toRows)
private def box27686_23_gram1511_left : Option (Grid 12) := box27686_23_gram1511_leftRows.map Grid.ofRows
private theorem box27686_23_gram1511_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1511_run0 0 0 1 7 (-82972851789727) false = box27686_23_gram1511_left := by decide +kernel

private def box27686_23_gram1511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1511_run0 0 0 1 7 (-82972851789727) true).map Grid.toRows)
private def box27686_23_gram1511_right : Option (Grid 12) := box27686_23_gram1511_rightRows.map Grid.ofRows
private theorem box27686_23_gram1511_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1511_run0 0 0 1 7 (-82972851789727) true = box27686_23_gram1511_right := by decide +kernel

private def box27686_23_gram1512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1511_left.bind (run row27686Orientation.signs 9 0x8073403187a35073a3716371437197317031))).map Grid.toRows)
private def box27686_23_gram1512_run0 : Option (Grid 12) := box27686_23_gram1512_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1512_run0_eq : (box27686_23_gram1511_left.bind (run row27686Orientation.signs 9 0x8073403187a35073a3716371437197317031)) = box27686_23_gram1512_run0 := by decide +kernel

private theorem box27686_23_gram1512_run : box27686_23_gram1511_left.bind (run row27686Orientation.signs 9 0x8073403187a35073a3716371437197317031) = box27686_23_gram1512_run0 :=
  box27686_23_gram1512_run0_eq

private def box27686_23_gram1512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1512_run0 0 0 1 10 (151290085734442) false).map Grid.toRows)
private def box27686_23_gram1512_left : Option (Grid 12) := box27686_23_gram1512_leftRows.map Grid.ofRows
private theorem box27686_23_gram1512_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1512_run0 0 0 1 10 (151290085734442) false = box27686_23_gram1512_left := by decide +kernel

private def box27686_23_gram1512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1512_run0 0 0 1 10 (151290085734442) true).map Grid.toRows)
private def box27686_23_gram1512_right : Option (Grid 12) := box27686_23_gram1512_rightRows.map Grid.ofRows
private theorem box27686_23_gram1512_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1512_run0 0 0 1 10 (151290085734442) true = box27686_23_gram1512_right := by decide +kernel

private def box27686_23_gram1513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1512_left.bind (run row27686Orientation.signs 17 0x90a3a940984084a787a390a3a983a341a940984084a7a675a07375a1a471a051a341))).map Grid.toRows)
private def box27686_23_gram1513_run0 : Option (Grid 12) := box27686_23_gram1513_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1513_run0_eq : (box27686_23_gram1512_left.bind (run row27686Orientation.signs 17 0x90a3a940984084a787a390a3a983a341a940984084a7a675a07375a1a471a051a341)) = box27686_23_gram1513_run0 := by decide +kernel

private theorem box27686_23_gram1513_run : box27686_23_gram1512_left.bind (run row27686Orientation.signs 17 0x90a3a940984084a787a390a3a983a341a940984084a7a675a07375a1a471a051a341) = box27686_23_gram1513_run0 :=
  box27686_23_gram1513_run0_eq

private def box27686_23_gram1513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1513_run0 0 0 3 7 (48432733406125) false).map Grid.toRows)
private def box27686_23_gram1513_left : Option (Grid 12) := box27686_23_gram1513_leftRows.map Grid.ofRows
private theorem box27686_23_gram1513_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1513_run0 0 0 3 7 (48432733406125) false = box27686_23_gram1513_left := by decide +kernel

private def box27686_23_gram1513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1513_run0 0 0 3 7 (48432733406125) true).map Grid.toRows)
private def box27686_23_gram1513_right : Option (Grid 12) := box27686_23_gram1513_rightRows.map Grid.ofRows
private theorem box27686_23_gram1513_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1513_run0 0 0 3 7 (48432733406125) true = box27686_23_gram1513_right := by decide +kernel

private def box27686_23_gram1514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1513_left.bind (run row27686Orientation.signs 32 0x769376926372769196719761762196b861a59873a6218621974086b961a596a390a3819397839873a2738273a65376929672635232a0a9409740914087a392a390a38793a9839873a27352732173a07376536372a341403192a032a03270a9409740a0739143537143717031))).map Grid.toRows)
private def box27686_23_gram1514_run0 : Option (Grid 12) := box27686_23_gram1514_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1514_run0_eq : (box27686_23_gram1513_left.bind (run row27686Orientation.signs 32 0x769376926372769196719761762196b861a59873a6218621974086b961a596a390a3819397839873a2738273a65376929672635232a0a9409740914087a392a390a38793a9839873a27352732173a07376536372a341403192a032a03270a9409740a0739143537143717031)) = box27686_23_gram1514_run0 := by decide +kernel

private def box27686_23_gram1514_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1514_run0.bind (run row27686Orientation.signs 22 0x769376926372769196719761762196b861a59873a6218621974086b961a596a390a3819397839873a2738273))).map Grid.toRows)
private def box27686_23_gram1514_run32 : Option (Grid 12) := box27686_23_gram1514_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1514_run32_eq : (box27686_23_gram1514_run0.bind (run row27686Orientation.signs 22 0x769376926372769196719761762196b861a59873a6218621974086b961a596a390a3819397839873a2738273)) = box27686_23_gram1514_run32 := by decide +kernel

private theorem box27686_23_gram1514_run : box27686_23_gram1513_left.bind (run row27686Orientation.signs 54 0x769376926372769196719761762196b861a59873a6218621974086b961a596a390a3819397839873a2738273a65376929672635232a0a9409740914087a392a390a38793a9839873a27352732173a07376536372a341403192a032a03270a9409740a0739143537143717031) = box27686_23_gram1514_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x769376926372769196719761762196b861a59873a6218621974086b961a596a390a3819397839873a2738273a65376929672635232a0a9409740914087a392a390a38793a9839873a27352732173a07376536372a341403192a032a03270a9409740a0739143537143717031 box27686_23_gram1514_run0_eq (box27686_23_gram1514_run32_eq)

def box27686_23_gram1514 : Tree 12 := .close 54 0x769376926372769196719761762196b861a59873a6218621974086b961a596a390a3819397839873a2738273a65376929672635232a0a9409740914087a392a390a38793a9839873a27352732173a07376536372a341403192a032a03270a9409740a0739143537143717031
private theorem box27686_23_gram1514_checked : box27686_23_gram1514.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1513_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1514_run (by decide +kernel)

private def box27686_23_gram1515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1513_right.bind (run row27686Orientation.signs 32 0x719696a561a57695a965976597a3a693a98395737692a38295629671826176216321a94086b996b861a596a390a3a621862186b982a761a596a38793819397839873a2738273a65376929672635292a032a0a9409740914087a392a390a3a9839873a27352732173a07376536372a341403132a03270a9409740a07391436371537143717031))).map Grid.toRows)
private def box27686_23_gram1515_run0 : Option (Grid 12) := box27686_23_gram1515_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1515_run0_eq : (box27686_23_gram1513_right.bind (run row27686Orientation.signs 32 0x719696a561a57695a965976597a3a693a98395737692a38295629671826176216321a94086b996b861a596a390a3a621862186b982a761a596a38793819397839873a2738273a65376929672635292a032a0a9409740914087a392a390a3a9839873a27352732173a07376536372a341403132a03270a9409740a07391436371537143717031)) = box27686_23_gram1515_run0 := by decide +kernel

private def box27686_23_gram1515_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1515_run0.bind (run row27686Orientation.signs 32 0x719696a561a57695a965976597a3a693a98395737692a38295629671826176216321a94086b996b861a596a390a3a621862186b982a761a596a38793819397839873a2738273))).map Grid.toRows)
private def box27686_23_gram1515_run32 : Option (Grid 12) := box27686_23_gram1515_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1515_run32_eq : (box27686_23_gram1515_run0.bind (run row27686Orientation.signs 32 0x719696a561a57695a965976597a3a693a98395737692a38295629671826176216321a94086b996b861a596a390a3a621862186b982a761a596a38793819397839873a2738273)) = box27686_23_gram1515_run32 := by decide +kernel

private def box27686_23_gram1515_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1515_run32.bind (run row27686Orientation.signs 3 0x719696a561a5))).map Grid.toRows)
private def box27686_23_gram1515_run64 : Option (Grid 12) := box27686_23_gram1515_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1515_run64_eq : (box27686_23_gram1515_run32.bind (run row27686Orientation.signs 3 0x719696a561a5)) = box27686_23_gram1515_run64 := by decide +kernel

private theorem box27686_23_gram1515_run : box27686_23_gram1513_right.bind (run row27686Orientation.signs 67 0x719696a561a57695a965976597a3a693a98395737692a38295629671826176216321a94086b996b861a596a390a3a621862186b982a761a596a38793819397839873a2738273a65376929672635292a032a0a9409740914087a392a390a3a9839873a27352732173a07376536372a341403132a03270a9409740a07391436371537143717031) = box27686_23_gram1515_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x719696a561a57695a965976597a3a693a98395737692a38295629671826176216321a94086b996b861a596a390a3a621862186b982a761a596a38793819397839873a2738273a65376929672635292a032a0a9409740914087a392a390a3a9839873a27352732173a07376536372a341403132a03270a9409740a07391436371537143717031 box27686_23_gram1515_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x719696a561a57695a965976597a3a693a98395737692a38295629671826176216321a94086b996b861a596a390a3a621862186b982a761a596a38793819397839873a2738273 box27686_23_gram1515_run32_eq (box27686_23_gram1515_run64_eq))

def box27686_23_gram1515 : Tree 12 := .close 67 0x719696a561a57695a965976597a3a693a98395737692a38295629671826176216321a94086b996b861a596a390a3a621862186b982a761a596a38793819397839873a2738273a65376929672635292a032a0a9409740914087a392a390a3a9839873a27352732173a07376536372a341403132a03270a9409740a07391436371537143717031
private theorem box27686_23_gram1515_checked : box27686_23_gram1515.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1513_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1515_run (by decide +kernel)

def box27686_23_gram1513 : Tree 12 := .split 17 0x90a3a940984084a787a390a3a983a341a940984084a7a675a07375a1a471a051a341 3 7 (48432733406125) box27686_23_gram1514 box27686_23_gram1515
private theorem box27686_23_gram1513_checked : box27686_23_gram1513.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1512_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1513_run box27686_23_gram1513_left_eq box27686_23_gram1513_right_eq box27686_23_gram1514_checked box27686_23_gram1515_checked

private def box27686_23_gram1516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1512_right.bind (run row27686Orientation.signs 28 0x637232a0a27332a0a27332a090a3a273a051a341503132a0a94043a7a2735371a34132a0984084a7a675a273a07387a175a1a471a051a341))).map Grid.toRows)
private def box27686_23_gram1516_run0 : Option (Grid 12) := box27686_23_gram1516_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1516_run0_eq : (box27686_23_gram1512_right.bind (run row27686Orientation.signs 28 0x637232a0a27332a0a27332a090a3a273a051a341503132a0a94043a7a2735371a34132a0984084a7a675a273a07387a175a1a471a051a341)) = box27686_23_gram1516_run0 := by decide +kernel

private theorem box27686_23_gram1516_run : box27686_23_gram1512_right.bind (run row27686Orientation.signs 28 0x637232a0a27332a0a27332a090a3a273a051a341503132a0a94043a7a2735371a34132a0984084a7a675a273a07387a175a1a471a051a341) = box27686_23_gram1516_run0 :=
  box27686_23_gram1516_run0_eq

private def box27686_23_gram1516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1516_run0 0 0 3 7 (48432733406125) false).map Grid.toRows)
private def box27686_23_gram1516_left : Option (Grid 12) := box27686_23_gram1516_leftRows.map Grid.ofRows
private theorem box27686_23_gram1516_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1516_run0 0 0 3 7 (48432733406125) false = box27686_23_gram1516_left := by decide +kernel

private def box27686_23_gram1516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1516_run0 0 0 3 7 (48432733406125) true).map Grid.toRows)
private def box27686_23_gram1516_right : Option (Grid 12) := box27686_23_gram1516_rightRows.map Grid.ofRows
private theorem box27686_23_gram1516_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1516_run0 0 0 3 7 (48432733406125) true = box27686_23_gram1516_right := by decide +kernel

private def box27686_23_gram1517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1516_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6987396718621762163219740914086b996a561a590a381939873957382739143967295714031a621a9409740914043a761a587a392a390a3a2732173a073a653765391436352a341403132a03270a94043a75273a0737031))).map Grid.toRows)
private def box27686_23_gram1517_run0 : Option (Grid 12) := box27686_23_gram1517_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1517_run0_eq : (box27686_23_gram1516_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6987396718621762163219740914086b996a561a590a381939873957382739143967295714031a621a9409740914043a761a587a392a390a3a2732173a073a653765391436352a341403132a03270a94043a75273a0737031)) = box27686_23_gram1517_run0 := by decide +kernel

private def box27686_23_gram1517_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1517_run0.bind (run row27686Orientation.signs 16 0x63b996b8b39898b6987396718621762163219740914086b996a561a590a38193))).map Grid.toRows)
private def box27686_23_gram1517_run32 : Option (Grid 12) := box27686_23_gram1517_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1517_run32_eq : (box27686_23_gram1517_run0.bind (run row27686Orientation.signs 16 0x63b996b8b39898b6987396718621762163219740914086b996a561a590a38193)) = box27686_23_gram1517_run32 := by decide +kernel

private theorem box27686_23_gram1517_run : box27686_23_gram1516_left.bind (run row27686Orientation.signs 48 0x63b996b8b39898b6987396718621762163219740914086b996a561a590a381939873957382739143967295714031a621a9409740914043a761a587a392a390a3a2732173a073a653765391436352a341403132a03270a94043a75273a0737031) = box27686_23_gram1517_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x63b996b8b39898b6987396718621762163219740914086b996a561a590a381939873957382739143967295714031a621a9409740914043a761a587a392a390a3a2732173a073a653765391436352a341403132a03270a94043a75273a0737031 box27686_23_gram1517_run0_eq (box27686_23_gram1517_run32_eq)

def box27686_23_gram1517 : Tree 12 := .close 48 0x63b996b8b39898b6987396718621762163219740914086b996a561a590a381939873957382739143967295714031a621a9409740914043a761a587a392a390a3a2732173a073a653765391436352a341403132a03270a94043a75273a0737031
private theorem box27686_23_gram1517_checked : box27686_23_gram1517.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1516_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1517_run (by decide +kernel)

private def box27686_23_gram1518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1516_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762186b996a561a5819398739573827321739571a62132a0a9409740914061a587a390a3a2732173a653914396726352403132a0a940974043a792a3a2735273a07376a253717031))).map Grid.toRows)
private def box27686_23_gram1518_run0 : Option (Grid 12) := box27686_23_gram1518_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1518_run0_eq : (box27686_23_gram1516_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762186b996a561a5819398739573827321739571a62132a0a9409740914061a587a390a3a2732173a653914396726352403132a0a940974043a792a3a2735273a07376a253717031)) = box27686_23_gram1518_run0 := by decide +kernel

private def box27686_23_gram1518_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1518_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b6637596718621762186b996a561a5))).map Grid.toRows)
private def box27686_23_gram1518_run32 : Option (Grid 12) := box27686_23_gram1518_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1518_run32_eq : (box27686_23_gram1518_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b6637596718621762186b996a561a5)) = box27686_23_gram1518_run32 := by decide +kernel

private theorem box27686_23_gram1518_run : box27686_23_gram1516_right.bind (run row27686Orientation.signs 43 0x63b996b8b39898b6637596718621762186b996a561a5819398739573827321739571a62132a0a9409740914061a587a390a3a2732173a653914396726352403132a0a940974043a792a3a2735273a07376a253717031) = box27686_23_gram1518_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x63b996b8b39898b6637596718621762186b996a561a5819398739573827321739571a62132a0a9409740914061a587a390a3a2732173a653914396726352403132a0a940974043a792a3a2735273a07376a253717031 box27686_23_gram1518_run0_eq (box27686_23_gram1518_run32_eq)

def box27686_23_gram1518 : Tree 12 := .close 43 0x63b996b8b39898b6637596718621762186b996a561a5819398739573827321739571a62132a0a9409740914061a587a390a3a2732173a653914396726352403132a0a940974043a792a3a2735273a07376a253717031
private theorem box27686_23_gram1518_checked : box27686_23_gram1518.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1516_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1518_run (by decide +kernel)

def box27686_23_gram1516 : Tree 12 := .split 28 0x637232a0a27332a0a27332a090a3a273a051a341503132a0a94043a7a2735371a34132a0984084a7a675a273a07387a175a1a471a051a341 3 7 (48432733406125) box27686_23_gram1517 box27686_23_gram1518
private theorem box27686_23_gram1516_checked : box27686_23_gram1516.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1512_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1516_run box27686_23_gram1516_left_eq box27686_23_gram1516_right_eq box27686_23_gram1517_checked box27686_23_gram1518_checked

def box27686_23_gram1512 : Tree 12 := .split 9 0x8073403187a35073a3716371437197317031 1 10 (151290085734442) box27686_23_gram1513 box27686_23_gram1516
private theorem box27686_23_gram1512_checked : box27686_23_gram1512.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1511_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1512_run box27686_23_gram1512_left_eq box27686_23_gram1512_right_eq box27686_23_gram1513_checked box27686_23_gram1516_checked

private def box27686_23_gram1519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1511_right.bind (run row27686Orientation.signs 4 0x6372327097317031))).map Grid.toRows)
private def box27686_23_gram1519_run0 : Option (Grid 12) := box27686_23_gram1519_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1519_run0_eq : (box27686_23_gram1511_right.bind (run row27686Orientation.signs 4 0x6372327097317031)) = box27686_23_gram1519_run0 := by decide +kernel

private theorem box27686_23_gram1519_run : box27686_23_gram1511_right.bind (run row27686Orientation.signs 4 0x6372327097317031) = box27686_23_gram1519_run0 :=
  box27686_23_gram1519_run0_eq

private def box27686_23_gram1519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1519_run0 0 0 1 10 (151290085734442) false).map Grid.toRows)
private def box27686_23_gram1519_left : Option (Grid 12) := box27686_23_gram1519_leftRows.map Grid.ofRows
private theorem box27686_23_gram1519_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1519_run0 0 0 1 10 (151290085734442) false = box27686_23_gram1519_left := by decide +kernel

private def box27686_23_gram1519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1519_run0 0 0 1 10 (151290085734442) true).map Grid.toRows)
private def box27686_23_gram1519_right : Option (Grid 12) := box27686_23_gram1519_rightRows.map Grid.ofRows
private theorem box27686_23_gram1519_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1519_run0 0 0 1 10 (151290085734442) true = box27686_23_gram1519_right := by decide +kernel

private def box27686_23_gram1520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1519_left.bind (run row27686Orientation.signs 4 0x87a375a1a471a371))).map Grid.toRows)
private def box27686_23_gram1520_run0 : Option (Grid 12) := box27686_23_gram1520_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1520_run0_eq : (box27686_23_gram1519_left.bind (run row27686Orientation.signs 4 0x87a375a1a471a371)) = box27686_23_gram1520_run0 := by decide +kernel

private theorem box27686_23_gram1520_run : box27686_23_gram1519_left.bind (run row27686Orientation.signs 4 0x87a375a1a471a371) = box27686_23_gram1520_run0 :=
  box27686_23_gram1520_run0_eq

private def box27686_23_gram1520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1520_run0 0 0 3 7 (48432733406125) false).map Grid.toRows)
private def box27686_23_gram1520_left : Option (Grid 12) := box27686_23_gram1520_leftRows.map Grid.ofRows
private theorem box27686_23_gram1520_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1520_run0 0 0 3 7 (48432733406125) false = box27686_23_gram1520_left := by decide +kernel

private def box27686_23_gram1520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1520_run0 0 0 3 7 (48432733406125) true).map Grid.toRows)
private def box27686_23_gram1520_right : Option (Grid 12) := box27686_23_gram1520_rightRows.map Grid.ofRows
private theorem box27686_23_gram1520_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1520_run0 0 0 3 7 (48432733406125) true = box27686_23_gram1520_right := by decide +kernel

private def box27686_23_gram1521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1520_left.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b961a581939873827396719731a62176219740914061a587a39143904376a282a1a3414031a621984043a761a58493a27321738073a6536352a34140313270984084a787a352738073a3715371437170313270))).map Grid.toRows)
private def box27686_23_gram1521_run0 : Option (Grid 12) := box27686_23_gram1521_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1521_run0_eq : (box27686_23_gram1520_left.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b961a581939873827396719731a62176219740914061a587a39143904376a282a1a3414031a621984043a761a58493a27321738073a6536352a34140313270984084a787a352738073a3715371437170313270)) = box27686_23_gram1521_run0 := by decide +kernel

private def box27686_23_gram1521_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1521_run0.bind (run row27686Orientation.signs 15 0x96b898b696718621762186b961a581939873827396719731a62176219740))).map Grid.toRows)
private def box27686_23_gram1521_run32 : Option (Grid 12) := box27686_23_gram1521_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1521_run32_eq : (box27686_23_gram1521_run0.bind (run row27686Orientation.signs 15 0x96b898b696718621762186b961a581939873827396719731a62176219740)) = box27686_23_gram1521_run32 := by decide +kernel

private theorem box27686_23_gram1521_run : box27686_23_gram1520_left.bind (run row27686Orientation.signs 47 0x96b898b696718621762186b961a581939873827396719731a62176219740914061a587a39143904376a282a1a3414031a621984043a761a58493a27321738073a6536352a34140313270984084a787a352738073a3715371437170313270) = box27686_23_gram1521_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x96b898b696718621762186b961a581939873827396719731a62176219740914061a587a39143904376a282a1a3414031a621984043a761a58493a27321738073a6536352a34140313270984084a787a352738073a3715371437170313270 box27686_23_gram1521_run0_eq (box27686_23_gram1521_run32_eq)

def box27686_23_gram1521 : Tree 12 := .close 47 0x96b898b696718621762186b961a581939873827396719731a62176219740914061a587a39143904376a282a1a3414031a621984043a761a58493a27321738073a6536352a34140313270984084a787a352738073a3715371437170313270
private theorem box27686_23_gram1521_checked : box27686_23_gram1521.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1520_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1521_run (by decide +kernel)

private def box27686_23_gram1522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1520_right.bind (run row27686Orientation.signs 32 0x96b898b6987396718621762186b961a587a381939873827391439671a62176219740914043a761a59143904376a2a3414031a621984043a761a587a38493a27321738073a6536352a34140313270984084a743a787a352738073a371537170313270))).map Grid.toRows)
private def box27686_23_gram1522_run0 : Option (Grid 12) := box27686_23_gram1522_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1522_run0_eq : (box27686_23_gram1520_right.bind (run row27686Orientation.signs 32 0x96b898b6987396718621762186b961a587a381939873827391439671a62176219740914043a761a59143904376a2a3414031a621984043a761a587a38493a27321738073a6536352a34140313270984084a743a787a352738073a371537170313270)) = box27686_23_gram1522_run0 := by decide +kernel

private def box27686_23_gram1522_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1522_run0.bind (run row27686Orientation.signs 17 0x96b898b6987396718621762186b961a587a381939873827391439671a62176219740))).map Grid.toRows)
private def box27686_23_gram1522_run32 : Option (Grid 12) := box27686_23_gram1522_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1522_run32_eq : (box27686_23_gram1522_run0.bind (run row27686Orientation.signs 17 0x96b898b6987396718621762186b961a587a381939873827391439671a62176219740)) = box27686_23_gram1522_run32 := by decide +kernel

private theorem box27686_23_gram1522_run : box27686_23_gram1520_right.bind (run row27686Orientation.signs 49 0x96b898b6987396718621762186b961a587a381939873827391439671a62176219740914043a761a59143904376a2a3414031a621984043a761a587a38493a27321738073a6536352a34140313270984084a743a787a352738073a371537170313270) = box27686_23_gram1522_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x96b898b6987396718621762186b961a587a381939873827391439671a62176219740914043a761a59143904376a2a3414031a621984043a761a587a38493a27321738073a6536352a34140313270984084a743a787a352738073a371537170313270 box27686_23_gram1522_run0_eq (box27686_23_gram1522_run32_eq)

def box27686_23_gram1522 : Tree 12 := .close 49 0x96b898b6987396718621762186b961a587a381939873827391439671a62176219740914043a761a59143904376a2a3414031a621984043a761a587a38493a27321738073a6536352a34140313270984084a743a787a352738073a371537170313270
private theorem box27686_23_gram1522_checked : box27686_23_gram1522.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1520_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1522_run (by decide +kernel)

def box27686_23_gram1520 : Tree 12 := .split 4 0x87a375a1a471a371 3 7 (48432733406125) box27686_23_gram1521 box27686_23_gram1522
private theorem box27686_23_gram1520_checked : box27686_23_gram1520.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1519_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1520_run box27686_23_gram1520_left_eq box27686_23_gram1520_right_eq box27686_23_gram1521_checked box27686_23_gram1522_checked

private def box27686_23_gram1523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1519_right.bind (run row27686Orientation.signs 26 0x4031a94043a79043a051a34150314031984084a743a787a380a35273a0735371a3415041403143a7a67587a175a154a1a471a341))).map Grid.toRows)
private def box27686_23_gram1523_run0 : Option (Grid 12) := box27686_23_gram1523_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1523_run0_eq : (box27686_23_gram1519_right.bind (run row27686Orientation.signs 26 0x4031a94043a79043a051a34150314031984084a743a787a380a35273a0735371a3415041403143a7a67587a175a154a1a471a341)) = box27686_23_gram1523_run0 := by decide +kernel

private theorem box27686_23_gram1523_run : box27686_23_gram1519_right.bind (run row27686Orientation.signs 26 0x4031a94043a79043a051a34150314031984084a743a787a380a35273a0735371a3415041403143a7a67587a175a154a1a471a341) = box27686_23_gram1523_run0 :=
  box27686_23_gram1523_run0_eq

private def box27686_23_gram1523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1523_run0 0 0 3 7 (48432733406125) false).map Grid.toRows)
private def box27686_23_gram1523_left : Option (Grid 12) := box27686_23_gram1523_leftRows.map Grid.ofRows
private theorem box27686_23_gram1523_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1523_run0 0 0 3 7 (48432733406125) false = box27686_23_gram1523_left := by decide +kernel

private def box27686_23_gram1523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1523_run0 0 0 3 7 (48432733406125) true).map Grid.toRows)
private def box27686_23_gram1523_right : Option (Grid 12) := box27686_23_gram1523_rightRows.map Grid.ofRows
private theorem box27686_23_gram1523_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1523_run0 0 0 3 7 (48432733406125) true = box27686_23_gram1523_right := by decide +kernel

private def box27686_23_gram1524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1523_left.bind (run row27686Orientation.signs 32 0x63b8b39898b698739671862176216321974086b961a5967587a3819398738273967195714031a6217621974043a761a5a27321739143904376929672a34197314031a62192a03270a9409740914043a761a587a392a3a2732173a073a653914390436352537170313270))).map Grid.toRows)
private def box27686_23_gram1524_run0 : Option (Grid 12) := box27686_23_gram1524_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1524_run0_eq : (box27686_23_gram1523_left.bind (run row27686Orientation.signs 32 0x63b8b39898b698739671862176216321974086b961a5967587a3819398738273967195714031a6217621974043a761a5a27321739143904376929672a34197314031a62192a03270a9409740914043a761a587a392a3a2732173a073a653914390436352537170313270)) = box27686_23_gram1524_run0 := by decide +kernel

private def box27686_23_gram1524_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1524_run0.bind (run row27686Orientation.signs 21 0x63b8b39898b698739671862176216321974086b961a5967587a3819398738273967195714031a6217621))).map Grid.toRows)
private def box27686_23_gram1524_run32 : Option (Grid 12) := box27686_23_gram1524_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1524_run32_eq : (box27686_23_gram1524_run0.bind (run row27686Orientation.signs 21 0x63b8b39898b698739671862176216321974086b961a5967587a3819398738273967195714031a6217621)) = box27686_23_gram1524_run32 := by decide +kernel

private theorem box27686_23_gram1524_run : box27686_23_gram1523_left.bind (run row27686Orientation.signs 53 0x63b8b39898b698739671862176216321974086b961a5967587a3819398738273967195714031a6217621974043a761a5a27321739143904376929672a34197314031a62192a03270a9409740914043a761a587a392a3a2732173a073a653914390436352537170313270) = box27686_23_gram1524_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x63b8b39898b698739671862176216321974086b961a5967587a3819398738273967195714031a6217621974043a761a5a27321739143904376929672a34197314031a62192a03270a9409740914043a761a587a392a3a2732173a073a653914390436352537170313270 box27686_23_gram1524_run0_eq (box27686_23_gram1524_run32_eq)

def box27686_23_gram1524 : Tree 12 := .close 53 0x63b8b39898b698739671862176216321974086b961a5967587a3819398738273967195714031a6217621974043a761a5a27321739143904376929672a34197314031a62192a03270a9409740914043a761a587a392a3a2732173a073a653914390436352537170313270
private theorem box27686_23_gram1524_checked : box27686_23_gram1524.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1523_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1524_run (by decide +kernel)

private def box27686_23_gram1525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1523_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b961a5819398739671a62176219740914061a5a273827321739143904376929672a3414031a62192a03270974043a761a587a392a3a2732173a073a6536352537170313270))).map Grid.toRows)
private def box27686_23_gram1525_run0 : Option (Grid 12) := box27686_23_gram1525_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1525_run0_eq : (box27686_23_gram1523_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b961a5819398739671a62176219740914061a5a273827321739143904376929672a3414031a62192a03270974043a761a587a392a3a2732173a073a6536352537170313270)) = box27686_23_gram1525_run0 := by decide +kernel

private def box27686_23_gram1525_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1525_run0.bind (run row27686Orientation.signs 7 0x98b696718621762186b961a58193))).map Grid.toRows)
private def box27686_23_gram1525_run32 : Option (Grid 12) := box27686_23_gram1525_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1525_run32_eq : (box27686_23_gram1525_run0.bind (run row27686Orientation.signs 7 0x98b696718621762186b961a58193)) = box27686_23_gram1525_run32 := by decide +kernel

private theorem box27686_23_gram1525_run : box27686_23_gram1523_right.bind (run row27686Orientation.signs 39 0x98b696718621762186b961a5819398739671a62176219740914061a5a273827321739143904376929672a3414031a62192a03270974043a761a587a392a3a2732173a073a6536352537170313270) = box27686_23_gram1525_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x98b696718621762186b961a5819398739671a62176219740914061a5a273827321739143904376929672a3414031a62192a03270974043a761a587a392a3a2732173a073a6536352537170313270 box27686_23_gram1525_run0_eq (box27686_23_gram1525_run32_eq)

def box27686_23_gram1525 : Tree 12 := .close 39 0x98b696718621762186b961a5819398739671a62176219740914061a5a273827321739143904376929672a3414031a62192a03270974043a761a587a392a3a2732173a073a6536352537170313270
private theorem box27686_23_gram1525_checked : box27686_23_gram1525.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1523_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1525_run (by decide +kernel)

def box27686_23_gram1523 : Tree 12 := .split 26 0x4031a94043a79043a051a34150314031984084a743a787a380a35273a0735371a3415041403143a7a67587a175a154a1a471a341 3 7 (48432733406125) box27686_23_gram1524 box27686_23_gram1525
private theorem box27686_23_gram1523_checked : box27686_23_gram1523.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1519_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1523_run box27686_23_gram1523_left_eq box27686_23_gram1523_right_eq box27686_23_gram1524_checked box27686_23_gram1525_checked

def box27686_23_gram1519 : Tree 12 := .split 4 0x6372327097317031 1 10 (151290085734442) box27686_23_gram1520 box27686_23_gram1523
private theorem box27686_23_gram1519_checked : box27686_23_gram1519.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1511_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1519_run box27686_23_gram1519_left_eq box27686_23_gram1519_right_eq box27686_23_gram1520_checked box27686_23_gram1523_checked

def box27686_23_gram1511 : Tree 12 := .split 2 0x92303270 1 7 (-82972851789727) box27686_23_gram1512 box27686_23_gram1519
theorem box27686_23_gram1511_checked : box27686_23_gram1511.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1510_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1511_run box27686_23_gram1511_left_eq box27686_23_gram1511_right_eq box27686_23_gram1512_checked box27686_23_gram1519_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
