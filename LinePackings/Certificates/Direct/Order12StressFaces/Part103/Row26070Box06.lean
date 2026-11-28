module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26070 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26070_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26070Pattern row26070Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box26070_6_start : Option (Grid 12) := box26070_6_startRows.map Grid.ofRows
private theorem box26070_6_start_eq : (some (angleStart row26070Pattern row26070Cuts (206373934487043, 206743370393976))) = box26070_6_start := by decide +kernel

private def box26070_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_6_start.bind (run row26070Orientation.signs 4 0xa194954182303210))).map Grid.toRows)
private def box26070_6_gram0_run0 : Option (Grid 12) := box26070_6_gram0_run0Rows.map Grid.ofRows
private theorem box26070_6_gram0_run0_eq : (box26070_6_start.bind (run row26070Orientation.signs 4 0xa194954182303210)) = box26070_6_gram0_run0 := by decide +kernel

private theorem box26070_6_gram0_run : box26070_6_start.bind (run row26070Orientation.signs 4 0xa194954182303210) = box26070_6_gram0_run0 :=
  box26070_6_gram0_run0_eq

private def box26070_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_6_gram0_run0 0 0 1 10 (97368413790033) false).map Grid.toRows)
private def box26070_6_gram0_left : Option (Grid 12) := box26070_6_gram0_leftRows.map Grid.ofRows
private theorem box26070_6_gram0_left_eq : splitChild? row26070Orientation.signs box26070_6_gram0_run0 0 0 1 10 (97368413790033) false = box26070_6_gram0_left := by decide +kernel

private def box26070_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_6_gram0_run0 0 0 1 10 (97368413790033) true).map Grid.toRows)
private def box26070_6_gram0_right : Option (Grid 12) := box26070_6_gram0_rightRows.map Grid.ofRows
private theorem box26070_6_gram0_right_eq : splitChild? row26070Orientation.signs box26070_6_gram0_run0 0 0 1 10 (97368413790033) true = box26070_6_gram0_right := by decide +kernel

private def box26070_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_6_gram0_left.bind (run row26070Orientation.signs 29 0x81939783984021303210a395917340819571327121303210819397833271954198402130321040813271745121303210819354a1327198402130))).map Grid.toRows)
private def box26070_6_gram1_run0 : Option (Grid 12) := box26070_6_gram1_run0Rows.map Grid.ofRows
private theorem box26070_6_gram1_run0_eq : (box26070_6_gram0_left.bind (run row26070Orientation.signs 29 0x81939783984021303210a395917340819571327121303210819397833271954198402130321040813271745121303210819354a1327198402130)) = box26070_6_gram1_run0 := by decide +kernel

private theorem box26070_6_gram1_run : box26070_6_gram0_left.bind (run row26070Orientation.signs 29 0x81939783984021303210a395917340819571327121303210819397833271954198402130321040813271745121303210819354a1327198402130) = box26070_6_gram1_run0 :=
  box26070_6_gram1_run0_eq

private def box26070_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_6_gram1_run0 0 0 3 10 (-85656090138177) false).map Grid.toRows)
private def box26070_6_gram1_left : Option (Grid 12) := box26070_6_gram1_leftRows.map Grid.ofRows
private theorem box26070_6_gram1_left_eq : splitChild? row26070Orientation.signs box26070_6_gram1_run0 0 0 3 10 (-85656090138177) false = box26070_6_gram1_left := by decide +kernel

private def box26070_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_6_gram1_run0 0 0 3 10 (-85656090138177) true).map Grid.toRows)
private def box26070_6_gram1_right : Option (Grid 12) := box26070_6_gram1_rightRows.map Grid.ofRows
private theorem box26070_6_gram1_right_eq : splitChild? row26070Orientation.signs box26070_6_gram1_run0 0 0 3 10 (-85656090138177) true = box26070_6_gram1_right := by decide +kernel

private def box26070_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_6_gram1_left.bind (run row26070Orientation.signs 11 0xa971a940a197a097978387a1a940a197a093a983a073))).map Grid.toRows)
private def box26070_6_gram2_run0 : Option (Grid 12) := box26070_6_gram2_run0Rows.map Grid.ofRows
private theorem box26070_6_gram2_run0_eq : (box26070_6_gram1_left.bind (run row26070Orientation.signs 11 0xa971a940a197a097978387a1a940a197a093a983a073)) = box26070_6_gram2_run0 := by decide +kernel

private theorem box26070_6_gram2_run : box26070_6_gram1_left.bind (run row26070Orientation.signs 11 0xa971a940a197a097978387a1a940a197a093a983a073) = box26070_6_gram2_run0 :=
  box26070_6_gram2_run0_eq

def box26070_6_gram2 : Tree 12 := .close 11 0xa971a940a197a097978387a1a940a197a093a983a073
private theorem box26070_6_gram2_checked : box26070_6_gram2.checkToFrom row26070Orientation.signs (fun _ => false) box26070_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box26070_6_gram2_run (by decide +kernel)

private def box26070_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_6_gram1_right.bind (run row26070Orientation.signs 6 0x97a4a97171a887a3a172a231))).map Grid.toRows)
private def box26070_6_gram3_run0 : Option (Grid 12) := box26070_6_gram3_run0Rows.map Grid.ofRows
private theorem box26070_6_gram3_run0_eq : (box26070_6_gram1_right.bind (run row26070Orientation.signs 6 0x97a4a97171a887a3a172a231)) = box26070_6_gram3_run0 := by decide +kernel

private theorem box26070_6_gram3_run : box26070_6_gram1_right.bind (run row26070Orientation.signs 6 0x97a4a97171a887a3a172a231) = box26070_6_gram3_run0 :=
  box26070_6_gram3_run0_eq

def box26070_6_gram3 : Tree 12 := .close 6 0x97a4a97171a887a3a172a231
private theorem box26070_6_gram3_checked : box26070_6_gram3.checkToFrom row26070Orientation.signs (fun _ => false) box26070_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box26070_6_gram3_run (by decide +kernel)

def box26070_6_gram1 : Tree 12 := .split 29 0x81939783984021303210a395917340819571327121303210819397833271954198402130321040813271745121303210819354a1327198402130 3 10 (-85656090138177) box26070_6_gram2 box26070_6_gram3
private theorem box26070_6_gram1_checked : box26070_6_gram1.checkToFrom row26070Orientation.signs (fun _ => false) box26070_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box26070_6_gram1_run box26070_6_gram1_left_eq box26070_6_gram1_right_eq box26070_6_gram2_checked box26070_6_gram3_checked

private def box26070_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_6_gram0_right.bind (run row26070Orientation.signs 14 0x2130321032712130321032712130321032712130b1a5ba8132712130))).map Grid.toRows)
private def box26070_6_gram4_run0 : Option (Grid 12) := box26070_6_gram4_run0Rows.map Grid.ofRows
private theorem box26070_6_gram4_run0_eq : (box26070_6_gram0_right.bind (run row26070Orientation.signs 14 0x2130321032712130321032712130321032712130b1a5ba8132712130)) = box26070_6_gram4_run0 := by decide +kernel

private theorem box26070_6_gram4_run : box26070_6_gram0_right.bind (run row26070Orientation.signs 14 0x2130321032712130321032712130321032712130b1a5ba8132712130) = box26070_6_gram4_run0 :=
  box26070_6_gram4_run0_eq

private def box26070_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_6_gram4_run0 0 0 3 10 (-92163753032325) false).map Grid.toRows)
private def box26070_6_gram4_left : Option (Grid 12) := box26070_6_gram4_leftRows.map Grid.ofRows
private theorem box26070_6_gram4_left_eq : splitChild? row26070Orientation.signs box26070_6_gram4_run0 0 0 3 10 (-92163753032325) false = box26070_6_gram4_left := by decide +kernel

private def box26070_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_6_gram4_run0 0 0 3 10 (-92163753032325) true).map Grid.toRows)
private def box26070_6_gram4_right : Option (Grid 12) := box26070_6_gram4_rightRows.map Grid.ofRows
private theorem box26070_6_gram4_right_eq : splitChild? row26070Orientation.signs box26070_6_gram4_run0 0 0 3 10 (-92163753032325) true = box26070_6_gram4_right := by decide +kernel

private def box26070_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_6_gram4_left.bind (run row26070Orientation.signs 21 0xb781b28182714051819354a198404051a13054a3a07354a143905097a39595a39571a19491a3a093a983))).map Grid.toRows)
private def box26070_6_gram5_run0 : Option (Grid 12) := box26070_6_gram5_run0Rows.map Grid.ofRows
private theorem box26070_6_gram5_run0_eq : (box26070_6_gram4_left.bind (run row26070Orientation.signs 21 0xb781b28182714051819354a198404051a13054a3a07354a143905097a39595a39571a19491a3a093a983)) = box26070_6_gram5_run0 := by decide +kernel

private theorem box26070_6_gram5_run : box26070_6_gram4_left.bind (run row26070Orientation.signs 21 0xb781b28182714051819354a198404051a13054a3a07354a143905097a39595a39571a19491a3a093a983) = box26070_6_gram5_run0 :=
  box26070_6_gram5_run0_eq

private def box26070_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_6_gram5_run0 0 0 3 10 (-120553796019970) false).map Grid.toRows)
private def box26070_6_gram5_left : Option (Grid 12) := box26070_6_gram5_leftRows.map Grid.ofRows
private theorem box26070_6_gram5_left_eq : splitChild? row26070Orientation.signs box26070_6_gram5_run0 0 0 3 10 (-120553796019970) false = box26070_6_gram5_left := by decide +kernel

private def box26070_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_6_gram5_run0 0 0 3 10 (-120553796019970) true).map Grid.toRows)
private def box26070_6_gram5_right : Option (Grid 12) := box26070_6_gram5_rightRows.map Grid.ofRows
private theorem box26070_6_gram5_right_eq : splitChild? row26070Orientation.signs box26070_6_gram5_run0 0 0 3 10 (-120553796019970) true = box26070_6_gram5_right := by decide +kernel

private def box26070_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_6_gram5_left.bind (run row26070Orientation.signs 1 0xa031))).map Grid.toRows)
private def box26070_6_gram6_run0 : Option (Grid 12) := box26070_6_gram6_run0Rows.map Grid.ofRows
private theorem box26070_6_gram6_run0_eq : (box26070_6_gram5_left.bind (run row26070Orientation.signs 1 0xa031)) = box26070_6_gram6_run0 := by decide +kernel

private theorem box26070_6_gram6_run : box26070_6_gram5_left.bind (run row26070Orientation.signs 1 0xa031) = box26070_6_gram6_run0 :=
  box26070_6_gram6_run0_eq

def box26070_6_gram6 : Tree 12 := .close 1 0xa031
private theorem box26070_6_gram6_checked : box26070_6_gram6.checkToFrom row26070Orientation.signs (fun _ => false) box26070_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box26070_6_gram6_run (by decide +kernel)

private def box26070_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_6_gram5_right.bind (run row26070Orientation.signs 32 0xb976b795b9757692b962b781b28195718271b72192a082a0a290a94075a9a29792b6b29681939783b2814081b97195718271b72198a084a092a0a940a29792b6819397838073b781b2814081b971827198a084a0a940b7a887a395a390a381939783a073b7219840))).map Grid.toRows)
private def box26070_6_gram7_run0 : Option (Grid 12) := box26070_6_gram7_run0Rows.map Grid.ofRows
private theorem box26070_6_gram7_run0_eq : (box26070_6_gram5_right.bind (run row26070Orientation.signs 32 0xb976b795b9757692b962b781b28195718271b72192a082a0a290a94075a9a29792b6b29681939783b2814081b97195718271b72198a084a092a0a940a29792b6819397838073b781b2814081b971827198a084a0a940b7a887a395a390a381939783a073b7219840)) = box26070_6_gram7_run0 := by decide +kernel

private def box26070_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_6_gram7_run0.bind (run row26070Orientation.signs 20 0xb976b795b9757692b962b781b28195718271b72192a082a0a290a94075a9a29792b6b29681939783))).map Grid.toRows)
private def box26070_6_gram7_run32 : Option (Grid 12) := box26070_6_gram7_run32Rows.map Grid.ofRows
private theorem box26070_6_gram7_run32_eq : (box26070_6_gram7_run0.bind (run row26070Orientation.signs 20 0xb976b795b9757692b962b781b28195718271b72192a082a0a290a94075a9a29792b6b29681939783)) = box26070_6_gram7_run32 := by decide +kernel

private theorem box26070_6_gram7_run : box26070_6_gram5_right.bind (run row26070Orientation.signs 52 0xb976b795b9757692b962b781b28195718271b72192a082a0a290a94075a9a29792b6b29681939783b2814081b97195718271b72198a084a092a0a940a29792b6819397838073b781b2814081b971827198a084a0a940b7a887a395a390a381939783a073b7219840) = box26070_6_gram7_run32 :=
  run_from_eq row26070Orientation.signs 32 20 0xb976b795b9757692b962b781b28195718271b72192a082a0a290a94075a9a29792b6b29681939783b2814081b97195718271b72198a084a092a0a940a29792b6819397838073b781b2814081b971827198a084a0a940b7a887a395a390a381939783a073b7219840 box26070_6_gram7_run0_eq (box26070_6_gram7_run32_eq)

def box26070_6_gram7 : Tree 12 := .close 52 0xb976b795b9757692b962b781b28195718271b72192a082a0a290a94075a9a29792b6b29681939783b2814081b97195718271b72198a084a092a0a940a29792b6819397838073b781b2814081b971827198a084a0a940b7a887a395a390a381939783a073b7219840
private theorem box26070_6_gram7_checked : box26070_6_gram7.checkToFrom row26070Orientation.signs (fun _ => false) box26070_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box26070_6_gram7_run (by decide +kernel)

def box26070_6_gram5 : Tree 12 := .split 21 0xb781b28182714051819354a198404051a13054a3a07354a143905097a39595a39571a19491a3a093a983 3 10 (-120553796019970) box26070_6_gram6 box26070_6_gram7
private theorem box26070_6_gram5_checked : box26070_6_gram5.checkToFrom row26070Orientation.signs (fun _ => false) box26070_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box26070_6_gram5_run box26070_6_gram5_left_eq box26070_6_gram5_right_eq box26070_6_gram6_checked box26070_6_gram7_checked

private theorem box26070_6_gram8_run : box26070_6_gram4_right.bind (run row26070Orientation.signs 0 0x0) = box26070_6_gram4_right :=
  run_from_zero row26070Orientation.signs 0 box26070_6_gram4_right

private def box26070_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_6_gram4_right 0 0 1 10 (135479261268154) false).map Grid.toRows)
private def box26070_6_gram8_left : Option (Grid 12) := box26070_6_gram8_leftRows.map Grid.ofRows
private theorem box26070_6_gram8_left_eq : splitChild? row26070Orientation.signs box26070_6_gram4_right 0 0 1 10 (135479261268154) false = box26070_6_gram8_left := by decide +kernel

private def box26070_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_6_gram4_right 0 0 1 10 (135479261268154) true).map Grid.toRows)
private def box26070_6_gram8_right : Option (Grid 12) := box26070_6_gram8_rightRows.map Grid.ofRows
private theorem box26070_6_gram8_right_eq : splitChild? row26070Orientation.signs box26070_6_gram4_right 0 0 1 10 (135479261268154) true = box26070_6_gram8_right := by decide +kernel

private def box26070_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_6_gram8_left.bind (run row26070Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box26070_6_gram9_run0 : Option (Grid 12) := box26070_6_gram9_run0Rows.map Grid.ofRows
private theorem box26070_6_gram9_run0_eq : (box26070_6_gram8_left.bind (run row26070Orientation.signs 1 0x54a1)) = box26070_6_gram9_run0 := by decide +kernel

private theorem box26070_6_gram9_run : box26070_6_gram8_left.bind (run row26070Orientation.signs 1 0x54a1) = box26070_6_gram9_run0 :=
  box26070_6_gram9_run0_eq

private def box26070_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_6_gram9_run0 0 0 3 10 (-56655177252553) false).map Grid.toRows)
private def box26070_6_gram9_left : Option (Grid 12) := box26070_6_gram9_leftRows.map Grid.ofRows
private theorem box26070_6_gram9_left_eq : splitChild? row26070Orientation.signs box26070_6_gram9_run0 0 0 3 10 (-56655177252553) false = box26070_6_gram9_left := by decide +kernel

private def box26070_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_6_gram9_run0 0 0 3 10 (-56655177252553) true).map Grid.toRows)
private def box26070_6_gram9_right : Option (Grid 12) := box26070_6_gram9_rightRows.map Grid.ofRows
private theorem box26070_6_gram9_right_eq : splitChild? row26070Orientation.signs box26070_6_gram9_run0 0 0 3 10 (-56655177252553) true = box26070_6_gram9_right := by decide +kernel

private def box26070_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_6_gram9_left.bind (run row26070Orientation.signs 16 0x9173b781827121808193984082714051b7a8509787a395a39783a07395419840))).map Grid.toRows)
private def box26070_6_gram10_run0 : Option (Grid 12) := box26070_6_gram10_run0Rows.map Grid.ofRows
private theorem box26070_6_gram10_run0_eq : (box26070_6_gram9_left.bind (run row26070Orientation.signs 16 0x9173b781827121808193984082714051b7a8509787a395a39783a07395419840)) = box26070_6_gram10_run0 := by decide +kernel

private theorem box26070_6_gram10_run : box26070_6_gram9_left.bind (run row26070Orientation.signs 16 0x9173b781827121808193984082714051b7a8509787a395a39783a07395419840) = box26070_6_gram10_run0 :=
  box26070_6_gram10_run0_eq

private def box26070_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_6_gram10_run0 0 0 1 10 (116423837529093) false).map Grid.toRows)
private def box26070_6_gram10_left : Option (Grid 12) := box26070_6_gram10_leftRows.map Grid.ofRows
private theorem box26070_6_gram10_left_eq : splitChild? row26070Orientation.signs box26070_6_gram10_run0 0 0 1 10 (116423837529093) false = box26070_6_gram10_left := by decide +kernel

private def box26070_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_6_gram10_run0 0 0 1 10 (116423837529093) true).map Grid.toRows)
private def box26070_6_gram10_right : Option (Grid 12) := box26070_6_gram10_rightRows.map Grid.ofRows
private theorem box26070_6_gram10_right_eq : splitChild? row26070Orientation.signs box26070_6_gram10_run0 0 0 1 10 (116423837529093) true = box26070_6_gram10_right := by decide +kernel

private def box26070_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_6_gram10_left.bind (run row26070Orientation.signs 32 0xb96292a1b281a2718271829021b892b6b296b1a5b975b2818271ba21b72192a0a2902130321032a792b6b296b97592a1a271b721a29792b6b296b975b7212180b296b975b2818271b721b296b975b721b296b97192719541b7212180b2969173b781b281b97192718271218081939783a9409840405154a150a1a051))).map Grid.toRows)
private def box26070_6_gram11_run0 : Option (Grid 12) := box26070_6_gram11_run0Rows.map Grid.ofRows
private theorem box26070_6_gram11_run0_eq : (box26070_6_gram10_left.bind (run row26070Orientation.signs 32 0xb96292a1b281a2718271829021b892b6b296b1a5b975b2818271ba21b72192a0a2902130321032a792b6b296b97592a1a271b721a29792b6b296b975b7212180b296b975b2818271b721b296b975b721b296b97192719541b7212180b2969173b781b281b97192718271218081939783a9409840405154a150a1a051)) = box26070_6_gram11_run0 := by decide +kernel

private def box26070_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_6_gram11_run0.bind (run row26070Orientation.signs 30 0xb96292a1b281a2718271829021b892b6b296b1a5b975b2818271ba21b72192a0a2902130321032a792b6b296b97592a1a271b721a29792b6b296b975))).map Grid.toRows)
private def box26070_6_gram11_run32 : Option (Grid 12) := box26070_6_gram11_run32Rows.map Grid.ofRows
private theorem box26070_6_gram11_run32_eq : (box26070_6_gram11_run0.bind (run row26070Orientation.signs 30 0xb96292a1b281a2718271829021b892b6b296b1a5b975b2818271ba21b72192a0a2902130321032a792b6b296b97592a1a271b721a29792b6b296b975)) = box26070_6_gram11_run32 := by decide +kernel

private theorem box26070_6_gram11_run : box26070_6_gram10_left.bind (run row26070Orientation.signs 62 0xb96292a1b281a2718271829021b892b6b296b1a5b975b2818271ba21b72192a0a2902130321032a792b6b296b97592a1a271b721a29792b6b296b975b7212180b296b975b2818271b721b296b975b721b296b97192719541b7212180b2969173b781b281b97192718271218081939783a9409840405154a150a1a051) = box26070_6_gram11_run32 :=
  run_from_eq row26070Orientation.signs 32 30 0xb96292a1b281a2718271829021b892b6b296b1a5b975b2818271ba21b72192a0a2902130321032a792b6b296b97592a1a271b721a29792b6b296b975b7212180b296b975b2818271b721b296b975b721b296b97192719541b7212180b2969173b781b281b97192718271218081939783a9409840405154a150a1a051 box26070_6_gram11_run0_eq (box26070_6_gram11_run32_eq)

def box26070_6_gram11 : Tree 12 := .close 62 0xb96292a1b281a2718271829021b892b6b296b1a5b975b2818271ba21b72192a0a2902130321032a792b6b296b97592a1a271b721a29792b6b296b975b7212180b296b975b2818271b721b296b975b721b296b97192719541b7212180b2969173b781b281b97192718271218081939783a9409840405154a150a1a051
private theorem box26070_6_gram11_checked : box26070_6_gram11.checkToFrom row26070Orientation.signs (fun _ => false) box26070_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box26070_6_gram11_run (by decide +kernel)

private def box26070_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_6_gram10_right.bind (run row26070Orientation.signs 11 0x21b7219792b6b296b781b281b9719271b1a591a4ba81))).map Grid.toRows)
private def box26070_6_gram12_run0 : Option (Grid 12) := box26070_6_gram12_run0Rows.map Grid.ofRows
private theorem box26070_6_gram12_run0_eq : (box26070_6_gram10_right.bind (run row26070Orientation.signs 11 0x21b7219792b6b296b781b281b9719271b1a591a4ba81)) = box26070_6_gram12_run0 := by decide +kernel

private theorem box26070_6_gram12_run : box26070_6_gram10_right.bind (run row26070Orientation.signs 11 0x21b7219792b6b296b781b281b9719271b1a591a4ba81) = box26070_6_gram12_run0 :=
  box26070_6_gram12_run0_eq

def box26070_6_gram12 : Tree 12 := .close 11 0x21b7219792b6b296b781b281b9719271b1a591a4ba81
private theorem box26070_6_gram12_checked : box26070_6_gram12.checkToFrom row26070Orientation.signs (fun _ => false) box26070_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box26070_6_gram12_run (by decide +kernel)

def box26070_6_gram10 : Tree 12 := .split 16 0x9173b781827121808193984082714051b7a8509787a395a39783a07395419840 1 10 (116423837529093) box26070_6_gram11 box26070_6_gram12
private theorem box26070_6_gram10_checked : box26070_6_gram10.checkToFrom row26070Orientation.signs (fun _ => false) box26070_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box26070_6_gram10_run box26070_6_gram10_left_eq box26070_6_gram10_right_eq box26070_6_gram11_checked box26070_6_gram12_checked

private def box26070_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_6_gram9_right.bind (run row26070Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box26070_6_gram13_run0 : Option (Grid 12) := box26070_6_gram13_run0Rows.map Grid.ofRows
private theorem box26070_6_gram13_run0_eq : (box26070_6_gram9_right.bind (run row26070Orientation.signs 1 0x87a3)) = box26070_6_gram13_run0 := by decide +kernel

private theorem box26070_6_gram13_run : box26070_6_gram9_right.bind (run row26070Orientation.signs 1 0x87a3) = box26070_6_gram13_run0 :=
  box26070_6_gram13_run0_eq

def box26070_6_gram13 : Tree 12 := .close 1 0x87a3
private theorem box26070_6_gram13_checked : box26070_6_gram13.checkToFrom row26070Orientation.signs (fun _ => false) box26070_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box26070_6_gram13_run (by decide +kernel)

def box26070_6_gram9 : Tree 12 := .split 1 0x54a1 3 10 (-56655177252553) box26070_6_gram10 box26070_6_gram13
private theorem box26070_6_gram9_checked : box26070_6_gram9.checkToFrom row26070Orientation.signs (fun _ => false) box26070_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box26070_6_gram9_run box26070_6_gram9_left_eq box26070_6_gram9_right_eq box26070_6_gram10_checked box26070_6_gram13_checked

private def box26070_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_6_gram8_right.bind (run row26070Orientation.signs 10 0xb2969276b971b2719271b7a8b1a591a487a1ba81))).map Grid.toRows)
private def box26070_6_gram14_run0 : Option (Grid 12) := box26070_6_gram14_run0Rows.map Grid.ofRows
private theorem box26070_6_gram14_run0_eq : (box26070_6_gram8_right.bind (run row26070Orientation.signs 10 0xb2969276b971b2719271b7a8b1a591a487a1ba81)) = box26070_6_gram14_run0 := by decide +kernel

private theorem box26070_6_gram14_run : box26070_6_gram8_right.bind (run row26070Orientation.signs 10 0xb2969276b971b2719271b7a8b1a591a487a1ba81) = box26070_6_gram14_run0 :=
  box26070_6_gram14_run0_eq

def box26070_6_gram14 : Tree 12 := .close 10 0xb2969276b971b2719271b7a8b1a591a487a1ba81
private theorem box26070_6_gram14_checked : box26070_6_gram14.checkToFrom row26070Orientation.signs (fun _ => false) box26070_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box26070_6_gram14_run (by decide +kernel)

def box26070_6_gram8 : Tree 12 := .split 0 0x0 1 10 (135479261268154) box26070_6_gram9 box26070_6_gram14
private theorem box26070_6_gram8_checked : box26070_6_gram8.checkToFrom row26070Orientation.signs (fun _ => false) box26070_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box26070_6_gram8_run box26070_6_gram8_left_eq box26070_6_gram8_right_eq box26070_6_gram9_checked box26070_6_gram14_checked

def box26070_6_gram4 : Tree 12 := .split 14 0x2130321032712130321032712130321032712130b1a5ba8132712130 3 10 (-92163753032325) box26070_6_gram5 box26070_6_gram8
private theorem box26070_6_gram4_checked : box26070_6_gram4.checkToFrom row26070Orientation.signs (fun _ => false) box26070_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box26070_6_gram4_run box26070_6_gram4_left_eq box26070_6_gram4_right_eq box26070_6_gram5_checked box26070_6_gram8_checked

def box26070_6_gram0 : Tree 12 := .split 4 0xa194954182303210 1 10 (97368413790033) box26070_6_gram1 box26070_6_gram4
private theorem box26070_6_gram0_checked : box26070_6_gram0.checkToFrom row26070Orientation.signs (fun _ => false) box26070_6_start = true :=
  Tree.checkToFrom_split_eq box26070_6_gram0_run box26070_6_gram0_left_eq box26070_6_gram0_right_eq box26070_6_gram1_checked box26070_6_gram4_checked

def box26070_6 : CoherenceTree 12 := .box box26070_6_gram0

theorem box26070_6_checked : box26070_6.withAngles row26070Pattern row26070Orientation.signs row26070Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26070Pattern) (s := row26070Orientation.signs) (cuts := row26070Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box26070_6_gram0)
    box26070_6_start_eq box26070_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
