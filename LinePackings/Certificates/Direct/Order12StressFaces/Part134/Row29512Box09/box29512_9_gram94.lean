module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box09.Bounds

/-! # Gram checks for row 29512 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_9_gram94_run : box29512_9_gram42_right.bind (run row29512Orientation.signs 0 0x0) = box29512_9_gram42_right :=
  run_from_zero row29512Orientation.signs 0 box29512_9_gram42_right

private def box29512_9_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram42_right 0 0 0 8 (162505405643904) false).map Grid.toRows)
private def box29512_9_gram94_left : Option (Grid 12) := box29512_9_gram94_leftRows.map Grid.ofRows
private theorem box29512_9_gram94_left_eq : splitChild? row29512Orientation.signs box29512_9_gram42_right 0 0 0 8 (162505405643904) false = box29512_9_gram94_left := by decide +kernel

private def box29512_9_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram42_right 0 0 0 8 (162505405643904) true).map Grid.toRows)
private def box29512_9_gram94_right : Option (Grid 12) := box29512_9_gram94_rightRows.map Grid.ofRows
private theorem box29512_9_gram94_right_eq : splitChild? row29512Orientation.signs box29512_9_gram42_right 0 0 0 8 (162505405643904) true = box29512_9_gram94_right := by decide +kernel

private def box29512_9_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram94_left.bind (run row29512Orientation.signs 8 0x80728740847087a4a740a082a2844280))).map Grid.toRows)
private def box29512_9_gram95_run0 : Option (Grid 12) := box29512_9_gram95_run0Rows.map Grid.ofRows
private theorem box29512_9_gram95_run0_eq : (box29512_9_gram94_left.bind (run row29512Orientation.signs 8 0x80728740847087a4a740a082a2844280)) = box29512_9_gram95_run0 := by decide +kernel

private theorem box29512_9_gram95_run : box29512_9_gram94_left.bind (run row29512Orientation.signs 8 0x80728740847087a4a740a082a2844280) = box29512_9_gram95_run0 :=
  box29512_9_gram95_run0_eq

def box29512_9_gram95 : Tree 12 := .close 8 0x80728740847087a4a740a082a2844280
private theorem box29512_9_gram95_checked : box29512_9_gram95.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram94_left = true :=
  Tree.checkToFrom_close_eq box29512_9_gram95_run (by decide +kernel)

private theorem box29512_9_gram96_run : box29512_9_gram94_right.bind (run row29512Orientation.signs 0 0x0) = box29512_9_gram94_right :=
  run_from_zero row29512Orientation.signs 0 box29512_9_gram94_right

private def box29512_9_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram94_right 0 0 4 8 (-46338011280155) false).map Grid.toRows)
private def box29512_9_gram96_left : Option (Grid 12) := box29512_9_gram96_leftRows.map Grid.ofRows
private theorem box29512_9_gram96_left_eq : splitChild? row29512Orientation.signs box29512_9_gram94_right 0 0 4 8 (-46338011280155) false = box29512_9_gram96_left := by decide +kernel

private def box29512_9_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram94_right 0 0 4 8 (-46338011280155) true).map Grid.toRows)
private def box29512_9_gram96_right : Option (Grid 12) := box29512_9_gram96_rightRows.map Grid.ofRows
private theorem box29512_9_gram96_right_eq : splitChild? row29512Orientation.signs box29512_9_gram94_right 0 0 4 8 (-46338011280155) true = box29512_9_gram96_right := by decide +kernel

private theorem box29512_9_gram97_run : box29512_9_gram96_left.bind (run row29512Orientation.signs 0 0x0) = box29512_9_gram96_left :=
  run_from_zero row29512Orientation.signs 0 box29512_9_gram96_left

private def box29512_9_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram96_left 0 0 0 8 (184993823925872) false).map Grid.toRows)
private def box29512_9_gram97_left : Option (Grid 12) := box29512_9_gram97_leftRows.map Grid.ofRows
private theorem box29512_9_gram97_left_eq : splitChild? row29512Orientation.signs box29512_9_gram96_left 0 0 0 8 (184993823925872) false = box29512_9_gram97_left := by decide +kernel

private def box29512_9_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram96_left 0 0 0 8 (184993823925872) true).map Grid.toRows)
private def box29512_9_gram97_right : Option (Grid 12) := box29512_9_gram97_rightRows.map Grid.ofRows
private theorem box29512_9_gram97_right_eq : splitChild? row29512Orientation.signs box29512_9_gram96_left 0 0 0 8 (184993823925872) true = box29512_9_gram97_right := by decide +kernel

private def box29512_9_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram97_left.bind (run row29512Orientation.signs 29 0x76b996b797b697819681768196b781a761a5a1659781a651a740a140a1876187a7847184a0847682a0828740a284a25387314280834081408130))).map Grid.toRows)
private def box29512_9_gram98_run0 : Option (Grid 12) := box29512_9_gram98_run0Rows.map Grid.ofRows
private theorem box29512_9_gram98_run0_eq : (box29512_9_gram97_left.bind (run row29512Orientation.signs 29 0x76b996b797b697819681768196b781a761a5a1659781a651a740a140a1876187a7847184a0847682a0828740a284a25387314280834081408130)) = box29512_9_gram98_run0 := by decide +kernel

private theorem box29512_9_gram98_run : box29512_9_gram97_left.bind (run row29512Orientation.signs 29 0x76b996b797b697819681768196b781a761a5a1659781a651a740a140a1876187a7847184a0847682a0828740a284a25387314280834081408130) = box29512_9_gram98_run0 :=
  box29512_9_gram98_run0_eq

def box29512_9_gram98 : Tree 12 := .close 29 0x76b996b797b697819681768196b781a761a5a1659781a651a740a140a1876187a7847184a0847682a0828740a284a25387314280834081408130
private theorem box29512_9_gram98_checked : box29512_9_gram98.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram97_left = true :=
  Tree.checkToFrom_close_eq box29512_9_gram98_run (by decide +kernel)

private def box29512_9_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram97_right.bind (run row29512Orientation.signs 4 0x8742428081308320))).map Grid.toRows)
private def box29512_9_gram99_run0 : Option (Grid 12) := box29512_9_gram99_run0Rows.map Grid.ofRows
private theorem box29512_9_gram99_run0_eq : (box29512_9_gram97_right.bind (run row29512Orientation.signs 4 0x8742428081308320)) = box29512_9_gram99_run0 := by decide +kernel

private theorem box29512_9_gram99_run : box29512_9_gram97_right.bind (run row29512Orientation.signs 4 0x8742428081308320) = box29512_9_gram99_run0 :=
  box29512_9_gram99_run0_eq

private def box29512_9_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram99_run0 0 0 4 8 (-57848313489276) false).map Grid.toRows)
private def box29512_9_gram99_left : Option (Grid 12) := box29512_9_gram99_leftRows.map Grid.ofRows
private theorem box29512_9_gram99_left_eq : splitChild? row29512Orientation.signs box29512_9_gram99_run0 0 0 4 8 (-57848313489276) false = box29512_9_gram99_left := by decide +kernel

private def box29512_9_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram99_run0 0 0 4 8 (-57848313489276) true).map Grid.toRows)
private def box29512_9_gram99_right : Option (Grid 12) := box29512_9_gram99_rightRows.map Grid.ofRows
private theorem box29512_9_gram99_right_eq : splitChild? row29512Orientation.signs box29512_9_gram99_run0 0 0 4 8 (-57848313489276) true = box29512_9_gram99_right := by decide +kernel

private def box29512_9_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram99_left.bind (run row29512Orientation.signs 28 0x8761874076b996b7618797b6706276b996b797b6608496b77684968164816487618761a5a1849781a187a685a78471847682647287408140))).map Grid.toRows)
private def box29512_9_gram100_run0 : Option (Grid 12) := box29512_9_gram100_run0Rows.map Grid.ofRows
private theorem box29512_9_gram100_run0_eq : (box29512_9_gram99_left.bind (run row29512Orientation.signs 28 0x8761874076b996b7618797b6706276b996b797b6608496b77684968164816487618761a5a1849781a187a685a78471847682647287408140)) = box29512_9_gram100_run0 := by decide +kernel

private theorem box29512_9_gram100_run : box29512_9_gram99_left.bind (run row29512Orientation.signs 28 0x8761874076b996b7618797b6706276b996b797b6608496b77684968164816487618761a5a1849781a187a685a78471847682647287408140) = box29512_9_gram100_run0 :=
  box29512_9_gram100_run0_eq

def box29512_9_gram100 : Tree 12 := .close 28 0x8761874076b996b7618797b6706276b996b797b6608496b77684968164816487618761a5a1849781a187a685a78471847682647287408140
private theorem box29512_9_gram100_checked : box29512_9_gram100.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram99_left = true :=
  Tree.checkToFrom_close_eq box29512_9_gram100_run (by decide +kernel)

private def box29512_9_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram99_right.bind (run row29512Orientation.signs 24 0x8762867176b996b797b676849681648196b761a5a165a18497816487a1876187a7847184768264818740873183408140))).map Grid.toRows)
private def box29512_9_gram101_run0 : Option (Grid 12) := box29512_9_gram101_run0Rows.map Grid.ofRows
private theorem box29512_9_gram101_run0_eq : (box29512_9_gram99_right.bind (run row29512Orientation.signs 24 0x8762867176b996b797b676849681648196b761a5a165a18497816487a1876187a7847184768264818740873183408140)) = box29512_9_gram101_run0 := by decide +kernel

private theorem box29512_9_gram101_run : box29512_9_gram99_right.bind (run row29512Orientation.signs 24 0x8762867176b996b797b676849681648196b761a5a165a18497816487a1876187a7847184768264818740873183408140) = box29512_9_gram101_run0 :=
  box29512_9_gram101_run0_eq

def box29512_9_gram101 : Tree 12 := .close 24 0x8762867176b996b797b676849681648196b761a5a165a18497816487a1876187a7847184768264818740873183408140
private theorem box29512_9_gram101_checked : box29512_9_gram101.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram99_right = true :=
  Tree.checkToFrom_close_eq box29512_9_gram101_run (by decide +kernel)

def box29512_9_gram99 : Tree 12 := .split 4 0x8742428081308320 4 8 (-57848313489276) box29512_9_gram100 box29512_9_gram101
private theorem box29512_9_gram99_checked : box29512_9_gram99.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram97_right = true :=
  Tree.checkToFrom_split_eq box29512_9_gram99_run box29512_9_gram99_left_eq box29512_9_gram99_right_eq box29512_9_gram100_checked box29512_9_gram101_checked

def box29512_9_gram97 : Tree 12 := .split 0 0x0 0 8 (184993823925872) box29512_9_gram98 box29512_9_gram99
private theorem box29512_9_gram97_checked : box29512_9_gram97.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram96_left = true :=
  Tree.checkToFrom_split_eq box29512_9_gram97_run box29512_9_gram97_left_eq box29512_9_gram97_right_eq box29512_9_gram98_checked box29512_9_gram99_checked

private def box29512_9_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram96_right.bind (run row29512Orientation.signs 12 0x87a4a740a082a2538374a07464a8a784a284648287424280))).map Grid.toRows)
private def box29512_9_gram102_run0 : Option (Grid 12) := box29512_9_gram102_run0Rows.map Grid.ofRows
private theorem box29512_9_gram102_run0_eq : (box29512_9_gram96_right.bind (run row29512Orientation.signs 12 0x87a4a740a082a2538374a07464a8a784a284648287424280)) = box29512_9_gram102_run0 := by decide +kernel

private theorem box29512_9_gram102_run : box29512_9_gram96_right.bind (run row29512Orientation.signs 12 0x87a4a740a082a2538374a07464a8a784a284648287424280) = box29512_9_gram102_run0 :=
  box29512_9_gram102_run0_eq

private def box29512_9_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram102_run0 0 0 0 8 (184993823925872) false).map Grid.toRows)
private def box29512_9_gram102_left : Option (Grid 12) := box29512_9_gram102_leftRows.map Grid.ofRows
private theorem box29512_9_gram102_left_eq : splitChild? row29512Orientation.signs box29512_9_gram102_run0 0 0 0 8 (184993823925872) false = box29512_9_gram102_left := by decide +kernel

private def box29512_9_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram102_run0 0 0 0 8 (184993823925872) true).map Grid.toRows)
private def box29512_9_gram102_right : Option (Grid 12) := box29512_9_gram102_rightRows.map Grid.ofRows
private theorem box29512_9_gram102_right_eq : splitChild? row29512Orientation.signs box29512_9_gram102_run0 0 0 0 8 (184993823925872) true = box29512_9_gram102_right := by decide +kernel

private def box29512_9_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram102_left.bind (run row29512Orientation.signs 2 0x80728740))).map Grid.toRows)
private def box29512_9_gram103_run0 : Option (Grid 12) := box29512_9_gram103_run0Rows.map Grid.ofRows
private theorem box29512_9_gram103_run0_eq : (box29512_9_gram102_left.bind (run row29512Orientation.signs 2 0x80728740)) = box29512_9_gram103_run0 := by decide +kernel

private theorem box29512_9_gram103_run : box29512_9_gram102_left.bind (run row29512Orientation.signs 2 0x80728740) = box29512_9_gram103_run0 :=
  box29512_9_gram103_run0_eq

def box29512_9_gram103 : Tree 12 := .close 2 0x80728740
private theorem box29512_9_gram103_checked : box29512_9_gram103.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram102_left = true :=
  Tree.checkToFrom_close_eq box29512_9_gram103_run (by decide +kernel)

private def box29512_9_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram102_right.bind (run row29512Orientation.signs 24 0xa140a187a7406487a0827620a2849473a253607297813280427073407184708460848374768287408742428081408130))).map Grid.toRows)
private def box29512_9_gram104_run0 : Option (Grid 12) := box29512_9_gram104_run0Rows.map Grid.ofRows
private theorem box29512_9_gram104_run0_eq : (box29512_9_gram102_right.bind (run row29512Orientation.signs 24 0xa140a187a7406487a0827620a2849473a253607297813280427073407184708460848374768287408742428081408130)) = box29512_9_gram104_run0 := by decide +kernel

private theorem box29512_9_gram104_run : box29512_9_gram102_right.bind (run row29512Orientation.signs 24 0xa140a187a7406487a0827620a2849473a253607297813280427073407184708460848374768287408742428081408130) = box29512_9_gram104_run0 :=
  box29512_9_gram104_run0_eq

private def box29512_9_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram104_run0 0 0 4 8 (-34827709071035) false).map Grid.toRows)
private def box29512_9_gram104_left : Option (Grid 12) := box29512_9_gram104_leftRows.map Grid.ofRows
private theorem box29512_9_gram104_left_eq : splitChild? row29512Orientation.signs box29512_9_gram104_run0 0 0 4 8 (-34827709071035) false = box29512_9_gram104_left := by decide +kernel

private def box29512_9_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram104_run0 0 0 4 8 (-34827709071035) true).map Grid.toRows)
private def box29512_9_gram104_right : Option (Grid 12) := box29512_9_gram104_rightRows.map Grid.ofRows
private theorem box29512_9_gram104_right_eq : splitChild? row29512Orientation.signs box29512_9_gram104_run0 0 0 4 8 (-34827709071035) true = box29512_9_gram104_right := by decide +kernel

private def box29512_9_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram104_left.bind (run row29512Orientation.signs 16 0x76b996b797b6768497819681648196b7618761a5a18471849143978194818140))).map Grid.toRows)
private def box29512_9_gram105_run0 : Option (Grid 12) := box29512_9_gram105_run0Rows.map Grid.ofRows
private theorem box29512_9_gram105_run0_eq : (box29512_9_gram104_left.bind (run row29512Orientation.signs 16 0x76b996b797b6768497819681648196b7618761a5a18471849143978194818140)) = box29512_9_gram105_run0 := by decide +kernel

private theorem box29512_9_gram105_run : box29512_9_gram104_left.bind (run row29512Orientation.signs 16 0x76b996b797b6768497819681648196b7618761a5a18471849143978194818140) = box29512_9_gram105_run0 :=
  box29512_9_gram105_run0_eq

def box29512_9_gram105 : Tree 12 := .close 16 0x76b996b797b6768497819681648196b7618761a5a18471849143978194818140
private theorem box29512_9_gram105_checked : box29512_9_gram105.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram104_left = true :=
  Tree.checkToFrom_close_eq box29512_9_gram105_run (by decide +kernel)

private def box29512_9_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram104_right.bind (run row29512Orientation.signs 4 0x20a5a28442707084))).map Grid.toRows)
private def box29512_9_gram106_run0 : Option (Grid 12) := box29512_9_gram106_run0Rows.map Grid.ofRows
private theorem box29512_9_gram106_run0_eq : (box29512_9_gram104_right.bind (run row29512Orientation.signs 4 0x20a5a28442707084)) = box29512_9_gram106_run0 := by decide +kernel

private theorem box29512_9_gram106_run : box29512_9_gram104_right.bind (run row29512Orientation.signs 4 0x20a5a28442707084) = box29512_9_gram106_run0 :=
  box29512_9_gram106_run0_eq

def box29512_9_gram106 : Tree 12 := .close 4 0x20a5a28442707084
private theorem box29512_9_gram106_checked : box29512_9_gram106.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram104_right = true :=
  Tree.checkToFrom_close_eq box29512_9_gram106_run (by decide +kernel)

def box29512_9_gram104 : Tree 12 := .split 24 0xa140a187a7406487a0827620a2849473a253607297813280427073407184708460848374768287408742428081408130 4 8 (-34827709071035) box29512_9_gram105 box29512_9_gram106
private theorem box29512_9_gram104_checked : box29512_9_gram104.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram102_right = true :=
  Tree.checkToFrom_split_eq box29512_9_gram104_run box29512_9_gram104_left_eq box29512_9_gram104_right_eq box29512_9_gram105_checked box29512_9_gram106_checked

def box29512_9_gram102 : Tree 12 := .split 12 0x87a4a740a082a2538374a07464a8a784a284648287424280 0 8 (184993823925872) box29512_9_gram103 box29512_9_gram104
private theorem box29512_9_gram102_checked : box29512_9_gram102.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram96_right = true :=
  Tree.checkToFrom_split_eq box29512_9_gram102_run box29512_9_gram102_left_eq box29512_9_gram102_right_eq box29512_9_gram103_checked box29512_9_gram104_checked

def box29512_9_gram96 : Tree 12 := .split 0 0x0 4 8 (-46338011280155) box29512_9_gram97 box29512_9_gram102
private theorem box29512_9_gram96_checked : box29512_9_gram96.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram94_right = true :=
  Tree.checkToFrom_split_eq box29512_9_gram96_run box29512_9_gram96_left_eq box29512_9_gram96_right_eq box29512_9_gram97_checked box29512_9_gram102_checked

def box29512_9_gram94 : Tree 12 := .split 0 0x0 0 8 (162505405643904) box29512_9_gram95 box29512_9_gram96
theorem box29512_9_gram94_checked : box29512_9_gram94.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram42_right = true :=
  Tree.checkToFrom_split_eq box29512_9_gram94_run box29512_9_gram94_left_eq box29512_9_gram94_right_eq box29512_9_gram95_checked box29512_9_gram96_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
