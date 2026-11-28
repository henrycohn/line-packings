module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box07.Bounds

/-! # Gram checks for row 27758 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_7_gram1_run : box27758_7_gram0_left.bind (run row27758Orientation.signs 0 0x0) = box27758_7_gram0_left :=
  run_from_zero row27758Orientation.signs 0 box27758_7_gram0_left

private def box27758_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram0_left 0 0 1 9 (128729686645062) false).map Grid.toRows)
private def box27758_7_gram1_left : Option (Grid 12) := box27758_7_gram1_leftRows.map Grid.ofRows
private theorem box27758_7_gram1_left_eq : splitChild? row27758Orientation.signs box27758_7_gram0_left 0 0 1 9 (128729686645062) false = box27758_7_gram1_left := by decide +kernel

private def box27758_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram0_left 0 0 1 9 (128729686645062) true).map Grid.toRows)
private def box27758_7_gram1_right : Option (Grid 12) := box27758_7_gram1_rightRows.map Grid.ofRows
private theorem box27758_7_gram1_right_eq : splitChild? row27758Orientation.signs box27758_7_gram0_left 0 0 1 9 (128729686645062) true = box27758_7_gram1_right := by decide +kernel

private def box27758_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram1_left.bind (run row27758Orientation.signs 8 0x95409053954076946194905350919741))).map Grid.toRows)
private def box27758_7_gram2_run0 : Option (Grid 12) := box27758_7_gram2_run0Rows.map Grid.ofRows
private theorem box27758_7_gram2_run0_eq : (box27758_7_gram1_left.bind (run row27758Orientation.signs 8 0x95409053954076946194905350919741)) = box27758_7_gram2_run0 := by decide +kernel

private theorem box27758_7_gram2_run : box27758_7_gram1_left.bind (run row27758Orientation.signs 8 0x95409053954076946194905350919741) = box27758_7_gram2_run0 :=
  box27758_7_gram2_run0_eq

private def box27758_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram2_run0 0 0 4 6 (-161441581636485) false).map Grid.toRows)
private def box27758_7_gram2_left : Option (Grid 12) := box27758_7_gram2_leftRows.map Grid.ofRows
private theorem box27758_7_gram2_left_eq : splitChild? row27758Orientation.signs box27758_7_gram2_run0 0 0 4 6 (-161441581636485) false = box27758_7_gram2_left := by decide +kernel

private def box27758_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram2_run0 0 0 4 6 (-161441581636485) true).map Grid.toRows)
private def box27758_7_gram2_right : Option (Grid 12) := box27758_7_gram2_rightRows.map Grid.ofRows
private theorem box27758_7_gram2_right_eq : splitChild? row27758Orientation.signs box27758_7_gram2_run0 0 0 4 6 (-161441581636485) true = box27758_7_gram2_right := by decide +kernel

private def box27758_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram2_left.bind (run row27758Orientation.signs 9 0x506360727091916576946594976461546540))).map Grid.toRows)
private def box27758_7_gram3_run0 : Option (Grid 12) := box27758_7_gram3_run0Rows.map Grid.ofRows
private theorem box27758_7_gram3_run0_eq : (box27758_7_gram2_left.bind (run row27758Orientation.signs 9 0x506360727091916576946594976461546540)) = box27758_7_gram3_run0 := by decide +kernel

private theorem box27758_7_gram3_run : box27758_7_gram2_left.bind (run row27758Orientation.signs 9 0x506360727091916576946594976461546540) = box27758_7_gram3_run0 :=
  box27758_7_gram3_run0_eq

def box27758_7_gram3 : Tree 12 := .close 9 0x506360727091916576946594976461546540
private theorem box27758_7_gram3_checked : box27758_7_gram3.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box27758_7_gram3_run (by decide +kernel)

private def box27758_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram2_right.bind (run row27758Orientation.signs 32 0x40966094607270919071917071949174976470549053706295407620769460727062509197417694719460949174976490535091974176207194917497647054607270627590762097647054607275907620705470627591769460949764))).map Grid.toRows)
private def box27758_7_gram4_run0 : Option (Grid 12) := box27758_7_gram4_run0Rows.map Grid.ofRows
private theorem box27758_7_gram4_run0_eq : (box27758_7_gram2_right.bind (run row27758Orientation.signs 32 0x40966094607270919071917071949174976470549053706295407620769460727062509197417694719460949174976490535091974176207194917497647054607270627590762097647054607275907620705470627591769460949764)) = box27758_7_gram4_run0 := by decide +kernel

private def box27758_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram4_run0.bind (run row27758Orientation.signs 15 0x409660946072709190719170719491749764705490537062954076207694))).map Grid.toRows)
private def box27758_7_gram4_run32 : Option (Grid 12) := box27758_7_gram4_run32Rows.map Grid.ofRows
private theorem box27758_7_gram4_run32_eq : (box27758_7_gram4_run0.bind (run row27758Orientation.signs 15 0x409660946072709190719170719491749764705490537062954076207694)) = box27758_7_gram4_run32 := by decide +kernel

private theorem box27758_7_gram4_run : box27758_7_gram2_right.bind (run row27758Orientation.signs 47 0x40966094607270919071917071949174976470549053706295407620769460727062509197417694719460949174976490535091974176207194917497647054607270627590762097647054607275907620705470627591769460949764) = box27758_7_gram4_run32 :=
  run_from_eq row27758Orientation.signs 32 15 0x40966094607270919071917071949174976470549053706295407620769460727062509197417694719460949174976490535091974176207194917497647054607270627590762097647054607275907620705470627591769460949764 box27758_7_gram4_run0_eq (box27758_7_gram4_run32_eq)

def box27758_7_gram4 : Tree 12 := .close 47 0x40966094607270919071917071949174976470549053706295407620769460727062509197417694719460949174976490535091974176207194917497647054607270627590762097647054607275907620705470627591769460949764
private theorem box27758_7_gram4_checked : box27758_7_gram4.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box27758_7_gram4_run (by decide +kernel)

def box27758_7_gram2 : Tree 12 := .split 8 0x95409053954076946194905350919741 4 6 (-161441581636485) box27758_7_gram3 box27758_7_gram4
private theorem box27758_7_gram2_checked : box27758_7_gram2.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box27758_7_gram2_run box27758_7_gram2_left_eq box27758_7_gram2_right_eq box27758_7_gram3_checked box27758_7_gram4_checked

private theorem box27758_7_gram5_run : box27758_7_gram1_right.bind (run row27758Orientation.signs 0 0x0) = box27758_7_gram1_right :=
  run_from_zero row27758Orientation.signs 0 box27758_7_gram1_right

private def box27758_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram1_right 0 0 4 6 (-161441581636485) false).map Grid.toRows)
private def box27758_7_gram5_left : Option (Grid 12) := box27758_7_gram5_leftRows.map Grid.ofRows
private theorem box27758_7_gram5_left_eq : splitChild? row27758Orientation.signs box27758_7_gram1_right 0 0 4 6 (-161441581636485) false = box27758_7_gram5_left := by decide +kernel

private def box27758_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram1_right 0 0 4 6 (-161441581636485) true).map Grid.toRows)
private def box27758_7_gram5_right : Option (Grid 12) := box27758_7_gram5_rightRows.map Grid.ofRows
private theorem box27758_7_gram5_right_eq : splitChild? row27758Orientation.signs box27758_7_gram1_right 0 0 4 6 (-161441581636485) true = box27758_7_gram5_right := by decide +kernel

private def box27758_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram5_left.bind (run row27758Orientation.signs 5 0x9764a154a46576946594))).map Grid.toRows)
private def box27758_7_gram6_run0 : Option (Grid 12) := box27758_7_gram6_run0Rows.map Grid.ofRows
private theorem box27758_7_gram6_run0_eq : (box27758_7_gram5_left.bind (run row27758Orientation.signs 5 0x9764a154a46576946594)) = box27758_7_gram6_run0 := by decide +kernel

private theorem box27758_7_gram6_run : box27758_7_gram5_left.bind (run row27758Orientation.signs 5 0x9764a154a46576946594) = box27758_7_gram6_run0 :=
  box27758_7_gram6_run0_eq

private def box27758_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram6_run0 0 0 1 9 (167736528519519) false).map Grid.toRows)
private def box27758_7_gram6_left : Option (Grid 12) := box27758_7_gram6_leftRows.map Grid.ofRows
private theorem box27758_7_gram6_left_eq : splitChild? row27758Orientation.signs box27758_7_gram6_run0 0 0 1 9 (167736528519519) false = box27758_7_gram6_left := by decide +kernel

private def box27758_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram6_run0 0 0 1 9 (167736528519519) true).map Grid.toRows)
private def box27758_7_gram6_right : Option (Grid 12) := box27758_7_gram6_rightRows.map Grid.ofRows
private theorem box27758_7_gram6_right_eq : splitChild? row27758Orientation.signs box27758_7_gram6_run0 0 0 1 9 (167736528519519) true = box27758_7_gram6_right := by decide +kernel

private def box27758_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram6_left.bind (run row27758Orientation.signs 14 0x85bab563b6715361a841854163956195b1a465946194a18481939541))).map Grid.toRows)
private def box27758_7_gram7_run0 : Option (Grid 12) := box27758_7_gram7_run0Rows.map Grid.ofRows
private theorem box27758_7_gram7_run0_eq : (box27758_7_gram6_left.bind (run row27758Orientation.signs 14 0x85bab563b6715361a841854163956195b1a465946194a18481939541)) = box27758_7_gram7_run0 := by decide +kernel

private theorem box27758_7_gram7_run : box27758_7_gram6_left.bind (run row27758Orientation.signs 14 0x85bab563b6715361a841854163956195b1a465946194a18481939541) = box27758_7_gram7_run0 :=
  box27758_7_gram7_run0_eq

def box27758_7_gram7 : Tree 12 := .close 14 0x85bab563b6715361a841854163956195b1a465946194a18481939541
private theorem box27758_7_gram7_checked : box27758_7_gram7.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box27758_7_gram7_run (by decide +kernel)

private def box27758_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram6_right.bind (run row27758Orientation.signs 24 0x85bab57485417540b4a8759470625041849097406094706270814081a841874180318490609481938093804343919031))).map Grid.toRows)
private def box27758_7_gram8_run0 : Option (Grid 12) := box27758_7_gram8_run0Rows.map Grid.ofRows
private theorem box27758_7_gram8_run0_eq : (box27758_7_gram6_right.bind (run row27758Orientation.signs 24 0x85bab57485417540b4a8759470625041849097406094706270814081a841874180318490609481938093804343919031)) = box27758_7_gram8_run0 := by decide +kernel

private theorem box27758_7_gram8_run : box27758_7_gram6_right.bind (run row27758Orientation.signs 24 0x85bab57485417540b4a8759470625041849097406094706270814081a841874180318490609481938093804343919031) = box27758_7_gram8_run0 :=
  box27758_7_gram8_run0_eq

def box27758_7_gram8 : Tree 12 := .close 24 0x85bab57485417540b4a8759470625041849097406094706270814081a841874180318490609481938093804343919031
private theorem box27758_7_gram8_checked : box27758_7_gram8.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box27758_7_gram8_run (by decide +kernel)

def box27758_7_gram6 : Tree 12 := .split 5 0x9764a154a46576946594 1 9 (167736528519519) box27758_7_gram7 box27758_7_gram8
private theorem box27758_7_gram6_checked : box27758_7_gram6.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box27758_7_gram6_run box27758_7_gram6_left_eq box27758_7_gram6_right_eq box27758_7_gram7_checked box27758_7_gram8_checked

private theorem box27758_7_gram9_run : box27758_7_gram5_right.bind (run row27758Orientation.signs 0 0x0) = box27758_7_gram5_right :=
  run_from_zero row27758Orientation.signs 0 box27758_7_gram5_right

private def box27758_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram5_right 0 0 1 9 (167736528519519) false).map Grid.toRows)
private def box27758_7_gram9_left : Option (Grid 12) := box27758_7_gram9_leftRows.map Grid.ofRows
private theorem box27758_7_gram9_left_eq : splitChild? row27758Orientation.signs box27758_7_gram5_right 0 0 1 9 (167736528519519) false = box27758_7_gram9_left := by decide +kernel

private def box27758_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram5_right 0 0 1 9 (167736528519519) true).map Grid.toRows)
private def box27758_7_gram9_right : Option (Grid 12) := box27758_7_gram9_rightRows.map Grid.ofRows
private theorem box27758_7_gram9_right_eq : splitChild? row27758Orientation.signs box27758_7_gram5_right 0 0 1 9 (167736528519519) true = box27758_7_gram9_right := by decide +kernel

private def box27758_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram9_left.bind (run row27758Orientation.signs 15 0x403173547381438170818741619460948193804343918091509195419031))).map Grid.toRows)
private def box27758_7_gram10_run0 : Option (Grid 12) := box27758_7_gram10_run0Rows.map Grid.ofRows
private theorem box27758_7_gram10_run0_eq : (box27758_7_gram9_left.bind (run row27758Orientation.signs 15 0x403173547381438170818741619460948193804343918091509195419031)) = box27758_7_gram10_run0 := by decide +kernel

private theorem box27758_7_gram10_run : box27758_7_gram9_left.bind (run row27758Orientation.signs 15 0x403173547381438170818741619460948193804343918091509195419031) = box27758_7_gram10_run0 :=
  box27758_7_gram10_run0_eq

private def box27758_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram10_run0 0 0 4 6 (-138790687257740) false).map Grid.toRows)
private def box27758_7_gram10_left : Option (Grid 12) := box27758_7_gram10_leftRows.map Grid.ofRows
private theorem box27758_7_gram10_left_eq : splitChild? row27758Orientation.signs box27758_7_gram10_run0 0 0 4 6 (-138790687257740) false = box27758_7_gram10_left := by decide +kernel

private def box27758_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram10_run0 0 0 4 6 (-138790687257740) true).map Grid.toRows)
private def box27758_7_gram10_right : Option (Grid 12) := box27758_7_gram10_rightRows.map Grid.ofRows
private theorem box27758_7_gram10_right_eq : splitChild? row27758Orientation.signs box27758_7_gram10_run0 0 0 4 6 (-138790687257740) true = box27758_7_gram10_right := by decide +kernel

private def box27758_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram10_left.bind (run row27758Orientation.signs 32 0x10b7b187b0877196b1a5a165a184b5746174976476218490b48021808710b073b07270814081827180718261871073108073708173107364827380737081213076207310321073648073607270818741327021307620731082b77364715480736072708132707540762087107310321073648073706275908740762073109764a164607270627361764121607620a46565946194609470627641))).map Grid.toRows)
private def box27758_7_gram11_run0 : Option (Grid 12) := box27758_7_gram11_run0Rows.map Grid.ofRows
private theorem box27758_7_gram11_run0_eq : (box27758_7_gram10_left.bind (run row27758Orientation.signs 32 0x10b7b187b0877196b1a5a165a184b5746174976476218490b48021808710b073b07270814081827180718261871073108073708173107364827380737081213076207310321073648073607270818741327021307620731082b77364715480736072708132707540762087107310321073648073706275908740762073109764a164607270627361764121607620a46565946194609470627641)) = box27758_7_gram11_run0 := by decide +kernel

private def box27758_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram11_run0.bind (run row27758Orientation.signs 32 0x10b7b187b0877196b1a5a165a184b5746174976476218490b48021808710b073b07270814081827180718261871073108073708173107364827380737081213076207310321073648073607270818741327021307620731082b7))).map Grid.toRows)
private def box27758_7_gram11_run32 : Option (Grid 12) := box27758_7_gram11_run32Rows.map Grid.ofRows
private theorem box27758_7_gram11_run32_eq : (box27758_7_gram11_run0.bind (run row27758Orientation.signs 32 0x10b7b187b0877196b1a5a165a184b5746174976476218490b48021808710b073b07270814081827180718261871073108073708173107364827380737081213076207310321073648073607270818741327021307620731082b7)) = box27758_7_gram11_run32 := by decide +kernel

private def box27758_7_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram11_run32.bind (run row27758Orientation.signs 13 0x10b7b187b0877196b1a5a165a184b5746174976476218490b480))).map Grid.toRows)
private def box27758_7_gram11_run64 : Option (Grid 12) := box27758_7_gram11_run64Rows.map Grid.ofRows
private theorem box27758_7_gram11_run64_eq : (box27758_7_gram11_run32.bind (run row27758Orientation.signs 13 0x10b7b187b0877196b1a5a165a184b5746174976476218490b480)) = box27758_7_gram11_run64 := by decide +kernel

private theorem box27758_7_gram11_run : box27758_7_gram10_left.bind (run row27758Orientation.signs 77 0x10b7b187b0877196b1a5a165a184b5746174976476218490b48021808710b073b07270814081827180718261871073108073708173107364827380737081213076207310321073648073607270818741327021307620731082b77364715480736072708132707540762087107310321073648073706275908740762073109764a164607270627361764121607620a46565946194609470627641) = box27758_7_gram11_run64 :=
  run_from_eq row27758Orientation.signs 32 45 0x10b7b187b0877196b1a5a165a184b5746174976476218490b48021808710b073b07270814081827180718261871073108073708173107364827380737081213076207310321073648073607270818741327021307620731082b77364715480736072708132707540762087107310321073648073706275908740762073109764a164607270627361764121607620a46565946194609470627641 box27758_7_gram11_run0_eq (run_from_eq row27758Orientation.signs 32 13 0x10b7b187b0877196b1a5a165a184b5746174976476218490b48021808710b073b07270814081827180718261871073108073708173107364827380737081213076207310321073648073607270818741327021307620731082b7 box27758_7_gram11_run32_eq (box27758_7_gram11_run64_eq))

def box27758_7_gram11 : Tree 12 := .close 77 0x10b7b187b0877196b1a5a165a184b5746174976476218490b48021808710b073b07270814081827180718261871073108073708173107364827380737081213076207310321073648073607270818741327021307620731082b77364715480736072708132707540762087107310321073648073706275908740762073109764a164607270627361764121607620a46565946194609470627641
private theorem box27758_7_gram11_checked : box27758_7_gram11.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box27758_7_gram11_run (by decide +kernel)

private theorem box27758_7_gram12_run : box27758_7_gram10_right.bind (run row27758Orientation.signs 0 0x0) = box27758_7_gram10_right :=
  run_from_zero row27758Orientation.signs 0 box27758_7_gram10_right

private def box27758_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram10_right 0 0 1 9 (148233107582290) false).map Grid.toRows)
private def box27758_7_gram12_left : Option (Grid 12) := box27758_7_gram12_leftRows.map Grid.ofRows
private theorem box27758_7_gram12_left_eq : splitChild? row27758Orientation.signs box27758_7_gram10_right 0 0 1 9 (148233107582290) false = box27758_7_gram12_left := by decide +kernel

private def box27758_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram10_right 0 0 1 9 (148233107582290) true).map Grid.toRows)
private def box27758_7_gram12_right : Option (Grid 12) := box27758_7_gram12_rightRows.map Grid.ofRows
private theorem box27758_7_gram12_right_eq : splitChild? row27758Orientation.signs box27758_7_gram10_right 0 0 1 9 (148233107582290) true = box27758_7_gram12_right := by decide +kernel

private def box27758_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram12_left.bind (run row27758Orientation.signs 28 0x9461649061707620607270627081408180718741718087106094849380436072706270818741764180314031619460948193439180919031))).map Grid.toRows)
private def box27758_7_gram13_run0 : Option (Grid 12) := box27758_7_gram13_run0Rows.map Grid.ofRows
private theorem box27758_7_gram13_run0_eq : (box27758_7_gram12_left.bind (run row27758Orientation.signs 28 0x9461649061707620607270627081408180718741718087106094849380436072706270818741764180314031619460948193439180919031)) = box27758_7_gram13_run0 := by decide +kernel

private theorem box27758_7_gram13_run : box27758_7_gram12_left.bind (run row27758Orientation.signs 28 0x9461649061707620607270627081408180718741718087106094849380436072706270818741764180314031619460948193439180919031) = box27758_7_gram13_run0 :=
  box27758_7_gram13_run0_eq

def box27758_7_gram13 : Tree 12 := .close 28 0x9461649061707620607270627081408180718741718087106094849380436072706270818741764180314031619460948193439180919031
private theorem box27758_7_gram13_checked : box27758_7_gram13.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box27758_7_gram13_run (by decide +kernel)

private def box27758_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram12_right.bind (run row27758Orientation.signs 32 0xb082b072b2817081b27182718741218082b7b287b1a5b285a165527461747164b593b193a1824281827187617561a26182615261854176218490b9802180b398b984b184b0838261b48021608230b3986094b984408132618490b48021606094b0838643b0724381708140818741534180318490a1656594619481938043439195419031))).map Grid.toRows)
private def box27758_7_gram14_run0 : Option (Grid 12) := box27758_7_gram14_run0Rows.map Grid.ofRows
private theorem box27758_7_gram14_run0_eq : (box27758_7_gram12_right.bind (run row27758Orientation.signs 32 0xb082b072b2817081b27182718741218082b7b287b1a5b285a165527461747164b593b193a1824281827187617561a26182615261854176218490b9802180b398b984b184b0838261b48021608230b3986094b984408132618490b48021606094b0838643b0724381708140818741534180318490a1656594619481938043439195419031)) = box27758_7_gram14_run0 := by decide +kernel

private def box27758_7_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram14_run0.bind (run row27758Orientation.signs 32 0xb082b072b2817081b27182718741218082b7b287b1a5b285a165527461747164b593b193a1824281827187617561a26182615261854176218490b9802180b398b984b184))).map Grid.toRows)
private def box27758_7_gram14_run32 : Option (Grid 12) := box27758_7_gram14_run32Rows.map Grid.ofRows
private theorem box27758_7_gram14_run32_eq : (box27758_7_gram14_run0.bind (run row27758Orientation.signs 32 0xb082b072b2817081b27182718741218082b7b287b1a5b285a165527461747164b593b193a1824281827187617561a26182615261854176218490b9802180b398b984b184)) = box27758_7_gram14_run32 := by decide +kernel

private def box27758_7_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram14_run32.bind (run row27758Orientation.signs 2 0xb082b072))).map Grid.toRows)
private def box27758_7_gram14_run64 : Option (Grid 12) := box27758_7_gram14_run64Rows.map Grid.ofRows
private theorem box27758_7_gram14_run64_eq : (box27758_7_gram14_run32.bind (run row27758Orientation.signs 2 0xb082b072)) = box27758_7_gram14_run64 := by decide +kernel

private theorem box27758_7_gram14_run : box27758_7_gram12_right.bind (run row27758Orientation.signs 66 0xb082b072b2817081b27182718741218082b7b287b1a5b285a165527461747164b593b193a1824281827187617561a26182615261854176218490b9802180b398b984b184b0838261b48021608230b3986094b984408132618490b48021606094b0838643b0724381708140818741534180318490a1656594619481938043439195419031) = box27758_7_gram14_run64 :=
  run_from_eq row27758Orientation.signs 32 34 0xb082b072b2817081b27182718741218082b7b287b1a5b285a165527461747164b593b193a1824281827187617561a26182615261854176218490b9802180b398b984b184b0838261b48021608230b3986094b984408132618490b48021606094b0838643b0724381708140818741534180318490a1656594619481938043439195419031 box27758_7_gram14_run0_eq (run_from_eq row27758Orientation.signs 32 2 0xb082b072b2817081b27182718741218082b7b287b1a5b285a165527461747164b593b193a1824281827187617561a26182615261854176218490b9802180b398b984b184 box27758_7_gram14_run32_eq (box27758_7_gram14_run64_eq))

def box27758_7_gram14 : Tree 12 := .close 66 0xb082b072b2817081b27182718741218082b7b287b1a5b285a165527461747164b593b193a1824281827187617561a26182615261854176218490b9802180b398b984b184b0838261b48021608230b3986094b984408132618490b48021606094b0838643b0724381708140818741534180318490a1656594619481938043439195419031
private theorem box27758_7_gram14_checked : box27758_7_gram14.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box27758_7_gram14_run (by decide +kernel)

def box27758_7_gram12 : Tree 12 := .split 0 0x0 1 9 (148233107582290) box27758_7_gram13 box27758_7_gram14
private theorem box27758_7_gram12_checked : box27758_7_gram12.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box27758_7_gram12_run box27758_7_gram12_left_eq box27758_7_gram12_right_eq box27758_7_gram13_checked box27758_7_gram14_checked

def box27758_7_gram10 : Tree 12 := .split 15 0x403173547381438170818741619460948193804343918091509195419031 4 6 (-138790687257740) box27758_7_gram11 box27758_7_gram12
private theorem box27758_7_gram10_checked : box27758_7_gram10.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box27758_7_gram10_run box27758_7_gram10_left_eq box27758_7_gram10_right_eq box27758_7_gram11_checked box27758_7_gram12_checked

private def box27758_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram9_right.bind (run row27758Orientation.signs 16 0xb07270418490b398b98440818490738040818031849081938093804343919031))).map Grid.toRows)
private def box27758_7_gram15_run0 : Option (Grid 12) := box27758_7_gram15_run0Rows.map Grid.ofRows
private theorem box27758_7_gram15_run0_eq : (box27758_7_gram9_right.bind (run row27758Orientation.signs 16 0xb07270418490b398b98440818490738040818031849081938093804343919031)) = box27758_7_gram15_run0 := by decide +kernel

private theorem box27758_7_gram15_run : box27758_7_gram9_right.bind (run row27758Orientation.signs 16 0xb07270418490b398b98440818490738040818031849081938093804343919031) = box27758_7_gram15_run0 :=
  box27758_7_gram15_run0_eq

private def box27758_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram15_run0 0 0 4 6 (-138790687257740) false).map Grid.toRows)
private def box27758_7_gram15_left : Option (Grid 12) := box27758_7_gram15_leftRows.map Grid.ofRows
private theorem box27758_7_gram15_left_eq : splitChild? row27758Orientation.signs box27758_7_gram15_run0 0 0 4 6 (-138790687257740) false = box27758_7_gram15_left := by decide +kernel

private def box27758_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram15_run0 0 0 4 6 (-138790687257740) true).map Grid.toRows)
private def box27758_7_gram15_right : Option (Grid 12) := box27758_7_gram15_rightRows.map Grid.ofRows
private theorem box27758_7_gram15_right_eq : splitChild? row27758Orientation.signs box27758_7_gram15_run0 0 0 4 6 (-138790687257740) true = box27758_7_gram15_right := by decide +kernel

private def box27758_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram15_left.bind (run row27758Orientation.signs 9 0x82b787403210706221606120769461946094))).map Grid.toRows)
private def box27758_7_gram16_run0 : Option (Grid 12) := box27758_7_gram16_run0Rows.map Grid.ofRows
private theorem box27758_7_gram16_run0_eq : (box27758_7_gram15_left.bind (run row27758Orientation.signs 9 0x82b787403210706221606120769461946094)) = box27758_7_gram16_run0 := by decide +kernel

private theorem box27758_7_gram16_run : box27758_7_gram15_left.bind (run row27758Orientation.signs 9 0x82b787403210706221606120769461946094) = box27758_7_gram16_run0 :=
  box27758_7_gram16_run0_eq

private def box27758_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram16_run0 0 0 1 9 (187239949456747) false).map Grid.toRows)
private def box27758_7_gram16_left : Option (Grid 12) := box27758_7_gram16_leftRows.map Grid.ofRows
private theorem box27758_7_gram16_left_eq : splitChild? row27758Orientation.signs box27758_7_gram16_run0 0 0 1 9 (187239949456747) false = box27758_7_gram16_left := by decide +kernel

private def box27758_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram16_run0 0 0 1 9 (187239949456747) true).map Grid.toRows)
private def box27758_7_gram16_right : Option (Grid 12) := box27758_7_gram16_rightRows.map Grid.ofRows
private theorem box27758_7_gram16_right_eq : splitChild? row27758Orientation.signs box27758_7_gram16_run0 0 0 1 9 (187239949456747) true = box27758_7_gram16_right := by decide +kernel

private def box27758_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram16_left.bind (run row27758Orientation.signs 22 0x85bab563b671a841764185415341849061206094b184a1844381b1a5a465a165659481938093439195419031))).map Grid.toRows)
private def box27758_7_gram17_run0 : Option (Grid 12) := box27758_7_gram17_run0Rows.map Grid.ofRows
private theorem box27758_7_gram17_run0_eq : (box27758_7_gram16_left.bind (run row27758Orientation.signs 22 0x85bab563b671a841764185415341849061206094b184a1844381b1a5a465a165659481938093439195419031)) = box27758_7_gram17_run0 := by decide +kernel

private theorem box27758_7_gram17_run : box27758_7_gram16_left.bind (run row27758Orientation.signs 22 0x85bab563b671a841764185415341849061206094b184a1844381b1a5a465a165659481938093439195419031) = box27758_7_gram17_run0 :=
  box27758_7_gram17_run0_eq

def box27758_7_gram17 : Tree 12 := .close 22 0x85bab563b671a841764185415341849061206094b184a1844381b1a5a465a165659481938093439195419031
private theorem box27758_7_gram17_checked : box27758_7_gram17.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box27758_7_gram17_run (by decide +kernel)

private def box27758_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram16_right.bind (run row27758Orientation.signs 32 0x20b882b7b297b097b095b2855084b574b274527497649264b983b483b0839253b372b2814281876175617361826152613261823176214280218082305210321085bab398b1a5b984a184b5637062b6718261a451a84185415341704150418490b480b140213061203210b3986094b984a1847354b08386435043b072438170814081326187415341803184904390b48021808230b1a5a465a165659461948193809395419031))).map Grid.toRows)
private def box27758_7_gram18_run0 : Option (Grid 12) := box27758_7_gram18_run0Rows.map Grid.ofRows
private theorem box27758_7_gram18_run0_eq : (box27758_7_gram16_right.bind (run row27758Orientation.signs 32 0x20b882b7b297b097b095b2855084b574b274527497649264b983b483b0839253b372b2814281876175617361826152613261823176214280218082305210321085bab398b1a5b984a184b5637062b6718261a451a84185415341704150418490b480b140213061203210b3986094b984a1847354b08386435043b072438170814081326187415341803184904390b48021808230b1a5a465a165659461948193809395419031)) = box27758_7_gram18_run0 := by decide +kernel

private def box27758_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram18_run0.bind (run row27758Orientation.signs 32 0x20b882b7b297b097b095b2855084b574b274527497649264b983b483b0839253b372b2814281876175617361826152613261823176214280218082305210321085bab398b1a5b984a184b5637062b6718261a451a84185415341704150418490b480b1402130))).map Grid.toRows)
private def box27758_7_gram18_run32 : Option (Grid 12) := box27758_7_gram18_run32Rows.map Grid.ofRows
private theorem box27758_7_gram18_run32_eq : (box27758_7_gram18_run0.bind (run row27758Orientation.signs 32 0x20b882b7b297b097b095b2855084b574b274527497649264b983b483b0839253b372b2814281876175617361826152613261823176214280218082305210321085bab398b1a5b984a184b5637062b6718261a451a84185415341704150418490b480b1402130)) = box27758_7_gram18_run32 := by decide +kernel

private def box27758_7_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram18_run32.bind (run row27758Orientation.signs 19 0x20b882b7b297b097b095b2855084b574b274527497649264b983b483b0839253b372b2814281))).map Grid.toRows)
private def box27758_7_gram18_run64 : Option (Grid 12) := box27758_7_gram18_run64Rows.map Grid.ofRows
private theorem box27758_7_gram18_run64_eq : (box27758_7_gram18_run32.bind (run row27758Orientation.signs 19 0x20b882b7b297b097b095b2855084b574b274527497649264b983b483b0839253b372b2814281)) = box27758_7_gram18_run64 := by decide +kernel

private theorem box27758_7_gram18_run : box27758_7_gram16_right.bind (run row27758Orientation.signs 83 0x20b882b7b297b097b095b2855084b574b274527497649264b983b483b0839253b372b2814281876175617361826152613261823176214280218082305210321085bab398b1a5b984a184b5637062b6718261a451a84185415341704150418490b480b140213061203210b3986094b984a1847354b08386435043b072438170814081326187415341803184904390b48021808230b1a5a465a165659461948193809395419031) = box27758_7_gram18_run64 :=
  run_from_eq row27758Orientation.signs 32 51 0x20b882b7b297b097b095b2855084b574b274527497649264b983b483b0839253b372b2814281876175617361826152613261823176214280218082305210321085bab398b1a5b984a184b5637062b6718261a451a84185415341704150418490b480b140213061203210b3986094b984a1847354b08386435043b072438170814081326187415341803184904390b48021808230b1a5a465a165659461948193809395419031 box27758_7_gram18_run0_eq (run_from_eq row27758Orientation.signs 32 19 0x20b882b7b297b097b095b2855084b574b274527497649264b983b483b0839253b372b2814281876175617361826152613261823176214280218082305210321085bab398b1a5b984a184b5637062b6718261a451a84185415341704150418490b480b1402130 box27758_7_gram18_run32_eq (box27758_7_gram18_run64_eq))

def box27758_7_gram18 : Tree 12 := .close 83 0x20b882b7b297b097b095b2855084b574b274527497649264b983b483b0839253b372b2814281876175617361826152613261823176214280218082305210321085bab398b1a5b984a184b5637062b6718261a451a84185415341704150418490b480b140213061203210b3986094b984a1847354b08386435043b072438170814081326187415341803184904390b48021808230b1a5a465a165659461948193809395419031
private theorem box27758_7_gram18_checked : box27758_7_gram18.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box27758_7_gram18_run (by decide +kernel)

def box27758_7_gram16 : Tree 12 := .split 9 0x82b787403210706221606120769461946094 1 9 (187239949456747) box27758_7_gram17 box27758_7_gram18
private theorem box27758_7_gram16_checked : box27758_7_gram16.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box27758_7_gram16_run box27758_7_gram16_left_eq box27758_7_gram16_right_eq box27758_7_gram17_checked box27758_7_gram18_checked

private theorem box27758_7_gram19_run : box27758_7_gram15_right.bind (run row27758Orientation.signs 0 0x0) = box27758_7_gram15_right :=
  run_from_zero row27758Orientation.signs 0 box27758_7_gram15_right

private def box27758_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram15_right 0 0 1 9 (187239949456747) false).map Grid.toRows)
private def box27758_7_gram19_left : Option (Grid 12) := box27758_7_gram19_leftRows.map Grid.ofRows
private theorem box27758_7_gram19_left_eq : splitChild? row27758Orientation.signs box27758_7_gram15_right 0 0 1 9 (187239949456747) false = box27758_7_gram19_left := by decide +kernel

private def box27758_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram15_right 0 0 1 9 (187239949456747) true).map Grid.toRows)
private def box27758_7_gram19_right : Option (Grid 12) := box27758_7_gram19_rightRows.map Grid.ofRows
private theorem box27758_7_gram19_right_eq : splitChild? row27758Orientation.signs box27758_7_gram15_right 0 0 1 9 (187239949456747) true = box27758_7_gram19_right := by decide +kernel

private def box27758_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram19_left.bind (run row27758Orientation.signs 32 0x85bab593a821b9808271a26182612180a165b984654343818261854153418490b4802160864082306094b083b072438170814081326187418031216061946094819395419031))).map Grid.toRows)
private def box27758_7_gram20_run0 : Option (Grid 12) := box27758_7_gram20_run0Rows.map Grid.ofRows
private theorem box27758_7_gram20_run0_eq : (box27758_7_gram19_left.bind (run row27758Orientation.signs 32 0x85bab593a821b9808271a26182612180a165b984654343818261854153418490b4802160864082306094b083b072438170814081326187418031216061946094819395419031)) = box27758_7_gram20_run0 := by decide +kernel

private def box27758_7_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram20_run0.bind (run row27758Orientation.signs 3 0x85bab593a821))).map Grid.toRows)
private def box27758_7_gram20_run32 : Option (Grid 12) := box27758_7_gram20_run32Rows.map Grid.ofRows
private theorem box27758_7_gram20_run32_eq : (box27758_7_gram20_run0.bind (run row27758Orientation.signs 3 0x85bab593a821)) = box27758_7_gram20_run32 := by decide +kernel

private theorem box27758_7_gram20_run : box27758_7_gram19_left.bind (run row27758Orientation.signs 35 0x85bab593a821b9808271a26182612180a165b984654343818261854153418490b4802160864082306094b083b072438170814081326187418031216061946094819395419031) = box27758_7_gram20_run32 :=
  run_from_eq row27758Orientation.signs 32 3 0x85bab593a821b9808271a26182612180a165b984654343818261854153418490b4802160864082306094b083b072438170814081326187418031216061946094819395419031 box27758_7_gram20_run0_eq (box27758_7_gram20_run32_eq)

def box27758_7_gram20 : Tree 12 := .close 35 0x85bab593a821b9808271a26182612180a165b984654343818261854153418490b4802160864082306094b083b072438170814081326187418031216061946094819395419031
private theorem box27758_7_gram20_checked : box27758_7_gram20.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram19_left = true :=
  Tree.checkToFrom_close_eq box27758_7_gram20_run (by decide +kernel)

private def box27758_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram19_right.bind (run row27758Orientation.signs 32 0x418585bab593a821b980218082303210b083a2618261218082303210b3988261b980823021303210b083326121303210b398b98432615341b48086402140b083b07243818541704184904260609440818031a16565946194819395419031))).map Grid.toRows)
private def box27758_7_gram21_run0 : Option (Grid 12) := box27758_7_gram21_run0Rows.map Grid.ofRows
private theorem box27758_7_gram21_run0_eq : (box27758_7_gram19_right.bind (run row27758Orientation.signs 32 0x418585bab593a821b980218082303210b083a2618261218082303210b3988261b980823021303210b083326121303210b398b98432615341b48086402140b083b07243818541704184904260609440818031a16565946194819395419031)) = box27758_7_gram21_run0 := by decide +kernel

private def box27758_7_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram21_run0.bind (run row27758Orientation.signs 15 0x418585bab593a821b980218082303210b083a2618261218082303210b398))).map Grid.toRows)
private def box27758_7_gram21_run32 : Option (Grid 12) := box27758_7_gram21_run32Rows.map Grid.ofRows
private theorem box27758_7_gram21_run32_eq : (box27758_7_gram21_run0.bind (run row27758Orientation.signs 15 0x418585bab593a821b980218082303210b083a2618261218082303210b398)) = box27758_7_gram21_run32 := by decide +kernel

private theorem box27758_7_gram21_run : box27758_7_gram19_right.bind (run row27758Orientation.signs 47 0x418585bab593a821b980218082303210b083a2618261218082303210b3988261b980823021303210b083326121303210b398b98432615341b48086402140b083b07243818541704184904260609440818031a16565946194819395419031) = box27758_7_gram21_run32 :=
  run_from_eq row27758Orientation.signs 32 15 0x418585bab593a821b980218082303210b083a2618261218082303210b3988261b980823021303210b083326121303210b398b98432615341b48086402140b083b07243818541704184904260609440818031a16565946194819395419031 box27758_7_gram21_run0_eq (box27758_7_gram21_run32_eq)

def box27758_7_gram21 : Tree 12 := .close 47 0x418585bab593a821b980218082303210b083a2618261218082303210b3988261b980823021303210b083326121303210b398b98432615341b48086402140b083b07243818541704184904260609440818031a16565946194819395419031
private theorem box27758_7_gram21_checked : box27758_7_gram21.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram19_right = true :=
  Tree.checkToFrom_close_eq box27758_7_gram21_run (by decide +kernel)

def box27758_7_gram19 : Tree 12 := .split 0 0x0 1 9 (187239949456747) box27758_7_gram20 box27758_7_gram21
private theorem box27758_7_gram19_checked : box27758_7_gram19.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box27758_7_gram19_run box27758_7_gram19_left_eq box27758_7_gram19_right_eq box27758_7_gram20_checked box27758_7_gram21_checked

def box27758_7_gram15 : Tree 12 := .split 16 0xb07270418490b398b98440818490738040818031849081938093804343919031 4 6 (-138790687257740) box27758_7_gram16 box27758_7_gram19
private theorem box27758_7_gram15_checked : box27758_7_gram15.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box27758_7_gram15_run box27758_7_gram15_left_eq box27758_7_gram15_right_eq box27758_7_gram16_checked box27758_7_gram19_checked

def box27758_7_gram9 : Tree 12 := .split 0 0x0 1 9 (167736528519519) box27758_7_gram10 box27758_7_gram15
private theorem box27758_7_gram9_checked : box27758_7_gram9.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box27758_7_gram9_run box27758_7_gram9_left_eq box27758_7_gram9_right_eq box27758_7_gram10_checked box27758_7_gram15_checked

def box27758_7_gram5 : Tree 12 := .split 0 0x0 4 6 (-161441581636485) box27758_7_gram6 box27758_7_gram9
private theorem box27758_7_gram5_checked : box27758_7_gram5.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box27758_7_gram5_run box27758_7_gram5_left_eq box27758_7_gram5_right_eq box27758_7_gram6_checked box27758_7_gram9_checked

def box27758_7_gram1 : Tree 12 := .split 0 0x0 1 9 (128729686645062) box27758_7_gram2 box27758_7_gram5
theorem box27758_7_gram1_checked : box27758_7_gram1.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27758_7_gram1_run box27758_7_gram1_left_eq box27758_7_gram1_right_eq box27758_7_gram2_checked box27758_7_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
