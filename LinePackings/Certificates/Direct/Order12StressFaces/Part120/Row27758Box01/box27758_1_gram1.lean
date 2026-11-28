module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box01.Bounds

/-! # Gram checks for row 27758 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_1_gram1_run : box27758_1_gram0_left.bind (run row27758Orientation.signs 0 0x0) = box27758_1_gram0_left :=
  run_from_zero row27758Orientation.signs 0 box27758_1_gram0_left

private def box27758_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram0_left 0 0 1 9 (124929373640300) false).map Grid.toRows)
private def box27758_1_gram1_left : Option (Grid 12) := box27758_1_gram1_leftRows.map Grid.ofRows
private theorem box27758_1_gram1_left_eq : splitChild? row27758Orientation.signs box27758_1_gram0_left 0 0 1 9 (124929373640300) false = box27758_1_gram1_left := by decide +kernel

private def box27758_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram0_left 0 0 1 9 (124929373640300) true).map Grid.toRows)
private def box27758_1_gram1_right : Option (Grid 12) := box27758_1_gram1_rightRows.map Grid.ofRows
private theorem box27758_1_gram1_right_eq : splitChild? row27758Orientation.signs box27758_1_gram0_left 0 0 1 9 (124929373640300) true = box27758_1_gram1_right := by decide +kernel

private def box27758_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram1_left.bind (run row27758Orientation.signs 18 0x762076947094971060947054905370629540609475848593905395407694905350919741))).map Grid.toRows)
private def box27758_1_gram2_run0 : Option (Grid 12) := box27758_1_gram2_run0Rows.map Grid.ofRows
private theorem box27758_1_gram2_run0_eq : (box27758_1_gram1_left.bind (run row27758Orientation.signs 18 0x762076947094971060947054905370629540609475848593905395407694905350919741)) = box27758_1_gram2_run0 := by decide +kernel

private theorem box27758_1_gram2_run : box27758_1_gram1_left.bind (run row27758Orientation.signs 18 0x762076947094971060947054905370629540609475848593905395407694905350919741) = box27758_1_gram2_run0 :=
  box27758_1_gram2_run0_eq

def box27758_1_gram2 : Tree 12 := .close 18 0x762076947094971060947054905370629540609475848593905395407694905350919741
private theorem box27758_1_gram2_checked : box27758_1_gram2.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box27758_1_gram2_run (by decide +kernel)

private theorem box27758_1_gram3_run : box27758_1_gram1_right.bind (run row27758Orientation.signs 0 0x0) = box27758_1_gram1_right :=
  run_from_zero row27758Orientation.signs 0 box27758_1_gram1_right

private def box27758_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram1_right 0 0 4 6 (-158265958901298) false).map Grid.toRows)
private def box27758_1_gram3_left : Option (Grid 12) := box27758_1_gram3_leftRows.map Grid.ofRows
private theorem box27758_1_gram3_left_eq : splitChild? row27758Orientation.signs box27758_1_gram1_right 0 0 4 6 (-158265958901298) false = box27758_1_gram3_left := by decide +kernel

private def box27758_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram1_right 0 0 4 6 (-158265958901298) true).map Grid.toRows)
private def box27758_1_gram3_right : Option (Grid 12) := box27758_1_gram3_rightRows.map Grid.ofRows
private theorem box27758_1_gram3_right_eq : splitChild? row27758Orientation.signs box27758_1_gram1_right 0 0 4 6 (-158265958901298) true = box27758_1_gram3_right := by decide +kernel

private def box27758_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram3_left.bind (run row27758Orientation.signs 5 0xb1a5a165769465946194))).map Grid.toRows)
private def box27758_1_gram4_run0 : Option (Grid 12) := box27758_1_gram4_run0Rows.map Grid.ofRows
private theorem box27758_1_gram4_run0_eq : (box27758_1_gram3_left.bind (run row27758Orientation.signs 5 0xb1a5a165769465946194)) = box27758_1_gram4_run0 := by decide +kernel

private theorem box27758_1_gram4_run : box27758_1_gram3_left.bind (run row27758Orientation.signs 5 0xb1a5a165769465946194) = box27758_1_gram4_run0 :=
  box27758_1_gram4_run0_eq

private def box27758_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram4_run0 0 0 1 9 (164728064296339) false).map Grid.toRows)
private def box27758_1_gram4_left : Option (Grid 12) := box27758_1_gram4_leftRows.map Grid.ofRows
private theorem box27758_1_gram4_left_eq : splitChild? row27758Orientation.signs box27758_1_gram4_run0 0 0 1 9 (164728064296339) false = box27758_1_gram4_left := by decide +kernel

private def box27758_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram4_run0 0 0 1 9 (164728064296339) true).map Grid.toRows)
private def box27758_1_gram4_right : Option (Grid 12) := box27758_1_gram4_rightRows.map Grid.ofRows
private theorem box27758_1_gram4_right_eq : splitChild? row27758Orientation.signs box27758_1_gram4_run0 0 0 1 9 (164728064296339) true = box27758_1_gram4_right := by decide +kernel

private def box27758_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram4_left.bind (run row27758Orientation.signs 13 0x85bab563b6715361a84185416395a46565946194b18481939541))).map Grid.toRows)
private def box27758_1_gram5_run0 : Option (Grid 12) := box27758_1_gram5_run0Rows.map Grid.ofRows
private theorem box27758_1_gram5_run0_eq : (box27758_1_gram4_left.bind (run row27758Orientation.signs 13 0x85bab563b6715361a84185416395a46565946194b18481939541)) = box27758_1_gram5_run0 := by decide +kernel

private theorem box27758_1_gram5_run : box27758_1_gram4_left.bind (run row27758Orientation.signs 13 0x85bab563b6715361a84185416395a46565946194b18481939541) = box27758_1_gram5_run0 :=
  box27758_1_gram5_run0_eq

def box27758_1_gram5 : Tree 12 := .close 13 0x85bab563b6715361a84185416395a46565946194b18481939541
private theorem box27758_1_gram5_checked : box27758_1_gram5.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box27758_1_gram5_run (by decide +kernel)

private def box27758_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram4_right.bind (run row27758Orientation.signs 25 0x85bab563b671536185416120b1a5b1a46094a184b5634081a84180318490a465a16565946194819380938043439195419031))).map Grid.toRows)
private def box27758_1_gram6_run0 : Option (Grid 12) := box27758_1_gram6_run0Rows.map Grid.ofRows
private theorem box27758_1_gram6_run0_eq : (box27758_1_gram4_right.bind (run row27758Orientation.signs 25 0x85bab563b671536185416120b1a5b1a46094a184b5634081a84180318490a465a16565946194819380938043439195419031)) = box27758_1_gram6_run0 := by decide +kernel

private theorem box27758_1_gram6_run : box27758_1_gram4_right.bind (run row27758Orientation.signs 25 0x85bab563b671536185416120b1a5b1a46094a184b5634081a84180318490a465a16565946194819380938043439195419031) = box27758_1_gram6_run0 :=
  box27758_1_gram6_run0_eq

def box27758_1_gram6 : Tree 12 := .close 25 0x85bab563b671536185416120b1a5b1a46094a184b5634081a84180318490a465a16565946194819380938043439195419031
private theorem box27758_1_gram6_checked : box27758_1_gram6.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box27758_1_gram6_run (by decide +kernel)

def box27758_1_gram4 : Tree 12 := .split 5 0xb1a5a165769465946194 1 9 (164728064296339) box27758_1_gram5 box27758_1_gram6
private theorem box27758_1_gram4_checked : box27758_1_gram4.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box27758_1_gram4_run box27758_1_gram4_left_eq box27758_1_gram4_right_eq box27758_1_gram5_checked box27758_1_gram6_checked

private theorem box27758_1_gram7_run : box27758_1_gram3_right.bind (run row27758Orientation.signs 0 0x0) = box27758_1_gram3_right :=
  run_from_zero row27758Orientation.signs 0 box27758_1_gram3_right

private def box27758_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram3_right 0 0 1 9 (164728064296339) false).map Grid.toRows)
private def box27758_1_gram7_left : Option (Grid 12) := box27758_1_gram7_leftRows.map Grid.ofRows
private theorem box27758_1_gram7_left_eq : splitChild? row27758Orientation.signs box27758_1_gram3_right 0 0 1 9 (164728064296339) false = box27758_1_gram7_left := by decide +kernel

private def box27758_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram3_right 0 0 1 9 (164728064296339) true).map Grid.toRows)
private def box27758_1_gram7_right : Option (Grid 12) := box27758_1_gram7_rightRows.map Grid.ofRows
private theorem box27758_1_gram7_right_eq : splitChild? row27758Orientation.signs box27758_1_gram3_right 0 0 1 9 (164728064296339) true = box27758_1_gram7_right := by decide +kernel

private def box27758_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram7_left.bind (run row27758Orientation.signs 10 0x4031438170818741619481938043439180919031))).map Grid.toRows)
private def box27758_1_gram8_run0 : Option (Grid 12) := box27758_1_gram8_run0Rows.map Grid.ofRows
private theorem box27758_1_gram8_run0_eq : (box27758_1_gram7_left.bind (run row27758Orientation.signs 10 0x4031438170818741619481938043439180919031)) = box27758_1_gram8_run0 := by decide +kernel

private theorem box27758_1_gram8_run : box27758_1_gram7_left.bind (run row27758Orientation.signs 10 0x4031438170818741619481938043439180919031) = box27758_1_gram8_run0 :=
  box27758_1_gram8_run0_eq

private def box27758_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram8_run0 0 0 4 6 (-135135560875758) false).map Grid.toRows)
private def box27758_1_gram8_left : Option (Grid 12) := box27758_1_gram8_leftRows.map Grid.ofRows
private theorem box27758_1_gram8_left_eq : splitChild? row27758Orientation.signs box27758_1_gram8_run0 0 0 4 6 (-135135560875758) false = box27758_1_gram8_left := by decide +kernel

private def box27758_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram8_run0 0 0 4 6 (-135135560875758) true).map Grid.toRows)
private def box27758_1_gram8_right : Option (Grid 12) := box27758_1_gram8_rightRows.map Grid.ofRows
private theorem box27758_1_gram8_right_eq : splitChild? row27758Orientation.signs box27758_1_gram8_run0 0 0 4 6 (-135135560875758) true = box27758_1_gram8_right := by decide +kernel

private def box27758_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram8_left.bind (run row27758Orientation.signs 9 0x761060727062764176206194609460727641))).map Grid.toRows)
private def box27758_1_gram9_run0 : Option (Grid 12) := box27758_1_gram9_run0Rows.map Grid.ofRows
private theorem box27758_1_gram9_run0_eq : (box27758_1_gram8_left.bind (run row27758Orientation.signs 9 0x761060727062764176206194609460727641)) = box27758_1_gram9_run0 := by decide +kernel

private theorem box27758_1_gram9_run : box27758_1_gram8_left.bind (run row27758Orientation.signs 9 0x761060727062764176206194609460727641) = box27758_1_gram9_run0 :=
  box27758_1_gram9_run0_eq

def box27758_1_gram9 : Tree 12 := .close 9 0x761060727062764176206194609460727641
private theorem box27758_1_gram9_checked : box27758_1_gram9.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box27758_1_gram9_run (by decide +kernel)

private theorem box27758_1_gram10_run : box27758_1_gram8_right.bind (run row27758Orientation.signs 0 0x0) = box27758_1_gram8_right :=
  run_from_zero row27758Orientation.signs 0 box27758_1_gram8_right

private def box27758_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram8_right 0 0 1 9 (144828718968319) false).map Grid.toRows)
private def box27758_1_gram10_left : Option (Grid 12) := box27758_1_gram10_leftRows.map Grid.ofRows
private theorem box27758_1_gram10_left_eq : splitChild? row27758Orientation.signs box27758_1_gram8_right 0 0 1 9 (144828718968319) false = box27758_1_gram10_left := by decide +kernel

private def box27758_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram8_right 0 0 1 9 (144828718968319) true).map Grid.toRows)
private def box27758_1_gram10_right : Option (Grid 12) := box27758_1_gram10_rightRows.map Grid.ofRows
private theorem box27758_1_gram10_right_eq : splitChild? row27758Orientation.signs box27758_1_gram8_right 0 0 1 9 (144828718968319) true = box27758_1_gram10_right := by decide +kernel

private def box27758_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram10_left.bind (run row27758Orientation.signs 11 0x60946072708187417641403161948193804343919031))).map Grid.toRows)
private def box27758_1_gram11_run0 : Option (Grid 12) := box27758_1_gram11_run0Rows.map Grid.ofRows
private theorem box27758_1_gram11_run0_eq : (box27758_1_gram10_left.bind (run row27758Orientation.signs 11 0x60946072708187417641403161948193804343919031)) = box27758_1_gram11_run0 := by decide +kernel

private theorem box27758_1_gram11_run : box27758_1_gram10_left.bind (run row27758Orientation.signs 11 0x60946072708187417641403161948193804343919031) = box27758_1_gram11_run0 :=
  box27758_1_gram11_run0_eq

def box27758_1_gram11 : Tree 12 := .close 11 0x60946072708187417641403161948193804343919031
private theorem box27758_1_gram11_checked : box27758_1_gram11.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box27758_1_gram11_run (by decide +kernel)

private def box27758_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram10_right.bind (run row27758Orientation.signs 32 0xb172b152b132b2813281b2718271b1802180b39882b7b287b095b28552747164b593b193b18342815081827187618261526150417621b98086402130321085bab398a895b984b58475848271876132618541534176218490b48021606094b083b072438170814081874180318490762065946194609481938043439195419031))).map Grid.toRows)
private def box27758_1_gram12_run0 : Option (Grid 12) := box27758_1_gram12_run0Rows.map Grid.ofRows
private theorem box27758_1_gram12_run0_eq : (box27758_1_gram10_right.bind (run row27758Orientation.signs 32 0xb172b152b132b2813281b2718271b1802180b39882b7b287b095b28552747164b593b193b18342815081827187618261526150417621b98086402130321085bab398a895b984b58475848271876132618541534176218490b48021606094b083b072438170814081874180318490762065946194609481938043439195419031)) = box27758_1_gram12_run0 := by decide +kernel

private def box27758_1_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram12_run0.bind (run row27758Orientation.signs 32 0xb172b152b132b2813281b2718271b1802180b39882b7b287b095b28552747164b593b193b18342815081827187618261526150417621b98086402130321085ba))).map Grid.toRows)
private def box27758_1_gram12_run32 : Option (Grid 12) := box27758_1_gram12_run32Rows.map Grid.ofRows
private theorem box27758_1_gram12_run32_eq : (box27758_1_gram12_run0.bind (run row27758Orientation.signs 32 0xb172b152b132b2813281b2718271b1802180b39882b7b287b095b28552747164b593b193b18342815081827187618261526150417621b98086402130321085ba)) = box27758_1_gram12_run32 := by decide +kernel

private theorem box27758_1_gram12_run : box27758_1_gram10_right.bind (run row27758Orientation.signs 64 0xb172b152b132b2813281b2718271b1802180b39882b7b287b095b28552747164b593b193b18342815081827187618261526150417621b98086402130321085bab398a895b984b58475848271876132618541534176218490b48021606094b083b072438170814081874180318490762065946194609481938043439195419031) = box27758_1_gram12_run32 :=
  run_from_eq row27758Orientation.signs 32 32 0xb172b152b132b2813281b2718271b1802180b39882b7b287b095b28552747164b593b193b18342815081827187618261526150417621b98086402130321085bab398a895b984b58475848271876132618541534176218490b48021606094b083b072438170814081874180318490762065946194609481938043439195419031 box27758_1_gram12_run0_eq (box27758_1_gram12_run32_eq)

def box27758_1_gram12 : Tree 12 := .close 64 0xb172b152b132b2813281b2718271b1802180b39882b7b287b095b28552747164b593b193b18342815081827187618261526150417621b98086402130321085bab398a895b984b58475848271876132618541534176218490b48021606094b083b072438170814081874180318490762065946194609481938043439195419031
private theorem box27758_1_gram12_checked : box27758_1_gram12.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box27758_1_gram12_run (by decide +kernel)

def box27758_1_gram10 : Tree 12 := .split 0 0x0 1 9 (144828718968319) box27758_1_gram11 box27758_1_gram12
private theorem box27758_1_gram10_checked : box27758_1_gram10.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box27758_1_gram10_run box27758_1_gram10_left_eq box27758_1_gram10_right_eq box27758_1_gram11_checked box27758_1_gram12_checked

def box27758_1_gram8 : Tree 12 := .split 10 0x4031438170818741619481938043439180919031 4 6 (-135135560875758) box27758_1_gram9 box27758_1_gram10
private theorem box27758_1_gram8_checked : box27758_1_gram8.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram7_left = true :=
  Tree.checkToFrom_split_eq box27758_1_gram8_run box27758_1_gram8_left_eq box27758_1_gram8_right_eq box27758_1_gram9_checked box27758_1_gram10_checked

private def box27758_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram7_right.bind (run row27758Orientation.signs 15 0xb07285417041408150418490738040818031849081938093804343919031))).map Grid.toRows)
private def box27758_1_gram13_run0 : Option (Grid 12) := box27758_1_gram13_run0Rows.map Grid.ofRows
private theorem box27758_1_gram13_run0_eq : (box27758_1_gram7_right.bind (run row27758Orientation.signs 15 0xb07285417041408150418490738040818031849081938093804343919031)) = box27758_1_gram13_run0 := by decide +kernel

private theorem box27758_1_gram13_run : box27758_1_gram7_right.bind (run row27758Orientation.signs 15 0xb07285417041408150418490738040818031849081938093804343919031) = box27758_1_gram13_run0 :=
  box27758_1_gram13_run0_eq

private def box27758_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram13_run0 0 0 4 6 (-135135560875758) false).map Grid.toRows)
private def box27758_1_gram13_left : Option (Grid 12) := box27758_1_gram13_leftRows.map Grid.ofRows
private theorem box27758_1_gram13_left_eq : splitChild? row27758Orientation.signs box27758_1_gram13_run0 0 0 4 6 (-135135560875758) false = box27758_1_gram13_left := by decide +kernel

private def box27758_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram13_run0 0 0 4 6 (-135135560875758) true).map Grid.toRows)
private def box27758_1_gram13_right : Option (Grid 12) := box27758_1_gram13_rightRows.map Grid.ofRows
private theorem box27758_1_gram13_right_eq : splitChild? row27758Orientation.signs box27758_1_gram13_run0 0 0 4 6 (-135135560875758) true = box27758_1_gram13_right := by decide +kernel

private def box27758_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram13_left.bind (run row27758Orientation.signs 23 0x418585bab574a841b4807540b073a4617361762175909740213032107062326121606120a1657694659461946094))).map Grid.toRows)
private def box27758_1_gram14_run0 : Option (Grid 12) := box27758_1_gram14_run0Rows.map Grid.ofRows
private theorem box27758_1_gram14_run0_eq : (box27758_1_gram13_left.bind (run row27758Orientation.signs 23 0x418585bab574a841b4807540b073a4617361762175909740213032107062326121606120a1657694659461946094)) = box27758_1_gram14_run0 := by decide +kernel

private theorem box27758_1_gram14_run : box27758_1_gram13_left.bind (run row27758Orientation.signs 23 0x418585bab574a841b4807540b073a4617361762175909740213032107062326121606120a1657694659461946094) = box27758_1_gram14_run0 :=
  box27758_1_gram14_run0_eq

def box27758_1_gram14 : Tree 12 := .close 23 0x418585bab574a841b4807540b073a4617361762175909740213032107062326121606120a1657694659461946094
private theorem box27758_1_gram14_checked : box27758_1_gram14.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box27758_1_gram14_run (by decide +kernel)

private def box27758_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram13_right.bind (run row27758Orientation.signs 1 0xb083))).map Grid.toRows)
private def box27758_1_gram15_run0 : Option (Grid 12) := box27758_1_gram15_run0Rows.map Grid.ofRows
private theorem box27758_1_gram15_run0_eq : (box27758_1_gram13_right.bind (run row27758Orientation.signs 1 0xb083)) = box27758_1_gram15_run0 := by decide +kernel

private theorem box27758_1_gram15_run : box27758_1_gram13_right.bind (run row27758Orientation.signs 1 0xb083) = box27758_1_gram15_run0 :=
  box27758_1_gram15_run0_eq

private def box27758_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram15_run0 0 0 1 9 (184627409624359) false).map Grid.toRows)
private def box27758_1_gram15_left : Option (Grid 12) := box27758_1_gram15_leftRows.map Grid.ofRows
private theorem box27758_1_gram15_left_eq : splitChild? row27758Orientation.signs box27758_1_gram15_run0 0 0 1 9 (184627409624359) false = box27758_1_gram15_left := by decide +kernel

private def box27758_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram15_run0 0 0 1 9 (184627409624359) true).map Grid.toRows)
private def box27758_1_gram15_right : Option (Grid 12) := box27758_1_gram15_rightRows.map Grid.ofRows
private theorem box27758_1_gram15_right_eq : splitChild? row27758Orientation.signs box27758_1_gram15_run0 0 0 1 9 (184627409624359) true = box27758_1_gram15_right := by decide +kernel

private def box27758_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram15_left.bind (run row27758Orientation.signs 32 0xb182b152b5325281b27182715280b180218085bab398b095b184b2745274b593b08350434381428182718761756182615341504176218490b980b480a84021303210b398b984b08386438243b072a062438170814081a4613261874180318490b48042602160a165659461946094819395419031))).map Grid.toRows)
private def box27758_1_gram16_run0 : Option (Grid 12) := box27758_1_gram16_run0Rows.map Grid.ofRows
private theorem box27758_1_gram16_run0_eq : (box27758_1_gram15_left.bind (run row27758Orientation.signs 32 0xb182b152b5325281b27182715280b180218085bab398b095b184b2745274b593b08350434381428182718761756182615341504176218490b980b480a84021303210b398b984b08386438243b072a062438170814081a4613261874180318490b48042602160a165659461946094819395419031)) = box27758_1_gram16_run0 := by decide +kernel

private def box27758_1_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram16_run0.bind (run row27758Orientation.signs 26 0xb182b152b5325281b27182715280b180218085bab398b095b184b2745274b593b083504343814281827187617561826153415041))).map Grid.toRows)
private def box27758_1_gram16_run32 : Option (Grid 12) := box27758_1_gram16_run32Rows.map Grid.ofRows
private theorem box27758_1_gram16_run32_eq : (box27758_1_gram16_run0.bind (run row27758Orientation.signs 26 0xb182b152b5325281b27182715280b180218085bab398b095b184b2745274b593b083504343814281827187617561826153415041)) = box27758_1_gram16_run32 := by decide +kernel

private theorem box27758_1_gram16_run : box27758_1_gram15_left.bind (run row27758Orientation.signs 58 0xb182b152b5325281b27182715280b180218085bab398b095b184b2745274b593b08350434381428182718761756182615341504176218490b980b480a84021303210b398b984b08386438243b072a062438170814081a4613261874180318490b48042602160a165659461946094819395419031) = box27758_1_gram16_run32 :=
  run_from_eq row27758Orientation.signs 32 26 0xb182b152b5325281b27182715280b180218085bab398b095b184b2745274b593b08350434381428182718761756182615341504176218490b980b480a84021303210b398b984b08386438243b072a062438170814081a4613261874180318490b48042602160a165659461946094819395419031 box27758_1_gram16_run0_eq (box27758_1_gram16_run32_eq)

def box27758_1_gram16 : Tree 12 := .close 58 0xb182b152b5325281b27182715280b180218085bab398b095b184b2745274b593b08350434381428182718761756182615341504176218490b980b480a84021303210b398b984b08386438243b072a062438170814081a4613261874180318490b48042602160a165659461946094819395419031
private theorem box27758_1_gram16_checked : box27758_1_gram16.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram15_left = true :=
  Tree.checkToFrom_close_eq box27758_1_gram16_run (by decide +kernel)

private def box27758_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram15_right.bind (run row27758Orientation.signs 19 0x8154845185bab584a84185418490b480a465a1656594619481938093b0838043439195419031))).map Grid.toRows)
private def box27758_1_gram17_run0 : Option (Grid 12) := box27758_1_gram17_run0Rows.map Grid.ofRows
private theorem box27758_1_gram17_run0_eq : (box27758_1_gram15_right.bind (run row27758Orientation.signs 19 0x8154845185bab584a84185418490b480a465a1656594619481938093b0838043439195419031)) = box27758_1_gram17_run0 := by decide +kernel

private theorem box27758_1_gram17_run : box27758_1_gram15_right.bind (run row27758Orientation.signs 19 0x8154845185bab584a84185418490b480a465a1656594619481938093b0838043439195419031) = box27758_1_gram17_run0 :=
  box27758_1_gram17_run0_eq

def box27758_1_gram17 : Tree 12 := .close 19 0x8154845185bab584a84185418490b480a465a1656594619481938093b0838043439195419031
private theorem box27758_1_gram17_checked : box27758_1_gram17.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram15_right = true :=
  Tree.checkToFrom_close_eq box27758_1_gram17_run (by decide +kernel)

def box27758_1_gram15 : Tree 12 := .split 1 0xb083 1 9 (184627409624359) box27758_1_gram16 box27758_1_gram17
private theorem box27758_1_gram15_checked : box27758_1_gram15.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram13_right = true :=
  Tree.checkToFrom_split_eq box27758_1_gram15_run box27758_1_gram15_left_eq box27758_1_gram15_right_eq box27758_1_gram16_checked box27758_1_gram17_checked

def box27758_1_gram13 : Tree 12 := .split 15 0xb07285417041408150418490738040818031849081938093804343919031 4 6 (-135135560875758) box27758_1_gram14 box27758_1_gram15
private theorem box27758_1_gram13_checked : box27758_1_gram13.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram7_right = true :=
  Tree.checkToFrom_split_eq box27758_1_gram13_run box27758_1_gram13_left_eq box27758_1_gram13_right_eq box27758_1_gram14_checked box27758_1_gram15_checked

def box27758_1_gram7 : Tree 12 := .split 0 0x0 1 9 (164728064296339) box27758_1_gram8 box27758_1_gram13
private theorem box27758_1_gram7_checked : box27758_1_gram7.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box27758_1_gram7_run box27758_1_gram7_left_eq box27758_1_gram7_right_eq box27758_1_gram8_checked box27758_1_gram13_checked

def box27758_1_gram3 : Tree 12 := .split 0 0x0 4 6 (-158265958901298) box27758_1_gram4 box27758_1_gram7
private theorem box27758_1_gram3_checked : box27758_1_gram3.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box27758_1_gram3_run box27758_1_gram3_left_eq box27758_1_gram3_right_eq box27758_1_gram4_checked box27758_1_gram7_checked

def box27758_1_gram1 : Tree 12 := .split 0 0x0 1 9 (124929373640300) box27758_1_gram2 box27758_1_gram3
theorem box27758_1_gram1_checked : box27758_1_gram1.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27758_1_gram1_run box27758_1_gram1_left_eq box27758_1_gram1_right_eq box27758_1_gram2_checked box27758_1_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
