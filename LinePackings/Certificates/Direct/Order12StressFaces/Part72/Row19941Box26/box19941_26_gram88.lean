module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.Bounds

/-! # Gram checks for row 19941 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_26_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram70_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3))).map Grid.toRows)
private def box19941_26_gram88_run0 : Option (Grid 12) := box19941_26_gram88_run0Rows.map Grid.ofRows
private theorem box19941_26_gram88_run0_eq : (box19941_26_gram70_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3)) = box19941_26_gram88_run0 := by decide +kernel

private theorem box19941_26_gram88_run : box19941_26_gram70_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3) = box19941_26_gram88_run0 :=
  box19941_26_gram88_run0_eq

private def box19941_26_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram88_run0 0 0 1 11 (61637225061036) false).map Grid.toRows)
private def box19941_26_gram88_left : Option (Grid 12) := box19941_26_gram88_leftRows.map Grid.ofRows
private theorem box19941_26_gram88_left_eq : splitChild? row19941Orientation.signs box19941_26_gram88_run0 0 0 1 11 (61637225061036) false = box19941_26_gram88_left := by decide +kernel

private def box19941_26_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram88_run0 0 0 1 11 (61637225061036) true).map Grid.toRows)
private def box19941_26_gram88_right : Option (Grid 12) := box19941_26_gram88_rightRows.map Grid.ofRows
private theorem box19941_26_gram88_right_eq : splitChild? row19941Orientation.signs box19941_26_gram88_run0 0 0 1 11 (61637225061036) true = box19941_26_gram88_right := by decide +kernel

private def box19941_26_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram88_left.bind (run row19941Orientation.signs 32 0xb651b6406540b630613060b4b652605265326351b25164b061b0b6802130321061b460b486942153b65260526532b6716351b2515341803164b061b02130321081b321536052653243b1b671435184b081b061b06320531080b3b652605254b150b140b1b671b251b051b731b031))).map Grid.toRows)
private def box19941_26_gram89_run0 : Option (Grid 12) := box19941_26_gram89_run0Rows.map Grid.ofRows
private theorem box19941_26_gram89_run0_eq : (box19941_26_gram88_left.bind (run row19941Orientation.signs 32 0xb651b6406540b630613060b4b652605265326351b25164b061b0b6802130321061b460b486942153b65260526532b6716351b2515341803164b061b02130321081b321536052653243b1b671435184b081b061b06320531080b3b652605254b150b140b1b671b251b051b731b031)) = box19941_26_gram89_run0 := by decide +kernel

private def box19941_26_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram89_run0.bind (run row19941Orientation.signs 23 0xb651b6406540b630613060b4b652605265326351b25164b061b0b6802130321061b460b486942153b65260526532))).map Grid.toRows)
private def box19941_26_gram89_run32 : Option (Grid 12) := box19941_26_gram89_run32Rows.map Grid.ofRows
private theorem box19941_26_gram89_run32_eq : (box19941_26_gram89_run0.bind (run row19941Orientation.signs 23 0xb651b6406540b630613060b4b652605265326351b25164b061b0b6802130321061b460b486942153b65260526532)) = box19941_26_gram89_run32 := by decide +kernel

private theorem box19941_26_gram89_run : box19941_26_gram88_left.bind (run row19941Orientation.signs 55 0xb651b6406540b630613060b4b652605265326351b25164b061b0b6802130321061b460b486942153b65260526532b6716351b2515341803164b061b02130321081b321536052653243b1b671435184b081b061b06320531080b3b652605254b150b140b1b671b251b051b731b031) = box19941_26_gram89_run32 :=
  run_from_eq row19941Orientation.signs 32 23 0xb651b6406540b630613060b4b652605265326351b25164b061b0b6802130321061b460b486942153b65260526532b6716351b2515341803164b061b02130321081b321536052653243b1b671435184b081b061b06320531080b3b652605254b150b140b1b671b251b051b731b031 box19941_26_gram89_run0_eq (box19941_26_gram89_run32_eq)

def box19941_26_gram89 : Tree 12 := .close 55 0xb651b6406540b630613060b4b652605265326351b25164b061b0b6802130321061b460b486942153b65260526532b6716351b2515341803164b061b02130321081b321536052653243b1b671435184b081b061b06320531080b3b652605254b150b140b1b671b251b051b731b031
private theorem box19941_26_gram89_checked : box19941_26_gram89.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram88_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram89_run (by decide +kernel)

private def box19941_26_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram88_right.bind (run row19941Orientation.signs 14 0x6532632065716120605250b1b073708181b3b652b671b251b051b731))).map Grid.toRows)
private def box19941_26_gram90_run0 : Option (Grid 12) := box19941_26_gram90_run0Rows.map Grid.ofRows
private theorem box19941_26_gram90_run0_eq : (box19941_26_gram88_right.bind (run row19941Orientation.signs 14 0x6532632065716120605250b1b073708181b3b652b671b251b051b731)) = box19941_26_gram90_run0 := by decide +kernel

private theorem box19941_26_gram90_run : box19941_26_gram88_right.bind (run row19941Orientation.signs 14 0x6532632065716120605250b1b073708181b3b652b671b251b051b731) = box19941_26_gram90_run0 :=
  box19941_26_gram90_run0_eq

private def box19941_26_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram90_run0 0 0 4 11 (39000603088564) false).map Grid.toRows)
private def box19941_26_gram90_left : Option (Grid 12) := box19941_26_gram90_leftRows.map Grid.ofRows
private theorem box19941_26_gram90_left_eq : splitChild? row19941Orientation.signs box19941_26_gram90_run0 0 0 4 11 (39000603088564) false = box19941_26_gram90_left := by decide +kernel

private def box19941_26_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram90_run0 0 0 4 11 (39000603088564) true).map Grid.toRows)
private def box19941_26_gram90_right : Option (Grid 12) := box19941_26_gram90_rightRows.map Grid.ofRows
private theorem box19941_26_gram90_right_eq : splitChild? row19941Orientation.signs box19941_26_gram90_run0 0 0 4 11 (39000603088564) true = box19941_26_gram90_right := by decide +kernel

private def box19941_26_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram90_left.bind (run row19941Orientation.signs 25 0x2130321060b4b0732153605270b1b671503153414031612043ba60b4b7a3b671a341b7a34351a341403143baa1b454b143b1))).map Grid.toRows)
private def box19941_26_gram91_run0 : Option (Grid 12) := box19941_26_gram91_run0Rows.map Grid.ofRows
private theorem box19941_26_gram91_run0_eq : (box19941_26_gram90_left.bind (run row19941Orientation.signs 25 0x2130321060b4b0732153605270b1b671503153414031612043ba60b4b7a3b671a341b7a34351a341403143baa1b454b143b1)) = box19941_26_gram91_run0 := by decide +kernel

private theorem box19941_26_gram91_run : box19941_26_gram90_left.bind (run row19941Orientation.signs 25 0x2130321060b4b0732153605270b1b671503153414031612043ba60b4b7a3b671a341b7a34351a341403143baa1b454b143b1) = box19941_26_gram91_run0 :=
  box19941_26_gram91_run0_eq

private def box19941_26_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram91_run0 0 0 3 11 (-123887935485336) false).map Grid.toRows)
private def box19941_26_gram91_left : Option (Grid 12) := box19941_26_gram91_leftRows.map Grid.ofRows
private theorem box19941_26_gram91_left_eq : splitChild? row19941Orientation.signs box19941_26_gram91_run0 0 0 3 11 (-123887935485336) false = box19941_26_gram91_left := by decide +kernel

private def box19941_26_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram91_run0 0 0 3 11 (-123887935485336) true).map Grid.toRows)
private def box19941_26_gram91_right : Option (Grid 12) := box19941_26_gram91_rightRows.map Grid.ofRows
private theorem box19941_26_gram91_right_eq : splitChild? row19941Orientation.signs box19941_26_gram91_run0 0 0 3 11 (-123887935485336) true = box19941_26_gram91_right := by decide +kernel

private def box19941_26_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram91_left.bind (run row19941Orientation.signs 32 0x43104098809480a39062923184b02130321060b493849184a0b380a32153b051904184b064b0b68021303210b6a786949184a0b380a321535062b05184b064b0a630213063203210b6a760b4a0b380a321535062a0b1b671a671b05164b0213061203210b6a760b4b0545062b671a67164b0213061203210b6a760b421536052a671503164b0213061203210b6a7a0b460b4b07321536052b671a67153415031403164b021306120321043bab6a760b4a8b3a1b3b7a371838173b0732153b6527081b671a671b251a3415341403164b021306120321043ba60b487b3a1b381b3b7a3b0732153a043b65243b1b671b251b73164b0213061203210))).map Grid.toRows)
private def box19941_26_gram92_run0 : Option (Grid 12) := box19941_26_gram92_run0Rows.map Grid.ofRows
private theorem box19941_26_gram92_run0_eq : (box19941_26_gram91_left.bind (run row19941Orientation.signs 32 0x43104098809480a39062923184b02130321060b493849184a0b380a32153b051904184b064b0b68021303210b6a786949184a0b380a321535062b05184b064b0a630213063203210b6a760b4a0b380a321535062a0b1b671a671b05164b0213061203210b6a760b4b0545062b671a67164b0213061203210b6a760b421536052a671503164b0213061203210b6a7a0b460b4b07321536052b671a67153415031403164b021306120321043bab6a760b4a8b3a1b3b7a371838173b0732153b6527081b671a671b251a3415341403164b021306120321043ba60b487b3a1b381b3b7a3b0732153a043b65243b1b671b251b73164b0213061203210)) = box19941_26_gram92_run0 := by decide +kernel

private def box19941_26_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram92_run0.bind (run row19941Orientation.signs 32 0x43104098809480a39062923184b02130321060b493849184a0b380a32153b051904184b064b0b68021303210b6a786949184a0b380a321535062b05184b064b0a630213063203210b6a760b4a0b380a321535062a0b1b671a671b05164b0213061203210b6a760b4b0545062b671a67164b0213061203210b6a760b421536052a671503164b0213061203210b6a7a0b460b4b07321536052b671a67153415031403164b021306120321043bab6a760b4a8b3a1b3b7a371838173))).map Grid.toRows)
private def box19941_26_gram92_run32 : Option (Grid 12) := box19941_26_gram92_run32Rows.map Grid.ofRows
private theorem box19941_26_gram92_run32_eq : (box19941_26_gram92_run0.bind (run row19941Orientation.signs 32 0x43104098809480a39062923184b02130321060b493849184a0b380a32153b051904184b064b0b68021303210b6a786949184a0b380a321535062b05184b064b0a630213063203210b6a760b4a0b380a321535062a0b1b671a671b05164b0213061203210b6a760b4b0545062b671a67164b0213061203210b6a760b421536052a671503164b0213061203210b6a7a0b460b4b07321536052b671a67153415031403164b021306120321043bab6a760b4a8b3a1b3b7a371838173)) = box19941_26_gram92_run32 := by decide +kernel

private def box19941_26_gram92_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram92_run32.bind (run row19941Orientation.signs 32 0x43104098809480a39062923184b02130321060b493849184a0b380a32153b051904184b064b0b68021303210b6a786949184a0b380a321535062b05184b064b0a630213063203210b6a760b4a0b380a321535062a0b1b671a671b05164b0213061203210b6a760b4b0545062b671a67164b0213061203210b6a7))).map Grid.toRows)
private def box19941_26_gram92_run64 : Option (Grid 12) := box19941_26_gram92_run64Rows.map Grid.ofRows
private theorem box19941_26_gram92_run64_eq : (box19941_26_gram92_run32.bind (run row19941Orientation.signs 32 0x43104098809480a39062923184b02130321060b493849184a0b380a32153b051904184b064b0b68021303210b6a786949184a0b380a321535062b05184b064b0a630213063203210b6a760b4a0b380a321535062a0b1b671a671b05164b0213061203210b6a760b4b0545062b671a67164b0213061203210b6a7)) = box19941_26_gram92_run64 := by decide +kernel

private def box19941_26_gram92_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram92_run64.bind (run row19941Orientation.signs 29 0x43104098809480a39062923184b02130321060b493849184a0b380a32153b051904184b064b0b68021303210b6a786949184a0b380a321535062))).map Grid.toRows)
private def box19941_26_gram92_run96 : Option (Grid 12) := box19941_26_gram92_run96Rows.map Grid.ofRows
private theorem box19941_26_gram92_run96_eq : (box19941_26_gram92_run64.bind (run row19941Orientation.signs 29 0x43104098809480a39062923184b02130321060b493849184a0b380a32153b051904184b064b0b68021303210b6a786949184a0b380a321535062)) = box19941_26_gram92_run96 := by decide +kernel

private theorem box19941_26_gram92_run : box19941_26_gram91_left.bind (run row19941Orientation.signs 125 0x43104098809480a39062923184b02130321060b493849184a0b380a32153b051904184b064b0b68021303210b6a786949184a0b380a321535062b05184b064b0a630213063203210b6a760b4a0b380a321535062a0b1b671a671b05164b0213061203210b6a760b4b0545062b671a67164b0213061203210b6a760b421536052a671503164b0213061203210b6a7a0b460b4b07321536052b671a67153415031403164b021306120321043bab6a760b4a8b3a1b3b7a371838173b0732153b6527081b671a671b251a3415341403164b021306120321043ba60b487b3a1b381b3b7a3b0732153a043b65243b1b671b251b73164b0213061203210) = box19941_26_gram92_run96 :=
  run_from_eq row19941Orientation.signs 32 93 0x43104098809480a39062923184b02130321060b493849184a0b380a32153b051904184b064b0b68021303210b6a786949184a0b380a321535062b05184b064b0a630213063203210b6a760b4a0b380a321535062a0b1b671a671b05164b0213061203210b6a760b4b0545062b671a67164b0213061203210b6a760b421536052a671503164b0213061203210b6a7a0b460b4b07321536052b671a67153415031403164b021306120321043bab6a760b4a8b3a1b3b7a371838173b0732153b6527081b671a671b251a3415341403164b021306120321043ba60b487b3a1b381b3b7a3b0732153a043b65243b1b671b251b73164b0213061203210 box19941_26_gram92_run0_eq (run_from_eq row19941Orientation.signs 32 61 0x43104098809480a39062923184b02130321060b493849184a0b380a32153b051904184b064b0b68021303210b6a786949184a0b380a321535062b05184b064b0a630213063203210b6a760b4a0b380a321535062a0b1b671a671b05164b0213061203210b6a760b4b0545062b671a67164b0213061203210b6a760b421536052a671503164b0213061203210b6a7a0b460b4b07321536052b671a67153415031403164b021306120321043bab6a760b4a8b3a1b3b7a371838173 box19941_26_gram92_run32_eq (run_from_eq row19941Orientation.signs 32 29 0x43104098809480a39062923184b02130321060b493849184a0b380a32153b051904184b064b0b68021303210b6a786949184a0b380a321535062b05184b064b0a630213063203210b6a760b4a0b380a321535062a0b1b671a671b05164b0213061203210b6a760b4b0545062b671a67164b0213061203210b6a7 box19941_26_gram92_run64_eq (box19941_26_gram92_run96_eq)))

def box19941_26_gram92 : Tree 12 := .close 125 0x43104098809480a39062923184b02130321060b493849184a0b380a32153b051904184b064b0b68021303210b6a786949184a0b380a321535062b05184b064b0a630213063203210b6a760b4a0b380a321535062a0b1b671a671b05164b0213061203210b6a760b4b0545062b671a67164b0213061203210b6a760b421536052a671503164b0213061203210b6a7a0b460b4b07321536052b671a67153415031403164b021306120321043bab6a760b4a8b3a1b3b7a371838173b0732153b6527081b671a671b251a3415341403164b021306120321043ba60b487b3a1b381b3b7a3b0732153a043b65243b1b671b251b73164b0213061203210
private theorem box19941_26_gram92_checked : box19941_26_gram92.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram91_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram92_run (by decide +kernel)

private def box19941_26_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram91_right.bind (run row19941Orientation.signs 32 0x9064906260526532923164b0b6806350652063203210b6a760b4869493849184908481b321535062b6526052b671b2515341904184b064b081b061b0a63021306520321060b4918484b3a0b380b32153a043b6526052653243b150b140b1b671b251b03164b02130632061203210))).map Grid.toRows)
private def box19941_26_gram93_run0 : Option (Grid 12) := box19941_26_gram93_run0Rows.map Grid.ofRows
private theorem box19941_26_gram93_run0_eq : (box19941_26_gram91_right.bind (run row19941Orientation.signs 32 0x9064906260526532923164b0b6806350652063203210b6a760b4869493849184908481b321535062b6526052b671b2515341904184b064b081b061b0a63021306520321060b4918484b3a0b380b32153a043b6526052653243b150b140b1b671b251b03164b02130632061203210)) = box19941_26_gram93_run0 := by decide +kernel

private def box19941_26_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram93_run0.bind (run row19941Orientation.signs 23 0x9064906260526532923164b0b6806350652063203210b6a760b4869493849184908481b321535062b6526052b671))).map Grid.toRows)
private def box19941_26_gram93_run32 : Option (Grid 12) := box19941_26_gram93_run32Rows.map Grid.ofRows
private theorem box19941_26_gram93_run32_eq : (box19941_26_gram93_run0.bind (run row19941Orientation.signs 23 0x9064906260526532923164b0b6806350652063203210b6a760b4869493849184908481b321535062b6526052b671)) = box19941_26_gram93_run32 := by decide +kernel

private theorem box19941_26_gram93_run : box19941_26_gram91_right.bind (run row19941Orientation.signs 55 0x9064906260526532923164b0b6806350652063203210b6a760b4869493849184908481b321535062b6526052b671b2515341904184b064b081b061b0a63021306520321060b4918484b3a0b380b32153a043b6526052653243b150b140b1b671b251b03164b02130632061203210) = box19941_26_gram93_run32 :=
  run_from_eq row19941Orientation.signs 32 23 0x9064906260526532923164b0b6806350652063203210b6a760b4869493849184908481b321535062b6526052b671b2515341904184b064b081b061b0a63021306520321060b4918484b3a0b380b32153a043b6526052653243b150b140b1b671b251b03164b02130632061203210 box19941_26_gram93_run0_eq (box19941_26_gram93_run32_eq)

def box19941_26_gram93 : Tree 12 := .close 55 0x9064906260526532923164b0b6806350652063203210b6a760b4869493849184908481b321535062b6526052b671b2515341904184b064b081b061b0a63021306520321060b4918484b3a0b380b32153a043b6526052653243b150b140b1b671b251b03164b02130632061203210
private theorem box19941_26_gram93_checked : box19941_26_gram93.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram91_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram93_run (by decide +kernel)

def box19941_26_gram91 : Tree 12 := .split 25 0x2130321060b4b0732153605270b1b671503153414031612043ba60b4b7a3b671a341b7a34351a341403143baa1b454b143b1 3 11 (-123887935485336) box19941_26_gram92 box19941_26_gram93
private theorem box19941_26_gram91_checked : box19941_26_gram91.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram90_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram91_run box19941_26_gram91_left_eq box19941_26_gram91_right_eq box19941_26_gram92_checked box19941_26_gram93_checked

private def box19941_26_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram90_right.bind (run row19941Orientation.signs 5 0x4351a05143baa1b454b1))).map Grid.toRows)
private def box19941_26_gram94_run0 : Option (Grid 12) := box19941_26_gram94_run0Rows.map Grid.ofRows
private theorem box19941_26_gram94_run0_eq : (box19941_26_gram90_right.bind (run row19941Orientation.signs 5 0x4351a05143baa1b454b1)) = box19941_26_gram94_run0 := by decide +kernel

private theorem box19941_26_gram94_run : box19941_26_gram90_right.bind (run row19941Orientation.signs 5 0x4351a05143baa1b454b1) = box19941_26_gram94_run0 :=
  box19941_26_gram94_run0_eq

private def box19941_26_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram94_run0 0 0 3 11 (-123887935485336) false).map Grid.toRows)
private def box19941_26_gram94_left : Option (Grid 12) := box19941_26_gram94_leftRows.map Grid.ofRows
private theorem box19941_26_gram94_left_eq : splitChild? row19941Orientation.signs box19941_26_gram94_run0 0 0 3 11 (-123887935485336) false = box19941_26_gram94_left := by decide +kernel

private def box19941_26_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram94_run0 0 0 3 11 (-123887935485336) true).map Grid.toRows)
private def box19941_26_gram94_right : Option (Grid 12) := box19941_26_gram94_rightRows.map Grid.ofRows
private theorem box19941_26_gram94_right_eq : splitChild? row19941Orientation.signs box19941_26_gram94_run0 0 0 3 11 (-123887935485336) true = box19941_26_gram94_right := by decide +kernel

private def box19941_26_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram94_left.bind (run row19941Orientation.signs 17 0x65326320612060b4605250b171838173b07340b17081b671a8b387b381b3a3b1b731))).map Grid.toRows)
private def box19941_26_gram95_run0 : Option (Grid 12) := box19941_26_gram95_run0Rows.map Grid.ofRows
private theorem box19941_26_gram95_run0_eq : (box19941_26_gram94_left.bind (run row19941Orientation.signs 17 0x65326320612060b4605250b171838173b07340b17081b671a8b387b381b3a3b1b731)) = box19941_26_gram95_run0 := by decide +kernel

private theorem box19941_26_gram95_run : box19941_26_gram94_left.bind (run row19941Orientation.signs 17 0x65326320612060b4605250b171838173b07340b17081b671a8b387b381b3a3b1b731) = box19941_26_gram95_run0 :=
  box19941_26_gram95_run0_eq

private def box19941_26_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram95_run0 0 0 1 11 (67296380554154) false).map Grid.toRows)
private def box19941_26_gram95_left : Option (Grid 12) := box19941_26_gram95_leftRows.map Grid.ofRows
private theorem box19941_26_gram95_left_eq : splitChild? row19941Orientation.signs box19941_26_gram95_run0 0 0 1 11 (67296380554154) false = box19941_26_gram95_left := by decide +kernel

private def box19941_26_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram95_run0 0 0 1 11 (67296380554154) true).map Grid.toRows)
private def box19941_26_gram95_right : Option (Grid 12) := box19941_26_gram95_rightRows.map Grid.ofRows
private theorem box19941_26_gram95_right_eq : splitChild? row19941Orientation.signs box19941_26_gram95_run0 0 0 1 11 (67296380554154) true = box19941_26_gram95_right := by decide +kernel

private def box19941_26_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram95_left.bind (run row19941Orientation.signs 28 0x6530631061b460b4b6545062b652605253b164b061b0b2406520531042b5b26560b4b652605264b154b150b140b1b671b251b051b731b031))).map Grid.toRows)
private def box19941_26_gram96_run0 : Option (Grid 12) := box19941_26_gram96_run0Rows.map Grid.ofRows
private theorem box19941_26_gram96_run0_eq : (box19941_26_gram95_left.bind (run row19941Orientation.signs 28 0x6530631061b460b4b6545062b652605253b164b061b0b2406520531042b5b26560b4b652605264b154b150b140b1b671b251b051b731b031)) = box19941_26_gram96_run0 := by decide +kernel

private theorem box19941_26_gram96_run : box19941_26_gram95_left.bind (run row19941Orientation.signs 28 0x6530631061b460b4b6545062b652605253b164b061b0b2406520531042b5b26560b4b652605264b154b150b140b1b671b251b051b731b031) = box19941_26_gram96_run0 :=
  box19941_26_gram96_run0_eq

def box19941_26_gram96 : Tree 12 := .close 28 0x6530631061b460b4b6545062b652605253b164b061b0b2406520531042b5b26560b4b652605264b154b150b140b1b671b251b051b731b031
private theorem box19941_26_gram96_checked : box19941_26_gram96.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram95_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram96_run (by decide +kernel)

private def box19941_26_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram95_right.bind (run row19941Orientation.signs 32 0x81308094906292b1b25184b0b980b940213032109076b26560b49184908480a32153653263b19781b6715341904184b06180b6a786949184a8b380a371836052a3b150b140b1a05184b064b0a6306320a5b4a1b4a0b4a8b387b381b370b380a3b073b652605254b1a3b1a0b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_26_gram97_run0 : Option (Grid 12) := box19941_26_gram97_run0Rows.map Grid.ofRows
private theorem box19941_26_gram97_run0_eq : (box19941_26_gram95_right.bind (run row19941Orientation.signs 32 0x81308094906292b1b25184b0b980b940213032109076b26560b49184908480a32153653263b19781b6715341904184b06180b6a786949184a8b380a371836052a3b150b140b1a05184b064b0a6306320a5b4a1b4a0b4a8b387b381b370b380a3b073b652605254b1a3b1a0b150b140b1b671b251b731b031)) = box19941_26_gram97_run0 := by decide +kernel

private def box19941_26_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram97_run0.bind (run row19941Orientation.signs 28 0x81308094906292b1b25184b0b980b940213032109076b26560b49184908480a32153653263b19781b6715341904184b06180b6a786949184))).map Grid.toRows)
private def box19941_26_gram97_run32 : Option (Grid 12) := box19941_26_gram97_run32Rows.map Grid.ofRows
private theorem box19941_26_gram97_run32_eq : (box19941_26_gram97_run0.bind (run row19941Orientation.signs 28 0x81308094906292b1b25184b0b980b940213032109076b26560b49184908480a32153653263b19781b6715341904184b06180b6a786949184)) = box19941_26_gram97_run32 := by decide +kernel

private theorem box19941_26_gram97_run : box19941_26_gram95_right.bind (run row19941Orientation.signs 60 0x81308094906292b1b25184b0b980b940213032109076b26560b49184908480a32153653263b19781b6715341904184b06180b6a786949184a8b380a371836052a3b150b140b1a05184b064b0a6306320a5b4a1b4a0b4a8b387b381b370b380a3b073b652605254b1a3b1a0b150b140b1b671b251b731b031) = box19941_26_gram97_run32 :=
  run_from_eq row19941Orientation.signs 32 28 0x81308094906292b1b25184b0b980b940213032109076b26560b49184908480a32153653263b19781b6715341904184b06180b6a786949184a8b380a371836052a3b150b140b1a05184b064b0a6306320a5b4a1b4a0b4a8b387b381b370b380a3b073b652605254b1a3b1a0b150b140b1b671b251b731b031 box19941_26_gram97_run0_eq (box19941_26_gram97_run32_eq)

def box19941_26_gram97 : Tree 12 := .close 60 0x81308094906292b1b25184b0b980b940213032109076b26560b49184908480a32153653263b19781b6715341904184b06180b6a786949184a8b380a371836052a3b150b140b1a05184b064b0a6306320a5b4a1b4a0b4a8b387b381b370b380a3b073b652605254b1a3b1a0b150b140b1b671b251b731b031
private theorem box19941_26_gram97_checked : box19941_26_gram97.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram95_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram97_run (by decide +kernel)

def box19941_26_gram95 : Tree 12 := .split 17 0x65326320612060b4605250b171838173b07340b17081b671a8b387b381b3a3b1b731 1 11 (67296380554154) box19941_26_gram96 box19941_26_gram97
private theorem box19941_26_gram95_checked : box19941_26_gram95.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram94_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram95_run box19941_26_gram95_left_eq box19941_26_gram95_right_eq box19941_26_gram96_checked box19941_26_gram97_checked

private def box19941_26_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram94_right.bind (run row19941Orientation.signs 32 0x60949062605265326351923161b0b68021303210b6a760b4869493849184908481b3215360526532b6715341904184b064b081b061b0a6306320a3b4a0b460b4918484b380b3605243b1a0b150b140b1b031))).map Grid.toRows)
private def box19941_26_gram98_run0 : Option (Grid 12) := box19941_26_gram98_run0Rows.map Grid.ofRows
private theorem box19941_26_gram98_run0_eq : (box19941_26_gram94_right.bind (run row19941Orientation.signs 32 0x60949062605265326351923161b0b68021303210b6a760b4869493849184908481b3215360526532b6715341904184b064b081b061b0a6306320a3b4a0b460b4918484b380b3605243b1a0b150b140b1b031)) = box19941_26_gram98_run0 := by decide +kernel

private def box19941_26_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram98_run0.bind (run row19941Orientation.signs 9 0x60949062605265326351923161b0b6802130))).map Grid.toRows)
private def box19941_26_gram98_run32 : Option (Grid 12) := box19941_26_gram98_run32Rows.map Grid.ofRows
private theorem box19941_26_gram98_run32_eq : (box19941_26_gram98_run0.bind (run row19941Orientation.signs 9 0x60949062605265326351923161b0b6802130)) = box19941_26_gram98_run32 := by decide +kernel

private theorem box19941_26_gram98_run : box19941_26_gram94_right.bind (run row19941Orientation.signs 41 0x60949062605265326351923161b0b68021303210b6a760b4869493849184908481b3215360526532b6715341904184b064b081b061b0a6306320a3b4a0b460b4918484b380b3605243b1a0b150b140b1b031) = box19941_26_gram98_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0x60949062605265326351923161b0b68021303210b6a760b4869493849184908481b3215360526532b6715341904184b064b081b061b0a6306320a3b4a0b460b4918484b380b3605243b1a0b150b140b1b031 box19941_26_gram98_run0_eq (box19941_26_gram98_run32_eq)

def box19941_26_gram98 : Tree 12 := .close 41 0x60949062605265326351923161b0b68021303210b6a760b4869493849184908481b3215360526532b6715341904184b064b081b061b0a6306320a3b4a0b460b4918484b380b3605243b1a0b150b140b1b031
private theorem box19941_26_gram98_checked : box19941_26_gram98.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram94_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram98_run (by decide +kernel)

def box19941_26_gram94 : Tree 12 := .split 5 0x4351a05143baa1b454b1 3 11 (-123887935485336) box19941_26_gram95 box19941_26_gram98
private theorem box19941_26_gram94_checked : box19941_26_gram94.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram90_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram94_run box19941_26_gram94_left_eq box19941_26_gram94_right_eq box19941_26_gram95_checked box19941_26_gram98_checked

def box19941_26_gram90 : Tree 12 := .split 14 0x6532632065716120605250b1b073708181b3b652b671b251b051b731 4 11 (39000603088564) box19941_26_gram91 box19941_26_gram94
private theorem box19941_26_gram90_checked : box19941_26_gram90.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram88_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram90_run box19941_26_gram90_left_eq box19941_26_gram90_right_eq box19941_26_gram91_checked box19941_26_gram94_checked

def box19941_26_gram88 : Tree 12 := .split 4 0xb073708187b381b3 1 11 (61637225061036) box19941_26_gram89 box19941_26_gram90
theorem box19941_26_gram88_checked : box19941_26_gram88.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram70_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram88_run box19941_26_gram88_left_eq box19941_26_gram88_right_eq box19941_26_gram89_checked box19941_26_gram90_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
