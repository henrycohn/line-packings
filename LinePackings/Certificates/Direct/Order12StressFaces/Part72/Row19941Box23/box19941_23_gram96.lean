module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.Bounds

/-! # Gram checks for row 19941 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_23_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram82_right.bind (run row19941Orientation.signs 3 0xb652b251b051))).map Grid.toRows)
private def box19941_23_gram96_run0 : Option (Grid 12) := box19941_23_gram96_run0Rows.map Grid.ofRows
private theorem box19941_23_gram96_run0_eq : (box19941_23_gram82_right.bind (run row19941Orientation.signs 3 0xb652b251b051)) = box19941_23_gram96_run0 := by decide +kernel

private theorem box19941_23_gram96_run : box19941_23_gram82_right.bind (run row19941Orientation.signs 3 0xb652b251b051) = box19941_23_gram96_run0 :=
  box19941_23_gram96_run0_eq

private def box19941_23_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram96_run0 0 0 3 11 (-128517674419538) false).map Grid.toRows)
private def box19941_23_gram96_left : Option (Grid 12) := box19941_23_gram96_leftRows.map Grid.ofRows
private theorem box19941_23_gram96_left_eq : splitChild? row19941Orientation.signs box19941_23_gram96_run0 0 0 3 11 (-128517674419538) false = box19941_23_gram96_left := by decide +kernel

private def box19941_23_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram96_run0 0 0 3 11 (-128517674419538) true).map Grid.toRows)
private def box19941_23_gram96_right : Option (Grid 12) := box19941_23_gram96_rightRows.map Grid.ofRows
private theorem box19941_23_gram96_right_eq : splitChild? row19941Orientation.signs box19941_23_gram96_run0 0 0 3 11 (-128517674419538) true = box19941_23_gram96_right := by decide +kernel

private def box19941_23_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram96_left.bind (run row19941Orientation.signs 9 0x605250b1657171838173b073708187b381b3))).map Grid.toRows)
private def box19941_23_gram97_run0 : Option (Grid 12) := box19941_23_gram97_run0Rows.map Grid.ofRows
private theorem box19941_23_gram97_run0_eq : (box19941_23_gram96_left.bind (run row19941Orientation.signs 9 0x605250b1657171838173b073708187b381b3)) = box19941_23_gram97_run0 := by decide +kernel

private theorem box19941_23_gram97_run : box19941_23_gram96_left.bind (run row19941Orientation.signs 9 0x605250b1657171838173b073708187b381b3) = box19941_23_gram97_run0 :=
  box19941_23_gram97_run0_eq

private def box19941_23_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram97_run0 0 0 4 11 (37428029159914) false).map Grid.toRows)
private def box19941_23_gram97_left : Option (Grid 12) := box19941_23_gram97_leftRows.map Grid.ofRows
private theorem box19941_23_gram97_left_eq : splitChild? row19941Orientation.signs box19941_23_gram97_run0 0 0 4 11 (37428029159914) false = box19941_23_gram97_left := by decide +kernel

private def box19941_23_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram97_run0 0 0 4 11 (37428029159914) true).map Grid.toRows)
private def box19941_23_gram97_right : Option (Grid 12) := box19941_23_gram97_rightRows.map Grid.ofRows
private theorem box19941_23_gram97_right_eq : splitChild? row19941Orientation.signs box19941_23_gram97_run0 0 0 4 11 (37428029159914) true = box19941_23_gram97_right := by decide +kernel

private def box19941_23_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram97_left.bind (run row19941Orientation.signs 32 0x21303210b6a760b491842153b671a67184b064b061203210b6a760b421536052653250b1b671a67164b0213063206120321060b4b0732153b6715341403164b043bab6a7a8b3b7a3a341a2b5a5b4a1b454b143b1))).map Grid.toRows)
private def box19941_23_gram98_run0 : Option (Grid 12) := box19941_23_gram98_run0Rows.map Grid.ofRows
private theorem box19941_23_gram98_run0_eq : (box19941_23_gram97_left.bind (run row19941Orientation.signs 32 0x21303210b6a760b491842153b671a67184b064b061203210b6a760b421536052653250b1b671a67164b0213063206120321060b4b0732153b6715341403164b043bab6a7a8b3b7a3a341a2b5a5b4a1b454b143b1)) = box19941_23_gram98_run0 := by decide +kernel

private def box19941_23_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram98_run0.bind (run row19941Orientation.signs 10 0x21303210b6a760b491842153b671a67184b064b0))).map Grid.toRows)
private def box19941_23_gram98_run32 : Option (Grid 12) := box19941_23_gram98_run32Rows.map Grid.ofRows
private theorem box19941_23_gram98_run32_eq : (box19941_23_gram98_run0.bind (run row19941Orientation.signs 10 0x21303210b6a760b491842153b671a67184b064b0)) = box19941_23_gram98_run32 := by decide +kernel

private theorem box19941_23_gram98_run : box19941_23_gram97_left.bind (run row19941Orientation.signs 42 0x21303210b6a760b491842153b671a67184b064b061203210b6a760b421536052653250b1b671a67164b0213063206120321060b4b0732153b6715341403164b043bab6a7a8b3b7a3a341a2b5a5b4a1b454b143b1) = box19941_23_gram98_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x21303210b6a760b491842153b671a67184b064b061203210b6a760b421536052653250b1b671a67164b0213063206120321060b4b0732153b6715341403164b043bab6a7a8b3b7a3a341a2b5a5b4a1b454b143b1 box19941_23_gram98_run0_eq (box19941_23_gram98_run32_eq)

private def box19941_23_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram98_run32 0 0 1 11 (65893543303546) false).map Grid.toRows)
private def box19941_23_gram98_left : Option (Grid 12) := box19941_23_gram98_leftRows.map Grid.ofRows
private theorem box19941_23_gram98_left_eq : splitChild? row19941Orientation.signs box19941_23_gram98_run32 0 0 1 11 (65893543303546) false = box19941_23_gram98_left := by decide +kernel

private def box19941_23_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram98_run32 0 0 1 11 (65893543303546) true).map Grid.toRows)
private def box19941_23_gram98_right : Option (Grid 12) := box19941_23_gram98_rightRows.map Grid.ofRows
private theorem box19941_23_gram98_right_eq : splitChild? row19941Orientation.signs box19941_23_gram98_run32 0 0 1 11 (65893543303546) true = box19941_23_gram98_right := by decide +kernel

private def box19941_23_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram98_left.bind (run row19941Orientation.signs 32 0x4098809480a39062923184b02130321093b860b49184a0b380a32153b652a0b1b251b05184b064b0b680b94021303210869480a390625062a0b1b05184b064b0b680928660b4869482a380a3a2535062b652a0b1b251b05184b064b0b6802130321060b4869480a321535062b652a0b1b251b05184b064b0b6802130321060b4869480a321535062b652a0b1b671b251b051a0515341403184b064b021306120321043ba60b4a8b380a321535062b6526052a0b150b140b1b671b251a051a3415341904164b0213061203210a5b4a1b460b4b0732153b652605254b143b150b140b1b671b251b731b03164b0213061203210))).map Grid.toRows)
private def box19941_23_gram99_run0 : Option (Grid 12) := box19941_23_gram99_run0Rows.map Grid.ofRows
private theorem box19941_23_gram99_run0_eq : (box19941_23_gram98_left.bind (run row19941Orientation.signs 32 0x4098809480a39062923184b02130321093b860b49184a0b380a32153b652a0b1b251b05184b064b0b680b94021303210869480a390625062a0b1b05184b064b0b680928660b4869482a380a3a2535062b652a0b1b251b05184b064b0b6802130321060b4869480a321535062b652a0b1b251b05184b064b0b6802130321060b4869480a321535062b652a0b1b671b251b051a0515341403184b064b021306120321043ba60b4a8b380a321535062b6526052a0b150b140b1b671b251a051a3415341904164b0213061203210a5b4a1b460b4b0732153b652605254b143b150b140b1b671b251b731b03164b0213061203210)) = box19941_23_gram99_run0 := by decide +kernel

private def box19941_23_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram99_run0.bind (run row19941Orientation.signs 32 0x4098809480a39062923184b02130321093b860b49184a0b380a32153b652a0b1b251b05184b064b0b680b94021303210869480a390625062a0b1b05184b064b0b680928660b4869482a380a3a2535062b652a0b1b251b05184b064b0b6802130321060b4869480a321535062b652a0b1b251b05184b064b0b6802130321060b4869480a321535062b652a0b1b671b251b051a0515341403184b064b021306120321043ba60b4a8b380a321535062b6526052))).map Grid.toRows)
private def box19941_23_gram99_run32 : Option (Grid 12) := box19941_23_gram99_run32Rows.map Grid.ofRows
private theorem box19941_23_gram99_run32_eq : (box19941_23_gram99_run0.bind (run row19941Orientation.signs 32 0x4098809480a39062923184b02130321093b860b49184a0b380a32153b652a0b1b251b05184b064b0b680b94021303210869480a390625062a0b1b05184b064b0b680928660b4869482a380a3a2535062b652a0b1b251b05184b064b0b6802130321060b4869480a321535062b652a0b1b251b05184b064b0b6802130321060b4869480a321535062b652a0b1b671b251b051a0515341403184b064b021306120321043ba60b4a8b380a321535062b6526052)) = box19941_23_gram99_run32 := by decide +kernel

private def box19941_23_gram99_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram99_run32.bind (run row19941Orientation.signs 32 0x4098809480a39062923184b02130321093b860b49184a0b380a32153b652a0b1b251b05184b064b0b680b94021303210869480a390625062a0b1b05184b064b0b680928660b4869482a380a3a2535062b652a0b1b251b05184b064b0b6802130321060b4869480a321535062b652a0b1b251))).map Grid.toRows)
private def box19941_23_gram99_run64 : Option (Grid 12) := box19941_23_gram99_run64Rows.map Grid.ofRows
private theorem box19941_23_gram99_run64_eq : (box19941_23_gram99_run32.bind (run row19941Orientation.signs 32 0x4098809480a39062923184b02130321093b860b49184a0b380a32153b652a0b1b251b05184b064b0b680b94021303210869480a390625062a0b1b05184b064b0b680928660b4869482a380a3a2535062b652a0b1b251b05184b064b0b6802130321060b4869480a321535062b652a0b1b251)) = box19941_23_gram99_run64 := by decide +kernel

private def box19941_23_gram99_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram99_run64.bind (run row19941Orientation.signs 25 0x4098809480a39062923184b02130321093b860b49184a0b380a32153b652a0b1b251b05184b064b0b680b940213032108694))).map Grid.toRows)
private def box19941_23_gram99_run96 : Option (Grid 12) := box19941_23_gram99_run96Rows.map Grid.ofRows
private theorem box19941_23_gram99_run96_eq : (box19941_23_gram99_run64.bind (run row19941Orientation.signs 25 0x4098809480a39062923184b02130321093b860b49184a0b380a32153b652a0b1b251b05184b064b0b680b940213032108694)) = box19941_23_gram99_run96 := by decide +kernel

private theorem box19941_23_gram99_run : box19941_23_gram98_left.bind (run row19941Orientation.signs 121 0x4098809480a39062923184b02130321093b860b49184a0b380a32153b652a0b1b251b05184b064b0b680b94021303210869480a390625062a0b1b05184b064b0b680928660b4869482a380a3a2535062b652a0b1b251b05184b064b0b6802130321060b4869480a321535062b652a0b1b251b05184b064b0b6802130321060b4869480a321535062b652a0b1b671b251b051a0515341403184b064b021306120321043ba60b4a8b380a321535062b6526052a0b150b140b1b671b251a051a3415341904164b0213061203210a5b4a1b460b4b0732153b652605254b143b150b140b1b671b251b731b03164b0213061203210) = box19941_23_gram99_run96 :=
  run_from_eq row19941Orientation.signs 32 89 0x4098809480a39062923184b02130321093b860b49184a0b380a32153b652a0b1b251b05184b064b0b680b94021303210869480a390625062a0b1b05184b064b0b680928660b4869482a380a3a2535062b652a0b1b251b05184b064b0b6802130321060b4869480a321535062b652a0b1b251b05184b064b0b6802130321060b4869480a321535062b652a0b1b671b251b051a0515341403184b064b021306120321043ba60b4a8b380a321535062b6526052a0b150b140b1b671b251a051a3415341904164b0213061203210a5b4a1b460b4b0732153b652605254b143b150b140b1b671b251b731b03164b0213061203210 box19941_23_gram99_run0_eq (run_from_eq row19941Orientation.signs 32 57 0x4098809480a39062923184b02130321093b860b49184a0b380a32153b652a0b1b251b05184b064b0b680b94021303210869480a390625062a0b1b05184b064b0b680928660b4869482a380a3a2535062b652a0b1b251b05184b064b0b6802130321060b4869480a321535062b652a0b1b251b05184b064b0b6802130321060b4869480a321535062b652a0b1b671b251b051a0515341403184b064b021306120321043ba60b4a8b380a321535062b6526052 box19941_23_gram99_run32_eq (run_from_eq row19941Orientation.signs 32 25 0x4098809480a39062923184b02130321093b860b49184a0b380a32153b652a0b1b251b05184b064b0b680b94021303210869480a390625062a0b1b05184b064b0b680928660b4869482a380a3a2535062b652a0b1b251b05184b064b0b6802130321060b4869480a321535062b652a0b1b251 box19941_23_gram99_run64_eq (box19941_23_gram99_run96_eq)))

def box19941_23_gram99 : Tree 12 := .close 121 0x4098809480a39062923184b02130321093b860b49184a0b380a32153b652a0b1b251b05184b064b0b680b94021303210869480a390625062a0b1b05184b064b0b680928660b4869482a380a3a2535062b652a0b1b251b05184b064b0b6802130321060b4869480a321535062b652a0b1b251b05184b064b0b6802130321060b4869480a321535062b652a0b1b671b251b051a0515341403184b064b021306120321043ba60b4a8b380a321535062b6526052a0b150b140b1b671b251a051a3415341904164b0213061203210a5b4a1b460b4b0732153b652605254b143b150b140b1b671b251b731b03164b0213061203210
private theorem box19941_23_gram99_checked : box19941_23_gram99.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram98_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram99_run (by decide +kernel)

private def box19941_23_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram98_right.bind (run row19941Orientation.signs 24 0x809480a39062605250b19231403160b49384918481b3a0b384b064b080a3b0732153a04353b143b1a0b1b341b731b031))).map Grid.toRows)
private def box19941_23_gram100_run0 : Option (Grid 12) := box19941_23_gram100_run0Rows.map Grid.ofRows
private theorem box19941_23_gram100_run0_eq : (box19941_23_gram98_right.bind (run row19941Orientation.signs 24 0x809480a39062605250b19231403160b49384918481b3a0b384b064b080a3b0732153a04353b143b1a0b1b341b731b031)) = box19941_23_gram100_run0 := by decide +kernel

private theorem box19941_23_gram100_run : box19941_23_gram98_right.bind (run row19941Orientation.signs 24 0x809480a39062605250b19231403160b49384918481b3a0b384b064b080a3b0732153a04353b143b1a0b1b341b731b031) = box19941_23_gram100_run0 :=
  box19941_23_gram100_run0_eq

def box19941_23_gram100 : Tree 12 := .close 24 0x809480a39062605250b19231403160b49384918481b3a0b384b064b080a3b0732153a04353b143b1a0b1b341b731b031
private theorem box19941_23_gram100_checked : box19941_23_gram100.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram98_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram100_run (by decide +kernel)

def box19941_23_gram98 : Tree 12 := .split 42 0x21303210b6a760b491842153b671a67184b064b061203210b6a760b421536052653250b1b671a67164b0213063206120321060b4b0732153b6715341403164b043bab6a7a8b3b7a3a341a2b5a5b4a1b454b143b1 1 11 (65893543303546) box19941_23_gram99 box19941_23_gram100
private theorem box19941_23_gram98_checked : box19941_23_gram98.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram97_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram98_run box19941_23_gram98_left_eq box19941_23_gram98_right_eq box19941_23_gram99_checked box19941_23_gram100_checked

private def box19941_23_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram97_right.bind (run row19941Orientation.signs 2 0xa051a1b4))).map Grid.toRows)
private def box19941_23_gram101_run0 : Option (Grid 12) := box19941_23_gram101_run0Rows.map Grid.ofRows
private theorem box19941_23_gram101_run0_eq : (box19941_23_gram97_right.bind (run row19941Orientation.signs 2 0xa051a1b4)) = box19941_23_gram101_run0 := by decide +kernel

private theorem box19941_23_gram101_run : box19941_23_gram97_right.bind (run row19941Orientation.signs 2 0xa051a1b4) = box19941_23_gram101_run0 :=
  box19941_23_gram101_run0_eq

private def box19941_23_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram101_run0 0 0 1 11 (65893543303546) false).map Grid.toRows)
private def box19941_23_gram101_left : Option (Grid 12) := box19941_23_gram101_leftRows.map Grid.ofRows
private theorem box19941_23_gram101_left_eq : splitChild? row19941Orientation.signs box19941_23_gram101_run0 0 0 1 11 (65893543303546) false = box19941_23_gram101_left := by decide +kernel

private def box19941_23_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram101_run0 0 0 1 11 (65893543303546) true).map Grid.toRows)
private def box19941_23_gram101_right : Option (Grid 12) := box19941_23_gram101_rightRows.map Grid.ofRows
private theorem box19941_23_gram101_right_eq : splitChild? row19941Orientation.signs box19941_23_gram101_run0 0 0 1 11 (65893543303546) true = box19941_23_gram101_right := by decide +kernel

private def box19941_23_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram101_left.bind (run row19941Orientation.signs 32 0x9041b6a7918484b0a63080a361b4a0b4b051506260b4b671612060b4b671a0516320612060b460526532a5b164b150b140b1b67163206120a1b460b4a8b3b073b65254b1a3b140b1b671b251b731))).map Grid.toRows)
private def box19941_23_gram102_run0 : Option (Grid 12) := box19941_23_gram102_run0Rows.map Grid.ofRows
private theorem box19941_23_gram102_run0_eq : (box19941_23_gram101_left.bind (run row19941Orientation.signs 32 0x9041b6a7918484b0a63080a361b4a0b4b051506260b4b671612060b4b671a0516320612060b460526532a5b164b150b140b1b67163206120a1b460b4a8b3b073b65254b1a3b140b1b671b251b731)) = box19941_23_gram102_run0 := by decide +kernel

private def box19941_23_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram102_run0.bind (run row19941Orientation.signs 7 0x9041b6a7918484b0a63080a361b4))).map Grid.toRows)
private def box19941_23_gram102_run32 : Option (Grid 12) := box19941_23_gram102_run32Rows.map Grid.ofRows
private theorem box19941_23_gram102_run32_eq : (box19941_23_gram102_run0.bind (run row19941Orientation.signs 7 0x9041b6a7918484b0a63080a361b4)) = box19941_23_gram102_run32 := by decide +kernel

private theorem box19941_23_gram102_run : box19941_23_gram101_left.bind (run row19941Orientation.signs 39 0x9041b6a7918484b0a63080a361b4a0b4b051506260b4b671612060b4b671a0516320612060b460526532a5b164b150b140b1b67163206120a1b460b4a8b3b073b65254b1a3b140b1b671b251b731) = box19941_23_gram102_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x9041b6a7918484b0a63080a361b4a0b4b051506260b4b671612060b4b671a0516320612060b460526532a5b164b150b140b1b67163206120a1b460b4a8b3b073b65254b1a3b140b1b671b251b731 box19941_23_gram102_run0_eq (box19941_23_gram102_run32_eq)

private def box19941_23_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram102_run32 0 0 3 11 (-134210777248265) false).map Grid.toRows)
private def box19941_23_gram102_left : Option (Grid 12) := box19941_23_gram102_leftRows.map Grid.ofRows
private theorem box19941_23_gram102_left_eq : splitChild? row19941Orientation.signs box19941_23_gram102_run32 0 0 3 11 (-134210777248265) false = box19941_23_gram102_left := by decide +kernel

private def box19941_23_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram102_run32 0 0 3 11 (-134210777248265) true).map Grid.toRows)
private def box19941_23_gram102_right : Option (Grid 12) := box19941_23_gram102_rightRows.map Grid.ofRows
private theorem box19941_23_gram102_right_eq : splitChild? row19941Orientation.signs box19941_23_gram102_run32 0 0 3 11 (-134210777248265) true = box19941_23_gram102_right := by decide +kernel

private def box19941_23_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram102_left.bind (run row19941Orientation.signs 30 0xb380809480739062605292b150b140b1b25184b0b940213032109076b26560b4918487b381b380b370b3b0732153653264b163b153b1b671b731b031))).map Grid.toRows)
private def box19941_23_gram103_run0 : Option (Grid 12) := box19941_23_gram103_run0Rows.map Grid.ofRows
private theorem box19941_23_gram103_run0_eq : (box19941_23_gram102_left.bind (run row19941Orientation.signs 30 0xb380809480739062605292b150b140b1b25184b0b940213032109076b26560b4918487b381b380b370b3b0732153653264b163b153b1b671b731b031)) = box19941_23_gram103_run0 := by decide +kernel

private theorem box19941_23_gram103_run : box19941_23_gram102_left.bind (run row19941Orientation.signs 30 0xb380809480739062605292b150b140b1b25184b0b940213032109076b26560b4918487b381b380b370b3b0732153653264b163b153b1b671b731b031) = box19941_23_gram103_run0 :=
  box19941_23_gram103_run0_eq

def box19941_23_gram103 : Tree 12 := .close 30 0xb380809480739062605292b150b140b1b25184b0b940213032109076b26560b4918487b381b380b370b3b0732153653264b163b153b1b671b731b031
private theorem box19941_23_gram103_checked : box19941_23_gram103.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram102_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram103_run (by decide +kernel)

private def box19941_23_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram102_right.bind (run row19941Orientation.signs 11 0x6540653053105062605264b0652060b450b140b1b031))).map Grid.toRows)
private def box19941_23_gram104_run0 : Option (Grid 12) := box19941_23_gram104_run0Rows.map Grid.ofRows
private theorem box19941_23_gram104_run0_eq : (box19941_23_gram102_right.bind (run row19941Orientation.signs 11 0x6540653053105062605264b0652060b450b140b1b031)) = box19941_23_gram104_run0 := by decide +kernel

private theorem box19941_23_gram104_run : box19941_23_gram102_right.bind (run row19941Orientation.signs 11 0x6540653053105062605264b0652060b450b140b1b031) = box19941_23_gram104_run0 :=
  box19941_23_gram104_run0_eq

def box19941_23_gram104 : Tree 12 := .close 11 0x6540653053105062605264b0652060b450b140b1b031
private theorem box19941_23_gram104_checked : box19941_23_gram104.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram102_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram104_run (by decide +kernel)

def box19941_23_gram102 : Tree 12 := .split 39 0x9041b6a7918484b0a63080a361b4a0b4b051506260b4b671612060b4b671a0516320612060b460526532a5b164b150b140b1b67163206120a1b460b4a8b3b073b65254b1a3b140b1b671b251b731 3 11 (-134210777248265) box19941_23_gram103 box19941_23_gram104
private theorem box19941_23_gram102_checked : box19941_23_gram102.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram101_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram102_run box19941_23_gram102_left_eq box19941_23_gram102_right_eq box19941_23_gram103_checked box19941_23_gram104_checked

private def box19941_23_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram101_right.bind (run row19941Orientation.signs 32 0x8094906292719761726161b460b49184978184b064b06120b6a760b4918471838073725321536052653250b140b184b064b0a630213063203210a0b460b487b381b370b3b0732153b652a3b153b1a0b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_23_gram105_run0 : Option (Grid 12) := box19941_23_gram105_run0Rows.map Grid.ofRows
private theorem box19941_23_gram105_run0_eq : (box19941_23_gram101_right.bind (run row19941Orientation.signs 32 0x8094906292719761726161b460b49184978184b064b06120b6a760b4918471838073725321536052653250b140b184b064b0a630213063203210a0b460b487b381b370b3b0732153b652a3b153b1a0b140b1b671b251b731b031)) = box19941_23_gram105_run0 := by decide +kernel

private def box19941_23_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram105_run0.bind (run row19941Orientation.signs 13 0x8094906292719761726161b460b49184978184b064b06120b6a7))).map Grid.toRows)
private def box19941_23_gram105_run32 : Option (Grid 12) := box19941_23_gram105_run32Rows.map Grid.ofRows
private theorem box19941_23_gram105_run32_eq : (box19941_23_gram105_run0.bind (run row19941Orientation.signs 13 0x8094906292719761726161b460b49184978184b064b06120b6a7)) = box19941_23_gram105_run32 := by decide +kernel

private theorem box19941_23_gram105_run : box19941_23_gram101_right.bind (run row19941Orientation.signs 45 0x8094906292719761726161b460b49184978184b064b06120b6a760b4918471838073725321536052653250b140b184b064b0a630213063203210a0b460b487b381b370b3b0732153b652a3b153b1a0b140b1b671b251b731b031) = box19941_23_gram105_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0x8094906292719761726161b460b49184978184b064b06120b6a760b4918471838073725321536052653250b140b184b064b0a630213063203210a0b460b487b381b370b3b0732153b652a3b153b1a0b140b1b671b251b731b031 box19941_23_gram105_run0_eq (box19941_23_gram105_run32_eq)

def box19941_23_gram105 : Tree 12 := .close 45 0x8094906292719761726161b460b49184978184b064b06120b6a760b4918471838073725321536052653250b140b184b064b0a630213063203210a0b460b487b381b370b3b0732153b652a3b153b1a0b140b1b671b251b731b031
private theorem box19941_23_gram105_checked : box19941_23_gram105.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram101_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram105_run (by decide +kernel)

def box19941_23_gram101 : Tree 12 := .split 2 0xa051a1b4 1 11 (65893543303546) box19941_23_gram102 box19941_23_gram105
private theorem box19941_23_gram101_checked : box19941_23_gram101.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram97_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram101_run box19941_23_gram101_left_eq box19941_23_gram101_right_eq box19941_23_gram102_checked box19941_23_gram105_checked

def box19941_23_gram97 : Tree 12 := .split 9 0x605250b1657171838173b073708187b381b3 4 11 (37428029159914) box19941_23_gram98 box19941_23_gram101
private theorem box19941_23_gram97_checked : box19941_23_gram97.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram96_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram97_run box19941_23_gram97_left_eq box19941_23_gram97_right_eq box19941_23_gram98_checked box19941_23_gram101_checked

private def box19941_23_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram96_right.bind (run row19941Orientation.signs 20 0xb0736152653263206052653270b150b1657163206120b0736153605270b150b1b073708187b381b3))).map Grid.toRows)
private def box19941_23_gram106_run0 : Option (Grid 12) := box19941_23_gram106_run0Rows.map Grid.ofRows
private theorem box19941_23_gram106_run0_eq : (box19941_23_gram96_right.bind (run row19941Orientation.signs 20 0xb0736152653263206052653270b150b1657163206120b0736153605270b150b1b073708187b381b3)) = box19941_23_gram106_run0 := by decide +kernel

private theorem box19941_23_gram106_run : box19941_23_gram96_right.bind (run row19941Orientation.signs 20 0xb0736152653263206052653270b150b1657163206120b0736153605270b150b1b073708187b381b3) = box19941_23_gram106_run0 :=
  box19941_23_gram106_run0_eq

private def box19941_23_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram106_run0 0 0 4 11 (37428029159914) false).map Grid.toRows)
private def box19941_23_gram106_left : Option (Grid 12) := box19941_23_gram106_leftRows.map Grid.ofRows
private theorem box19941_23_gram106_left_eq : splitChild? row19941Orientation.signs box19941_23_gram106_run0 0 0 4 11 (37428029159914) false = box19941_23_gram106_left := by decide +kernel

private def box19941_23_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram106_run0 0 0 4 11 (37428029159914) true).map Grid.toRows)
private def box19941_23_gram106_right : Option (Grid 12) := box19941_23_gram106_rightRows.map Grid.ofRows
private theorem box19941_23_gram106_right_eq : splitChild? row19941Orientation.signs box19941_23_gram106_run0 0 0 4 11 (37428029159914) true = box19941_23_gram106_right := by decide +kernel

private def box19941_23_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram106_left.bind (run row19941Orientation.signs 32 0x60b4b67184b021306120321060b42153b6526052b671b251a051503121303210b7a32153a34153414031213032102153b04343b14351534143baa2b5a5b4a1b454b1))).map Grid.toRows)
private def box19941_23_gram107_run0 : Option (Grid 12) := box19941_23_gram107_run0Rows.map Grid.ofRows
private theorem box19941_23_gram107_run0_eq : (box19941_23_gram106_left.bind (run row19941Orientation.signs 32 0x60b4b67184b021306120321060b42153b6526052b671b251a051503121303210b7a32153a34153414031213032102153b04343b14351534143baa2b5a5b4a1b454b1)) = box19941_23_gram107_run0 := by decide +kernel

private def box19941_23_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram107_run0.bind (run row19941Orientation.signs 1 0x60b4))).map Grid.toRows)
private def box19941_23_gram107_run32 : Option (Grid 12) := box19941_23_gram107_run32Rows.map Grid.ofRows
private theorem box19941_23_gram107_run32_eq : (box19941_23_gram107_run0.bind (run row19941Orientation.signs 1 0x60b4)) = box19941_23_gram107_run32 := by decide +kernel

private theorem box19941_23_gram107_run : box19941_23_gram106_left.bind (run row19941Orientation.signs 33 0x60b4b67184b021306120321060b42153b6526052b671b251a051503121303210b7a32153a34153414031213032102153b04343b14351534143baa2b5a5b4a1b454b1) = box19941_23_gram107_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x60b4b67184b021306120321060b42153b6526052b671b251a051503121303210b7a32153a34153414031213032102153b04343b14351534143baa2b5a5b4a1b454b1 box19941_23_gram107_run0_eq (box19941_23_gram107_run32_eq)

private def box19941_23_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram107_run32 0 0 1 11 (65893543303546) false).map Grid.toRows)
private def box19941_23_gram107_left : Option (Grid 12) := box19941_23_gram107_leftRows.map Grid.ofRows
private theorem box19941_23_gram107_left_eq : splitChild? row19941Orientation.signs box19941_23_gram107_run32 0 0 1 11 (65893543303546) false = box19941_23_gram107_left := by decide +kernel

private def box19941_23_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram107_run32 0 0 1 11 (65893543303546) true).map Grid.toRows)
private def box19941_23_gram107_right : Option (Grid 12) := box19941_23_gram107_rightRows.map Grid.ofRows
private theorem box19941_23_gram107_right_eq : splitChild? row19941Orientation.signs box19941_23_gram107_run32 0 0 1 11 (65893543303546) true = box19941_23_gram107_right := by decide +kernel

private def box19941_23_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram107_left.bind (run row19941Orientation.signs 10 0x6540652060b46052653250b140b1b03164b06320))).map Grid.toRows)
private def box19941_23_gram108_run0 : Option (Grid 12) := box19941_23_gram108_run0Rows.map Grid.ofRows
private theorem box19941_23_gram108_run0_eq : (box19941_23_gram107_left.bind (run row19941Orientation.signs 10 0x6540652060b46052653250b140b1b03164b06320)) = box19941_23_gram108_run0 := by decide +kernel

private theorem box19941_23_gram108_run : box19941_23_gram107_left.bind (run row19941Orientation.signs 10 0x6540652060b46052653250b140b1b03164b06320) = box19941_23_gram108_run0 :=
  box19941_23_gram108_run0_eq

def box19941_23_gram108 : Tree 12 := .close 10 0x6540652060b46052653250b140b1b03164b06320
private theorem box19941_23_gram108_checked : box19941_23_gram108.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram107_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram108_run (by decide +kernel)

private def box19941_23_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram107_right.bind (run row19941Orientation.signs 32 0xb652b640b2404296928660b48694b654b05482a3a25350626052a3415341a8b084b064b0b68065203210a5b4a1b4a0b460b4869480b32153b6526052653254b143b1a0b150b140b1b671b251b051b03164b02130632061203210))).map Grid.toRows)
private def box19941_23_gram109_run0 : Option (Grid 12) := box19941_23_gram109_run0Rows.map Grid.ofRows
private theorem box19941_23_gram109_run0_eq : (box19941_23_gram107_right.bind (run row19941Orientation.signs 32 0xb652b640b2404296928660b48694b654b05482a3a25350626052a3415341a8b084b064b0b68065203210a5b4a1b4a0b460b4869480b32153b6526052653254b143b1a0b150b140b1b671b251b051b03164b02130632061203210)) = box19941_23_gram109_run0 := by decide +kernel

private def box19941_23_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram109_run0.bind (run row19941Orientation.signs 13 0xb652b640b2404296928660b48694b654b05482a3a25350626052))).map Grid.toRows)
private def box19941_23_gram109_run32 : Option (Grid 12) := box19941_23_gram109_run32Rows.map Grid.ofRows
private theorem box19941_23_gram109_run32_eq : (box19941_23_gram109_run0.bind (run row19941Orientation.signs 13 0xb652b640b2404296928660b48694b654b05482a3a25350626052)) = box19941_23_gram109_run32 := by decide +kernel

private theorem box19941_23_gram109_run : box19941_23_gram107_right.bind (run row19941Orientation.signs 45 0xb652b640b2404296928660b48694b654b05482a3a25350626052a3415341a8b084b064b0b68065203210a5b4a1b4a0b460b4869480b32153b6526052653254b143b1a0b150b140b1b671b251b051b03164b02130632061203210) = box19941_23_gram109_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0xb652b640b2404296928660b48694b654b05482a3a25350626052a3415341a8b084b064b0b68065203210a5b4a1b4a0b460b4869480b32153b6526052653254b143b1a0b150b140b1b671b251b051b03164b02130632061203210 box19941_23_gram109_run0_eq (box19941_23_gram109_run32_eq)

def box19941_23_gram109 : Tree 12 := .close 45 0xb652b640b2404296928660b48694b654b05482a3a25350626052a3415341a8b084b064b0b68065203210a5b4a1b4a0b460b4869480b32153b6526052653254b143b1a0b150b140b1b671b251b051b03164b02130632061203210
private theorem box19941_23_gram109_checked : box19941_23_gram109.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram107_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram109_run (by decide +kernel)

def box19941_23_gram107 : Tree 12 := .split 33 0x60b4b67184b021306120321060b42153b6526052b671b251a051503121303210b7a32153a34153414031213032102153b04343b14351534143baa2b5a5b4a1b454b1 1 11 (65893543303546) box19941_23_gram108 box19941_23_gram109
private theorem box19941_23_gram107_checked : box19941_23_gram107.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram106_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram107_run box19941_23_gram107_left_eq box19941_23_gram107_right_eq box19941_23_gram108_checked box19941_23_gram109_checked

private def box19941_23_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram106_right.bind (run row19941Orientation.signs 3 0x435143ba54b1))).map Grid.toRows)
private def box19941_23_gram110_run0 : Option (Grid 12) := box19941_23_gram110_run0Rows.map Grid.ofRows
private theorem box19941_23_gram110_run0_eq : (box19941_23_gram106_right.bind (run row19941Orientation.signs 3 0x435143ba54b1)) = box19941_23_gram110_run0 := by decide +kernel

private theorem box19941_23_gram110_run : box19941_23_gram106_right.bind (run row19941Orientation.signs 3 0x435143ba54b1) = box19941_23_gram110_run0 :=
  box19941_23_gram110_run0_eq

private def box19941_23_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram110_run0 0 0 1 11 (65893543303546) false).map Grid.toRows)
private def box19941_23_gram110_left : Option (Grid 12) := box19941_23_gram110_leftRows.map Grid.ofRows
private theorem box19941_23_gram110_left_eq : splitChild? row19941Orientation.signs box19941_23_gram110_run0 0 0 1 11 (65893543303546) false = box19941_23_gram110_left := by decide +kernel

private def box19941_23_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram110_run0 0 0 1 11 (65893543303546) true).map Grid.toRows)
private def box19941_23_gram110_right : Option (Grid 12) := box19941_23_gram110_rightRows.map Grid.ofRows
private theorem box19941_23_gram110_right_eq : splitChild? row19941Orientation.signs box19941_23_gram110_run0 0 0 1 11 (65893543303546) true = box19941_23_gram110_right := by decide +kernel

private def box19941_23_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram110_left.bind (run row19941Orientation.signs 26 0xb064b654b652605265326351b25164b061b0b6802150869484b380b3b652605264b154b143b150b140b1b671b251b051b731b031))).map Grid.toRows)
private def box19941_23_gram111_run0 : Option (Grid 12) := box19941_23_gram111_run0Rows.map Grid.ofRows
private theorem box19941_23_gram111_run0_eq : (box19941_23_gram110_left.bind (run row19941Orientation.signs 26 0xb064b654b652605265326351b25164b061b0b6802150869484b380b3b652605264b154b143b150b140b1b671b251b051b731b031)) = box19941_23_gram111_run0 := by decide +kernel

private theorem box19941_23_gram111_run : box19941_23_gram110_left.bind (run row19941Orientation.signs 26 0xb064b654b652605265326351b25164b061b0b6802150869484b380b3b652605264b154b143b150b140b1b671b251b051b731b031) = box19941_23_gram111_run0 :=
  box19941_23_gram111_run0_eq

def box19941_23_gram111 : Tree 12 := .close 26 0xb064b654b652605265326351b25164b061b0b6802150869484b380b3b652605264b154b143b150b140b1b671b251b051b731b031
private theorem box19941_23_gram111_checked : box19941_23_gram111.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram110_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram111_run (by decide +kernel)

private def box19941_23_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram110_right.bind (run row19941Orientation.signs 32 0x90649062605265b164b192b1b6a161b0b260b940b640b63063203210b6a761b460b491849084b6542153904184b064b081b0b680a6306520531060b48694918480b3906260526532a3b1a0b150b140b1b671b03184b064b063206120a1b4a0b460b481b3b073b652605254b170b150b140b1b671b251b051b731))).map Grid.toRows)
private def box19941_23_gram112_run0 : Option (Grid 12) := box19941_23_gram112_run0Rows.map Grid.ofRows
private theorem box19941_23_gram112_run0_eq : (box19941_23_gram110_right.bind (run row19941Orientation.signs 32 0x90649062605265b164b192b1b6a161b0b260b940b640b63063203210b6a761b460b491849084b6542153904184b064b081b0b680a6306520531060b48694918480b3906260526532a3b1a0b150b140b1b671b03184b064b063206120a1b4a0b460b481b3b073b652605254b170b150b140b1b671b251b051b731)) = box19941_23_gram112_run0 := by decide +kernel

private def box19941_23_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram112_run0.bind (run row19941Orientation.signs 29 0x90649062605265b164b192b1b6a161b0b260b940b640b63063203210b6a761b460b491849084b6542153904184b064b081b0b680a63065205310))).map Grid.toRows)
private def box19941_23_gram112_run32 : Option (Grid 12) := box19941_23_gram112_run32Rows.map Grid.ofRows
private theorem box19941_23_gram112_run32_eq : (box19941_23_gram112_run0.bind (run row19941Orientation.signs 29 0x90649062605265b164b192b1b6a161b0b260b940b640b63063203210b6a761b460b491849084b6542153904184b064b081b0b680a63065205310)) = box19941_23_gram112_run32 := by decide +kernel

private theorem box19941_23_gram112_run : box19941_23_gram110_right.bind (run row19941Orientation.signs 61 0x90649062605265b164b192b1b6a161b0b260b940b640b63063203210b6a761b460b491849084b6542153904184b064b081b0b680a6306520531060b48694918480b3906260526532a3b1a0b150b140b1b671b03184b064b063206120a1b4a0b460b481b3b073b652605254b170b150b140b1b671b251b051b731) = box19941_23_gram112_run32 :=
  run_from_eq row19941Orientation.signs 32 29 0x90649062605265b164b192b1b6a161b0b260b940b640b63063203210b6a761b460b491849084b6542153904184b064b081b0b680a6306520531060b48694918480b3906260526532a3b1a0b150b140b1b671b03184b064b063206120a1b4a0b460b481b3b073b652605254b170b150b140b1b671b251b051b731 box19941_23_gram112_run0_eq (box19941_23_gram112_run32_eq)

def box19941_23_gram112 : Tree 12 := .close 61 0x90649062605265b164b192b1b6a161b0b260b940b640b63063203210b6a761b460b491849084b6542153904184b064b081b0b680a6306520531060b48694918480b3906260526532a3b1a0b150b140b1b671b03184b064b063206120a1b4a0b460b481b3b073b652605254b170b150b140b1b671b251b051b731
private theorem box19941_23_gram112_checked : box19941_23_gram112.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram110_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram112_run (by decide +kernel)

def box19941_23_gram110 : Tree 12 := .split 3 0x435143ba54b1 1 11 (65893543303546) box19941_23_gram111 box19941_23_gram112
private theorem box19941_23_gram110_checked : box19941_23_gram110.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram106_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram110_run box19941_23_gram110_left_eq box19941_23_gram110_right_eq box19941_23_gram111_checked box19941_23_gram112_checked

def box19941_23_gram106 : Tree 12 := .split 20 0xb0736152653263206052653270b150b1657163206120b0736153605270b150b1b073708187b381b3 4 11 (37428029159914) box19941_23_gram107 box19941_23_gram110
private theorem box19941_23_gram106_checked : box19941_23_gram106.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram96_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram106_run box19941_23_gram106_left_eq box19941_23_gram106_right_eq box19941_23_gram107_checked box19941_23_gram110_checked

def box19941_23_gram96 : Tree 12 := .split 3 0xb652b251b051 3 11 (-128517674419538) box19941_23_gram97 box19941_23_gram106
theorem box19941_23_gram96_checked : box19941_23_gram96.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram82_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram96_run box19941_23_gram96_left_eq box19941_23_gram96_right_eq box19941_23_gram97_checked box19941_23_gram106_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
