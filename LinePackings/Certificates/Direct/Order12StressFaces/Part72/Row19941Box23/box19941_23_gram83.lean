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
private def box19941_23_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram82_left.bind (run row19941Orientation.signs 5 0xb65254b1b251b051b731))).map Grid.toRows)
private def box19941_23_gram83_run0 : Option (Grid 12) := box19941_23_gram83_run0Rows.map Grid.ofRows
private theorem box19941_23_gram83_run0_eq : (box19941_23_gram82_left.bind (run row19941Orientation.signs 5 0xb65254b1b251b051b731)) = box19941_23_gram83_run0 := by decide +kernel

private theorem box19941_23_gram83_run : box19941_23_gram82_left.bind (run row19941Orientation.signs 5 0xb65254b1b251b051b731) = box19941_23_gram83_run0 :=
  box19941_23_gram83_run0_eq

private def box19941_23_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram83_run0 0 0 3 11 (-128517674419538) false).map Grid.toRows)
private def box19941_23_gram83_left : Option (Grid 12) := box19941_23_gram83_leftRows.map Grid.ofRows
private theorem box19941_23_gram83_left_eq : splitChild? row19941Orientation.signs box19941_23_gram83_run0 0 0 3 11 (-128517674419538) false = box19941_23_gram83_left := by decide +kernel

private def box19941_23_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram83_run0 0 0 3 11 (-128517674419538) true).map Grid.toRows)
private def box19941_23_gram83_right : Option (Grid 12) := box19941_23_gram83_rightRows.map Grid.ofRows
private theorem box19941_23_gram83_right_eq : splitChild? row19941Orientation.signs box19941_23_gram83_run0 0 0 3 11 (-128517674419538) true = box19941_23_gram83_right := by decide +kernel

private def box19941_23_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram83_left.bind (run row19941Orientation.signs 18 0x65326320605250b140b165716120b073605270b150b1b07370817183817387b381b3b731))).map Grid.toRows)
private def box19941_23_gram84_run0 : Option (Grid 12) := box19941_23_gram84_run0Rows.map Grid.ofRows
private theorem box19941_23_gram84_run0_eq : (box19941_23_gram83_left.bind (run row19941Orientation.signs 18 0x65326320605250b140b165716120b073605270b150b1b07370817183817387b381b3b731)) = box19941_23_gram84_run0 := by decide +kernel

private theorem box19941_23_gram84_run : box19941_23_gram83_left.bind (run row19941Orientation.signs 18 0x65326320605250b140b165716120b073605270b150b1b07370817183817387b381b3b731) = box19941_23_gram84_run0 :=
  box19941_23_gram84_run0_eq

private def box19941_23_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram84_run0 0 0 4 11 (37428029159914) false).map Grid.toRows)
private def box19941_23_gram84_left : Option (Grid 12) := box19941_23_gram84_leftRows.map Grid.ofRows
private theorem box19941_23_gram84_left_eq : splitChild? row19941Orientation.signs box19941_23_gram84_run0 0 0 4 11 (37428029159914) false = box19941_23_gram84_left := by decide +kernel

private def box19941_23_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram84_run0 0 0 4 11 (37428029159914) true).map Grid.toRows)
private def box19941_23_gram84_right : Option (Grid 12) := box19941_23_gram84_rightRows.map Grid.ofRows
private theorem box19941_23_gram84_right_eq : splitChild? row19941Orientation.signs box19941_23_gram84_run0 0 0 4 11 (37428029159914) true = box19941_23_gram84_right := by decide +kernel

private def box19941_23_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram84_left.bind (run row19941Orientation.signs 3 0x612060b4b671))).map Grid.toRows)
private def box19941_23_gram85_run0 : Option (Grid 12) := box19941_23_gram85_run0Rows.map Grid.ofRows
private theorem box19941_23_gram85_run0_eq : (box19941_23_gram84_left.bind (run row19941Orientation.signs 3 0x612060b4b671)) = box19941_23_gram85_run0 := by decide +kernel

private theorem box19941_23_gram85_run : box19941_23_gram84_left.bind (run row19941Orientation.signs 3 0x612060b4b671) = box19941_23_gram85_run0 :=
  box19941_23_gram85_run0_eq

private def box19941_23_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram85_run0 0 0 1 11 (54507337646093) false).map Grid.toRows)
private def box19941_23_gram85_left : Option (Grid 12) := box19941_23_gram85_leftRows.map Grid.ofRows
private theorem box19941_23_gram85_left_eq : splitChild? row19941Orientation.signs box19941_23_gram85_run0 0 0 1 11 (54507337646093) false = box19941_23_gram85_left := by decide +kernel

private def box19941_23_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram85_run0 0 0 1 11 (54507337646093) true).map Grid.toRows)
private def box19941_23_gram85_right : Option (Grid 12) := box19941_23_gram85_rightRows.map Grid.ofRows
private theorem box19941_23_gram85_right_eq : splitChild? row19941Orientation.signs box19941_23_gram85_run0 0 0 1 11 (54507337646093) true = box19941_23_gram85_right := by decide +kernel

private def box19941_23_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram85_left.bind (run row19941Orientation.signs 25 0x6532635161b0b680654060b48694b65460526532b671635184b064b061b0b652605254b150b140b1b671b251b051b731b031))).map Grid.toRows)
private def box19941_23_gram86_run0 : Option (Grid 12) := box19941_23_gram86_run0Rows.map Grid.ofRows
private theorem box19941_23_gram86_run0_eq : (box19941_23_gram85_left.bind (run row19941Orientation.signs 25 0x6532635161b0b680654060b48694b65460526532b671635184b064b061b0b652605254b150b140b1b671b251b051b731b031)) = box19941_23_gram86_run0 := by decide +kernel

private theorem box19941_23_gram86_run : box19941_23_gram85_left.bind (run row19941Orientation.signs 25 0x6532635161b0b680654060b48694b65460526532b671635184b064b061b0b652605254b150b140b1b671b251b051b731b031) = box19941_23_gram86_run0 :=
  box19941_23_gram86_run0_eq

def box19941_23_gram86 : Tree 12 := .close 25 0x6532635161b0b680654060b48694b65460526532b671635184b064b061b0b652605254b150b140b1b671b251b051b731b031
private theorem box19941_23_gram86_checked : box19941_23_gram86.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram85_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram86_run (by decide +kernel)

private def box19941_23_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram85_right.bind (run row19941Orientation.signs 25 0x61b460b42153b652b671a051534164b0612043ba60b471836052a3b150b140b1a1b481b3b07354b170b1b671b251b731b031))).map Grid.toRows)
private def box19941_23_gram87_run0 : Option (Grid 12) := box19941_23_gram87_run0Rows.map Grid.ofRows
private theorem box19941_23_gram87_run0_eq : (box19941_23_gram85_right.bind (run row19941Orientation.signs 25 0x61b460b42153b652b671a051534164b0612043ba60b471836052a3b150b140b1a1b481b3b07354b170b1b671b251b731b031)) = box19941_23_gram87_run0 := by decide +kernel

private theorem box19941_23_gram87_run : box19941_23_gram85_right.bind (run row19941Orientation.signs 25 0x61b460b42153b652b671a051534164b0612043ba60b471836052a3b150b140b1a1b481b3b07354b170b1b671b251b731b031) = box19941_23_gram87_run0 :=
  box19941_23_gram87_run0_eq

private def box19941_23_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram87_run0 0 0 3 11 (-134210777248265) false).map Grid.toRows)
private def box19941_23_gram87_left : Option (Grid 12) := box19941_23_gram87_leftRows.map Grid.ofRows
private theorem box19941_23_gram87_left_eq : splitChild? row19941Orientation.signs box19941_23_gram87_run0 0 0 3 11 (-134210777248265) false = box19941_23_gram87_left := by decide +kernel

private def box19941_23_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram87_run0 0 0 3 11 (-134210777248265) true).map Grid.toRows)
private def box19941_23_gram87_right : Option (Grid 12) := box19941_23_gram87_rightRows.map Grid.ofRows
private theorem box19941_23_gram87_right_eq : splitChild? row19941Orientation.signs box19941_23_gram87_run0 0 0 3 11 (-134210777248265) true = box19941_23_gram87_right := by decide +kernel

private def box19941_23_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram87_left.bind (run row19941Orientation.signs 32 0x809480a390626052923184b0213065203210a0b460b4918480a38173215350b140b1b03184b0321093b8a8b387b381b3a0b380b3b0732153a3b153b1a0b1b671b731b031))).map Grid.toRows)
private def box19941_23_gram88_run0 : Option (Grid 12) := box19941_23_gram88_run0Rows.map Grid.ofRows
private theorem box19941_23_gram88_run0_eq : (box19941_23_gram87_left.bind (run row19941Orientation.signs 32 0x809480a390626052923184b0213065203210a0b460b4918480a38173215350b140b1b03184b0321093b8a8b387b381b3a0b380b3b0732153a3b153b1a0b1b671b731b031)) = box19941_23_gram88_run0 := by decide +kernel

private def box19941_23_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram88_run0.bind (run row19941Orientation.signs 2 0x809480a3))).map Grid.toRows)
private def box19941_23_gram88_run32 : Option (Grid 12) := box19941_23_gram88_run32Rows.map Grid.ofRows
private theorem box19941_23_gram88_run32_eq : (box19941_23_gram88_run0.bind (run row19941Orientation.signs 2 0x809480a3)) = box19941_23_gram88_run32 := by decide +kernel

private theorem box19941_23_gram88_run : box19941_23_gram87_left.bind (run row19941Orientation.signs 34 0x809480a390626052923184b0213065203210a0b460b4918480a38173215350b140b1b03184b0321093b8a8b387b381b3a0b380b3b0732153a3b153b1a0b1b671b731b031) = box19941_23_gram88_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x809480a390626052923184b0213065203210a0b460b4918480a38173215350b140b1b03184b0321093b8a8b387b381b3a0b380b3b0732153a3b153b1a0b1b671b731b031 box19941_23_gram88_run0_eq (box19941_23_gram88_run32_eq)

def box19941_23_gram88 : Tree 12 := .close 34 0x809480a390626052923184b0213065203210a0b460b4918480a38173215350b140b1b03184b0321093b8a8b387b381b3a0b380b3b0732153a3b153b1a0b1b671b731b031
private theorem box19941_23_gram88_checked : box19941_23_gram88.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram87_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram88_run (by decide +kernel)

private def box19941_23_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram87_right.bind (run row19941Orientation.signs 19 0x6540652060b4b0545062b6526052653260b150b140b1b671b251b03164b02130632061203210))).map Grid.toRows)
private def box19941_23_gram89_run0 : Option (Grid 12) := box19941_23_gram89_run0Rows.map Grid.ofRows
private theorem box19941_23_gram89_run0_eq : (box19941_23_gram87_right.bind (run row19941Orientation.signs 19 0x6540652060b4b0545062b6526052653260b150b140b1b671b251b03164b02130632061203210)) = box19941_23_gram89_run0 := by decide +kernel

private theorem box19941_23_gram89_run : box19941_23_gram87_right.bind (run row19941Orientation.signs 19 0x6540652060b4b0545062b6526052653260b150b140b1b671b251b03164b02130632061203210) = box19941_23_gram89_run0 :=
  box19941_23_gram89_run0_eq

def box19941_23_gram89 : Tree 12 := .close 19 0x6540652060b4b0545062b6526052653260b150b140b1b671b251b03164b02130632061203210
private theorem box19941_23_gram89_checked : box19941_23_gram89.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram87_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram89_run (by decide +kernel)

def box19941_23_gram87 : Tree 12 := .split 25 0x61b460b42153b652b671a051534164b0612043ba60b471836052a3b150b140b1a1b481b3b07354b170b1b671b251b731b031 3 11 (-134210777248265) box19941_23_gram88 box19941_23_gram89
private theorem box19941_23_gram87_checked : box19941_23_gram87.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram85_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram87_run box19941_23_gram87_left_eq box19941_23_gram87_right_eq box19941_23_gram88_checked box19941_23_gram89_checked

def box19941_23_gram85 : Tree 12 := .split 3 0x612060b4b671 1 11 (54507337646093) box19941_23_gram86 box19941_23_gram87
private theorem box19941_23_gram85_checked : box19941_23_gram85.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram84_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram85_run box19941_23_gram85_left_eq box19941_23_gram85_right_eq box19941_23_gram86_checked box19941_23_gram87_checked

private theorem box19941_23_gram90_run : box19941_23_gram84_right.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram84_right :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram84_right

private def box19941_23_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram84_right 0 0 1 11 (54507337646093) false).map Grid.toRows)
private def box19941_23_gram90_left : Option (Grid 12) := box19941_23_gram90_leftRows.map Grid.ofRows
private theorem box19941_23_gram90_left_eq : splitChild? row19941Orientation.signs box19941_23_gram84_right 0 0 1 11 (54507337646093) false = box19941_23_gram90_left := by decide +kernel

private def box19941_23_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram84_right 0 0 1 11 (54507337646093) true).map Grid.toRows)
private def box19941_23_gram90_right : Option (Grid 12) := box19941_23_gram90_rightRows.map Grid.ofRows
private theorem box19941_23_gram90_right_eq : splitChild? row19941Orientation.signs box19941_23_gram84_right 0 0 1 11 (54507337646093) true = box19941_23_gram90_right := by decide +kernel

private def box19941_23_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram90_left.bind (run row19941Orientation.signs 16 0xb680b640869460526532635184b064b061b0b652605250b140b1b671b251b031))).map Grid.toRows)
private def box19941_23_gram91_run0 : Option (Grid 12) := box19941_23_gram91_run0Rows.map Grid.ofRows
private theorem box19941_23_gram91_run0_eq : (box19941_23_gram90_left.bind (run row19941Orientation.signs 16 0xb680b640869460526532635184b064b061b0b652605250b140b1b671b251b031)) = box19941_23_gram91_run0 := by decide +kernel

private theorem box19941_23_gram91_run : box19941_23_gram90_left.bind (run row19941Orientation.signs 16 0xb680b640869460526532635184b064b061b0b652605250b140b1b671b251b031) = box19941_23_gram91_run0 :=
  box19941_23_gram91_run0_eq

def box19941_23_gram91 : Tree 12 := .close 16 0xb680b640869460526532635184b064b061b0b652605250b140b1b671b251b031
private theorem box19941_23_gram91_checked : box19941_23_gram91.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram90_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram91_run (by decide +kernel)

private def box19941_23_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram90_right.bind (run row19941Orientation.signs 29 0x64b161b4b671612060b4b671612060b471836052653250b140b184b064b06320431081b3b073b652605254b170b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_23_gram92_run0 : Option (Grid 12) := box19941_23_gram92_run0Rows.map Grid.ofRows
private theorem box19941_23_gram92_run0_eq : (box19941_23_gram90_right.bind (run row19941Orientation.signs 29 0x64b161b4b671612060b4b671612060b471836052653250b140b184b064b06320431081b3b073b652605254b170b150b140b1b671b251b731b031)) = box19941_23_gram92_run0 := by decide +kernel

private theorem box19941_23_gram92_run : box19941_23_gram90_right.bind (run row19941Orientation.signs 29 0x64b161b4b671612060b4b671612060b471836052653250b140b184b064b06320431081b3b073b652605254b170b150b140b1b671b251b731b031) = box19941_23_gram92_run0 :=
  box19941_23_gram92_run0_eq

private def box19941_23_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram92_run0 0 0 3 11 (-134210777248265) false).map Grid.toRows)
private def box19941_23_gram92_left : Option (Grid 12) := box19941_23_gram92_leftRows.map Grid.ofRows
private theorem box19941_23_gram92_left_eq : splitChild? row19941Orientation.signs box19941_23_gram92_run0 0 0 3 11 (-134210777248265) false = box19941_23_gram92_left := by decide +kernel

private def box19941_23_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram92_run0 0 0 3 11 (-134210777248265) true).map Grid.toRows)
private def box19941_23_gram92_right : Option (Grid 12) := box19941_23_gram92_rightRows.map Grid.ofRows
private theorem box19941_23_gram92_right_eq : splitChild? row19941Orientation.signs box19941_23_gram92_run0 0 0 3 11 (-134210777248265) true = box19941_23_gram92_right := by decide +kernel

private def box19941_23_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram92_left.bind (run row19941Orientation.signs 32 0x809490626052653292b1b961b251923184b063b061b0b680b9402130632032109076b26561b460b486949184908480b381732153b6526052653264b163b150b140b19781b671b2519041b03184b021306120321093b860b4918487b381b380b3b073215353b1b671b731b031))).map Grid.toRows)
private def box19941_23_gram93_run0 : Option (Grid 12) := box19941_23_gram93_run0Rows.map Grid.ofRows
private theorem box19941_23_gram93_run0_eq : (box19941_23_gram92_left.bind (run row19941Orientation.signs 32 0x809490626052653292b1b961b251923184b063b061b0b680b9402130632032109076b26561b460b486949184908480b381732153b6526052653264b163b150b140b19781b671b2519041b03184b021306120321093b860b4918487b381b380b3b073215353b1b671b731b031)) = box19941_23_gram93_run0 := by decide +kernel

private def box19941_23_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram93_run0.bind (run row19941Orientation.signs 22 0x809490626052653292b1b961b251923184b063b061b0b680b9402130632032109076b26561b460b486949184))).map Grid.toRows)
private def box19941_23_gram93_run32 : Option (Grid 12) := box19941_23_gram93_run32Rows.map Grid.ofRows
private theorem box19941_23_gram93_run32_eq : (box19941_23_gram93_run0.bind (run row19941Orientation.signs 22 0x809490626052653292b1b961b251923184b063b061b0b680b9402130632032109076b26561b460b486949184)) = box19941_23_gram93_run32 := by decide +kernel

private theorem box19941_23_gram93_run : box19941_23_gram92_left.bind (run row19941Orientation.signs 54 0x809490626052653292b1b961b251923184b063b061b0b680b9402130632032109076b26561b460b486949184908480b381732153b6526052653264b163b150b140b19781b671b2519041b03184b021306120321093b860b4918487b381b380b3b073215353b1b671b731b031) = box19941_23_gram93_run32 :=
  run_from_eq row19941Orientation.signs 32 22 0x809490626052653292b1b961b251923184b063b061b0b680b9402130632032109076b26561b460b486949184908480b381732153b6526052653264b163b150b140b19781b671b2519041b03184b021306120321093b860b4918487b381b380b3b073215353b1b671b731b031 box19941_23_gram93_run0_eq (box19941_23_gram93_run32_eq)

def box19941_23_gram93 : Tree 12 := .close 54 0x809490626052653292b1b961b251923184b063b061b0b680b9402130632032109076b26561b460b486949184908480b381732153b6526052653264b163b150b140b19781b671b2519041b03184b021306120321093b860b4918487b381b380b3b073215353b1b671b731b031
private theorem box19941_23_gram93_checked : box19941_23_gram93.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram92_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram93_run (by decide +kernel)

private def box19941_23_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram92_right.bind (run row19941Orientation.signs 16 0x6532536063506540634065206320531060b45062605243b160b150b140b1b031))).map Grid.toRows)
private def box19941_23_gram94_run0 : Option (Grid 12) := box19941_23_gram94_run0Rows.map Grid.ofRows
private theorem box19941_23_gram94_run0_eq : (box19941_23_gram92_right.bind (run row19941Orientation.signs 16 0x6532536063506540634065206320531060b45062605243b160b150b140b1b031)) = box19941_23_gram94_run0 := by decide +kernel

private theorem box19941_23_gram94_run : box19941_23_gram92_right.bind (run row19941Orientation.signs 16 0x6532536063506540634065206320531060b45062605243b160b150b140b1b031) = box19941_23_gram94_run0 :=
  box19941_23_gram94_run0_eq

def box19941_23_gram94 : Tree 12 := .close 16 0x6532536063506540634065206320531060b45062605243b160b150b140b1b031
private theorem box19941_23_gram94_checked : box19941_23_gram94.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram92_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram94_run (by decide +kernel)

def box19941_23_gram92 : Tree 12 := .split 29 0x64b161b4b671612060b4b671612060b471836052653250b140b184b064b06320431081b3b073b652605254b170b150b140b1b671b251b731b031 3 11 (-134210777248265) box19941_23_gram93 box19941_23_gram94
private theorem box19941_23_gram92_checked : box19941_23_gram92.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram90_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram92_run box19941_23_gram92_left_eq box19941_23_gram92_right_eq box19941_23_gram93_checked box19941_23_gram94_checked

def box19941_23_gram90 : Tree 12 := .split 0 0x0 1 11 (54507337646093) box19941_23_gram91 box19941_23_gram92
private theorem box19941_23_gram90_checked : box19941_23_gram90.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram84_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram90_run box19941_23_gram90_left_eq box19941_23_gram90_right_eq box19941_23_gram91_checked box19941_23_gram92_checked

def box19941_23_gram84 : Tree 12 := .split 18 0x65326320605250b140b165716120b073605270b150b1b07370817183817387b381b3b731 4 11 (37428029159914) box19941_23_gram85 box19941_23_gram90
private theorem box19941_23_gram84_checked : box19941_23_gram84.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram83_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram84_run box19941_23_gram84_left_eq box19941_23_gram84_right_eq box19941_23_gram85_checked box19941_23_gram90_checked

private def box19941_23_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram83_right.bind (run row19941Orientation.signs 26 0xb680b6408694b65260526532b671635184b064b061b0b21080b321536052653250b140b1b6715341b031652050b4b04343b143ba))).map Grid.toRows)
private def box19941_23_gram95_run0 : Option (Grid 12) := box19941_23_gram95_run0Rows.map Grid.ofRows
private theorem box19941_23_gram95_run0_eq : (box19941_23_gram83_right.bind (run row19941Orientation.signs 26 0xb680b6408694b65260526532b671635184b064b061b0b21080b321536052653250b140b1b6715341b031652050b4b04343b143ba)) = box19941_23_gram95_run0 := by decide +kernel

private theorem box19941_23_gram95_run : box19941_23_gram83_right.bind (run row19941Orientation.signs 26 0xb680b6408694b65260526532b671635184b064b061b0b21080b321536052653250b140b1b6715341b031652050b4b04343b143ba) = box19941_23_gram95_run0 :=
  box19941_23_gram95_run0_eq

def box19941_23_gram95 : Tree 12 := .close 26 0xb680b6408694b65260526532b671635184b064b061b0b21080b321536052653250b140b1b6715341b031652050b4b04343b143ba
private theorem box19941_23_gram95_checked : box19941_23_gram95.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram83_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram95_run (by decide +kernel)

def box19941_23_gram83 : Tree 12 := .split 5 0xb65254b1b251b051b731 3 11 (-128517674419538) box19941_23_gram84 box19941_23_gram95
theorem box19941_23_gram83_checked : box19941_23_gram83.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram82_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram83_run box19941_23_gram83_left_eq box19941_23_gram83_right_eq box19941_23_gram84_checked box19941_23_gram95_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
