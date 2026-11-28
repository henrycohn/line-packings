module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.Bounds

/-! # Gram checks for row 19941 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_18_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram51_right.bind (run row19941Orientation.signs 2 0x708387b3))).map Grid.toRows)
private def box19941_18_gram71_run0 : Option (Grid 12) := box19941_18_gram71_run0Rows.map Grid.ofRows
private theorem box19941_18_gram71_run0_eq : (box19941_18_gram51_right.bind (run row19941Orientation.signs 2 0x708387b3)) = box19941_18_gram71_run0 := by decide +kernel

private theorem box19941_18_gram71_run : box19941_18_gram51_right.bind (run row19941Orientation.signs 2 0x708387b3) = box19941_18_gram71_run0 :=
  box19941_18_gram71_run0_eq

private def box19941_18_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram71_run0 0 0 4 11 (46314921535971) false).map Grid.toRows)
private def box19941_18_gram71_left : Option (Grid 12) := box19941_18_gram71_leftRows.map Grid.ofRows
private theorem box19941_18_gram71_left_eq : splitChild? row19941Orientation.signs box19941_18_gram71_run0 0 0 4 11 (46314921535971) false = box19941_18_gram71_left := by decide +kernel

private def box19941_18_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram71_run0 0 0 4 11 (46314921535971) true).map Grid.toRows)
private def box19941_18_gram71_right : Option (Grid 12) := box19941_18_gram71_rightRows.map Grid.ofRows
private theorem box19941_18_gram71_right_eq : splitChild? row19941Orientation.signs box19941_18_gram71_run0 0 0 4 11 (46314921535971) true = box19941_18_gram71_right := by decide +kernel

private theorem box19941_18_gram72_run : box19941_18_gram71_left.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram71_left :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram71_left

private def box19941_18_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram71_left 0 0 1 11 (57813678873000) false).map Grid.toRows)
private def box19941_18_gram72_left : Option (Grid 12) := box19941_18_gram72_leftRows.map Grid.ofRows
private theorem box19941_18_gram72_left_eq : splitChild? row19941Orientation.signs box19941_18_gram71_left 0 0 1 11 (57813678873000) false = box19941_18_gram72_left := by decide +kernel

private def box19941_18_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram71_left 0 0 1 11 (57813678873000) true).map Grid.toRows)
private def box19941_18_gram72_right : Option (Grid 12) := box19941_18_gram72_rightRows.map Grid.ofRows
private theorem box19941_18_gram72_right_eq : splitChild? row19941Orientation.signs box19941_18_gram71_left 0 0 1 11 (57813678873000) true = box19941_18_gram72_right := by decide +kernel

private def box19941_18_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram72_left.bind (run row19941Orientation.signs 5 0xb65254b1b251b051b731))).map Grid.toRows)
private def box19941_18_gram73_run0 : Option (Grid 12) := box19941_18_gram73_run0Rows.map Grid.ofRows
private theorem box19941_18_gram73_run0_eq : (box19941_18_gram72_left.bind (run row19941Orientation.signs 5 0xb65254b1b251b051b731)) = box19941_18_gram73_run0 := by decide +kernel

private theorem box19941_18_gram73_run : box19941_18_gram72_left.bind (run row19941Orientation.signs 5 0xb65254b1b251b051b731) = box19941_18_gram73_run0 :=
  box19941_18_gram73_run0_eq

private def box19941_18_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram73_run0 0 0 3 11 (-126806222895173) false).map Grid.toRows)
private def box19941_18_gram73_left : Option (Grid 12) := box19941_18_gram73_leftRows.map Grid.ofRows
private theorem box19941_18_gram73_left_eq : splitChild? row19941Orientation.signs box19941_18_gram73_run0 0 0 3 11 (-126806222895173) false = box19941_18_gram73_left := by decide +kernel

private def box19941_18_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram73_run0 0 0 3 11 (-126806222895173) true).map Grid.toRows)
private def box19941_18_gram73_right : Option (Grid 12) := box19941_18_gram73_rightRows.map Grid.ofRows
private theorem box19941_18_gram73_right_eq : splitChild? row19941Orientation.signs box19941_18_gram73_run0 0 0 3 11 (-126806222895173) true = box19941_18_gram73_right := by decide +kernel

private def box19941_18_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram73_left.bind (run row19941Orientation.signs 32 0x6531536065406130631061b460b460526532635164b061b0b6808694605265326351803164b061b081b360526532b67184b081b0652050b140b1b031b073708187b381b3b731))).map Grid.toRows)
private def box19941_18_gram74_run0 : Option (Grid 12) := box19941_18_gram74_run0Rows.map Grid.ofRows
private theorem box19941_18_gram74_run0_eq : (box19941_18_gram73_left.bind (run row19941Orientation.signs 32 0x6531536065406130631061b460b460526532635164b061b0b6808694605265326351803164b061b081b360526532b67184b081b0652050b140b1b031b073708187b381b3b731)) = box19941_18_gram74_run0 := by decide +kernel

private def box19941_18_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram74_run0.bind (run row19941Orientation.signs 3 0x653153606540))).map Grid.toRows)
private def box19941_18_gram74_run32 : Option (Grid 12) := box19941_18_gram74_run32Rows.map Grid.ofRows
private theorem box19941_18_gram74_run32_eq : (box19941_18_gram74_run0.bind (run row19941Orientation.signs 3 0x653153606540)) = box19941_18_gram74_run32 := by decide +kernel

private theorem box19941_18_gram74_run : box19941_18_gram73_left.bind (run row19941Orientation.signs 35 0x6531536065406130631061b460b460526532635164b061b0b6808694605265326351803164b061b081b360526532b67184b081b0652050b140b1b031b073708187b381b3b731) = box19941_18_gram74_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x6531536065406130631061b460b460526532635164b061b0b6808694605265326351803164b061b081b360526532b67184b081b0652050b140b1b031b073708187b381b3b731 box19941_18_gram74_run0_eq (box19941_18_gram74_run32_eq)

def box19941_18_gram74 : Tree 12 := .close 35 0x6531536065406130631061b460b460526532635164b061b0b6808694605265326351803164b061b081b360526532b67184b081b0652050b140b1b031b073708187b381b3b731
private theorem box19941_18_gram74_checked : box19941_18_gram74.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram73_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram74_run (by decide +kernel)

private def box19941_18_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram73_right.bind (run row19941Orientation.signs 6 0xb15353b1531050b1b031b073))).map Grid.toRows)
private def box19941_18_gram75_run0 : Option (Grid 12) := box19941_18_gram75_run0Rows.map Grid.ofRows
private theorem box19941_18_gram75_run0_eq : (box19941_18_gram73_right.bind (run row19941Orientation.signs 6 0xb15353b1531050b1b031b073)) = box19941_18_gram75_run0 := by decide +kernel

private theorem box19941_18_gram75_run : box19941_18_gram73_right.bind (run row19941Orientation.signs 6 0xb15353b1531050b1b031b073) = box19941_18_gram75_run0 :=
  box19941_18_gram75_run0_eq

def box19941_18_gram75 : Tree 12 := .close 6 0xb15353b1531050b1b031b073
private theorem box19941_18_gram75_checked : box19941_18_gram75.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram73_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram75_run (by decide +kernel)

def box19941_18_gram73 : Tree 12 := .split 5 0xb65254b1b251b051b731 3 11 (-126806222895173) box19941_18_gram74 box19941_18_gram75
private theorem box19941_18_gram73_checked : box19941_18_gram73.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram72_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram73_run box19941_18_gram73_left_eq box19941_18_gram73_right_eq box19941_18_gram74_checked box19941_18_gram75_checked

private def box19941_18_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram72_right.bind (run row19941Orientation.signs 4 0xb652b251b051b731))).map Grid.toRows)
private def box19941_18_gram76_run0 : Option (Grid 12) := box19941_18_gram76_run0Rows.map Grid.ofRows
private theorem box19941_18_gram76_run0_eq : (box19941_18_gram72_right.bind (run row19941Orientation.signs 4 0xb652b251b051b731)) = box19941_18_gram76_run0 := by decide +kernel

private theorem box19941_18_gram76_run : box19941_18_gram72_right.bind (run row19941Orientation.signs 4 0xb652b251b051b731) = box19941_18_gram76_run0 :=
  box19941_18_gram76_run0_eq

private def box19941_18_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram76_run0 0 0 3 11 (-126806222895173) false).map Grid.toRows)
private def box19941_18_gram76_left : Option (Grid 12) := box19941_18_gram76_leftRows.map Grid.ofRows
private theorem box19941_18_gram76_left_eq : splitChild? row19941Orientation.signs box19941_18_gram76_run0 0 0 3 11 (-126806222895173) false = box19941_18_gram76_left := by decide +kernel

private def box19941_18_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram76_run0 0 0 3 11 (-126806222895173) true).map Grid.toRows)
private def box19941_18_gram76_right : Option (Grid 12) := box19941_18_gram76_rightRows.map Grid.ofRows
private theorem box19941_18_gram76_right_eq : splitChild? row19941Orientation.signs box19941_18_gram76_run0 0 0 3 11 (-126806222895173) true = box19941_18_gram76_right := by decide +kernel

private def box19941_18_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram76_left.bind (run row19941Orientation.signs 16 0x605265326520b073605270b150b140b171838173b0737081657187b381b3b731))).map Grid.toRows)
private def box19941_18_gram77_run0 : Option (Grid 12) := box19941_18_gram77_run0Rows.map Grid.ofRows
private theorem box19941_18_gram77_run0_eq : (box19941_18_gram76_left.bind (run row19941Orientation.signs 16 0x605265326520b073605270b150b140b171838173b0737081657187b381b3b731)) = box19941_18_gram77_run0 := by decide +kernel

private theorem box19941_18_gram77_run : box19941_18_gram76_left.bind (run row19941Orientation.signs 16 0x605265326520b073605270b150b140b171838173b0737081657187b381b3b731) = box19941_18_gram77_run0 :=
  box19941_18_gram77_run0_eq

private def box19941_18_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram77_run0 0 0 4 11 (34816164198942) false).map Grid.toRows)
private def box19941_18_gram77_left : Option (Grid 12) := box19941_18_gram77_leftRows.map Grid.ofRows
private theorem box19941_18_gram77_left_eq : splitChild? row19941Orientation.signs box19941_18_gram77_run0 0 0 4 11 (34816164198942) false = box19941_18_gram77_left := by decide +kernel

private def box19941_18_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram77_run0 0 0 4 11 (34816164198942) true).map Grid.toRows)
private def box19941_18_gram77_right : Option (Grid 12) := box19941_18_gram77_rightRows.map Grid.ofRows
private theorem box19941_18_gram77_right_eq : splitChild? row19941Orientation.signs box19941_18_gram77_run0 0 0 4 11 (34816164198942) true = box19941_18_gram77_right := by decide +kernel

private def box19941_18_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram77_left.bind (run row19941Orientation.signs 12 0x60b4b67164b0612060b4a8b3b671a341a2b5a5b4a1b443b1))).map Grid.toRows)
private def box19941_18_gram78_run0 : Option (Grid 12) := box19941_18_gram78_run0Rows.map Grid.ofRows
private theorem box19941_18_gram78_run0_eq : (box19941_18_gram77_left.bind (run row19941Orientation.signs 12 0x60b4b67164b0612060b4a8b3b671a341a2b5a5b4a1b443b1)) = box19941_18_gram78_run0 := by decide +kernel

private theorem box19941_18_gram78_run : box19941_18_gram77_left.bind (run row19941Orientation.signs 12 0x60b4b67164b0612060b4a8b3b671a341a2b5a5b4a1b443b1) = box19941_18_gram78_run0 :=
  box19941_18_gram78_run0_eq

private def box19941_18_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram78_run0 0 0 1 11 (63563057541514) false).map Grid.toRows)
private def box19941_18_gram78_left : Option (Grid 12) := box19941_18_gram78_leftRows.map Grid.ofRows
private theorem box19941_18_gram78_left_eq : splitChild? row19941Orientation.signs box19941_18_gram78_run0 0 0 1 11 (63563057541514) false = box19941_18_gram78_left := by decide +kernel

private def box19941_18_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram78_run0 0 0 1 11 (63563057541514) true).map Grid.toRows)
private def box19941_18_gram78_right : Option (Grid 12) := box19941_18_gram78_rightRows.map Grid.ofRows
private theorem box19941_18_gram78_right_eq : splitChild? row19941Orientation.signs box19941_18_gram78_run0 0 0 1 11 (63563057541514) true = box19941_18_gram78_right := by decide +kernel

private def box19941_18_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram78_left.bind (run row19941Orientation.signs 32 0x809480a39062923184b02130321093b860b49184a0b380a32153a0b1b05184b0b680b94090625062b051534143ba928660b48694a8b382a3a2535062a051a341903184b064b0b680321060b4869491842153605250b140b1435184b064b0a5b4a1b4b073b652605254b150b140b1b671b251b051b7316120))).map Grid.toRows)
private def box19941_18_gram79_run0 : Option (Grid 12) := box19941_18_gram79_run0Rows.map Grid.ofRows
private theorem box19941_18_gram79_run0_eq : (box19941_18_gram78_left.bind (run row19941Orientation.signs 32 0x809480a39062923184b02130321093b860b49184a0b380a32153a0b1b05184b0b680b94090625062b051534143ba928660b48694a8b382a3a2535062a051a341903184b064b0b680321060b4869491842153605250b140b1435184b064b0a5b4a1b4b073b652605254b150b140b1b671b251b051b7316120)) = box19941_18_gram79_run0 := by decide +kernel

private def box19941_18_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram79_run0.bind (run row19941Orientation.signs 28 0x809480a39062923184b02130321093b860b49184a0b380a32153a0b1b05184b0b680b94090625062b051534143ba928660b48694a8b382a3))).map Grid.toRows)
private def box19941_18_gram79_run32 : Option (Grid 12) := box19941_18_gram79_run32Rows.map Grid.ofRows
private theorem box19941_18_gram79_run32_eq : (box19941_18_gram79_run0.bind (run row19941Orientation.signs 28 0x809480a39062923184b02130321093b860b49184a0b380a32153a0b1b05184b0b680b94090625062b051534143ba928660b48694a8b382a3)) = box19941_18_gram79_run32 := by decide +kernel

private theorem box19941_18_gram79_run : box19941_18_gram78_left.bind (run row19941Orientation.signs 60 0x809480a39062923184b02130321093b860b49184a0b380a32153a0b1b05184b0b680b94090625062b051534143ba928660b48694a8b382a3a2535062a051a341903184b064b0b680321060b4869491842153605250b140b1435184b064b0a5b4a1b4b073b652605254b150b140b1b671b251b051b7316120) = box19941_18_gram79_run32 :=
  run_from_eq row19941Orientation.signs 32 28 0x809480a39062923184b02130321093b860b49184a0b380a32153a0b1b05184b0b680b94090625062b051534143ba928660b48694a8b382a3a2535062a051a341903184b064b0b680321060b4869491842153605250b140b1435184b064b0a5b4a1b4b073b652605254b150b140b1b671b251b051b7316120 box19941_18_gram79_run0_eq (box19941_18_gram79_run32_eq)

def box19941_18_gram79 : Tree 12 := .close 60 0x809480a39062923184b02130321093b860b49184a0b380a32153a0b1b05184b0b680b94090625062b051534143ba928660b48694a8b382a3a2535062a051a341903184b064b0b680321060b4869491842153605250b140b1435184b064b0a5b4a1b4b073b652605254b150b140b1b671b251b051b7316120
private theorem box19941_18_gram79_checked : box19941_18_gram79.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram78_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram79_run (by decide +kernel)

private def box19941_18_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram78_right.bind (run row19941Orientation.signs 32 0x409880949062605240b1b05184b06520928660b48694b05482a380a3a2535062a05153419031403184b064b0b680321043bab6a760b486949184b654a8b3a0b380a3215360526532a0b150b1a671a051a3415341403184b064b06320612043bab6a7a5b4a1b460b4a8b3b073605254b1a3b143b150b140b1b671a671b051b7316120))).map Grid.toRows)
private def box19941_18_gram80_run0 : Option (Grid 12) := box19941_18_gram80_run0Rows.map Grid.ofRows
private theorem box19941_18_gram80_run0_eq : (box19941_18_gram78_right.bind (run row19941Orientation.signs 32 0x409880949062605240b1b05184b06520928660b48694b05482a380a3a2535062a05153419031403184b064b0b680321043bab6a760b486949184b654a8b3a0b380a3215360526532a0b150b1a671a051a3415341403184b064b06320612043bab6a7a5b4a1b460b4a8b3b073605254b1a3b143b150b140b1b671a671b051b7316120)) = box19941_18_gram80_run0 := by decide +kernel

private def box19941_18_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram80_run0.bind (run row19941Orientation.signs 32 0x409880949062605240b1b05184b06520928660b48694b05482a380a3a2535062a05153419031403184b064b0b680321043bab6a760b486949184b654a8b3a0b380a3))).map Grid.toRows)
private def box19941_18_gram80_run32 : Option (Grid 12) := box19941_18_gram80_run32Rows.map Grid.ofRows
private theorem box19941_18_gram80_run32_eq : (box19941_18_gram80_run0.bind (run row19941Orientation.signs 32 0x409880949062605240b1b05184b06520928660b48694b05482a380a3a2535062a05153419031403184b064b0b680321043bab6a760b486949184b654a8b3a0b380a3)) = box19941_18_gram80_run32 := by decide +kernel

private def box19941_18_gram80_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram80_run32.bind (run row19941Orientation.signs 1 0x4098))).map Grid.toRows)
private def box19941_18_gram80_run64 : Option (Grid 12) := box19941_18_gram80_run64Rows.map Grid.ofRows
private theorem box19941_18_gram80_run64_eq : (box19941_18_gram80_run32.bind (run row19941Orientation.signs 1 0x4098)) = box19941_18_gram80_run64 := by decide +kernel

private theorem box19941_18_gram80_run : box19941_18_gram78_right.bind (run row19941Orientation.signs 65 0x409880949062605240b1b05184b06520928660b48694b05482a380a3a2535062a05153419031403184b064b0b680321043bab6a760b486949184b654a8b3a0b380a3215360526532a0b150b1a671a051a3415341403184b064b06320612043bab6a7a5b4a1b460b4a8b3b073605254b1a3b143b150b140b1b671a671b051b7316120) = box19941_18_gram80_run64 :=
  run_from_eq row19941Orientation.signs 32 33 0x409880949062605240b1b05184b06520928660b48694b05482a380a3a2535062a05153419031403184b064b0b680321043bab6a760b486949184b654a8b3a0b380a3215360526532a0b150b1a671a051a3415341403184b064b06320612043bab6a7a5b4a1b460b4a8b3b073605254b1a3b143b150b140b1b671a671b051b7316120 box19941_18_gram80_run0_eq (run_from_eq row19941Orientation.signs 32 1 0x409880949062605240b1b05184b06520928660b48694b05482a380a3a2535062a05153419031403184b064b0b680321043bab6a760b486949184b654a8b3a0b380a3 box19941_18_gram80_run32_eq (box19941_18_gram80_run64_eq))

def box19941_18_gram80 : Tree 12 := .close 65 0x409880949062605240b1b05184b06520928660b48694b05482a380a3a2535062a05153419031403184b064b0b680321043bab6a760b486949184b654a8b3a0b380a3215360526532a0b150b1a671a051a3415341403184b064b06320612043bab6a7a5b4a1b460b4a8b3b073605254b1a3b143b150b140b1b671a671b051b7316120
private theorem box19941_18_gram80_checked : box19941_18_gram80.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram78_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram80_run (by decide +kernel)

def box19941_18_gram78 : Tree 12 := .split 12 0x60b4b67164b0612060b4a8b3b671a341a2b5a5b4a1b443b1 1 11 (63563057541514) box19941_18_gram79 box19941_18_gram80
private theorem box19941_18_gram78_checked : box19941_18_gram78.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram77_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram78_run box19941_18_gram78_left_eq box19941_18_gram78_right_eq box19941_18_gram79_checked box19941_18_gram80_checked

private def box19941_18_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram77_right.bind (run row19941Orientation.signs 3 0x6120a051a1b4))).map Grid.toRows)
private def box19941_18_gram81_run0 : Option (Grid 12) := box19941_18_gram81_run0Rows.map Grid.ofRows
private theorem box19941_18_gram81_run0_eq : (box19941_18_gram77_right.bind (run row19941Orientation.signs 3 0x6120a051a1b4)) = box19941_18_gram81_run0 := by decide +kernel

private theorem box19941_18_gram81_run : box19941_18_gram77_right.bind (run row19941Orientation.signs 3 0x6120a051a1b4) = box19941_18_gram81_run0 :=
  box19941_18_gram81_run0_eq

private def box19941_18_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram81_run0 0 0 1 11 (63563057541514) false).map Grid.toRows)
private def box19941_18_gram81_left : Option (Grid 12) := box19941_18_gram81_leftRows.map Grid.ofRows
private theorem box19941_18_gram81_left_eq : splitChild? row19941Orientation.signs box19941_18_gram81_run0 0 0 1 11 (63563057541514) false = box19941_18_gram81_left := by decide +kernel

private def box19941_18_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram81_run0 0 0 1 11 (63563057541514) true).map Grid.toRows)
private def box19941_18_gram81_right : Option (Grid 12) := box19941_18_gram81_rightRows.map Grid.ofRows
private theorem box19941_18_gram81_right_eq : splitChild? row19941Orientation.signs box19941_18_gram81_run0 0 0 1 11 (63563057541514) true = box19941_18_gram81_right := by decide +kernel

private def box19941_18_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram81_left.bind (run row19941Orientation.signs 32 0x809490629271976161b0b63061b460b491849764b05184b064b0b680b6a763758694b0545062a6b164b1b68065206120b6a761b460b4869484b064b0b680a630a0b48694605264b150b140b1a05184b06320612075ba74baa5b4a1b461b460b4b073b652605274b164b154b1a3b150b140b1b671b251b051b731))).map Grid.toRows)
private def box19941_18_gram82_run0 : Option (Grid 12) := box19941_18_gram82_run0Rows.map Grid.ofRows
private theorem box19941_18_gram82_run0_eq : (box19941_18_gram81_left.bind (run row19941Orientation.signs 32 0x809490629271976161b0b63061b460b491849764b05184b064b0b680b6a763758694b0545062a6b164b1b68065206120b6a761b460b4869484b064b0b680a630a0b48694605264b150b140b1a05184b06320612075ba74baa5b4a1b461b460b4b073b652605274b164b154b1a3b150b140b1b671b251b051b731)) = box19941_18_gram82_run0 := by decide +kernel

private def box19941_18_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram82_run0.bind (run row19941Orientation.signs 29 0x809490629271976161b0b63061b460b491849764b05184b064b0b680b6a763758694b0545062a6b164b1b68065206120b6a761b460b4869484b0))).map Grid.toRows)
private def box19941_18_gram82_run32 : Option (Grid 12) := box19941_18_gram82_run32Rows.map Grid.ofRows
private theorem box19941_18_gram82_run32_eq : (box19941_18_gram82_run0.bind (run row19941Orientation.signs 29 0x809490629271976161b0b63061b460b491849764b05184b064b0b680b6a763758694b0545062a6b164b1b68065206120b6a761b460b4869484b0)) = box19941_18_gram82_run32 := by decide +kernel

private theorem box19941_18_gram82_run : box19941_18_gram81_left.bind (run row19941Orientation.signs 61 0x809490629271976161b0b63061b460b491849764b05184b064b0b680b6a763758694b0545062a6b164b1b68065206120b6a761b460b4869484b064b0b680a630a0b48694605264b150b140b1a05184b06320612075ba74baa5b4a1b461b460b4b073b652605274b164b154b1a3b150b140b1b671b251b051b731) = box19941_18_gram82_run32 :=
  run_from_eq row19941Orientation.signs 32 29 0x809490629271976161b0b63061b460b491849764b05184b064b0b680b6a763758694b0545062a6b164b1b68065206120b6a761b460b4869484b064b0b680a630a0b48694605264b150b140b1a05184b06320612075ba74baa5b4a1b461b460b4b073b652605274b164b154b1a3b150b140b1b671b251b051b731 box19941_18_gram82_run0_eq (box19941_18_gram82_run32_eq)

def box19941_18_gram82 : Tree 12 := .close 61 0x809490629271976161b0b63061b460b491849764b05184b064b0b680b6a763758694b0545062a6b164b1b68065206120b6a761b460b4869484b064b0b680a630a0b48694605264b150b140b1a05184b06320612075ba74baa5b4a1b461b460b4b073b652605274b164b154b1a3b150b140b1b671b251b051b731
private theorem box19941_18_gram82_checked : box19941_18_gram82.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram81_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram82_run (by decide +kernel)

private def box19941_18_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram81_right.bind (run row19941Orientation.signs 32 0x809490629271976161b0b63061b460b491849764b054506284b064b0b680b6a760b48694b05480a3506264b0b680a630b6a760b48694a8b36052653264b1a3b150b140b1b671a05184b0a6306320612074baa5b4a1b461b4a0b460b481b3b073b652605274b164b154b1a3b1a0b150b140b1b671b251b051b731))).map Grid.toRows)
private def box19941_18_gram83_run0 : Option (Grid 12) := box19941_18_gram83_run0Rows.map Grid.ofRows
private theorem box19941_18_gram83_run0_eq : (box19941_18_gram81_right.bind (run row19941Orientation.signs 32 0x809490629271976161b0b63061b460b491849764b054506284b064b0b680b6a760b48694b05480a3506264b0b680a630b6a760b48694a8b36052653264b1a3b150b140b1b671a05184b0a6306320612074baa5b4a1b461b4a0b460b481b3b073b652605274b164b154b1a3b1a0b150b140b1b671b251b051b731)) = box19941_18_gram83_run0 := by decide +kernel

private def box19941_18_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram83_run0.bind (run row19941Orientation.signs 29 0x809490629271976161b0b63061b460b491849764b054506284b064b0b680b6a760b48694b05480a3506264b0b680a630b6a760b48694a8b36052))).map Grid.toRows)
private def box19941_18_gram83_run32 : Option (Grid 12) := box19941_18_gram83_run32Rows.map Grid.ofRows
private theorem box19941_18_gram83_run32_eq : (box19941_18_gram83_run0.bind (run row19941Orientation.signs 29 0x809490629271976161b0b63061b460b491849764b054506284b064b0b680b6a760b48694b05480a3506264b0b680a630b6a760b48694a8b36052)) = box19941_18_gram83_run32 := by decide +kernel

private theorem box19941_18_gram83_run : box19941_18_gram81_right.bind (run row19941Orientation.signs 61 0x809490629271976161b0b63061b460b491849764b054506284b064b0b680b6a760b48694b05480a3506264b0b680a630b6a760b48694a8b36052653264b1a3b150b140b1b671a05184b0a6306320612074baa5b4a1b461b4a0b460b481b3b073b652605274b164b154b1a3b1a0b150b140b1b671b251b051b731) = box19941_18_gram83_run32 :=
  run_from_eq row19941Orientation.signs 32 29 0x809490629271976161b0b63061b460b491849764b054506284b064b0b680b6a760b48694b05480a3506264b0b680a630b6a760b48694a8b36052653264b1a3b150b140b1b671a05184b0a6306320612074baa5b4a1b461b4a0b460b481b3b073b652605274b164b154b1a3b1a0b150b140b1b671b251b051b731 box19941_18_gram83_run0_eq (box19941_18_gram83_run32_eq)

def box19941_18_gram83 : Tree 12 := .close 61 0x809490629271976161b0b63061b460b491849764b054506284b064b0b680b6a760b48694b05480a3506264b0b680a630b6a760b48694a8b36052653264b1a3b150b140b1b671a05184b0a6306320612074baa5b4a1b461b4a0b460b481b3b073b652605274b164b154b1a3b1a0b150b140b1b671b251b051b731
private theorem box19941_18_gram83_checked : box19941_18_gram83.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram81_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram83_run (by decide +kernel)

def box19941_18_gram81 : Tree 12 := .split 3 0x6120a051a1b4 1 11 (63563057541514) box19941_18_gram82 box19941_18_gram83
private theorem box19941_18_gram81_checked : box19941_18_gram81.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram77_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram81_run box19941_18_gram81_left_eq box19941_18_gram81_right_eq box19941_18_gram82_checked box19941_18_gram83_checked

def box19941_18_gram77 : Tree 12 := .split 16 0x605265326520b073605270b150b140b171838173b0737081657187b381b3b731 4 11 (34816164198942) box19941_18_gram78 box19941_18_gram81
private theorem box19941_18_gram77_checked : box19941_18_gram77.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram76_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram77_run box19941_18_gram77_left_eq box19941_18_gram77_right_eq box19941_18_gram78_checked box19941_18_gram81_checked

private def box19941_18_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram76_right.bind (run row19941Orientation.signs 32 0x9084906490626052653263519231903164b061b0b680321060b486949384918481b32153b6526052653243b1b671b25184b064b081b061b02150b7305310431080b3605270b150b140b1b6716571b031b073708181b3))).map Grid.toRows)
private def box19941_18_gram84_run0 : Option (Grid 12) := box19941_18_gram84_run0Rows.map Grid.ofRows
private theorem box19941_18_gram84_run0_eq : (box19941_18_gram76_right.bind (run row19941Orientation.signs 32 0x9084906490626052653263519231903164b061b0b680321060b486949384918481b32153b6526052653243b1b671b25184b064b081b061b02150b7305310431080b3605270b150b140b1b6716571b031b073708181b3)) = box19941_18_gram84_run0 := by decide +kernel

private def box19941_18_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram84_run0.bind (run row19941Orientation.signs 11 0x9084906490626052653263519231903164b061b0b680))).map Grid.toRows)
private def box19941_18_gram84_run32 : Option (Grid 12) := box19941_18_gram84_run32Rows.map Grid.ofRows
private theorem box19941_18_gram84_run32_eq : (box19941_18_gram84_run0.bind (run row19941Orientation.signs 11 0x9084906490626052653263519231903164b061b0b680)) = box19941_18_gram84_run32 := by decide +kernel

private theorem box19941_18_gram84_run : box19941_18_gram76_right.bind (run row19941Orientation.signs 43 0x9084906490626052653263519231903164b061b0b680321060b486949384918481b32153b6526052653243b1b671b25184b064b081b061b02150b7305310431080b3605270b150b140b1b6716571b031b073708181b3) = box19941_18_gram84_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0x9084906490626052653263519231903164b061b0b680321060b486949384918481b32153b6526052653243b1b671b25184b064b081b061b02150b7305310431080b3605270b150b140b1b6716571b031b073708181b3 box19941_18_gram84_run0_eq (box19941_18_gram84_run32_eq)

def box19941_18_gram84 : Tree 12 := .close 43 0x9084906490626052653263519231903164b061b0b680321060b486949384918481b32153b6526052653243b1b671b25184b064b081b061b02150b7305310431080b3605270b150b140b1b6716571b031b073708181b3
private theorem box19941_18_gram84_checked : box19941_18_gram84.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram76_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram84_run (by decide +kernel)

def box19941_18_gram76 : Tree 12 := .split 4 0xb652b251b051b731 3 11 (-126806222895173) box19941_18_gram77 box19941_18_gram84
private theorem box19941_18_gram76_checked : box19941_18_gram76.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram72_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram76_run box19941_18_gram76_left_eq box19941_18_gram76_right_eq box19941_18_gram77_checked box19941_18_gram84_checked

def box19941_18_gram72 : Tree 12 := .split 0 0x0 1 11 (57813678873000) box19941_18_gram73 box19941_18_gram76
private theorem box19941_18_gram72_checked : box19941_18_gram72.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram71_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram72_run box19941_18_gram72_left_eq box19941_18_gram72_right_eq box19941_18_gram73_checked box19941_18_gram76_checked

private theorem box19941_18_gram85_run : box19941_18_gram71_right.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram71_right :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram71_right

private def box19941_18_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram71_right 0 0 1 11 (57813678873000) false).map Grid.toRows)
private def box19941_18_gram85_left : Option (Grid 12) := box19941_18_gram85_leftRows.map Grid.ofRows
private theorem box19941_18_gram85_left_eq : splitChild? row19941Orientation.signs box19941_18_gram71_right 0 0 1 11 (57813678873000) false = box19941_18_gram85_left := by decide +kernel

private def box19941_18_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram71_right 0 0 1 11 (57813678873000) true).map Grid.toRows)
private def box19941_18_gram85_right : Option (Grid 12) := box19941_18_gram85_rightRows.map Grid.ofRows
private theorem box19941_18_gram85_right_eq : splitChild? row19941Orientation.signs box19941_18_gram71_right 0 0 1 11 (57813678873000) true = box19941_18_gram85_right := by decide +kernel

private def box19941_18_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram85_left.bind (run row19941Orientation.signs 10 0xb073705175baa5b1a1b4b65254b1b251b051b731))).map Grid.toRows)
private def box19941_18_gram86_run0 : Option (Grid 12) := box19941_18_gram86_run0Rows.map Grid.ofRows
private theorem box19941_18_gram86_run0_eq : (box19941_18_gram85_left.bind (run row19941Orientation.signs 10 0xb073705175baa5b1a1b4b65254b1b251b051b731)) = box19941_18_gram86_run0 := by decide +kernel

private theorem box19941_18_gram86_run : box19941_18_gram85_left.bind (run row19941Orientation.signs 10 0xb073705175baa5b1a1b4b65254b1b251b051b731) = box19941_18_gram86_run0 :=
  box19941_18_gram86_run0_eq

private def box19941_18_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram86_run0 0 0 3 11 (-126806222895173) false).map Grid.toRows)
private def box19941_18_gram86_left : Option (Grid 12) := box19941_18_gram86_leftRows.map Grid.ofRows
private theorem box19941_18_gram86_left_eq : splitChild? row19941Orientation.signs box19941_18_gram86_run0 0 0 3 11 (-126806222895173) false = box19941_18_gram86_left := by decide +kernel

private def box19941_18_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram86_run0 0 0 3 11 (-126806222895173) true).map Grid.toRows)
private def box19941_18_gram86_right : Option (Grid 12) := box19941_18_gram86_rightRows.map Grid.ofRows
private theorem box19941_18_gram86_right_eq : splitChild? row19941Orientation.signs box19941_18_gram86_run0 0 0 3 11 (-126806222895173) true = box19941_18_gram86_right := by decide +kernel

private def box19941_18_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram86_left.bind (run row19941Orientation.signs 32 0x654065306310531061b460b450626052653260b1b6a1635161b0b68061b4869460526532b6a1a6716351803164b061b0b68061b4869481b360526532b671635184b064b081b061b06052653250b140b1b6716571b03171bab073b731))).map Grid.toRows)
private def box19941_18_gram87_run0 : Option (Grid 12) := box19941_18_gram87_run0Rows.map Grid.ofRows
private theorem box19941_18_gram87_run0_eq : (box19941_18_gram86_left.bind (run row19941Orientation.signs 32 0x654065306310531061b460b450626052653260b1b6a1635161b0b68061b4869460526532b6a1a6716351803164b061b0b68061b4869481b360526532b671635184b064b081b061b06052653250b140b1b6716571b03171bab073b731)) = box19941_18_gram87_run0 := by decide +kernel

private def box19941_18_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram87_run0.bind (run row19941Orientation.signs 14 0x654065306310531061b460b450626052653260b1b6a1635161b0b680))).map Grid.toRows)
private def box19941_18_gram87_run32 : Option (Grid 12) := box19941_18_gram87_run32Rows.map Grid.ofRows
private theorem box19941_18_gram87_run32_eq : (box19941_18_gram87_run0.bind (run row19941Orientation.signs 14 0x654065306310531061b460b450626052653260b1b6a1635161b0b680)) = box19941_18_gram87_run32 := by decide +kernel

private theorem box19941_18_gram87_run : box19941_18_gram86_left.bind (run row19941Orientation.signs 46 0x654065306310531061b460b450626052653260b1b6a1635161b0b68061b4869460526532b6a1a6716351803164b061b0b68061b4869481b360526532b671635184b064b081b061b06052653250b140b1b6716571b03171bab073b731) = box19941_18_gram87_run32 :=
  run_from_eq row19941Orientation.signs 32 14 0x654065306310531061b460b450626052653260b1b6a1635161b0b68061b4869460526532b6a1a6716351803164b061b0b68061b4869481b360526532b671635184b064b081b061b06052653250b140b1b6716571b03171bab073b731 box19941_18_gram87_run0_eq (box19941_18_gram87_run32_eq)

def box19941_18_gram87 : Tree 12 := .close 46 0x654065306310531061b460b450626052653260b1b6a1635161b0b68061b4869460526532b6a1a6716351803164b061b0b68061b4869481b360526532b671635184b064b081b061b06052653250b140b1b6716571b03171bab073b731
private theorem box19941_18_gram87_checked : box19941_18_gram87.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram86_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram87_run (by decide +kernel)

private def box19941_18_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram86_right.bind (run row19941Orientation.signs 5 0xb15353b1531050b1b031))).map Grid.toRows)
private def box19941_18_gram88_run0 : Option (Grid 12) := box19941_18_gram88_run0Rows.map Grid.ofRows
private theorem box19941_18_gram88_run0_eq : (box19941_18_gram86_right.bind (run row19941Orientation.signs 5 0xb15353b1531050b1b031)) = box19941_18_gram88_run0 := by decide +kernel

private theorem box19941_18_gram88_run : box19941_18_gram86_right.bind (run row19941Orientation.signs 5 0xb15353b1531050b1b031) = box19941_18_gram88_run0 :=
  box19941_18_gram88_run0_eq

def box19941_18_gram88 : Tree 12 := .close 5 0xb15353b1531050b1b031
private theorem box19941_18_gram88_checked : box19941_18_gram88.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram86_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram88_run (by decide +kernel)

def box19941_18_gram86 : Tree 12 := .split 10 0xb073705175baa5b1a1b4b65254b1b251b051b731 3 11 (-126806222895173) box19941_18_gram87 box19941_18_gram88
private theorem box19941_18_gram86_checked : box19941_18_gram86.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram85_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram86_run box19941_18_gram86_left_eq box19941_18_gram86_right_eq box19941_18_gram87_checked box19941_18_gram88_checked

private def box19941_18_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram85_right.bind (run row19941Orientation.signs 22 0x65326320605250b1b6716571b07370b1705175bab073a5b1705175ba71baa5b4a1b4b65254b1b251b051b731))).map Grid.toRows)
private def box19941_18_gram89_run0 : Option (Grid 12) := box19941_18_gram89_run0Rows.map Grid.ofRows
private theorem box19941_18_gram89_run0_eq : (box19941_18_gram85_right.bind (run row19941Orientation.signs 22 0x65326320605250b1b6716571b07370b1705175bab073a5b1705175ba71baa5b4a1b4b65254b1b251b051b731)) = box19941_18_gram89_run0 := by decide +kernel

private theorem box19941_18_gram89_run : box19941_18_gram85_right.bind (run row19941Orientation.signs 22 0x65326320605250b1b6716571b07370b1705175bab073a5b1705175ba71baa5b4a1b4b65254b1b251b051b731) = box19941_18_gram89_run0 :=
  box19941_18_gram89_run0_eq

private def box19941_18_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram89_run0 0 0 3 11 (-126806222895173) false).map Grid.toRows)
private def box19941_18_gram89_left : Option (Grid 12) := box19941_18_gram89_leftRows.map Grid.ofRows
private theorem box19941_18_gram89_left_eq : splitChild? row19941Orientation.signs box19941_18_gram89_run0 0 0 3 11 (-126806222895173) false = box19941_18_gram89_left := by decide +kernel

private def box19941_18_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram89_run0 0 0 3 11 (-126806222895173) true).map Grid.toRows)
private def box19941_18_gram89_right : Option (Grid 12) := box19941_18_gram89_rightRows.map Grid.ofRows
private theorem box19941_18_gram89_right_eq : splitChild? row19941Orientation.signs box19941_18_gram89_run0 0 0 3 11 (-126806222895173) true = box19941_18_gram89_right := by decide +kernel

private def box19941_18_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram89_left.bind (run row19941Orientation.signs 6 0x605250b171ba81b3b073b731))).map Grid.toRows)
private def box19941_18_gram90_run0 : Option (Grid 12) := box19941_18_gram90_run0Rows.map Grid.ofRows
private theorem box19941_18_gram90_run0_eq : (box19941_18_gram89_left.bind (run row19941Orientation.signs 6 0x605250b171ba81b3b073b731)) = box19941_18_gram90_run0 := by decide +kernel

private theorem box19941_18_gram90_run : box19941_18_gram89_left.bind (run row19941Orientation.signs 6 0x605250b171ba81b3b073b731) = box19941_18_gram90_run0 :=
  box19941_18_gram90_run0_eq

private def box19941_18_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram90_run0 0 0 4 11 (57813678873000) false).map Grid.toRows)
private def box19941_18_gram90_left : Option (Grid 12) := box19941_18_gram90_leftRows.map Grid.ofRows
private theorem box19941_18_gram90_left_eq : splitChild? row19941Orientation.signs box19941_18_gram90_run0 0 0 4 11 (57813678873000) false = box19941_18_gram90_left := by decide +kernel

private def box19941_18_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram90_run0 0 0 4 11 (57813678873000) true).map Grid.toRows)
private def box19941_18_gram90_right : Option (Grid 12) := box19941_18_gram90_rightRows.map Grid.ofRows
private theorem box19941_18_gram90_right_eq : splitChild? row19941Orientation.signs box19941_18_gram90_run0 0 0 4 11 (57813678873000) true = box19941_18_gram90_right := by decide +kernel

private def box19941_18_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram90_left.bind (run row19941Orientation.signs 20 0xb6a7a65361526532637061b460b4b671612060b464b1a3b1b671703184b071baa5b4a1b454b140b1))).map Grid.toRows)
private def box19941_18_gram91_run0 : Option (Grid 12) := box19941_18_gram91_run0Rows.map Grid.ofRows
private theorem box19941_18_gram91_run0_eq : (box19941_18_gram90_left.bind (run row19941Orientation.signs 20 0xb6a7a65361526532637061b460b4b671612060b464b1a3b1b671703184b071baa5b4a1b454b140b1)) = box19941_18_gram91_run0 := by decide +kernel

private theorem box19941_18_gram91_run : box19941_18_gram90_left.bind (run row19941Orientation.signs 20 0xb6a7a65361526532637061b460b4b671612060b464b1a3b1b671703184b071baa5b4a1b454b140b1) = box19941_18_gram91_run0 :=
  box19941_18_gram91_run0_eq

private def box19941_18_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram91_run0 0 0 1 11 (63563057541514) false).map Grid.toRows)
private def box19941_18_gram91_left : Option (Grid 12) := box19941_18_gram91_leftRows.map Grid.ofRows
private theorem box19941_18_gram91_left_eq : splitChild? row19941Orientation.signs box19941_18_gram91_run0 0 0 1 11 (63563057541514) false = box19941_18_gram91_left := by decide +kernel

private def box19941_18_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram91_run0 0 0 1 11 (63563057541514) true).map Grid.toRows)
private def box19941_18_gram91_right : Option (Grid 12) := box19941_18_gram91_rightRows.map Grid.ofRows
private theorem box19941_18_gram91_right_eq : splitChild? row19941Orientation.signs box19941_18_gram91_run0 0 0 1 11 (63563057541514) true = box19941_18_gram91_right := by decide +kernel

private def box19941_18_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram91_left.bind (run row19941Orientation.signs 32 0x80949062927197617261613061b460b491849764b654653264b1b6a184b063706130637561b460b46052653275b150b140b1b6a17031b6806370612075ba74ba71baa1b461b460b48694b073605274b164b150b140b1b671b051b731))).map Grid.toRows)
private def box19941_18_gram92_run0 : Option (Grid 12) := box19941_18_gram92_run0Rows.map Grid.ofRows
private theorem box19941_18_gram92_run0_eq : (box19941_18_gram91_left.bind (run row19941Orientation.signs 32 0x80949062927197617261613061b460b491849764b654653264b1b6a184b063706130637561b460b46052653275b150b140b1b6a17031b6806370612075ba74ba71baa1b461b460b48694b073605274b164b150b140b1b671b051b731)) = box19941_18_gram92_run0 := by decide +kernel

private def box19941_18_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram92_run0.bind (run row19941Orientation.signs 14 0x80949062927197617261613061b460b491849764b654653264b1b6a1))).map Grid.toRows)
private def box19941_18_gram92_run32 : Option (Grid 12) := box19941_18_gram92_run32Rows.map Grid.ofRows
private theorem box19941_18_gram92_run32_eq : (box19941_18_gram92_run0.bind (run row19941Orientation.signs 14 0x80949062927197617261613061b460b491849764b654653264b1b6a1)) = box19941_18_gram92_run32 := by decide +kernel

private theorem box19941_18_gram92_run : box19941_18_gram91_left.bind (run row19941Orientation.signs 46 0x80949062927197617261613061b460b491849764b654653264b1b6a184b063706130637561b460b46052653275b150b140b1b6a17031b6806370612075ba74ba71baa1b461b460b48694b073605274b164b150b140b1b671b051b731) = box19941_18_gram92_run32 :=
  run_from_eq row19941Orientation.signs 32 14 0x80949062927197617261613061b460b491849764b654653264b1b6a184b063706130637561b460b46052653275b150b140b1b6a17031b6806370612075ba74ba71baa1b461b460b48694b073605274b164b150b140b1b671b051b731 box19941_18_gram92_run0_eq (box19941_18_gram92_run32_eq)

def box19941_18_gram92 : Tree 12 := .close 46 0x80949062927197617261613061b460b491849764b654653264b1b6a184b063706130637561b460b46052653275b150b140b1b6a17031b6806370612075ba74ba71baa1b461b460b48694b073605274b164b150b140b1b671b051b731
private theorem box19941_18_gram92_checked : box19941_18_gram92.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram91_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram92_run (by decide +kernel)

private def box19941_18_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram91_right.bind (run row19941Orientation.signs 32 0x809490629271976172616130637561b460b49764b654653275b164b1613074ba71bab6a7637561b460b49184b65481b3b0736052a6b175b174b164b154b150b140b1b671b731))).map Grid.toRows)
private def box19941_18_gram93_run0 : Option (Grid 12) := box19941_18_gram93_run0Rows.map Grid.ofRows
private theorem box19941_18_gram93_run0_eq : (box19941_18_gram91_right.bind (run row19941Orientation.signs 32 0x809490629271976172616130637561b460b49764b654653275b164b1613074ba71bab6a7637561b460b49184b65481b3b0736052a6b175b174b164b154b150b140b1b671b731)) = box19941_18_gram93_run0 := by decide +kernel

private def box19941_18_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram93_run0.bind (run row19941Orientation.signs 3 0x809490629271))).map Grid.toRows)
private def box19941_18_gram93_run32 : Option (Grid 12) := box19941_18_gram93_run32Rows.map Grid.ofRows
private theorem box19941_18_gram93_run32_eq : (box19941_18_gram93_run0.bind (run row19941Orientation.signs 3 0x809490629271)) = box19941_18_gram93_run32 := by decide +kernel

private theorem box19941_18_gram93_run : box19941_18_gram91_right.bind (run row19941Orientation.signs 35 0x809490629271976172616130637561b460b49764b654653275b164b1613074ba71bab6a7637561b460b49184b65481b3b0736052a6b175b174b164b154b150b140b1b671b731) = box19941_18_gram93_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x809490629271976172616130637561b460b49764b654653275b164b1613074ba71bab6a7637561b460b49184b65481b3b0736052a6b175b174b164b154b150b140b1b671b731 box19941_18_gram93_run0_eq (box19941_18_gram93_run32_eq)

def box19941_18_gram93 : Tree 12 := .close 35 0x809490629271976172616130637561b460b49764b654653275b164b1613074ba71bab6a7637561b460b49184b65481b3b0736052a6b175b174b164b154b150b140b1b671b731
private theorem box19941_18_gram93_checked : box19941_18_gram93.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram91_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram93_run (by decide +kernel)

def box19941_18_gram91 : Tree 12 := .split 20 0xb6a7a65361526532637061b460b4b671612060b464b1a3b1b671703184b071baa5b4a1b454b140b1 1 11 (63563057541514) box19941_18_gram92 box19941_18_gram93
private theorem box19941_18_gram91_checked : box19941_18_gram91.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram90_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram91_run box19941_18_gram91_left_eq box19941_18_gram91_right_eq box19941_18_gram92_checked box19941_18_gram93_checked

private def box19941_18_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram90_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4))).map Grid.toRows)
private def box19941_18_gram94_run0 : Option (Grid 12) := box19941_18_gram94_run0Rows.map Grid.ofRows
private theorem box19941_18_gram94_run0_eq : (box19941_18_gram90_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4)) = box19941_18_gram94_run0 := by decide +kernel

private theorem box19941_18_gram94_run : box19941_18_gram90_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4) = box19941_18_gram94_run0 :=
  box19941_18_gram94_run0_eq

def box19941_18_gram94 : Tree 12 := .close 2 0xb1a7a1b4
private theorem box19941_18_gram94_checked : box19941_18_gram94.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram90_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram94_run (by decide +kernel)

def box19941_18_gram90 : Tree 12 := .split 6 0x605250b171ba81b3b073b731 4 11 (57813678873000) box19941_18_gram91 box19941_18_gram94
private theorem box19941_18_gram90_checked : box19941_18_gram90.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram89_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram90_run box19941_18_gram90_left_eq box19941_18_gram90_right_eq box19941_18_gram91_checked box19941_18_gram94_checked

private def box19941_18_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram89_right.bind (run row19941Orientation.signs 23 0x6052653260b1b651635161b0b680654061b460b4869460526532b67184b064b061b0b7306320605250b140b1b031))).map Grid.toRows)
private def box19941_18_gram95_run0 : Option (Grid 12) := box19941_18_gram95_run0Rows.map Grid.ofRows
private theorem box19941_18_gram95_run0_eq : (box19941_18_gram89_right.bind (run row19941Orientation.signs 23 0x6052653260b1b651635161b0b680654061b460b4869460526532b67184b064b061b0b7306320605250b140b1b031)) = box19941_18_gram95_run0 := by decide +kernel

private theorem box19941_18_gram95_run : box19941_18_gram89_right.bind (run row19941Orientation.signs 23 0x6052653260b1b651635161b0b680654061b460b4869460526532b67184b064b061b0b7306320605250b140b1b031) = box19941_18_gram95_run0 :=
  box19941_18_gram95_run0_eq

def box19941_18_gram95 : Tree 12 := .close 23 0x6052653260b1b651635161b0b680654061b460b4869460526532b67184b064b061b0b7306320605250b140b1b031
private theorem box19941_18_gram95_checked : box19941_18_gram95.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram89_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram95_run (by decide +kernel)

def box19941_18_gram89 : Tree 12 := .split 22 0x65326320605250b1b6716571b07370b1705175bab073a5b1705175ba71baa5b4a1b4b65254b1b251b051b731 3 11 (-126806222895173) box19941_18_gram90 box19941_18_gram95
private theorem box19941_18_gram89_checked : box19941_18_gram89.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram85_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram89_run box19941_18_gram89_left_eq box19941_18_gram89_right_eq box19941_18_gram90_checked box19941_18_gram95_checked

def box19941_18_gram85 : Tree 12 := .split 0 0x0 1 11 (57813678873000) box19941_18_gram86 box19941_18_gram89
private theorem box19941_18_gram85_checked : box19941_18_gram85.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram71_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram85_run box19941_18_gram85_left_eq box19941_18_gram85_right_eq box19941_18_gram86_checked box19941_18_gram89_checked

def box19941_18_gram71 : Tree 12 := .split 2 0x708387b3 4 11 (46314921535971) box19941_18_gram72 box19941_18_gram85
theorem box19941_18_gram71_checked : box19941_18_gram71.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram51_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram71_run box19941_18_gram71_left_eq box19941_18_gram71_right_eq box19941_18_gram72_checked box19941_18_gram85_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
