module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.Bounds

/-! # Gram checks for row 19941 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_20_gram78_run : box19941_20_gram77_left.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram77_left :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram77_left

private def box19941_20_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram77_left 0 0 1 11 (58767201607448) false).map Grid.toRows)
private def box19941_20_gram78_left : Option (Grid 12) := box19941_20_gram78_leftRows.map Grid.ofRows
private theorem box19941_20_gram78_left_eq : splitChild? row19941Orientation.signs box19941_20_gram77_left 0 0 1 11 (58767201607448) false = box19941_20_gram78_left := by decide +kernel

private def box19941_20_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram77_left 0 0 1 11 (58767201607448) true).map Grid.toRows)
private def box19941_20_gram78_right : Option (Grid 12) := box19941_20_gram78_rightRows.map Grid.ofRows
private theorem box19941_20_gram78_right_eq : splitChild? row19941Orientation.signs box19941_20_gram77_left 0 0 1 11 (58767201607448) true = box19941_20_gram78_right := by decide +kernel

private def box19941_20_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram78_left.bind (run row19941Orientation.signs 4 0xb65254b1b251b051))).map Grid.toRows)
private def box19941_20_gram79_run0 : Option (Grid 12) := box19941_20_gram79_run0Rows.map Grid.ofRows
private theorem box19941_20_gram79_run0_eq : (box19941_20_gram78_left.bind (run row19941Orientation.signs 4 0xb65254b1b251b051)) = box19941_20_gram79_run0 := by decide +kernel

private theorem box19941_20_gram79_run : box19941_20_gram78_left.bind (run row19941Orientation.signs 4 0xb65254b1b251b051) = box19941_20_gram79_run0 :=
  box19941_20_gram79_run0_eq

private def box19941_20_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram79_run0 0 0 3 11 (-127490167093845) false).map Grid.toRows)
private def box19941_20_gram79_left : Option (Grid 12) := box19941_20_gram79_leftRows.map Grid.ofRows
private theorem box19941_20_gram79_left_eq : splitChild? row19941Orientation.signs box19941_20_gram79_run0 0 0 3 11 (-127490167093845) false = box19941_20_gram79_left := by decide +kernel

private def box19941_20_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram79_run0 0 0 3 11 (-127490167093845) true).map Grid.toRows)
private def box19941_20_gram79_right : Option (Grid 12) := box19941_20_gram79_rightRows.map Grid.ofRows
private theorem box19941_20_gram79_right_eq : splitChild? row19941Orientation.signs box19941_20_gram79_run0 0 0 3 11 (-127490167093845) true = box19941_20_gram79_right := by decide +kernel

private def box19941_20_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram79_left.bind (run row19941Orientation.signs 32 0x605265326350654060b45062b652605264b1b25161b0b68021306520321061b460b4869464b0b6808694b652605265326351b25164b061b0b68086942153b65260526532b6716351b251534164b061b021536052653243b1b67184b061b0652063205310431050b140b1b031b073708187b381b3b671b731))).map Grid.toRows)
private def box19941_20_gram80_run0 : Option (Grid 12) := box19941_20_gram80_run0Rows.map Grid.ofRows
private theorem box19941_20_gram80_run0_eq : (box19941_20_gram79_left.bind (run row19941Orientation.signs 32 0x605265326350654060b45062b652605264b1b25161b0b68021306520321061b460b4869464b0b6808694b652605265326351b25164b061b0b68086942153b65260526532b6716351b251534164b061b021536052653243b1b67184b061b0652063205310431050b140b1b031b073708187b381b3b671b731)) = box19941_20_gram80_run0 := by decide +kernel

private def box19941_20_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram80_run0.bind (run row19941Orientation.signs 28 0x605265326350654060b45062b652605264b1b25161b0b68021306520321061b460b4869464b0b6808694b652605265326351b25164b061b0))).map Grid.toRows)
private def box19941_20_gram80_run32 : Option (Grid 12) := box19941_20_gram80_run32Rows.map Grid.ofRows
private theorem box19941_20_gram80_run32_eq : (box19941_20_gram80_run0.bind (run row19941Orientation.signs 28 0x605265326350654060b45062b652605264b1b25161b0b68021306520321061b460b4869464b0b6808694b652605265326351b25164b061b0)) = box19941_20_gram80_run32 := by decide +kernel

private theorem box19941_20_gram80_run : box19941_20_gram79_left.bind (run row19941Orientation.signs 60 0x605265326350654060b45062b652605264b1b25161b0b68021306520321061b460b4869464b0b6808694b652605265326351b25164b061b0b68086942153b65260526532b6716351b251534164b061b021536052653243b1b67184b061b0652063205310431050b140b1b031b073708187b381b3b671b731) = box19941_20_gram80_run32 :=
  run_from_eq row19941Orientation.signs 32 28 0x605265326350654060b45062b652605264b1b25161b0b68021306520321061b460b4869464b0b6808694b652605265326351b25164b061b0b68086942153b65260526532b6716351b251534164b061b021536052653243b1b67184b061b0652063205310431050b140b1b031b073708187b381b3b671b731 box19941_20_gram80_run0_eq (box19941_20_gram80_run32_eq)

def box19941_20_gram80 : Tree 12 := .close 60 0x605265326350654060b45062b652605264b1b25161b0b68021306520321061b460b4869464b0b6808694b652605265326351b25164b061b0b68086942153b65260526532b6716351b251534164b061b021536052653243b1b67184b061b0652063205310431050b140b1b031b073708187b381b3b671b731
private theorem box19941_20_gram80_checked : box19941_20_gram80.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram79_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram80_run (by decide +kernel)

private def box19941_20_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram79_right.bind (run row19941Orientation.signs 9 0xb153536265323210215353b1534143b143ba))).map Grid.toRows)
private def box19941_20_gram81_run0 : Option (Grid 12) := box19941_20_gram81_run0Rows.map Grid.ofRows
private theorem box19941_20_gram81_run0_eq : (box19941_20_gram79_right.bind (run row19941Orientation.signs 9 0xb153536265323210215353b1534143b143ba)) = box19941_20_gram81_run0 := by decide +kernel

private theorem box19941_20_gram81_run : box19941_20_gram79_right.bind (run row19941Orientation.signs 9 0xb153536265323210215353b1534143b143ba) = box19941_20_gram81_run0 :=
  box19941_20_gram81_run0_eq

def box19941_20_gram81 : Tree 12 := .close 9 0xb153536265323210215353b1534143b143ba
private theorem box19941_20_gram81_checked : box19941_20_gram81.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram79_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram81_run (by decide +kernel)

def box19941_20_gram79 : Tree 12 := .split 4 0xb65254b1b251b051 3 11 (-127490167093845) box19941_20_gram80 box19941_20_gram81
private theorem box19941_20_gram79_checked : box19941_20_gram79.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram78_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram79_run box19941_20_gram79_left_eq box19941_20_gram79_right_eq box19941_20_gram80_checked box19941_20_gram81_checked

private def box19941_20_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram78_right.bind (run row19941Orientation.signs 2 0xb051b731))).map Grid.toRows)
private def box19941_20_gram82_run0 : Option (Grid 12) := box19941_20_gram82_run0Rows.map Grid.ofRows
private theorem box19941_20_gram82_run0_eq : (box19941_20_gram78_right.bind (run row19941Orientation.signs 2 0xb051b731)) = box19941_20_gram82_run0 := by decide +kernel

private theorem box19941_20_gram82_run : box19941_20_gram78_right.bind (run row19941Orientation.signs 2 0xb051b731) = box19941_20_gram82_run0 :=
  box19941_20_gram82_run0_eq

private def box19941_20_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram82_run0 0 0 3 11 (-127490167093845) false).map Grid.toRows)
private def box19941_20_gram82_left : Option (Grid 12) := box19941_20_gram82_leftRows.map Grid.ofRows
private theorem box19941_20_gram82_left_eq : splitChild? row19941Orientation.signs box19941_20_gram82_run0 0 0 3 11 (-127490167093845) false = box19941_20_gram82_left := by decide +kernel

private def box19941_20_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram82_run0 0 0 3 11 (-127490167093845) true).map Grid.toRows)
private def box19941_20_gram82_right : Option (Grid 12) := box19941_20_gram82_rightRows.map Grid.ofRows
private theorem box19941_20_gram82_right_eq : splitChild? row19941Orientation.signs box19941_20_gram82_run0 0 0 3 11 (-127490167093845) true = box19941_20_gram82_right := by decide +kernel

private def box19941_20_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram82_left.bind (run row19941Orientation.signs 15 0x60526532652060b450b140b171838173b073708193b887b381b3b671b731))).map Grid.toRows)
private def box19941_20_gram83_run0 : Option (Grid 12) := box19941_20_gram83_run0Rows.map Grid.ofRows
private theorem box19941_20_gram83_run0_eq : (box19941_20_gram82_left.bind (run row19941Orientation.signs 15 0x60526532652060b450b140b171838173b073708193b887b381b3b671b731)) = box19941_20_gram83_run0 := by decide +kernel

private theorem box19941_20_gram83_run : box19941_20_gram82_left.bind (run row19941Orientation.signs 15 0x60526532652060b450b140b171838173b073708193b887b381b3b671b731) = box19941_20_gram83_run0 :=
  box19941_20_gram83_run0_eq

private def box19941_20_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram83_run0 0 0 4 11 (35859546445316) false).map Grid.toRows)
private def box19941_20_gram83_left : Option (Grid 12) := box19941_20_gram83_leftRows.map Grid.ofRows
private theorem box19941_20_gram83_left_eq : splitChild? row19941Orientation.signs box19941_20_gram83_run0 0 0 4 11 (35859546445316) false = box19941_20_gram83_left := by decide +kernel

private def box19941_20_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram83_run0 0 0 4 11 (35859546445316) true).map Grid.toRows)
private def box19941_20_gram83_right : Option (Grid 12) := box19941_20_gram83_rightRows.map Grid.ofRows
private theorem box19941_20_gram83_right_eq : splitChild? row19941Orientation.signs box19941_20_gram83_run0 0 0 4 11 (35859546445316) true = box19941_20_gram83_right := by decide +kernel

private def box19941_20_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram83_left.bind (run row19941Orientation.signs 32 0x2130321060b464b021303210b6a72153b671a67161203210a0b460b421535341403164b02130321043bab6a7a8b32153b671a671a051a34153414031612043baa2b5a5b4a3b4a1b460b454b143b164b0))).map Grid.toRows)
private def box19941_20_gram84_run0 : Option (Grid 12) := box19941_20_gram84_run0Rows.map Grid.ofRows
private theorem box19941_20_gram84_run0_eq : (box19941_20_gram83_left.bind (run row19941Orientation.signs 32 0x2130321060b464b021303210b6a72153b671a67161203210a0b460b421535341403164b02130321043bab6a7a8b32153b671a671a051a34153414031612043baa2b5a5b4a3b4a1b460b454b143b164b0)) = box19941_20_gram84_run0 := by decide +kernel

private def box19941_20_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram84_run0.bind (run row19941Orientation.signs 8 0x2130321060b464b021303210b6a72153))).map Grid.toRows)
private def box19941_20_gram84_run32 : Option (Grid 12) := box19941_20_gram84_run32Rows.map Grid.ofRows
private theorem box19941_20_gram84_run32_eq : (box19941_20_gram84_run0.bind (run row19941Orientation.signs 8 0x2130321060b464b021303210b6a72153)) = box19941_20_gram84_run32 := by decide +kernel

private theorem box19941_20_gram84_run : box19941_20_gram83_left.bind (run row19941Orientation.signs 40 0x2130321060b464b021303210b6a72153b671a67161203210a0b460b421535341403164b02130321043bab6a7a8b32153b671a671a051a34153414031612043baa2b5a5b4a3b4a1b460b454b143b164b0) = box19941_20_gram84_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0x2130321060b464b021303210b6a72153b671a67161203210a0b460b421535341403164b02130321043bab6a7a8b32153b671a671a051a34153414031612043baa2b5a5b4a3b4a1b460b454b143b164b0 box19941_20_gram84_run0_eq (box19941_20_gram84_run32_eq)

private def box19941_20_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram84_run32 0 0 1 11 (64494115397981) false).map Grid.toRows)
private def box19941_20_gram84_left : Option (Grid 12) := box19941_20_gram84_leftRows.map Grid.ofRows
private theorem box19941_20_gram84_left_eq : splitChild? row19941Orientation.signs box19941_20_gram84_run32 0 0 1 11 (64494115397981) false = box19941_20_gram84_left := by decide +kernel

private def box19941_20_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram84_run32 0 0 1 11 (64494115397981) true).map Grid.toRows)
private def box19941_20_gram84_right : Option (Grid 12) := box19941_20_gram84_rightRows.map Grid.ofRows
private theorem box19941_20_gram84_right_eq : splitChild? row19941Orientation.signs box19941_20_gram84_run32 0 0 1 11 (64494115397981) true = box19941_20_gram84_right := by decide +kernel

private def box19941_20_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram84_left.bind (run row19941Orientation.signs 32 0x809480a3906292312130321093b860b4918484b064b0b680b94021309062b652a0b1b251b0519031928660b4869482a3a2532153506284b064b0b680321060b48694918480a3a0b1b05121535062605250b140b1b671a051a341534184b064b06120a5b4a1b460b4b073b652605254b143b150b140b1b671b251b051b7316120))).map Grid.toRows)
private def box19941_20_gram85_run0 : Option (Grid 12) := box19941_20_gram85_run0Rows.map Grid.ofRows
private theorem box19941_20_gram85_run0_eq : (box19941_20_gram84_left.bind (run row19941Orientation.signs 32 0x809480a3906292312130321093b860b4918484b064b0b680b94021309062b652a0b1b251b0519031928660b4869482a3a2532153506284b064b0b680321060b48694918480a3a0b1b05121535062605250b140b1b671a051a341534184b064b06120a5b4a1b460b4b073b652605254b143b150b140b1b671b251b051b7316120)) = box19941_20_gram85_run0 := by decide +kernel

private def box19941_20_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram85_run0.bind (run row19941Orientation.signs 32 0x809480a3906292312130321093b860b4918484b064b0b680b94021309062b652a0b1b251b0519031928660b4869482a3a2532153506284b064b0b680321060b4))).map Grid.toRows)
private def box19941_20_gram85_run32 : Option (Grid 12) := box19941_20_gram85_run32Rows.map Grid.ofRows
private theorem box19941_20_gram85_run32_eq : (box19941_20_gram85_run0.bind (run row19941Orientation.signs 32 0x809480a3906292312130321093b860b4918484b064b0b680b94021309062b652a0b1b251b0519031928660b4869482a3a2532153506284b064b0b680321060b4)) = box19941_20_gram85_run32 := by decide +kernel

private theorem box19941_20_gram85_run : box19941_20_gram84_left.bind (run row19941Orientation.signs 64 0x809480a3906292312130321093b860b4918484b064b0b680b94021309062b652a0b1b251b0519031928660b4869482a3a2532153506284b064b0b680321060b48694918480a3a0b1b05121535062605250b140b1b671a051a341534184b064b06120a5b4a1b460b4b073b652605254b143b150b140b1b671b251b051b7316120) = box19941_20_gram85_run32 :=
  run_from_eq row19941Orientation.signs 32 32 0x809480a3906292312130321093b860b4918484b064b0b680b94021309062b652a0b1b251b0519031928660b4869482a3a2532153506284b064b0b680321060b48694918480a3a0b1b05121535062605250b140b1b671a051a341534184b064b06120a5b4a1b460b4b073b652605254b143b150b140b1b671b251b051b7316120 box19941_20_gram85_run0_eq (box19941_20_gram85_run32_eq)

def box19941_20_gram85 : Tree 12 := .close 64 0x809480a3906292312130321093b860b4918484b064b0b680b94021309062b652a0b1b251b0519031928660b4869482a3a2532153506284b064b0b680321060b48694918480a3a0b1b05121535062605250b140b1b671a051a341534184b064b06120a5b4a1b460b4b073b652605254b143b150b140b1b671b251b051b7316120
private theorem box19941_20_gram85_checked : box19941_20_gram85.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram84_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram85_run (by decide +kernel)

private def box19941_20_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram84_right.bind (run row19941Orientation.signs 32 0x908490626052653263b192b150b140b1b251b05184b061b08490b980b680b94021303210b6a7b26560b4869491849084b05480a3b073215390625062a05153419031403184b064b0b680a68043bab6a7928660b486949184a8b3a1b3a0b3b7a382a380a3a25360526532a0b150b1b671a671a051a3415341403184b064b06320612043bab6a7a5b4a1b460b4a8b381b380a3b073605254b1a3b143b1a0b150b140b1b671a671b731b03161203210))).map Grid.toRows)
private def box19941_20_gram86_run0 : Option (Grid 12) := box19941_20_gram86_run0Rows.map Grid.ofRows
private theorem box19941_20_gram86_run0_eq : (box19941_20_gram84_right.bind (run row19941Orientation.signs 32 0x908490626052653263b192b150b140b1b251b05184b061b08490b980b680b94021303210b6a7b26560b4869491849084b05480a3b073215390625062a05153419031403184b064b0b680a68043bab6a7928660b486949184a8b3a1b3a0b3b7a382a380a3a25360526532a0b150b1b671a671a051a3415341403184b064b06320612043bab6a7a5b4a1b460b4a8b381b380a3b073605254b1a3b143b1a0b150b140b1b671a671b731b03161203210)) = box19941_20_gram86_run0 := by decide +kernel

private def box19941_20_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram86_run0.bind (run row19941Orientation.signs 32 0x908490626052653263b192b150b140b1b251b05184b061b08490b980b680b94021303210b6a7b26560b4869491849084b05480a3b073215390625062a05153419031403184b064b0b680a68043bab6a7928660b486949184a8b3a1b3a0b3b7a382a380a3a25360526532a0b150b1))).map Grid.toRows)
private def box19941_20_gram86_run32 : Option (Grid 12) := box19941_20_gram86_run32Rows.map Grid.ofRows
private theorem box19941_20_gram86_run32_eq : (box19941_20_gram86_run0.bind (run row19941Orientation.signs 32 0x908490626052653263b192b150b140b1b251b05184b061b08490b980b680b94021303210b6a7b26560b4869491849084b05480a3b073215390625062a05153419031403184b064b0b680a68043bab6a7928660b486949184a8b3a1b3a0b3b7a382a380a3a25360526532a0b150b1)) = box19941_20_gram86_run32 := by decide +kernel

private def box19941_20_gram86_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram86_run32.bind (run row19941Orientation.signs 23 0x908490626052653263b192b150b140b1b251b05184b061b08490b980b680b94021303210b6a7b26560b486949184))).map Grid.toRows)
private def box19941_20_gram86_run64 : Option (Grid 12) := box19941_20_gram86_run64Rows.map Grid.ofRows
private theorem box19941_20_gram86_run64_eq : (box19941_20_gram86_run32.bind (run row19941Orientation.signs 23 0x908490626052653263b192b150b140b1b251b05184b061b08490b980b680b94021303210b6a7b26560b486949184)) = box19941_20_gram86_run64 := by decide +kernel

private theorem box19941_20_gram86_run : box19941_20_gram84_right.bind (run row19941Orientation.signs 87 0x908490626052653263b192b150b140b1b251b05184b061b08490b980b680b94021303210b6a7b26560b4869491849084b05480a3b073215390625062a05153419031403184b064b0b680a68043bab6a7928660b486949184a8b3a1b3a0b3b7a382a380a3a25360526532a0b150b1b671a671a051a3415341403184b064b06320612043bab6a7a5b4a1b460b4a8b381b380a3b073605254b1a3b143b1a0b150b140b1b671a671b731b03161203210) = box19941_20_gram86_run64 :=
  run_from_eq row19941Orientation.signs 32 55 0x908490626052653263b192b150b140b1b251b05184b061b08490b980b680b94021303210b6a7b26560b4869491849084b05480a3b073215390625062a05153419031403184b064b0b680a68043bab6a7928660b486949184a8b3a1b3a0b3b7a382a380a3a25360526532a0b150b1b671a671a051a3415341403184b064b06320612043bab6a7a5b4a1b460b4a8b381b380a3b073605254b1a3b143b1a0b150b140b1b671a671b731b03161203210 box19941_20_gram86_run0_eq (run_from_eq row19941Orientation.signs 32 23 0x908490626052653263b192b150b140b1b251b05184b061b08490b980b680b94021303210b6a7b26560b4869491849084b05480a3b073215390625062a05153419031403184b064b0b680a68043bab6a7928660b486949184a8b3a1b3a0b3b7a382a380a3a25360526532a0b150b1 box19941_20_gram86_run32_eq (box19941_20_gram86_run64_eq))

def box19941_20_gram86 : Tree 12 := .close 87 0x908490626052653263b192b150b140b1b251b05184b061b08490b980b680b94021303210b6a7b26560b4869491849084b05480a3b073215390625062a05153419031403184b064b0b680a68043bab6a7928660b486949184a8b3a1b3a0b3b7a382a380a3a25360526532a0b150b1b671a671a051a3415341403184b064b06320612043bab6a7a5b4a1b460b4a8b381b380a3b073605254b1a3b143b1a0b150b140b1b671a671b731b03161203210
private theorem box19941_20_gram86_checked : box19941_20_gram86.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram84_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram86_run (by decide +kernel)

def box19941_20_gram84 : Tree 12 := .split 40 0x2130321060b464b021303210b6a72153b671a67161203210a0b460b421535341403164b02130321043bab6a7a8b32153b671a671a051a34153414031612043baa2b5a5b4a3b4a1b460b454b143b164b0 1 11 (64494115397981) box19941_20_gram85 box19941_20_gram86
private theorem box19941_20_gram84_checked : box19941_20_gram84.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram83_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram84_run box19941_20_gram84_left_eq box19941_20_gram84_right_eq box19941_20_gram85_checked box19941_20_gram86_checked

private def box19941_20_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram83_right.bind (run row19941Orientation.signs 14 0x612061b460b464b1b671612060b4b6716120a051a2b5a5b4a1b440b1))).map Grid.toRows)
private def box19941_20_gram87_run0 : Option (Grid 12) := box19941_20_gram87_run0Rows.map Grid.ofRows
private theorem box19941_20_gram87_run0_eq : (box19941_20_gram83_right.bind (run row19941Orientation.signs 14 0x612061b460b464b1b671612060b4b6716120a051a2b5a5b4a1b440b1)) = box19941_20_gram87_run0 := by decide +kernel

private theorem box19941_20_gram87_run : box19941_20_gram83_right.bind (run row19941Orientation.signs 14 0x612061b460b464b1b671612060b4b6716120a051a2b5a5b4a1b440b1) = box19941_20_gram87_run0 :=
  box19941_20_gram87_run0_eq

private def box19941_20_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram87_run0 0 0 1 11 (64494115397981) false).map Grid.toRows)
private def box19941_20_gram87_left : Option (Grid 12) := box19941_20_gram87_leftRows.map Grid.ofRows
private theorem box19941_20_gram87_left_eq : splitChild? row19941Orientation.signs box19941_20_gram87_run0 0 0 1 11 (64494115397981) false = box19941_20_gram87_left := by decide +kernel

private def box19941_20_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram87_run0 0 0 1 11 (64494115397981) true).map Grid.toRows)
private def box19941_20_gram87_right : Option (Grid 12) := box19941_20_gram87_rightRows.map Grid.ofRows
private theorem box19941_20_gram87_right_eq : splitChild? row19941Orientation.signs box19941_20_gram87_run0 0 0 1 11 (64494115397981) true = box19941_20_gram87_right := by decide +kernel

private def box19941_20_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram87_left.bind (run row19941Orientation.signs 32 0x9084906292b184b08490b980b94080b3906292b1b051b9409286907621b5b26560b48694918490849764b054506284b064b0b6806520b6a760b486945062b051904184b064b0b680a630b6a7a0b460b486949184506264b1b05184b0b680a630612061b4a0b460b48694b054506264b1b6806120b6a760b4869464b184b0b680a6306120b6a761b4a0b460b4869482a3a2536052a5b164b150b140b1b671a05184b0a6306320612074baa5b4a1b461b4a0b460b4a8b3b073b652605274b164b154b1a3b1a0b150b140b1b671b251b051b731))).map Grid.toRows)
private def box19941_20_gram88_run0 : Option (Grid 12) := box19941_20_gram88_run0Rows.map Grid.ofRows
private theorem box19941_20_gram88_run0_eq : (box19941_20_gram87_left.bind (run row19941Orientation.signs 32 0x9084906292b184b08490b980b94080b3906292b1b051b9409286907621b5b26560b48694918490849764b054506284b064b0b6806520b6a760b486945062b051904184b064b0b680a630b6a7a0b460b486949184506264b1b05184b0b680a630612061b4a0b460b48694b054506264b1b6806120b6a760b4869464b184b0b680a6306120b6a761b4a0b460b4869482a3a2536052a5b164b150b140b1b671a05184b0a6306320612074baa5b4a1b461b4a0b460b4a8b3b073b652605274b164b154b1a3b1a0b150b140b1b671b251b051b731)) = box19941_20_gram88_run0 := by decide +kernel

private def box19941_20_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram88_run0.bind (run row19941Orientation.signs 32 0x9084906292b184b08490b980b94080b3906292b1b051b9409286907621b5b26560b48694918490849764b054506284b064b0b6806520b6a760b486945062b051904184b064b0b680a630b6a7a0b460b486949184506264b1b05184b0b680a630612061b4a0b460b48694b054506264b1b6806120b6a760b4869464b184b0b680a6306120b6a761b4a0b460b4869482a3a253))).map Grid.toRows)
private def box19941_20_gram88_run32 : Option (Grid 12) := box19941_20_gram88_run32Rows.map Grid.ofRows
private theorem box19941_20_gram88_run32_eq : (box19941_20_gram88_run0.bind (run row19941Orientation.signs 32 0x9084906292b184b08490b980b94080b3906292b1b051b9409286907621b5b26560b48694918490849764b054506284b064b0b6806520b6a760b486945062b051904184b064b0b680a630b6a7a0b460b486949184506264b1b05184b0b680a630612061b4a0b460b48694b054506264b1b6806120b6a760b4869464b184b0b680a6306120b6a761b4a0b460b4869482a3a253)) = box19941_20_gram88_run32 := by decide +kernel

private def box19941_20_gram88_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram88_run32.bind (run row19941Orientation.signs 32 0x9084906292b184b08490b980b94080b3906292b1b051b9409286907621b5b26560b48694918490849764b054506284b064b0b6806520b6a760b486945062b051904184b064b0b680a630b6a7a0b460b48694))).map Grid.toRows)
private def box19941_20_gram88_run64 : Option (Grid 12) := box19941_20_gram88_run64Rows.map Grid.ofRows
private theorem box19941_20_gram88_run64_eq : (box19941_20_gram88_run32.bind (run row19941Orientation.signs 32 0x9084906292b184b08490b980b94080b3906292b1b051b9409286907621b5b26560b48694918490849764b054506284b064b0b6806520b6a760b486945062b051904184b064b0b680a630b6a7a0b460b48694)) = box19941_20_gram88_run64 := by decide +kernel

private def box19941_20_gram88_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram88_run64.bind (run row19941Orientation.signs 9 0x9084906292b184b08490b980b94080b39062))).map Grid.toRows)
private def box19941_20_gram88_run96 : Option (Grid 12) := box19941_20_gram88_run96Rows.map Grid.ofRows
private theorem box19941_20_gram88_run96_eq : (box19941_20_gram88_run64.bind (run row19941Orientation.signs 9 0x9084906292b184b08490b980b94080b39062)) = box19941_20_gram88_run96 := by decide +kernel

private theorem box19941_20_gram88_run : box19941_20_gram87_left.bind (run row19941Orientation.signs 105 0x9084906292b184b08490b980b94080b3906292b1b051b9409286907621b5b26560b48694918490849764b054506284b064b0b6806520b6a760b486945062b051904184b064b0b680a630b6a7a0b460b486949184506264b1b05184b0b680a630612061b4a0b460b48694b054506264b1b6806120b6a760b4869464b184b0b680a6306120b6a761b4a0b460b4869482a3a2536052a5b164b150b140b1b671a05184b0a6306320612074baa5b4a1b461b4a0b460b4a8b3b073b652605274b164b154b1a3b1a0b150b140b1b671b251b051b731) = box19941_20_gram88_run96 :=
  run_from_eq row19941Orientation.signs 32 73 0x9084906292b184b08490b980b94080b3906292b1b051b9409286907621b5b26560b48694918490849764b054506284b064b0b6806520b6a760b486945062b051904184b064b0b680a630b6a7a0b460b486949184506264b1b05184b0b680a630612061b4a0b460b48694b054506264b1b6806120b6a760b4869464b184b0b680a6306120b6a761b4a0b460b4869482a3a2536052a5b164b150b140b1b671a05184b0a6306320612074baa5b4a1b461b4a0b460b4a8b3b073b652605274b164b154b1a3b1a0b150b140b1b671b251b051b731 box19941_20_gram88_run0_eq (run_from_eq row19941Orientation.signs 32 41 0x9084906292b184b08490b980b94080b3906292b1b051b9409286907621b5b26560b48694918490849764b054506284b064b0b6806520b6a760b486945062b051904184b064b0b680a630b6a7a0b460b486949184506264b1b05184b0b680a630612061b4a0b460b48694b054506264b1b6806120b6a760b4869464b184b0b680a6306120b6a761b4a0b460b4869482a3a253 box19941_20_gram88_run32_eq (run_from_eq row19941Orientation.signs 32 9 0x9084906292b184b08490b980b94080b3906292b1b051b9409286907621b5b26560b48694918490849764b054506284b064b0b6806520b6a760b486945062b051904184b064b0b680a630b6a7a0b460b48694 box19941_20_gram88_run64_eq (box19941_20_gram88_run96_eq)))

def box19941_20_gram88 : Tree 12 := .close 105 0x9084906292b184b08490b980b94080b3906292b1b051b9409286907621b5b26560b48694918490849764b054506284b064b0b6806520b6a760b486945062b051904184b064b0b680a630b6a7a0b460b486949184506264b1b05184b0b680a630612061b4a0b460b48694b054506264b1b6806120b6a760b4869464b184b0b680a6306120b6a761b4a0b460b4869482a3a2536052a5b164b150b140b1b671a05184b0a6306320612074baa5b4a1b461b4a0b460b4a8b3b073b652605274b164b154b1a3b1a0b150b140b1b671b251b051b731
private theorem box19941_20_gram88_checked : box19941_20_gram88.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram87_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram88_run (by decide +kernel)

private def box19941_20_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram87_right.bind (run row19941Orientation.signs 32 0x8094906292719761618061b460b486949184978184b064b0b680b6a786949184b05480a35062a05184b0a0b460b4a8b380a37183605250b140b1b671a051a34164b0a63063206120b6a7a5b4a1b4a0b460b4a8b387b381b3b073b6526052a6b154b1a3b143b1a0b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_20_gram89_run0 : Option (Grid 12) := box19941_20_gram89_run0Rows.map Grid.ofRows
private theorem box19941_20_gram89_run0_eq : (box19941_20_gram87_right.bind (run row19941Orientation.signs 32 0x8094906292719761618061b460b486949184978184b064b0b680b6a786949184b05480a35062a05184b0a0b460b4a8b380a37183605250b140b1b671a051a34164b0a63063206120b6a7a5b4a1b4a0b460b4a8b387b381b3b073b6526052a6b154b1a3b143b1a0b150b140b1b671b251b731b031)) = box19941_20_gram89_run0 := by decide +kernel

private def box19941_20_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram89_run0.bind (run row19941Orientation.signs 26 0x8094906292719761618061b460b486949184978184b064b0b680b6a786949184b05480a35062a05184b0a0b460b4a8b380a37183))).map Grid.toRows)
private def box19941_20_gram89_run32 : Option (Grid 12) := box19941_20_gram89_run32Rows.map Grid.ofRows
private theorem box19941_20_gram89_run32_eq : (box19941_20_gram89_run0.bind (run row19941Orientation.signs 26 0x8094906292719761618061b460b486949184978184b064b0b680b6a786949184b05480a35062a05184b0a0b460b4a8b380a37183)) = box19941_20_gram89_run32 := by decide +kernel

private theorem box19941_20_gram89_run : box19941_20_gram87_right.bind (run row19941Orientation.signs 58 0x8094906292719761618061b460b486949184978184b064b0b680b6a786949184b05480a35062a05184b0a0b460b4a8b380a37183605250b140b1b671a051a34164b0a63063206120b6a7a5b4a1b4a0b460b4a8b387b381b3b073b6526052a6b154b1a3b143b1a0b150b140b1b671b251b731b031) = box19941_20_gram89_run32 :=
  run_from_eq row19941Orientation.signs 32 26 0x8094906292719761618061b460b486949184978184b064b0b680b6a786949184b05480a35062a05184b0a0b460b4a8b380a37183605250b140b1b671a051a34164b0a63063206120b6a7a5b4a1b4a0b460b4a8b387b381b3b073b6526052a6b154b1a3b143b1a0b150b140b1b671b251b731b031 box19941_20_gram89_run0_eq (box19941_20_gram89_run32_eq)

def box19941_20_gram89 : Tree 12 := .close 58 0x8094906292719761618061b460b486949184978184b064b0b680b6a786949184b05480a35062a05184b0a0b460b4a8b380a37183605250b140b1b671a051a34164b0a63063206120b6a7a5b4a1b4a0b460b4a8b387b381b3b073b6526052a6b154b1a3b143b1a0b150b140b1b671b251b731b031
private theorem box19941_20_gram89_checked : box19941_20_gram89.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram87_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram89_run (by decide +kernel)

def box19941_20_gram87 : Tree 12 := .split 14 0x612061b460b464b1b671612060b4b6716120a051a2b5a5b4a1b440b1 1 11 (64494115397981) box19941_20_gram88 box19941_20_gram89
private theorem box19941_20_gram87_checked : box19941_20_gram87.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram83_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram87_run box19941_20_gram87_left_eq box19941_20_gram87_right_eq box19941_20_gram88_checked box19941_20_gram89_checked

def box19941_20_gram83 : Tree 12 := .split 15 0x60526532652060b450b140b171838173b073708193b887b381b3b671b731 4 11 (35859546445316) box19941_20_gram84 box19941_20_gram87
private theorem box19941_20_gram83_checked : box19941_20_gram83.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram82_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram83_run box19941_20_gram83_left_eq box19941_20_gram83_right_eq box19941_20_gram84_checked box19941_20_gram87_checked

private def box19941_20_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram82_right.bind (run row19941Orientation.signs 32 0x81308094906260526532904192316320321060b49384918481b321536052653243b1b67184b081b0b73065205310431080b370b150b140b1b031b073708187b381b3))).map Grid.toRows)
private def box19941_20_gram90_run0 : Option (Grid 12) := box19941_20_gram90_run0Rows.map Grid.ofRows
private theorem box19941_20_gram90_run0_eq : (box19941_20_gram82_right.bind (run row19941Orientation.signs 32 0x81308094906260526532904192316320321060b49384918481b321536052653243b1b67184b081b0b73065205310431080b370b150b140b1b031b073708187b381b3)) = box19941_20_gram90_run0 := by decide +kernel

private def box19941_20_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram90_run0.bind (run row19941Orientation.signs 1 0x8130))).map Grid.toRows)
private def box19941_20_gram90_run32 : Option (Grid 12) := box19941_20_gram90_run32Rows.map Grid.ofRows
private theorem box19941_20_gram90_run32_eq : (box19941_20_gram90_run0.bind (run row19941Orientation.signs 1 0x8130)) = box19941_20_gram90_run32 := by decide +kernel

private theorem box19941_20_gram90_run : box19941_20_gram82_right.bind (run row19941Orientation.signs 33 0x81308094906260526532904192316320321060b49384918481b321536052653243b1b67184b081b0b73065205310431080b370b150b140b1b031b073708187b381b3) = box19941_20_gram90_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x81308094906260526532904192316320321060b49384918481b321536052653243b1b67184b081b0b73065205310431080b370b150b140b1b031b073708187b381b3 box19941_20_gram90_run0_eq (box19941_20_gram90_run32_eq)

def box19941_20_gram90 : Tree 12 := .close 33 0x81308094906260526532904192316320321060b49384918481b321536052653243b1b67184b081b0b73065205310431080b370b150b140b1b031b073708187b381b3
private theorem box19941_20_gram90_checked : box19941_20_gram90.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram82_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram90_run (by decide +kernel)

def box19941_20_gram82 : Tree 12 := .split 2 0xb051b731 3 11 (-127490167093845) box19941_20_gram83 box19941_20_gram90
private theorem box19941_20_gram82_checked : box19941_20_gram82.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram78_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram82_run box19941_20_gram82_left_eq box19941_20_gram82_right_eq box19941_20_gram83_checked box19941_20_gram90_checked

def box19941_20_gram78 : Tree 12 := .split 0 0x0 1 11 (58767201607448) box19941_20_gram79 box19941_20_gram82
theorem box19941_20_gram78_checked : box19941_20_gram78.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram77_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram78_run box19941_20_gram78_left_eq box19941_20_gram78_right_eq box19941_20_gram79_checked box19941_20_gram82_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
