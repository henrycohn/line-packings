module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box08.Bounds

/-! # Gram checks for row 27928 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27928_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram2_right.bind (run row27928Orientation.signs 1 0x9031))).map Grid.toRows)
private def box27928_8_gram20_run0 : Option (Grid 12) := box27928_8_gram20_run0Rows.map Grid.ofRows
private theorem box27928_8_gram20_run0_eq : (box27928_8_gram2_right.bind (run row27928Orientation.signs 1 0x9031)) = box27928_8_gram20_run0 := by decide +kernel

private theorem box27928_8_gram20_run : box27928_8_gram2_right.bind (run row27928Orientation.signs 1 0x9031) = box27928_8_gram20_run0 :=
  box27928_8_gram20_run0_eq

private def box27928_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram20_run0 0 0 1 6 (57171289115686) false).map Grid.toRows)
private def box27928_8_gram20_left : Option (Grid 12) := box27928_8_gram20_leftRows.map Grid.ofRows
private theorem box27928_8_gram20_left_eq : splitChild? row27928Orientation.signs box27928_8_gram20_run0 0 0 1 6 (57171289115686) false = box27928_8_gram20_left := by decide +kernel

private def box27928_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram20_run0 0 0 1 6 (57171289115686) true).map Grid.toRows)
private def box27928_8_gram20_right : Option (Grid 12) := box27928_8_gram20_rightRows.map Grid.ofRows
private theorem box27928_8_gram20_right_eq : splitChild? row27928Orientation.signs box27928_8_gram20_run0 0 0 1 6 (57171289115686) true = box27928_8_gram20_right := by decide +kernel

private theorem box27928_8_gram21_run : box27928_8_gram20_left.bind (run row27928Orientation.signs 0 0x0) = box27928_8_gram20_left :=
  run_from_zero row27928Orientation.signs 0 box27928_8_gram20_left

private def box27928_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram20_left 0 0 1 9 (93238818459880) false).map Grid.toRows)
private def box27928_8_gram21_left : Option (Grid 12) := box27928_8_gram21_leftRows.map Grid.ofRows
private theorem box27928_8_gram21_left_eq : splitChild? row27928Orientation.signs box27928_8_gram20_left 0 0 1 9 (93238818459880) false = box27928_8_gram21_left := by decide +kernel

private def box27928_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram20_left 0 0 1 9 (93238818459880) true).map Grid.toRows)
private def box27928_8_gram21_right : Option (Grid 12) := box27928_8_gram21_rightRows.map Grid.ofRows
private theorem box27928_8_gram21_right_eq : splitChild? row27928Orientation.signs box27928_8_gram20_left 0 0 1 9 (93238818459880) true = box27928_8_gram21_right := by decide +kernel

private def box27928_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram21_left.bind (run row27928Orientation.signs 16 0x84934391409194a094a18691a091a0812190a196a0968193b083809160919031))).map Grid.toRows)
private def box27928_8_gram22_run0 : Option (Grid 12) := box27928_8_gram22_run0Rows.map Grid.ofRows
private theorem box27928_8_gram22_run0_eq : (box27928_8_gram21_left.bind (run row27928Orientation.signs 16 0x84934391409194a094a18691a091a0812190a196a0968193b083809160919031)) = box27928_8_gram22_run0 := by decide +kernel

private theorem box27928_8_gram22_run : box27928_8_gram21_left.bind (run row27928Orientation.signs 16 0x84934391409194a094a18691a091a0812190a196a0968193b083809160919031) = box27928_8_gram22_run0 :=
  box27928_8_gram22_run0_eq

private def box27928_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram22_run0 0 0 1 6 (39701161756889) false).map Grid.toRows)
private def box27928_8_gram22_left : Option (Grid 12) := box27928_8_gram22_leftRows.map Grid.ofRows
private theorem box27928_8_gram22_left_eq : splitChild? row27928Orientation.signs box27928_8_gram22_run0 0 0 1 6 (39701161756889) false = box27928_8_gram22_left := by decide +kernel

private def box27928_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram22_run0 0 0 1 6 (39701161756889) true).map Grid.toRows)
private def box27928_8_gram22_right : Option (Grid 12) := box27928_8_gram22_rightRows.map Grid.ofRows
private theorem box27928_8_gram22_right_eq : splitChild? row27928Orientation.signs box27928_8_gram22_run0 0 0 1 6 (39701161756889) true = box27928_8_gram22_right := by decide +kernel

private def box27928_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram22_left.bind (run row27928Orientation.signs 32 0x942042b7b283329140919261826194a0b4903210b398b986b685b065b983b653409185615361602194a02190b398b986b685b653a06286916391a2914091856153619261506163516031602194a0))).map Grid.toRows)
private def box27928_8_gram23_run0 : Option (Grid 12) := box27928_8_gram23_run0Rows.map Grid.ofRows
private theorem box27928_8_gram23_run0_eq : (box27928_8_gram22_left.bind (run row27928Orientation.signs 32 0x942042b7b283329140919261826194a0b4903210b398b986b685b065b983b653409185615361602194a02190b398b986b685b653a06286916391a2914091856153619261506163516031602194a0)) = box27928_8_gram23_run0 := by decide +kernel

private def box27928_8_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram23_run0.bind (run row27928Orientation.signs 7 0x942042b7b2833291409192618261))).map Grid.toRows)
private def box27928_8_gram23_run32 : Option (Grid 12) := box27928_8_gram23_run32Rows.map Grid.ofRows
private theorem box27928_8_gram23_run32_eq : (box27928_8_gram23_run0.bind (run row27928Orientation.signs 7 0x942042b7b2833291409192618261)) = box27928_8_gram23_run32 := by decide +kernel

private theorem box27928_8_gram23_run : box27928_8_gram22_left.bind (run row27928Orientation.signs 39 0x942042b7b283329140919261826194a0b4903210b398b986b685b065b983b653409185615361602194a02190b398b986b685b653a06286916391a2914091856153619261506163516031602194a0) = box27928_8_gram23_run32 :=
  run_from_eq row27928Orientation.signs 32 7 0x942042b7b283329140919261826194a0b4903210b398b986b685b065b983b653409185615361602194a02190b398b986b685b653a06286916391a2914091856153619261506163516031602194a0 box27928_8_gram23_run0_eq (box27928_8_gram23_run32_eq)

def box27928_8_gram23 : Tree 12 := .close 39 0x942042b7b283329140919261826194a0b4903210b398b986b685b065b983b653409185615361602194a02190b398b986b685b653a06286916391a2914091856153619261506163516031602194a0
private theorem box27928_8_gram23_checked : box27928_8_gram23.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram22_left = true :=
  Tree.checkToFrom_close_eq box27928_8_gram23_run (by decide +kernel)

private def box27928_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram22_right.bind (run row27928Orientation.signs 32 0xb398b983b051b940b398b983b182b051b940b398b274b983b283b182b051b490b940b39842b7b274b983b283b182b051b490b39842b7b274b983b283b182b490b398b274b983b283b4904290b9403210b398b98394a0b398b983a062b940b398a296b983429132914091b3819261b051602194a02190b940b182a062409192618261b251b05194a02190a296b182a062a2914091926182615061b2516031602194a02190a196a06286916391a2916091409192615261602194a0))).map Grid.toRows)
private def box27928_8_gram24_run0 : Option (Grid 12) := box27928_8_gram24_run0Rows.map Grid.ofRows
private theorem box27928_8_gram24_run0_eq : (box27928_8_gram22_right.bind (run row27928Orientation.signs 32 0xb398b983b051b940b398b983b182b051b940b398b274b983b283b182b051b490b940b39842b7b274b983b283b182b051b490b39842b7b274b983b283b182b490b398b274b983b283b4904290b9403210b398b98394a0b398b983a062b940b398a296b983429132914091b3819261b051602194a02190b940b182a062409192618261b251b05194a02190a296b182a062a2914091926182615061b2516031602194a02190a196a06286916391a2916091409192615261602194a0)) = box27928_8_gram24_run0 := by decide +kernel

private def box27928_8_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram24_run0.bind (run row27928Orientation.signs 32 0xb398b983b051b940b398b983b182b051b940b398b274b983b283b182b051b490b940b39842b7b274b983b283b182b051b490b39842b7b274b983b283b182b490b398b274b983b283b4904290b9403210b398b98394a0b398b983a062b940b398a296b983429132914091b3819261b051602194a02190b940b182))).map Grid.toRows)
private def box27928_8_gram24_run32 : Option (Grid 12) := box27928_8_gram24_run32Rows.map Grid.ofRows
private theorem box27928_8_gram24_run32_eq : (box27928_8_gram24_run0.bind (run row27928Orientation.signs 32 0xb398b983b051b940b398b983b182b051b940b398b274b983b283b182b051b490b940b39842b7b274b983b283b182b051b490b39842b7b274b983b283b182b490b398b274b983b283b4904290b9403210b398b98394a0b398b983a062b940b398a296b983429132914091b3819261b051602194a02190b940b182)) = box27928_8_gram24_run32 := by decide +kernel

private def box27928_8_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram24_run32.bind (run row27928Orientation.signs 29 0xb398b983b051b940b398b983b182b051b940b398b274b983b283b182b051b490b940b39842b7b274b983b283b182b051b490b39842b7b274b983))).map Grid.toRows)
private def box27928_8_gram24_run64 : Option (Grid 12) := box27928_8_gram24_run64Rows.map Grid.ofRows
private theorem box27928_8_gram24_run64_eq : (box27928_8_gram24_run32.bind (run row27928Orientation.signs 29 0xb398b983b051b940b398b983b182b051b940b398b274b983b283b182b051b490b940b39842b7b274b983b283b182b051b490b39842b7b274b983)) = box27928_8_gram24_run64 := by decide +kernel

private theorem box27928_8_gram24_run : box27928_8_gram22_right.bind (run row27928Orientation.signs 93 0xb398b983b051b940b398b983b182b051b940b398b274b983b283b182b051b490b940b39842b7b274b983b283b182b051b490b39842b7b274b983b283b182b490b398b274b983b283b4904290b9403210b398b98394a0b398b983a062b940b398a296b983429132914091b3819261b051602194a02190b940b182a062409192618261b251b05194a02190a296b182a062a2914091926182615061b2516031602194a02190a196a06286916391a2916091409192615261602194a0) = box27928_8_gram24_run64 :=
  run_from_eq row27928Orientation.signs 32 61 0xb398b983b051b940b398b983b182b051b940b398b274b983b283b182b051b490b940b39842b7b274b983b283b182b051b490b39842b7b274b983b283b182b490b398b274b983b283b4904290b9403210b398b98394a0b398b983a062b940b398a296b983429132914091b3819261b051602194a02190b940b182a062409192618261b251b05194a02190a296b182a062a2914091926182615061b2516031602194a02190a196a06286916391a2916091409192615261602194a0 box27928_8_gram24_run0_eq (run_from_eq row27928Orientation.signs 32 29 0xb398b983b051b940b398b983b182b051b940b398b274b983b283b182b051b490b940b39842b7b274b983b283b182b051b490b39842b7b274b983b283b182b490b398b274b983b283b4904290b9403210b398b98394a0b398b983a062b940b398a296b983429132914091b3819261b051602194a02190b940b182 box27928_8_gram24_run32_eq (box27928_8_gram24_run64_eq))

private def box27928_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram24_run64 0 0 1 9 (82124721982887) false).map Grid.toRows)
private def box27928_8_gram24_left : Option (Grid 12) := box27928_8_gram24_leftRows.map Grid.ofRows
private theorem box27928_8_gram24_left_eq : splitChild? row27928Orientation.signs box27928_8_gram24_run64 0 0 1 9 (82124721982887) false = box27928_8_gram24_left := by decide +kernel

private def box27928_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram24_run64 0 0 1 9 (82124721982887) true).map Grid.toRows)
private def box27928_8_gram24_right : Option (Grid 12) := box27928_8_gram24_rightRows.map Grid.ofRows
private theorem box27928_8_gram24_right_eq : splitChild? row27928Orientation.signs box27928_8_gram24_run64 0 0 1 9 (82124721982887) true = box27928_8_gram24_right := by decide +kernel

private def box27928_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram24_left.bind (run row27928Orientation.signs 11 0x942042b7b28382913291409192619031b4902190b940))).map Grid.toRows)
private def box27928_8_gram25_run0 : Option (Grid 12) := box27928_8_gram25_run0Rows.map Grid.ofRows
private theorem box27928_8_gram25_run0_eq : (box27928_8_gram24_left.bind (run row27928Orientation.signs 11 0x942042b7b28382913291409192619031b4902190b940)) = box27928_8_gram25_run0 := by decide +kernel

private theorem box27928_8_gram25_run : box27928_8_gram24_left.bind (run row27928Orientation.signs 11 0x942042b7b28382913291409192619031b4902190b940) = box27928_8_gram25_run0 :=
  box27928_8_gram25_run0_eq

def box27928_8_gram25 : Tree 12 := .close 11 0x942042b7b28382913291409192619031b4902190b940
private theorem box27928_8_gram25_checked : box27928_8_gram25.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram24_left = true :=
  Tree.checkToFrom_close_eq box27928_8_gram25_run (by decide +kernel)

private def box27928_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram24_right.bind (run row27928Orientation.signs 25 0x8274847287428732849182614290219042b773648193b28373827362764286916491639143918291429132919031b4902190))).map Grid.toRows)
private def box27928_8_gram26_run0 : Option (Grid 12) := box27928_8_gram26_run0Rows.map Grid.ofRows
private theorem box27928_8_gram26_run0_eq : (box27928_8_gram24_right.bind (run row27928Orientation.signs 25 0x8274847287428732849182614290219042b773648193b28373827362764286916491639143918291429132919031b4902190)) = box27928_8_gram26_run0 := by decide +kernel

private theorem box27928_8_gram26_run : box27928_8_gram24_right.bind (run row27928Orientation.signs 25 0x8274847287428732849182614290219042b773648193b28373827362764286916491639143918291429132919031b4902190) = box27928_8_gram26_run0 :=
  box27928_8_gram26_run0_eq

def box27928_8_gram26 : Tree 12 := .close 25 0x8274847287428732849182614290219042b773648193b28373827362764286916491639143918291429132919031b4902190
private theorem box27928_8_gram26_checked : box27928_8_gram26.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram24_right = true :=
  Tree.checkToFrom_close_eq box27928_8_gram26_run (by decide +kernel)

def box27928_8_gram24 : Tree 12 := .split 93 0xb398b983b051b940b398b983b182b051b940b398b274b983b283b182b051b490b940b39842b7b274b983b283b182b051b490b39842b7b274b983b283b182b490b398b274b983b283b4904290b9403210b398b98394a0b398b983a062b940b398a296b983429132914091b3819261b051602194a02190b940b182a062409192618261b251b05194a02190a296b182a062a2914091926182615061b2516031602194a02190a196a06286916391a2916091409192615261602194a0 1 9 (82124721982887) box27928_8_gram25 box27928_8_gram26
private theorem box27928_8_gram24_checked : box27928_8_gram24.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram22_right = true :=
  Tree.checkToFrom_split_eq box27928_8_gram24_run box27928_8_gram24_left_eq box27928_8_gram24_right_eq box27928_8_gram25_checked box27928_8_gram26_checked

def box27928_8_gram22 : Tree 12 := .split 16 0x84934391409194a094a18691a091a0812190a196a0968193b083809160919031 1 6 (39701161756889) box27928_8_gram23 box27928_8_gram24
private theorem box27928_8_gram22_checked : box27928_8_gram22.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram21_left = true :=
  Tree.checkToFrom_split_eq box27928_8_gram22_run box27928_8_gram22_left_eq box27928_8_gram22_right_eq box27928_8_gram23_checked box27928_8_gram24_checked

private def box27928_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram21_right.bind (run row27928Orientation.signs 19 0x8490849394a0a062a291a0918091a08160212190a196a0968193439180916091903160212190))).map Grid.toRows)
private def box27928_8_gram27_run0 : Option (Grid 12) := box27928_8_gram27_run0Rows.map Grid.ofRows
private theorem box27928_8_gram27_run0_eq : (box27928_8_gram21_right.bind (run row27928Orientation.signs 19 0x8490849394a0a062a291a0918091a08160212190a196a0968193439180916091903160212190)) = box27928_8_gram27_run0 := by decide +kernel

private theorem box27928_8_gram27_run : box27928_8_gram21_right.bind (run row27928Orientation.signs 19 0x8490849394a0a062a291a0918091a08160212190a196a0968193439180916091903160212190) = box27928_8_gram27_run0 :=
  box27928_8_gram27_run0_eq

private def box27928_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram27_run0 0 0 1 6 (39701161756889) false).map Grid.toRows)
private def box27928_8_gram27_left : Option (Grid 12) := box27928_8_gram27_leftRows.map Grid.ofRows
private theorem box27928_8_gram27_left_eq : splitChild? row27928Orientation.signs box27928_8_gram27_run0 0 0 1 6 (39701161756889) false = box27928_8_gram27_left := by decide +kernel

private def box27928_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram27_run0 0 0 1 6 (39701161756889) true).map Grid.toRows)
private def box27928_8_gram27_right : Option (Grid 12) := box27928_8_gram27_rightRows.map Grid.ofRows
private theorem box27928_8_gram27_right_eq : splitChild? row27928Orientation.signs box27928_8_gram27_run0 0 0 1 6 (39701161756889) true = box27928_8_gram27_right := by decide +kernel

private def box27928_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram27_left.bind (run row27928Orientation.signs 3 0x619363916351))).map Grid.toRows)
private def box27928_8_gram28_run0 : Option (Grid 12) := box27928_8_gram28_run0Rows.map Grid.ofRows
private theorem box27928_8_gram28_run0_eq : (box27928_8_gram27_left.bind (run row27928Orientation.signs 3 0x619363916351)) = box27928_8_gram28_run0 := by decide +kernel

private theorem box27928_8_gram28_run : box27928_8_gram27_left.bind (run row27928Orientation.signs 3 0x619363916351) = box27928_8_gram28_run0 :=
  box27928_8_gram28_run0_eq

def box27928_8_gram28 : Tree 12 := .close 3 0x619363916351
private theorem box27928_8_gram28_checked : box27928_8_gram28.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram27_left = true :=
  Tree.checkToFrom_close_eq box27928_8_gram28_run (by decide +kernel)

private def box27928_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram27_right.bind (run row27928Orientation.signs 6 0xa0623210a296609143619261))).map Grid.toRows)
private def box27928_8_gram29_run0 : Option (Grid 12) := box27928_8_gram29_run0Rows.map Grid.ofRows
private theorem box27928_8_gram29_run0_eq : (box27928_8_gram27_right.bind (run row27928Orientation.signs 6 0xa0623210a296609143619261)) = box27928_8_gram29_run0 := by decide +kernel

private theorem box27928_8_gram29_run : box27928_8_gram27_right.bind (run row27928Orientation.signs 6 0xa0623210a296609143619261) = box27928_8_gram29_run0 :=
  box27928_8_gram29_run0_eq

private def box27928_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram29_run0 0 0 1 9 (104352914936873) false).map Grid.toRows)
private def box27928_8_gram29_left : Option (Grid 12) := box27928_8_gram29_leftRows.map Grid.ofRows
private theorem box27928_8_gram29_left_eq : splitChild? row27928Orientation.signs box27928_8_gram29_run0 0 0 1 9 (104352914936873) false = box27928_8_gram29_left := by decide +kernel

private def box27928_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram29_run0 0 0 1 9 (104352914936873) true).map Grid.toRows)
private def box27928_8_gram29_right : Option (Grid 12) := box27928_8_gram29_rightRows.map Grid.ofRows
private theorem box27928_8_gram29_right_eq : splitChild? row27928Orientation.signs box27928_8_gram29_run0 0 0 1 9 (104352914936873) true = box27928_8_gram29_right := by decide +kernel

private def box27928_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram29_left.bind (run row27928Orientation.signs 32 0x428782748764847287327632869184916491829142913291926194a0219032107364819373827362a0627642649163914391829142913291409192619031602194a02190))).map Grid.toRows)
private def box27928_8_gram30_run0 : Option (Grid 12) := box27928_8_gram30_run0Rows.map Grid.ofRows
private theorem box27928_8_gram30_run0_eq : (box27928_8_gram29_left.bind (run row27928Orientation.signs 32 0x428782748764847287327632869184916491829142913291926194a0219032107364819373827362a0627642649163914391829142913291409192619031602194a02190)) = box27928_8_gram30_run0 := by decide +kernel

private def box27928_8_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram30_run0.bind (run row27928Orientation.signs 2 0x42878274))).map Grid.toRows)
private def box27928_8_gram30_run32 : Option (Grid 12) := box27928_8_gram30_run32Rows.map Grid.ofRows
private theorem box27928_8_gram30_run32_eq : (box27928_8_gram30_run0.bind (run row27928Orientation.signs 2 0x42878274)) = box27928_8_gram30_run32 := by decide +kernel

private theorem box27928_8_gram30_run : box27928_8_gram29_left.bind (run row27928Orientation.signs 34 0x428782748764847287327632869184916491829142913291926194a0219032107364819373827362a0627642649163914391829142913291409192619031602194a02190) = box27928_8_gram30_run32 :=
  run_from_eq row27928Orientation.signs 32 2 0x428782748764847287327632869184916491829142913291926194a0219032107364819373827362a0627642649163914391829142913291409192619031602194a02190 box27928_8_gram30_run0_eq (box27928_8_gram30_run32_eq)

def box27928_8_gram30 : Tree 12 := .close 34 0x428782748764847287327632869184916491829142913291926194a0219032107364819373827362a0627642649163914391829142913291409192619031602194a02190
private theorem box27928_8_gram30_checked : box27928_8_gram30.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram29_left = true :=
  Tree.checkToFrom_close_eq box27928_8_gram30_run (by decide +kernel)

private def box27928_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram29_right.bind (run row27928Orientation.signs 32 0x4320329842878274847287328491829142919261826194a0213032107364819373827362a0627642869164916391439182914291329160914091946192619031602194a02190))).map Grid.toRows)
private def box27928_8_gram31_run0 : Option (Grid 12) := box27928_8_gram31_run0Rows.map Grid.ofRows
private theorem box27928_8_gram31_run0_eq : (box27928_8_gram29_right.bind (run row27928Orientation.signs 32 0x4320329842878274847287328491829142919261826194a0213032107364819373827362a0627642869164916391439182914291329160914091946192619031602194a02190)) = box27928_8_gram31_run0 := by decide +kernel

private def box27928_8_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram31_run0.bind (run row27928Orientation.signs 3 0x432032984287))).map Grid.toRows)
private def box27928_8_gram31_run32 : Option (Grid 12) := box27928_8_gram31_run32Rows.map Grid.ofRows
private theorem box27928_8_gram31_run32_eq : (box27928_8_gram31_run0.bind (run row27928Orientation.signs 3 0x432032984287)) = box27928_8_gram31_run32 := by decide +kernel

private theorem box27928_8_gram31_run : box27928_8_gram29_right.bind (run row27928Orientation.signs 35 0x4320329842878274847287328491829142919261826194a0213032107364819373827362a0627642869164916391439182914291329160914091946192619031602194a02190) = box27928_8_gram31_run32 :=
  run_from_eq row27928Orientation.signs 32 3 0x4320329842878274847287328491829142919261826194a0213032107364819373827362a0627642869164916391439182914291329160914091946192619031602194a02190 box27928_8_gram31_run0_eq (box27928_8_gram31_run32_eq)

def box27928_8_gram31 : Tree 12 := .close 35 0x4320329842878274847287328491829142919261826194a0213032107364819373827362a0627642869164916391439182914291329160914091946192619031602194a02190
private theorem box27928_8_gram31_checked : box27928_8_gram31.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram29_right = true :=
  Tree.checkToFrom_close_eq box27928_8_gram31_run (by decide +kernel)

def box27928_8_gram29 : Tree 12 := .split 6 0xa0623210a296609143619261 1 9 (104352914936873) box27928_8_gram30 box27928_8_gram31
private theorem box27928_8_gram29_checked : box27928_8_gram29.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram27_right = true :=
  Tree.checkToFrom_split_eq box27928_8_gram29_run box27928_8_gram29_left_eq box27928_8_gram29_right_eq box27928_8_gram30_checked box27928_8_gram31_checked

def box27928_8_gram27 : Tree 12 := .split 19 0x8490849394a0a062a291a0918091a08160212190a196a0968193439180916091903160212190 1 6 (39701161756889) box27928_8_gram28 box27928_8_gram29
private theorem box27928_8_gram27_checked : box27928_8_gram27.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram21_right = true :=
  Tree.checkToFrom_split_eq box27928_8_gram27_run box27928_8_gram27_left_eq box27928_8_gram27_right_eq box27928_8_gram28_checked box27928_8_gram29_checked

def box27928_8_gram21 : Tree 12 := .split 0 0x0 1 9 (93238818459880) box27928_8_gram22 box27928_8_gram27
private theorem box27928_8_gram21_checked : box27928_8_gram21.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram20_left = true :=
  Tree.checkToFrom_split_eq box27928_8_gram21_run box27928_8_gram21_left_eq box27928_8_gram21_right_eq box27928_8_gram22_checked box27928_8_gram27_checked

private def box27928_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram20_right.bind (run row27928Orientation.signs 2 0xa1966031))).map Grid.toRows)
private def box27928_8_gram32_run0 : Option (Grid 12) := box27928_8_gram32_run0Rows.map Grid.ofRows
private theorem box27928_8_gram32_run0_eq : (box27928_8_gram20_right.bind (run row27928Orientation.signs 2 0xa1966031)) = box27928_8_gram32_run0 := by decide +kernel

private theorem box27928_8_gram32_run : box27928_8_gram20_right.bind (run row27928Orientation.signs 2 0xa1966031) = box27928_8_gram32_run0 :=
  box27928_8_gram32_run0_eq

private def box27928_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram32_run0 0 0 1 9 (93238818459880) false).map Grid.toRows)
private def box27928_8_gram32_left : Option (Grid 12) := box27928_8_gram32_leftRows.map Grid.ofRows
private theorem box27928_8_gram32_left_eq : splitChild? row27928Orientation.signs box27928_8_gram32_run0 0 0 1 9 (93238818459880) false = box27928_8_gram32_left := by decide +kernel

private def box27928_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram32_run0 0 0 1 9 (93238818459880) true).map Grid.toRows)
private def box27928_8_gram32_right : Option (Grid 12) := box27928_8_gram32_rightRows.map Grid.ofRows
private theorem box27928_8_gram32_right_eq : splitChild? row27928Orientation.signs box27928_8_gram32_run0 0 0 1 9 (93238818459880) true = box27928_8_gram32_right := by decide +kernel

private def box27928_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram32_left.bind (run row27928Orientation.signs 28 0x8493439182914091852194a02190a2965263a062869182913291a091a08192612190a296a1968193b083a062a29180916091926190312190))).map Grid.toRows)
private def box27928_8_gram33_run0 : Option (Grid 12) := box27928_8_gram33_run0Rows.map Grid.ofRows
private theorem box27928_8_gram33_run0_eq : (box27928_8_gram32_left.bind (run row27928Orientation.signs 28 0x8493439182914091852194a02190a2965263a062869182913291a091a08192612190a296a1968193b083a062a29180916091926190312190)) = box27928_8_gram33_run0 := by decide +kernel

private theorem box27928_8_gram33_run : box27928_8_gram32_left.bind (run row27928Orientation.signs 28 0x8493439182914091852194a02190a2965263a062869182913291a091a08192612190a296a1968193b083a062a29180916091926190312190) = box27928_8_gram33_run0 :=
  box27928_8_gram33_run0_eq

private def box27928_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram33_run0 0 0 1 6 (74641416474483) false).map Grid.toRows)
private def box27928_8_gram33_left : Option (Grid 12) := box27928_8_gram33_leftRows.map Grid.ofRows
private theorem box27928_8_gram33_left_eq : splitChild? row27928Orientation.signs box27928_8_gram33_run0 0 0 1 6 (74641416474483) false = box27928_8_gram33_left := by decide +kernel

private def box27928_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram33_run0 0 0 1 6 (74641416474483) true).map Grid.toRows)
private def box27928_8_gram33_right : Option (Grid 12) := box27928_8_gram33_rightRows.map Grid.ofRows
private theorem box27928_8_gram33_right_eq : splitChild? row27928Orientation.signs box27928_8_gram33_run0 0 0 1 6 (74641416474483) true = box27928_8_gram33_right := by decide +kernel

private def box27928_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram33_left.bind (run row27928Orientation.signs 32 0x84b78732b4907364b98376426491b05194a04290b386b186b6857382a062439142917341852194a03210a29671a47182a762439182914091b3818561926182615261506194a02190a296a196b186b685a0628691639160918561926160318621))).map Grid.toRows)
private def box27928_8_gram34_run0 : Option (Grid 12) := box27928_8_gram34_run0Rows.map Grid.ofRows
private theorem box27928_8_gram34_run0_eq : (box27928_8_gram33_left.bind (run row27928Orientation.signs 32 0x84b78732b4907364b98376426491b05194a04290b386b186b6857382a062439142917341852194a03210a29671a47182a762439182914091b3818561926182615261506194a02190a296a196b186b685a0628691639160918561926160318621)) = box27928_8_gram34_run0 := by decide +kernel

private def box27928_8_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram34_run0.bind (run row27928Orientation.signs 16 0x84b78732b4907364b98376426491b05194a04290b386b186b6857382a0624391))).map Grid.toRows)
private def box27928_8_gram34_run32 : Option (Grid 12) := box27928_8_gram34_run32Rows.map Grid.ofRows
private theorem box27928_8_gram34_run32_eq : (box27928_8_gram34_run0.bind (run row27928Orientation.signs 16 0x84b78732b4907364b98376426491b05194a04290b386b186b6857382a0624391)) = box27928_8_gram34_run32 := by decide +kernel

private theorem box27928_8_gram34_run : box27928_8_gram33_left.bind (run row27928Orientation.signs 48 0x84b78732b4907364b98376426491b05194a04290b386b186b6857382a062439142917341852194a03210a29671a47182a762439182914091b3818561926182615261506194a02190a296a196b186b685a0628691639160918561926160318621) = box27928_8_gram34_run32 :=
  run_from_eq row27928Orientation.signs 32 16 0x84b78732b4907364b98376426491b05194a04290b386b186b6857382a062439142917341852194a03210a29671a47182a762439182914091b3818561926182615261506194a02190a296a196b186b685a0628691639160918561926160318621 box27928_8_gram34_run0_eq (box27928_8_gram34_run32_eq)

private def box27928_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram34_run32 0 0 1 9 (82124721982887) false).map Grid.toRows)
private def box27928_8_gram34_left : Option (Grid 12) := box27928_8_gram34_leftRows.map Grid.ofRows
private theorem box27928_8_gram34_left_eq : splitChild? row27928Orientation.signs box27928_8_gram34_run32 0 0 1 9 (82124721982887) false = box27928_8_gram34_left := by decide +kernel

private def box27928_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram34_run32 0 0 1 9 (82124721982887) true).map Grid.toRows)
private def box27928_8_gram34_right : Option (Grid 12) := box27928_8_gram34_rightRows.map Grid.ofRows
private theorem box27928_8_gram34_right_eq : splitChild? row27928Orientation.signs box27928_8_gram34_run32 0 0 1 9 (82124721982887) true = box27928_8_gram34_right := by decide +kernel

private def box27928_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram34_left.bind (run row27928Orientation.signs 32 0x80748764706464838043708284728742764284916491439182914291809140919481926194a0219084b742b787648193b28376428691849164918291429132914091926190312190))).map Grid.toRows)
private def box27928_8_gram35_run0 : Option (Grid 12) := box27928_8_gram35_run0Rows.map Grid.ofRows
private theorem box27928_8_gram35_run0_eq : (box27928_8_gram34_left.bind (run row27928Orientation.signs 32 0x80748764706464838043708284728742764284916491439182914291809140919481926194a0219084b742b787648193b28376428691849164918291429132914091926190312190)) = box27928_8_gram35_run0 := by decide +kernel

private def box27928_8_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram35_run0.bind (run row27928Orientation.signs 4 0x8074876470646483))).map Grid.toRows)
private def box27928_8_gram35_run32 : Option (Grid 12) := box27928_8_gram35_run32Rows.map Grid.ofRows
private theorem box27928_8_gram35_run32_eq : (box27928_8_gram35_run0.bind (run row27928Orientation.signs 4 0x8074876470646483)) = box27928_8_gram35_run32 := by decide +kernel

private theorem box27928_8_gram35_run : box27928_8_gram34_left.bind (run row27928Orientation.signs 36 0x80748764706464838043708284728742764284916491439182914291809140919481926194a0219084b742b787648193b28376428691849164918291429132914091926190312190) = box27928_8_gram35_run32 :=
  run_from_eq row27928Orientation.signs 32 4 0x80748764706464838043708284728742764284916491439182914291809140919481926194a0219084b742b787648193b28376428691849164918291429132914091926190312190 box27928_8_gram35_run0_eq (box27928_8_gram35_run32_eq)

def box27928_8_gram35 : Tree 12 := .close 36 0x80748764706464838043708284728742764284916491439182914291809140919481926194a0219084b742b787648193b28376428691849164918291429132914091926190312190
private theorem box27928_8_gram35_checked : box27928_8_gram35.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram34_left = true :=
  Tree.checkToFrom_close_eq box27928_8_gram35_run (by decide +kernel)

private def box27928_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram34_right.bind (run row27928Orientation.signs 20 0x847287428491829142919481926194a0219084b78764819376428491649142914091926190312190))).map Grid.toRows)
private def box27928_8_gram36_run0 : Option (Grid 12) := box27928_8_gram36_run0Rows.map Grid.ofRows
private theorem box27928_8_gram36_run0_eq : (box27928_8_gram34_right.bind (run row27928Orientation.signs 20 0x847287428491829142919481926194a0219084b78764819376428491649142914091926190312190)) = box27928_8_gram36_run0 := by decide +kernel

private theorem box27928_8_gram36_run : box27928_8_gram34_right.bind (run row27928Orientation.signs 20 0x847287428491829142919481926194a0219084b78764819376428491649142914091926190312190) = box27928_8_gram36_run0 :=
  box27928_8_gram36_run0_eq

def box27928_8_gram36 : Tree 12 := .close 20 0x847287428491829142919481926194a0219084b78764819376428491649142914091926190312190
private theorem box27928_8_gram36_checked : box27928_8_gram36.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram34_right = true :=
  Tree.checkToFrom_close_eq box27928_8_gram36_run (by decide +kernel)

def box27928_8_gram34 : Tree 12 := .split 48 0x84b78732b4907364b98376426491b05194a04290b386b186b6857382a062439142917341852194a03210a29671a47182a762439182914091b3818561926182615261506194a02190a296a196b186b685a0628691639160918561926160318621 1 9 (82124721982887) box27928_8_gram35 box27928_8_gram36
private theorem box27928_8_gram34_checked : box27928_8_gram34.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram33_left = true :=
  Tree.checkToFrom_split_eq box27928_8_gram34_run box27928_8_gram34_left_eq box27928_8_gram34_right_eq box27928_8_gram35_checked box27928_8_gram36_checked

private def box27928_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram33_right.bind (run row27928Orientation.signs 4 0x9231912032102196))).map Grid.toRows)
private def box27928_8_gram37_run0 : Option (Grid 12) := box27928_8_gram37_run0Rows.map Grid.ofRows
private theorem box27928_8_gram37_run0_eq : (box27928_8_gram33_right.bind (run row27928Orientation.signs 4 0x9231912032102196)) = box27928_8_gram37_run0 := by decide +kernel

private theorem box27928_8_gram37_run : box27928_8_gram33_right.bind (run row27928Orientation.signs 4 0x9231912032102196) = box27928_8_gram37_run0 :=
  box27928_8_gram37_run0_eq

def box27928_8_gram37 : Tree 12 := .close 4 0x9231912032102196
private theorem box27928_8_gram37_checked : box27928_8_gram37.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram33_right = true :=
  Tree.checkToFrom_close_eq box27928_8_gram37_run (by decide +kernel)

def box27928_8_gram33 : Tree 12 := .split 28 0x8493439182914091852194a02190a2965263a062869182913291a091a08192612190a296a1968193b083a062a29180916091926190312190 1 6 (74641416474483) box27928_8_gram34 box27928_8_gram37
private theorem box27928_8_gram33_checked : box27928_8_gram33.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram32_left = true :=
  Tree.checkToFrom_split_eq box27928_8_gram33_run box27928_8_gram33_left_eq box27928_8_gram33_right_eq box27928_8_gram34_checked box27928_8_gram37_checked

private def box27928_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram32_right.bind (run row27928Orientation.signs 8 0x90212190912092102196926190312190))).map Grid.toRows)
private def box27928_8_gram38_run0 : Option (Grid 12) := box27928_8_gram38_run0Rows.map Grid.ofRows
private theorem box27928_8_gram38_run0_eq : (box27928_8_gram32_right.bind (run row27928Orientation.signs 8 0x90212190912092102196926190312190)) = box27928_8_gram38_run0 := by decide +kernel

private theorem box27928_8_gram38_run : box27928_8_gram32_right.bind (run row27928Orientation.signs 8 0x90212190912092102196926190312190) = box27928_8_gram38_run0 :=
  box27928_8_gram38_run0_eq

def box27928_8_gram38 : Tree 12 := .close 8 0x90212190912092102196926190312190
private theorem box27928_8_gram38_checked : box27928_8_gram38.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box27928_8_gram38_run (by decide +kernel)

def box27928_8_gram32 : Tree 12 := .split 2 0xa1966031 1 9 (93238818459880) box27928_8_gram33 box27928_8_gram38
private theorem box27928_8_gram32_checked : box27928_8_gram32.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram20_right = true :=
  Tree.checkToFrom_split_eq box27928_8_gram32_run box27928_8_gram32_left_eq box27928_8_gram32_right_eq box27928_8_gram33_checked box27928_8_gram38_checked

def box27928_8_gram20 : Tree 12 := .split 1 0x9031 1 6 (57171289115686) box27928_8_gram21 box27928_8_gram32
theorem box27928_8_gram20_checked : box27928_8_gram20.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box27928_8_gram20_run box27928_8_gram20_left_eq box27928_8_gram20_right_eq box27928_8_gram21_checked box27928_8_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
