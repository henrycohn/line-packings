module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box10.Bounds

/-! # Gram checks for row 27928 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27928_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram1_right.bind (run row27928Orientation.signs 1 0xb165))).map Grid.toRows)
private def box27928_10_gram39_run0 : Option (Grid 12) := box27928_10_gram39_run0Rows.map Grid.ofRows
private theorem box27928_10_gram39_run0_eq : (box27928_10_gram1_right.bind (run row27928Orientation.signs 1 0xb165)) = box27928_10_gram39_run0 := by decide +kernel

private theorem box27928_10_gram39_run : box27928_10_gram1_right.bind (run row27928Orientation.signs 1 0xb165) = box27928_10_gram39_run0 :=
  box27928_10_gram39_run0_eq

private def box27928_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram39_run0 0 0 1 9 (64156582317771) false).map Grid.toRows)
private def box27928_10_gram39_left : Option (Grid 12) := box27928_10_gram39_leftRows.map Grid.ofRows
private theorem box27928_10_gram39_left_eq : splitChild? row27928Orientation.signs box27928_10_gram39_run0 0 0 1 9 (64156582317771) false = box27928_10_gram39_left := by decide +kernel

private def box27928_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram39_run0 0 0 1 9 (64156582317771) true).map Grid.toRows)
private def box27928_10_gram39_right : Option (Grid 12) := box27928_10_gram39_rightRows.map Grid.ofRows
private theorem box27928_10_gram39_right_eq : splitChild? row27928Orientation.signs box27928_10_gram39_run0 0 0 1 9 (64156582317771) true = box27928_10_gram39_right := by decide +kernel

private def box27928_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram39_left.bind (run row27928Orientation.signs 2 0x82912190))).map Grid.toRows)
private def box27928_10_gram40_run0 : Option (Grid 12) := box27928_10_gram40_run0Rows.map Grid.ofRows
private theorem box27928_10_gram40_run0_eq : (box27928_10_gram39_left.bind (run row27928Orientation.signs 2 0x82912190)) = box27928_10_gram40_run0 := by decide +kernel

private theorem box27928_10_gram40_run : box27928_10_gram39_left.bind (run row27928Orientation.signs 2 0x82912190) = box27928_10_gram40_run0 :=
  box27928_10_gram40_run0_eq

private def box27928_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram40_run0 0 0 1 6 (124856610698459) false).map Grid.toRows)
private def box27928_10_gram40_left : Option (Grid 12) := box27928_10_gram40_leftRows.map Grid.ofRows
private theorem box27928_10_gram40_left_eq : splitChild? row27928Orientation.signs box27928_10_gram40_run0 0 0 1 6 (124856610698459) false = box27928_10_gram40_left := by decide +kernel

private def box27928_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram40_run0 0 0 1 6 (124856610698459) true).map Grid.toRows)
private def box27928_10_gram40_right : Option (Grid 12) := box27928_10_gram40_rightRows.map Grid.ofRows
private theorem box27928_10_gram40_right_eq : splitChild? row27928Orientation.signs box27928_10_gram40_run0 0 0 1 6 (124856610698459) true = box27928_10_gram40_right := by decide +kernel

private def box27928_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram40_left.bind (run row27928Orientation.signs 3 0xa19652618621))).map Grid.toRows)
private def box27928_10_gram41_run0 : Option (Grid 12) := box27928_10_gram41_run0Rows.map Grid.ofRows
private theorem box27928_10_gram41_run0_eq : (box27928_10_gram40_left.bind (run row27928Orientation.signs 3 0xa19652618621)) = box27928_10_gram41_run0 := by decide +kernel

private theorem box27928_10_gram41_run : box27928_10_gram40_left.bind (run row27928Orientation.signs 3 0xa19652618621) = box27928_10_gram41_run0 :=
  box27928_10_gram41_run0_eq

private def box27928_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram41_run0 0 0 1 9 (46377381359056) false).map Grid.toRows)
private def box27928_10_gram41_left : Option (Grid 12) := box27928_10_gram41_leftRows.map Grid.ofRows
private theorem box27928_10_gram41_left_eq : splitChild? row27928Orientation.signs box27928_10_gram41_run0 0 0 1 9 (46377381359056) false = box27928_10_gram41_left := by decide +kernel

private def box27928_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram41_run0 0 0 1 9 (46377381359056) true).map Grid.toRows)
private def box27928_10_gram41_right : Option (Grid 12) := box27928_10_gram41_rightRows.map Grid.ofRows
private theorem box27928_10_gram41_right_eq : splitChild? row27928Orientation.signs box27928_10_gram41_run0 0 0 1 9 (46377381359056) true = box27928_10_gram41_right := by decide +kernel

private def box27928_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram41_left.bind (run row27928Orientation.signs 5 0x21908193809190319521))).map Grid.toRows)
private def box27928_10_gram42_run0 : Option (Grid 12) := box27928_10_gram42_run0Rows.map Grid.ofRows
private theorem box27928_10_gram42_run0_eq : (box27928_10_gram41_left.bind (run row27928Orientation.signs 5 0x21908193809190319521)) = box27928_10_gram42_run0 := by decide +kernel

private theorem box27928_10_gram42_run : box27928_10_gram41_left.bind (run row27928Orientation.signs 5 0x21908193809190319521) = box27928_10_gram42_run0 :=
  box27928_10_gram42_run0_eq

private def box27928_10_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram42_run0 0 0 1 6 (109433859278401) false).map Grid.toRows)
private def box27928_10_gram42_left : Option (Grid 12) := box27928_10_gram42_leftRows.map Grid.ofRows
private theorem box27928_10_gram42_left_eq : splitChild? row27928Orientation.signs box27928_10_gram42_run0 0 0 1 6 (109433859278401) false = box27928_10_gram42_left := by decide +kernel

private def box27928_10_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram42_run0 0 0 1 6 (109433859278401) true).map Grid.toRows)
private def box27928_10_gram42_right : Option (Grid 12) := box27928_10_gram42_rightRows.map Grid.ofRows
private theorem box27928_10_gram42_right_eq : splitChild? row27928Orientation.signs box27928_10_gram42_run0 0 0 1 6 (109433859278401) true = box27928_10_gram42_right := by decide +kernel

private def box27928_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram42_left.bind (run row27928Orientation.signs 17 0xb398b186b695b983b398b983b398b983b398b983b39894a1a196b953869160919561))).map Grid.toRows)
private def box27928_10_gram43_run0 : Option (Grid 12) := box27928_10_gram43_run0Rows.map Grid.ofRows
private theorem box27928_10_gram43_run0_eq : (box27928_10_gram42_left.bind (run row27928Orientation.signs 17 0xb398b186b695b983b398b983b398b983b398b983b39894a1a196b953869160919561)) = box27928_10_gram43_run0 := by decide +kernel

private theorem box27928_10_gram43_run : box27928_10_gram42_left.bind (run row27928Orientation.signs 17 0xb398b186b695b983b398b983b398b983b398b983b39894a1a196b953869160919561) = box27928_10_gram43_run0 :=
  box27928_10_gram43_run0_eq

private def box27928_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram43_run0 0 0 1 9 (37487780879699) false).map Grid.toRows)
private def box27928_10_gram43_left : Option (Grid 12) := box27928_10_gram43_leftRows.map Grid.ofRows
private theorem box27928_10_gram43_left_eq : splitChild? row27928Orientation.signs box27928_10_gram43_run0 0 0 1 9 (37487780879699) false = box27928_10_gram43_left := by decide +kernel

private def box27928_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram43_run0 0 0 1 9 (37487780879699) true).map Grid.toRows)
private def box27928_10_gram43_right : Option (Grid 12) := box27928_10_gram43_rightRows.map Grid.ofRows
private theorem box27928_10_gram43_right_eq : splitChild? row27928Orientation.signs box27928_10_gram43_run0 0 0 1 9 (37487780879699) true = box27928_10_gram43_right := by decide +kernel

private def box27928_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram43_left.bind (run row27928Orientation.signs 32 0xb294b274b983b472b491b29142912190b398b19842b7b986b186b695b983b283b26394a18691b491329063b8b398b198a196b186b6958193b983b953b65394a18691639182913291956192619031))).map Grid.toRows)
private def box27928_10_gram44_run0 : Option (Grid 12) := box27928_10_gram44_run0Rows.map Grid.ofRows
private theorem box27928_10_gram44_run0_eq : (box27928_10_gram43_left.bind (run row27928Orientation.signs 32 0xb294b274b983b472b491b29142912190b398b19842b7b986b186b695b983b283b26394a18691b491329063b8b398b198a196b186b6958193b983b953b65394a18691639182913291956192619031)) = box27928_10_gram44_run0 := by decide +kernel

private def box27928_10_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram44_run0.bind (run row27928Orientation.signs 7 0xb294b274b983b472b491b2914291))).map Grid.toRows)
private def box27928_10_gram44_run32 : Option (Grid 12) := box27928_10_gram44_run32Rows.map Grid.ofRows
private theorem box27928_10_gram44_run32_eq : (box27928_10_gram44_run0.bind (run row27928Orientation.signs 7 0xb294b274b983b472b491b2914291)) = box27928_10_gram44_run32 := by decide +kernel

private theorem box27928_10_gram44_run : box27928_10_gram43_left.bind (run row27928Orientation.signs 39 0xb294b274b983b472b491b29142912190b398b19842b7b986b186b695b983b283b26394a18691b491329063b8b398b198a196b186b6958193b983b953b65394a18691639182913291956192619031) = box27928_10_gram44_run32 :=
  run_from_eq row27928Orientation.signs 32 7 0xb294b274b983b472b491b29142912190b398b19842b7b986b186b695b983b283b26394a18691b491329063b8b398b198a196b186b6958193b983b953b65394a18691639182913291956192619031 box27928_10_gram44_run0_eq (box27928_10_gram44_run32_eq)

def box27928_10_gram44 : Tree 12 := .close 39 0xb294b274b983b472b491b29142912190b398b19842b7b986b186b695b983b283b26394a18691b491329063b8b398b198a196b186b6958193b983b953b65394a18691639182913291956192619031
private theorem box27928_10_gram44_checked : box27928_10_gram44.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram43_left = true :=
  Tree.checkToFrom_close_eq box27928_10_gram44_run (by decide +kernel)

private def box27928_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram43_right.bind (run row27928Orientation.signs 32 0x942194a0942042b7b283b491829142913291a091926194a0b4902190b398a196b186b6958193b983b083b953a0628691a2916091409195619261b06190312190))).map Grid.toRows)
private def box27928_10_gram45_run0 : Option (Grid 12) := box27928_10_gram45_run0Rows.map Grid.ofRows
private theorem box27928_10_gram45_run0_eq : (box27928_10_gram43_right.bind (run row27928Orientation.signs 32 0x942194a0942042b7b283b491829142913291a091926194a0b4902190b398a196b186b6958193b983b083b953a0628691a2916091409195619261b06190312190)) = box27928_10_gram45_run0 := by decide +kernel

private theorem box27928_10_gram45_run : box27928_10_gram43_right.bind (run row27928Orientation.signs 32 0x942194a0942042b7b283b491829142913291a091926194a0b4902190b398a196b186b6958193b983b083b953a0628691a2916091409195619261b06190312190) = box27928_10_gram45_run0 :=
  box27928_10_gram45_run0_eq

def box27928_10_gram45 : Tree 12 := .close 32 0x942194a0942042b7b283b491829142913291a091926194a0b4902190b398a196b186b6958193b983b083b953a0628691a2916091409195619261b06190312190
private theorem box27928_10_gram45_checked : box27928_10_gram45.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram43_right = true :=
  Tree.checkToFrom_close_eq box27928_10_gram45_run (by decide +kernel)

def box27928_10_gram43 : Tree 12 := .split 17 0xb398b186b695b983b398b983b398b983b398b983b39894a1a196b953869160919561 1 9 (37487780879699) box27928_10_gram44 box27928_10_gram45
private theorem box27928_10_gram43_checked : box27928_10_gram43.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram42_left = true :=
  Tree.checkToFrom_split_eq box27928_10_gram43_run box27928_10_gram43_left_eq box27928_10_gram43_right_eq box27928_10_gram44_checked box27928_10_gram45_checked

private def box27928_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram42_right.bind (run row27928Orientation.signs 27 0xb398b983b398b983b398b983b953952194a0a06252613210b398a296a19621968463b9538691a2916091956143619261643160318410))).map Grid.toRows)
private def box27928_10_gram46_run0 : Option (Grid 12) := box27928_10_gram46_run0Rows.map Grid.ofRows
private theorem box27928_10_gram46_run0_eq : (box27928_10_gram42_right.bind (run row27928Orientation.signs 27 0xb398b983b398b983b398b983b953952194a0a06252613210b398a296a19621968463b9538691a2916091956143619261643160318410)) = box27928_10_gram46_run0 := by decide +kernel

private theorem box27928_10_gram46_run : box27928_10_gram42_right.bind (run row27928Orientation.signs 27 0xb398b983b398b983b398b983b953952194a0a06252613210b398a296a19621968463b9538691a2916091956143619261643160318410) = box27928_10_gram46_run0 :=
  box27928_10_gram46_run0_eq

private def box27928_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram46_run0 0 0 1 9 (37487780879699) false).map Grid.toRows)
private def box27928_10_gram46_left : Option (Grid 12) := box27928_10_gram46_leftRows.map Grid.ofRows
private theorem box27928_10_gram46_left_eq : splitChild? row27928Orientation.signs box27928_10_gram46_run0 0 0 1 9 (37487780879699) false = box27928_10_gram46_left := by decide +kernel

private def box27928_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram46_run0 0 0 1 9 (37487780879699) true).map Grid.toRows)
private def box27928_10_gram46_right : Option (Grid 12) := box27928_10_gram46_rightRows.map Grid.ofRows
private theorem box27928_10_gram46_right_eq : splitChild? row27928Orientation.signs box27928_10_gram46_run0 0 0 1 9 (37487780879699) true = box27928_10_gram46_right := by decide +kernel

private def box27928_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram46_left.bind (run row27928Orientation.signs 25 0x9421942042b7b486b283b653869184916491829140914231532194a0219063a9b3988193b983b953a062a391609195619031))).map Grid.toRows)
private def box27928_10_gram47_run0 : Option (Grid 12) := box27928_10_gram47_run0Rows.map Grid.ofRows
private theorem box27928_10_gram47_run0_eq : (box27928_10_gram46_left.bind (run row27928Orientation.signs 25 0x9421942042b7b486b283b653869184916491829140914231532194a0219063a9b3988193b983b953a062a391609195619031)) = box27928_10_gram47_run0 := by decide +kernel

private theorem box27928_10_gram47_run : box27928_10_gram46_left.bind (run row27928Orientation.signs 25 0x9421942042b7b486b283b653869184916491829140914231532194a0219063a9b3988193b983b953a062a391609195619031) = box27928_10_gram47_run0 :=
  box27928_10_gram47_run0_eq

def box27928_10_gram47 : Tree 12 := .close 25 0x9421942042b7b486b283b653869184916491829140914231532194a0219063a9b3988193b983b953a062a391609195619031
private theorem box27928_10_gram47_checked : box27928_10_gram47.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram46_left = true :=
  Tree.checkToFrom_close_eq box27928_10_gram47_run (by decide +kernel)

private def box27928_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram46_right.bind (run row27928Orientation.signs 32 0xb274b283b463b6536392b47264916391439182913291b2514231532194a0219091209210321063a92196b386b1868193b283b653a0628691a3914391a291829160914091926152619031632153212190))).map Grid.toRows)
private def box27928_10_gram48_run0 : Option (Grid 12) := box27928_10_gram48_run0Rows.map Grid.ofRows
private theorem box27928_10_gram48_run0_eq : (box27928_10_gram46_right.bind (run row27928Orientation.signs 32 0xb274b283b463b6536392b47264916391439182913291b2514231532194a0219091209210321063a92196b386b1868193b283b653a0628691a3914391a291829160914091926152619031632153212190)) = box27928_10_gram48_run0 := by decide +kernel

private def box27928_10_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram48_run0.bind (run row27928Orientation.signs 8 0xb274b283b463b6536392b47264916391))).map Grid.toRows)
private def box27928_10_gram48_run32 : Option (Grid 12) := box27928_10_gram48_run32Rows.map Grid.ofRows
private theorem box27928_10_gram48_run32_eq : (box27928_10_gram48_run0.bind (run row27928Orientation.signs 8 0xb274b283b463b6536392b47264916391)) = box27928_10_gram48_run32 := by decide +kernel

private theorem box27928_10_gram48_run : box27928_10_gram46_right.bind (run row27928Orientation.signs 40 0xb274b283b463b6536392b47264916391439182913291b2514231532194a0219091209210321063a92196b386b1868193b283b653a0628691a3914391a291829160914091926152619031632153212190) = box27928_10_gram48_run32 :=
  run_from_eq row27928Orientation.signs 32 8 0xb274b283b463b6536392b47264916391439182913291b2514231532194a0219091209210321063a92196b386b1868193b283b653a0628691a3914391a291829160914091926152619031632153212190 box27928_10_gram48_run0_eq (box27928_10_gram48_run32_eq)

def box27928_10_gram48 : Tree 12 := .close 40 0xb274b283b463b6536392b47264916391439182913291b2514231532194a0219091209210321063a92196b386b1868193b283b653a0628691a3914391a291829160914091926152619031632153212190
private theorem box27928_10_gram48_checked : box27928_10_gram48.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram46_right = true :=
  Tree.checkToFrom_close_eq box27928_10_gram48_run (by decide +kernel)

def box27928_10_gram46 : Tree 12 := .split 27 0xb398b983b398b983b398b983b953952194a0a06252613210b398a296a19621968463b9538691a2916091956143619261643160318410 1 9 (37487780879699) box27928_10_gram47 box27928_10_gram48
private theorem box27928_10_gram46_checked : box27928_10_gram46.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram42_right = true :=
  Tree.checkToFrom_split_eq box27928_10_gram46_run box27928_10_gram46_left_eq box27928_10_gram46_right_eq box27928_10_gram47_checked box27928_10_gram48_checked

def box27928_10_gram42 : Tree 12 := .split 5 0x21908193809190319521 1 6 (109433859278401) box27928_10_gram43 box27928_10_gram46
private theorem box27928_10_gram42_checked : box27928_10_gram42.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram41_left = true :=
  Tree.checkToFrom_split_eq box27928_10_gram42_run box27928_10_gram42_left_eq box27928_10_gram42_right_eq box27928_10_gram43_checked box27928_10_gram46_checked

private def box27928_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram41_right.bind (run row27928Orientation.signs 32 0xb283b273b372b386b6957364b983b283b653b382b3727632869163a97364b283b273b3827382a35276326491a3914391b25186219521532194a0a190321063a9a296a1967364b28352636192b3827382b182a062a35276326491a39143918291329140915261b251532194a0a1902190321063a9a5967364b283526361926092b3827382b182a062a35276326491a391439182913291a0914091436192615261b2519521532194a0219063a9a596a296a1967364b283526361926092b3827382b182a35276426491a3914391829142914091436192615261b2519521532194a0a190321063a9a19673a4b283a762a062a352a391439182913291a0914091532194a02190a596a296a19261926092a06292615261219095103210a296a196219681936092a2919461926190319521602150212190))).map Grid.toRows)
private def box27928_10_gram49_run0 : Option (Grid 12) := box27928_10_gram49_run0Rows.map Grid.ofRows
private theorem box27928_10_gram49_run0_eq : (box27928_10_gram41_right.bind (run row27928Orientation.signs 32 0xb283b273b372b386b6957364b983b283b653b382b3727632869163a97364b283b273b3827382a35276326491a3914391b25186219521532194a0a190321063a9a296a1967364b28352636192b3827382b182a062a35276326491a39143918291329140915261b251532194a0a1902190321063a9a5967364b283526361926092b3827382b182a062a35276326491a391439182913291a0914091436192615261b2519521532194a0219063a9a596a296a1967364b283526361926092b3827382b182a35276426491a3914391829142914091436192615261b2519521532194a0a190321063a9a19673a4b283a762a062a352a391439182913291a0914091532194a02190a596a296a19261926092a06292615261219095103210a296a196219681936092a2919461926190319521602150212190)) = box27928_10_gram49_run0 := by decide +kernel

private def box27928_10_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram49_run0.bind (run row27928Orientation.signs 32 0xb283b273b372b386b6957364b983b283b653b382b3727632869163a97364b283b273b3827382a35276326491a3914391b25186219521532194a0a190321063a9a296a1967364b28352636192b3827382b182a062a35276326491a39143918291329140915261b251532194a0a1902190321063a9a5967364b283526361926092b3827382b182a062a35276326491a391439182913291a0914091436192615261b2519521532194a0219063a9a596a296a1967364b283526361926092b3827382b182a35276426491a3914391829142914091436192615261b2519521532194a0a190321063a9a19673a4b283a762a062a352a391))).map Grid.toRows)
private def box27928_10_gram49_run32 : Option (Grid 12) := box27928_10_gram49_run32Rows.map Grid.ofRows
private theorem box27928_10_gram49_run32_eq : (box27928_10_gram49_run0.bind (run row27928Orientation.signs 32 0xb283b273b372b386b6957364b983b283b653b382b3727632869163a97364b283b273b3827382a35276326491a3914391b25186219521532194a0a190321063a9a296a1967364b28352636192b3827382b182a062a35276326491a39143918291329140915261b251532194a0a1902190321063a9a5967364b283526361926092b3827382b182a062a35276326491a391439182913291a0914091436192615261b2519521532194a0219063a9a596a296a1967364b283526361926092b3827382b182a35276426491a3914391829142914091436192615261b2519521532194a0a190321063a9a19673a4b283a762a062a352a391)) = box27928_10_gram49_run32 := by decide +kernel

private def box27928_10_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram49_run32.bind (run row27928Orientation.signs 32 0xb283b273b372b386b6957364b983b283b653b382b3727632869163a97364b283b273b3827382a35276326491a3914391b25186219521532194a0a190321063a9a296a1967364b28352636192b3827382b182a062a35276326491a39143918291329140915261b251532194a0a1902190321063a9a5967364b283526361926092b3827382b182a062a35276326491a391439182913291a0914091436192615261b2519521532194a0219063a9a596a296a1967364))).map Grid.toRows)
private def box27928_10_gram49_run64 : Option (Grid 12) := box27928_10_gram49_run64Rows.map Grid.ofRows
private theorem box27928_10_gram49_run64_eq : (box27928_10_gram49_run32.bind (run row27928Orientation.signs 32 0xb283b273b372b386b6957364b983b283b653b382b3727632869163a97364b283b273b3827382a35276326491a3914391b25186219521532194a0a190321063a9a296a1967364b28352636192b3827382b182a062a35276326491a39143918291329140915261b251532194a0a1902190321063a9a5967364b283526361926092b3827382b182a062a35276326491a391439182913291a0914091436192615261b2519521532194a0219063a9a596a296a1967364)) = box27928_10_gram49_run64 := by decide +kernel

private def box27928_10_gram49_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram49_run64.bind (run row27928Orientation.signs 32 0xb283b273b372b386b6957364b983b283b653b382b3727632869163a97364b283b273b3827382a35276326491a3914391b25186219521532194a0a190321063a9a296a1967364b28352636192b3827382b182a062a35276326491a39143918291329140915261b251532194a0a1902190321063a9))).map Grid.toRows)
private def box27928_10_gram49_run96 : Option (Grid 12) := box27928_10_gram49_run96Rows.map Grid.ofRows
private theorem box27928_10_gram49_run96_eq : (box27928_10_gram49_run64.bind (run row27928Orientation.signs 32 0xb283b273b372b386b6957364b983b283b653b382b3727632869163a97364b283b273b3827382a35276326491a3914391b25186219521532194a0a190321063a9a296a1967364b28352636192b3827382b182a062a35276326491a39143918291329140915261b251532194a0a1902190321063a9)) = box27928_10_gram49_run96 := by decide +kernel

private def box27928_10_gram49_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram49_run96.bind (run row27928Orientation.signs 26 0xb283b273b372b386b6957364b983b283b653b382b3727632869163a97364b283b273b3827382a35276326491a3914391b2518621))).map Grid.toRows)
private def box27928_10_gram49_run128 : Option (Grid 12) := box27928_10_gram49_run128Rows.map Grid.ofRows
private theorem box27928_10_gram49_run128_eq : (box27928_10_gram49_run96.bind (run row27928Orientation.signs 26 0xb283b273b372b386b6957364b983b283b653b382b3727632869163a97364b283b273b3827382a35276326491a3914391b2518621)) = box27928_10_gram49_run128 := by decide +kernel

private theorem box27928_10_gram49_run : box27928_10_gram41_right.bind (run row27928Orientation.signs 154 0xb283b273b372b386b6957364b983b283b653b382b3727632869163a97364b283b273b3827382a35276326491a3914391b25186219521532194a0a190321063a9a296a1967364b28352636192b3827382b182a062a35276326491a39143918291329140915261b251532194a0a1902190321063a9a5967364b283526361926092b3827382b182a062a35276326491a391439182913291a0914091436192615261b2519521532194a0219063a9a596a296a1967364b283526361926092b3827382b182a35276426491a3914391829142914091436192615261b2519521532194a0a190321063a9a19673a4b283a762a062a352a391439182913291a0914091532194a02190a596a296a19261926092a06292615261219095103210a296a196219681936092a2919461926190319521602150212190) = box27928_10_gram49_run128 :=
  run_from_eq row27928Orientation.signs 32 122 0xb283b273b372b386b6957364b983b283b653b382b3727632869163a97364b283b273b3827382a35276326491a3914391b25186219521532194a0a190321063a9a296a1967364b28352636192b3827382b182a062a35276326491a39143918291329140915261b251532194a0a1902190321063a9a5967364b283526361926092b3827382b182a062a35276326491a391439182913291a0914091436192615261b2519521532194a0219063a9a596a296a1967364b283526361926092b3827382b182a35276426491a3914391829142914091436192615261b2519521532194a0a190321063a9a19673a4b283a762a062a352a391439182913291a0914091532194a02190a596a296a19261926092a06292615261219095103210a296a196219681936092a2919461926190319521602150212190 box27928_10_gram49_run0_eq (run_from_eq row27928Orientation.signs 32 90 0xb283b273b372b386b6957364b983b283b653b382b3727632869163a97364b283b273b3827382a35276326491a3914391b25186219521532194a0a190321063a9a296a1967364b28352636192b3827382b182a062a35276326491a39143918291329140915261b251532194a0a1902190321063a9a5967364b283526361926092b3827382b182a062a35276326491a391439182913291a0914091436192615261b2519521532194a0219063a9a596a296a1967364b283526361926092b3827382b182a35276426491a3914391829142914091436192615261b2519521532194a0a190321063a9a19673a4b283a762a062a352a391 box27928_10_gram49_run32_eq (run_from_eq row27928Orientation.signs 32 58 0xb283b273b372b386b6957364b983b283b653b382b3727632869163a97364b283b273b3827382a35276326491a3914391b25186219521532194a0a190321063a9a296a1967364b28352636192b3827382b182a062a35276326491a39143918291329140915261b251532194a0a1902190321063a9a5967364b283526361926092b3827382b182a062a35276326491a391439182913291a0914091436192615261b2519521532194a0219063a9a596a296a1967364 box27928_10_gram49_run64_eq (run_from_eq row27928Orientation.signs 32 26 0xb283b273b372b386b6957364b983b283b653b382b3727632869163a97364b283b273b3827382a35276326491a3914391b25186219521532194a0a190321063a9a296a1967364b28352636192b3827382b182a062a35276326491a39143918291329140915261b251532194a0a1902190321063a9 box27928_10_gram49_run96_eq (box27928_10_gram49_run128_eq))))

def box27928_10_gram49 : Tree 12 := .close 154 0xb283b273b372b386b6957364b983b283b653b382b3727632869163a97364b283b273b3827382a35276326491a3914391b25186219521532194a0a190321063a9a296a1967364b28352636192b3827382b182a062a35276326491a39143918291329140915261b251532194a0a1902190321063a9a5967364b283526361926092b3827382b182a062a35276326491a391439182913291a0914091436192615261b2519521532194a0219063a9a596a296a1967364b283526361926092b3827382b182a35276426491a3914391829142914091436192615261b2519521532194a0a190321063a9a19673a4b283a762a062a352a391439182913291a0914091532194a02190a596a296a19261926092a06292615261219095103210a296a196219681936092a2919461926190319521602150212190
private theorem box27928_10_gram49_checked : box27928_10_gram49.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram41_right = true :=
  Tree.checkToFrom_close_eq box27928_10_gram49_run (by decide +kernel)

def box27928_10_gram41 : Tree 12 := .split 3 0xa19652618621 1 9 (46377381359056) box27928_10_gram42 box27928_10_gram49
private theorem box27928_10_gram41_checked : box27928_10_gram41.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram40_left = true :=
  Tree.checkToFrom_split_eq box27928_10_gram41_run box27928_10_gram41_left_eq box27928_10_gram41_right_eq box27928_10_gram42_checked box27928_10_gram49_checked

private def box27928_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram40_right.bind (run row27928Orientation.signs 2 0x92102196))).map Grid.toRows)
private def box27928_10_gram50_run0 : Option (Grid 12) := box27928_10_gram50_run0Rows.map Grid.ofRows
private theorem box27928_10_gram50_run0_eq : (box27928_10_gram40_right.bind (run row27928Orientation.signs 2 0x92102196)) = box27928_10_gram50_run0 := by decide +kernel

private theorem box27928_10_gram50_run : box27928_10_gram40_right.bind (run row27928Orientation.signs 2 0x92102196) = box27928_10_gram50_run0 :=
  box27928_10_gram50_run0_eq

def box27928_10_gram50 : Tree 12 := .close 2 0x92102196
private theorem box27928_10_gram50_checked : box27928_10_gram50.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram40_right = true :=
  Tree.checkToFrom_close_eq box27928_10_gram50_run (by decide +kernel)

def box27928_10_gram40 : Tree 12 := .split 2 0x82912190 1 6 (124856610698459) box27928_10_gram41 box27928_10_gram50
private theorem box27928_10_gram40_checked : box27928_10_gram40.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram39_left = true :=
  Tree.checkToFrom_split_eq box27928_10_gram40_run box27928_10_gram40_left_eq box27928_10_gram40_right_eq box27928_10_gram41_checked box27928_10_gram50_checked

private def box27928_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram39_right.bind (run row27928Orientation.signs 4 0x9210219691622190))).map Grid.toRows)
private def box27928_10_gram51_run0 : Option (Grid 12) := box27928_10_gram51_run0Rows.map Grid.ofRows
private theorem box27928_10_gram51_run0_eq : (box27928_10_gram39_right.bind (run row27928Orientation.signs 4 0x9210219691622190)) = box27928_10_gram51_run0 := by decide +kernel

private theorem box27928_10_gram51_run : box27928_10_gram39_right.bind (run row27928Orientation.signs 4 0x9210219691622190) = box27928_10_gram51_run0 :=
  box27928_10_gram51_run0_eq

def box27928_10_gram51 : Tree 12 := .close 4 0x9210219691622190
private theorem box27928_10_gram51_checked : box27928_10_gram51.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram39_right = true :=
  Tree.checkToFrom_close_eq box27928_10_gram51_run (by decide +kernel)

def box27928_10_gram39 : Tree 12 := .split 1 0xb165 1 9 (64156582317771) box27928_10_gram40 box27928_10_gram51
theorem box27928_10_gram39_checked : box27928_10_gram39.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box27928_10_gram39_run box27928_10_gram39_left_eq box27928_10_gram39_right_eq box27928_10_gram40_checked box27928_10_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
