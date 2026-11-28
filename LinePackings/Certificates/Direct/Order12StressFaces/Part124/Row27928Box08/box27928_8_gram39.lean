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
private def box27928_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram1_right.bind (run row27928Orientation.signs 3 0x91622190b165))).map Grid.toRows)
private def box27928_8_gram39_run0 : Option (Grid 12) := box27928_8_gram39_run0Rows.map Grid.ofRows
private theorem box27928_8_gram39_run0_eq : (box27928_8_gram1_right.bind (run row27928Orientation.signs 3 0x91622190b165)) = box27928_8_gram39_run0 := by decide +kernel

private theorem box27928_8_gram39_run : box27928_8_gram1_right.bind (run row27928Orientation.signs 3 0x91622190b165) = box27928_8_gram39_run0 :=
  box27928_8_gram39_run0_eq

private def box27928_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram39_run0 0 0 1 9 (62817053310159) false).map Grid.toRows)
private def box27928_8_gram39_left : Option (Grid 12) := box27928_8_gram39_leftRows.map Grid.ofRows
private theorem box27928_8_gram39_left_eq : splitChild? row27928Orientation.signs box27928_8_gram39_run0 0 0 1 9 (62817053310159) false = box27928_8_gram39_left := by decide +kernel

private def box27928_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram39_run0 0 0 1 9 (62817053310159) true).map Grid.toRows)
private def box27928_8_gram39_right : Option (Grid 12) := box27928_8_gram39_rightRows.map Grid.ofRows
private theorem box27928_8_gram39_right_eq : splitChild? row27928Orientation.signs box27928_8_gram39_run0 0 0 1 9 (62817053310159) true = box27928_8_gram39_right := by decide +kernel

private def box27928_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram39_left.bind (run row27928Orientation.signs 3 0x619282912190))).map Grid.toRows)
private def box27928_8_gram40_run0 : Option (Grid 12) := box27928_8_gram40_run0Rows.map Grid.ofRows
private theorem box27928_8_gram40_run0_eq : (box27928_8_gram39_left.bind (run row27928Orientation.signs 3 0x619282912190)) = box27928_8_gram40_run0 := by decide +kernel

private theorem box27928_8_gram40_run : box27928_8_gram39_left.bind (run row27928Orientation.signs 3 0x619282912190) = box27928_8_gram40_run0 :=
  box27928_8_gram40_run0_eq

private def box27928_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram40_run0 0 0 1 6 (122846176551904) false).map Grid.toRows)
private def box27928_8_gram40_left : Option (Grid 12) := box27928_8_gram40_leftRows.map Grid.ofRows
private theorem box27928_8_gram40_left_eq : splitChild? row27928Orientation.signs box27928_8_gram40_run0 0 0 1 6 (122846176551904) false = box27928_8_gram40_left := by decide +kernel

private def box27928_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram40_run0 0 0 1 6 (122846176551904) true).map Grid.toRows)
private def box27928_8_gram40_right : Option (Grid 12) := box27928_8_gram40_rightRows.map Grid.ofRows
private theorem box27928_8_gram40_right_eq : splitChild? row27928Orientation.signs box27928_8_gram40_run0 0 0 1 6 (122846176551904) true = box27928_8_gram40_right := by decide +kernel

private def box27928_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram40_left.bind (run row27928Orientation.signs 2 0xa1968621))).map Grid.toRows)
private def box27928_8_gram41_run0 : Option (Grid 12) := box27928_8_gram41_run0Rows.map Grid.ofRows
private theorem box27928_8_gram41_run0_eq : (box27928_8_gram40_left.bind (run row27928Orientation.signs 2 0xa1968621)) = box27928_8_gram41_run0 := by decide +kernel

private theorem box27928_8_gram41_run : box27928_8_gram40_left.bind (run row27928Orientation.signs 2 0xa1968621) = box27928_8_gram41_run0 :=
  box27928_8_gram41_run0_eq

private def box27928_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram41_run0 0 0 1 9 (44685646454040) false).map Grid.toRows)
private def box27928_8_gram41_left : Option (Grid 12) := box27928_8_gram41_leftRows.map Grid.ofRows
private theorem box27928_8_gram41_left_eq : splitChild? row27928Orientation.signs box27928_8_gram41_run0 0 0 1 9 (44685646454040) false = box27928_8_gram41_left := by decide +kernel

private def box27928_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram41_run0 0 0 1 9 (44685646454040) true).map Grid.toRows)
private def box27928_8_gram41_right : Option (Grid 12) := box27928_8_gram41_rightRows.map Grid.ofRows
private theorem box27928_8_gram41_right_eq : splitChild? row27928Orientation.signs box27928_8_gram41_run0 0 0 1 9 (44685646454040) true = box27928_8_gram41_right := by decide +kernel

private def box27928_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram41_left.bind (run row27928Orientation.signs 9 0x908380915261908380919083809181939031))).map Grid.toRows)
private def box27928_8_gram42_run0 : Option (Grid 12) := box27928_8_gram42_run0Rows.map Grid.ofRows
private theorem box27928_8_gram42_run0_eq : (box27928_8_gram41_left.bind (run row27928Orientation.signs 9 0x908380915261908380919083809181939031)) = box27928_8_gram42_run0 := by decide +kernel

private theorem box27928_8_gram42_run : box27928_8_gram41_left.bind (run row27928Orientation.signs 9 0x908380915261908380919083809181939031) = box27928_8_gram42_run0 :=
  box27928_8_gram42_run0_eq

private def box27928_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram42_run0 0 0 1 6 (107478860192592) false).map Grid.toRows)
private def box27928_8_gram42_left : Option (Grid 12) := box27928_8_gram42_leftRows.map Grid.ofRows
private theorem box27928_8_gram42_left_eq : splitChild? row27928Orientation.signs box27928_8_gram42_run0 0 0 1 6 (107478860192592) false = box27928_8_gram42_left := by decide +kernel

private def box27928_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram42_run0 0 0 1 6 (107478860192592) true).map Grid.toRows)
private def box27928_8_gram42_right : Option (Grid 12) := box27928_8_gram42_rightRows.map Grid.ofRows
private theorem box27928_8_gram42_right_eq : splitChild? row27928Orientation.signs box27928_8_gram42_run0 0 0 1 6 (107478860192592) true = box27928_8_gram42_right := by decide +kernel

private def box27928_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram42_left.bind (run row27928Orientation.signs 24 0xb398b983b398b983b490b398b983b061b398b186b695b983b398b983b39894a1a196b083b95386916091956160319521))).map Grid.toRows)
private def box27928_8_gram43_run0 : Option (Grid 12) := box27928_8_gram43_run0Rows.map Grid.ofRows
private theorem box27928_8_gram43_run0_eq : (box27928_8_gram42_left.bind (run row27928Orientation.signs 24 0xb398b983b398b983b490b398b983b061b398b186b695b983b398b983b39894a1a196b083b95386916091956160319521)) = box27928_8_gram43_run0 := by decide +kernel

private theorem box27928_8_gram43_run : box27928_8_gram42_left.bind (run row27928Orientation.signs 24 0xb398b983b398b983b490b398b983b061b398b186b695b983b398b983b39894a1a196b083b95386916091956160319521) = box27928_8_gram43_run0 :=
  box27928_8_gram43_run0_eq

private def box27928_8_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram43_run0 0 0 1 9 (35619943025981) false).map Grid.toRows)
private def box27928_8_gram43_left : Option (Grid 12) := box27928_8_gram43_leftRows.map Grid.ofRows
private theorem box27928_8_gram43_left_eq : splitChild? row27928Orientation.signs box27928_8_gram43_run0 0 0 1 9 (35619943025981) false = box27928_8_gram43_left := by decide +kernel

private def box27928_8_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram43_run0 0 0 1 9 (35619943025981) true).map Grid.toRows)
private def box27928_8_gram43_right : Option (Grid 12) := box27928_8_gram43_rightRows.map Grid.ofRows
private theorem box27928_8_gram43_right_eq : splitChild? row27928Orientation.signs box27928_8_gram43_run0 0 0 1 9 (35619943025981) true = box27928_8_gram43_right := by decide +kernel

private def box27928_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram43_left.bind (run row27928Orientation.signs 21 0x642042b7b4916491b291429140912190b198b186b6958193b983b953b65394a186916391609195619031))).map Grid.toRows)
private def box27928_8_gram44_run0 : Option (Grid 12) := box27928_8_gram44_run0Rows.map Grid.ofRows
private theorem box27928_8_gram44_run0_eq : (box27928_8_gram43_left.bind (run row27928Orientation.signs 21 0x642042b7b4916491b291429140912190b198b186b6958193b983b953b65394a186916391609195619031)) = box27928_8_gram44_run0 := by decide +kernel

private theorem box27928_8_gram44_run : box27928_8_gram43_left.bind (run row27928Orientation.signs 21 0x642042b7b4916491b291429140912190b198b186b6958193b983b953b65394a186916391609195619031) = box27928_8_gram44_run0 :=
  box27928_8_gram44_run0_eq

def box27928_8_gram44 : Tree 12 := .close 21 0x642042b7b4916491b291429140912190b198b186b6958193b983b953b65394a186916391609195619031
private theorem box27928_8_gram44_checked : box27928_8_gram44.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram43_left = true :=
  Tree.checkToFrom_close_eq box27928_8_gram44_run (by decide +kernel)

private def box27928_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram43_right.bind (run row27928Orientation.signs 17 0x42b7b283b491829142913291926194a02190b1868193a062a2916091409192619031))).map Grid.toRows)
private def box27928_8_gram45_run0 : Option (Grid 12) := box27928_8_gram45_run0Rows.map Grid.ofRows
private theorem box27928_8_gram45_run0_eq : (box27928_8_gram43_right.bind (run row27928Orientation.signs 17 0x42b7b283b491829142913291926194a02190b1868193a062a2916091409192619031)) = box27928_8_gram45_run0 := by decide +kernel

private theorem box27928_8_gram45_run : box27928_8_gram43_right.bind (run row27928Orientation.signs 17 0x42b7b283b491829142913291926194a02190b1868193a062a2916091409192619031) = box27928_8_gram45_run0 :=
  box27928_8_gram45_run0_eq

def box27928_8_gram45 : Tree 12 := .close 17 0x42b7b283b491829142913291926194a02190b1868193a062a2916091409192619031
private theorem box27928_8_gram45_checked : box27928_8_gram45.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram43_right = true :=
  Tree.checkToFrom_close_eq box27928_8_gram45_run (by decide +kernel)

def box27928_8_gram43 : Tree 12 := .split 24 0xb398b983b398b983b490b398b983b061b398b186b695b983b398b983b39894a1a196b083b95386916091956160319521 1 9 (35619943025981) box27928_8_gram44 box27928_8_gram45
private theorem box27928_8_gram43_checked : box27928_8_gram43.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram42_left = true :=
  Tree.checkToFrom_split_eq box27928_8_gram43_run box27928_8_gram43_left_eq box27928_8_gram43_right_eq box27928_8_gram44_checked box27928_8_gram45_checked

private def box27928_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram42_right.bind (run row27928Orientation.signs 32 0xb39842b7b186b274b983b653b253b472b932b49194a0b39842b7b186b274b983b653b253b472b932b49142b7b386b186b274b983b653b253b472b4914291409194a042b7b386b186b274b983b653b253b472b491409194a042b7b386b186b274b983b653b253b472b4914291409194a042b7b386b186b983b653b253b491409194a0b386b186b983b653409194a0b386b653409194a0b486b386b65384916491409194a0b398b165b983b95340919521532194a0b398b983b953a062526195213210b398a29621968463b9538691a29160919561946143619261526164316031952121908410))).map Grid.toRows)
private def box27928_8_gram46_run0 : Option (Grid 12) := box27928_8_gram46_run0Rows.map Grid.ofRows
private theorem box27928_8_gram46_run0_eq : (box27928_8_gram42_right.bind (run row27928Orientation.signs 32 0xb39842b7b186b274b983b653b253b472b932b49194a0b39842b7b186b274b983b653b253b472b932b49142b7b386b186b274b983b653b253b472b4914291409194a042b7b386b186b274b983b653b253b472b491409194a042b7b386b186b274b983b653b253b472b4914291409194a042b7b386b186b983b653b253b491409194a0b386b186b983b653409194a0b386b653409194a0b486b386b65384916491409194a0b398b165b983b95340919521532194a0b398b983b953a062526195213210b398a29621968463b9538691a29160919561946143619261526164316031952121908410)) = box27928_8_gram46_run0 := by decide +kernel

private def box27928_8_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram46_run0.bind (run row27928Orientation.signs 32 0xb39842b7b186b274b983b653b253b472b932b49194a0b39842b7b186b274b983b653b253b472b932b49142b7b386b186b274b983b653b253b472b4914291409194a042b7b386b186b274b983b653b253b472b491409194a042b7b386b186b274b983b653b253b472b4914291409194a042b7b386b186b983b653b253b491409194a0b386b186b983b653409194a0b386b653409194a0b486b386b65384916491409194a0b398))).map Grid.toRows)
private def box27928_8_gram46_run32 : Option (Grid 12) := box27928_8_gram46_run32Rows.map Grid.ofRows
private theorem box27928_8_gram46_run32_eq : (box27928_8_gram46_run0.bind (run row27928Orientation.signs 32 0xb39842b7b186b274b983b653b253b472b932b49194a0b39842b7b186b274b983b653b253b472b932b49142b7b386b186b274b983b653b253b472b4914291409194a042b7b386b186b274b983b653b253b472b491409194a042b7b386b186b274b983b653b253b472b4914291409194a042b7b386b186b983b653b253b491409194a0b386b186b983b653409194a0b386b653409194a0b486b386b65384916491409194a0b398)) = box27928_8_gram46_run32 := by decide +kernel

private def box27928_8_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram46_run32.bind (run row27928Orientation.signs 32 0xb39842b7b186b274b983b653b253b472b932b49194a0b39842b7b186b274b983b653b253b472b932b49142b7b386b186b274b983b653b253b472b4914291409194a042b7b386b186b274b983b653b253b472b491409194a042b7b386b186b274b983b653b253))).map Grid.toRows)
private def box27928_8_gram46_run64 : Option (Grid 12) := box27928_8_gram46_run64Rows.map Grid.ofRows
private theorem box27928_8_gram46_run64_eq : (box27928_8_gram46_run32.bind (run row27928Orientation.signs 32 0xb39842b7b186b274b983b653b253b472b932b49194a0b39842b7b186b274b983b653b253b472b932b49142b7b386b186b274b983b653b253b472b4914291409194a042b7b386b186b274b983b653b253b472b491409194a042b7b386b186b274b983b653b253)) = box27928_8_gram46_run64 := by decide +kernel

private def box27928_8_gram46_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram46_run64.bind (run row27928Orientation.signs 19 0xb39842b7b186b274b983b653b253b472b932b49194a0b39842b7b186b274b983b653b253b472))).map Grid.toRows)
private def box27928_8_gram46_run96 : Option (Grid 12) := box27928_8_gram46_run96Rows.map Grid.ofRows
private theorem box27928_8_gram46_run96_eq : (box27928_8_gram46_run64.bind (run row27928Orientation.signs 19 0xb39842b7b186b274b983b653b253b472b932b49194a0b39842b7b186b274b983b653b253b472)) = box27928_8_gram46_run96 := by decide +kernel

private theorem box27928_8_gram46_run : box27928_8_gram42_right.bind (run row27928Orientation.signs 115 0xb39842b7b186b274b983b653b253b472b932b49194a0b39842b7b186b274b983b653b253b472b932b49142b7b386b186b274b983b653b253b472b4914291409194a042b7b386b186b274b983b653b253b472b491409194a042b7b386b186b274b983b653b253b472b4914291409194a042b7b386b186b983b653b253b491409194a0b386b186b983b653409194a0b386b653409194a0b486b386b65384916491409194a0b398b165b983b95340919521532194a0b398b983b953a062526195213210b398a29621968463b9538691a29160919561946143619261526164316031952121908410) = box27928_8_gram46_run96 :=
  run_from_eq row27928Orientation.signs 32 83 0xb39842b7b186b274b983b653b253b472b932b49194a0b39842b7b186b274b983b653b253b472b932b49142b7b386b186b274b983b653b253b472b4914291409194a042b7b386b186b274b983b653b253b472b491409194a042b7b386b186b274b983b653b253b472b4914291409194a042b7b386b186b983b653b253b491409194a0b386b186b983b653409194a0b386b653409194a0b486b386b65384916491409194a0b398b165b983b95340919521532194a0b398b983b953a062526195213210b398a29621968463b9538691a29160919561946143619261526164316031952121908410 box27928_8_gram46_run0_eq (run_from_eq row27928Orientation.signs 32 51 0xb39842b7b186b274b983b653b253b472b932b49194a0b39842b7b186b274b983b653b253b472b932b49142b7b386b186b274b983b653b253b472b4914291409194a042b7b386b186b274b983b653b253b472b491409194a042b7b386b186b274b983b653b253b472b4914291409194a042b7b386b186b983b653b253b491409194a0b386b186b983b653409194a0b386b653409194a0b486b386b65384916491409194a0b398 box27928_8_gram46_run32_eq (run_from_eq row27928Orientation.signs 32 19 0xb39842b7b186b274b983b653b253b472b932b49194a0b39842b7b186b274b983b653b253b472b932b49142b7b386b186b274b983b653b253b472b4914291409194a042b7b386b186b274b983b653b253b472b491409194a042b7b386b186b274b983b653b253 box27928_8_gram46_run64_eq (box27928_8_gram46_run96_eq)))

private def box27928_8_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram46_run96 0 0 1 9 (35619943025981) false).map Grid.toRows)
private def box27928_8_gram46_left : Option (Grid 12) := box27928_8_gram46_leftRows.map Grid.ofRows
private theorem box27928_8_gram46_left_eq : splitChild? row27928Orientation.signs box27928_8_gram46_run96 0 0 1 9 (35619943025981) false = box27928_8_gram46_left := by decide +kernel

private def box27928_8_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram46_run96 0 0 1 9 (35619943025981) true).map Grid.toRows)
private def box27928_8_gram46_right : Option (Grid 12) := box27928_8_gram46_rightRows.map Grid.ofRows
private theorem box27928_8_gram46_right_eq : splitChild? row27928Orientation.signs box27928_8_gram46_run96 0 0 1 9 (35619943025981) true = box27928_8_gram46_right := by decide +kernel

private def box27928_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram46_left.bind (run row27928Orientation.signs 9 0xb194b98394b2b472b491b291429192619420))).map Grid.toRows)
private def box27928_8_gram47_run0 : Option (Grid 12) := box27928_8_gram47_run0Rows.map Grid.ofRows
private theorem box27928_8_gram47_run0_eq : (box27928_8_gram46_left.bind (run row27928Orientation.signs 9 0xb194b98394b2b472b491b291429192619420)) = box27928_8_gram47_run0 := by decide +kernel

private theorem box27928_8_gram47_run : box27928_8_gram46_left.bind (run row27928Orientation.signs 9 0xb194b98394b2b472b491b291429192619420) = box27928_8_gram47_run0 :=
  box27928_8_gram47_run0_eq

def box27928_8_gram47 : Tree 12 := .close 9 0xb194b98394b2b472b491b291429192619420
private theorem box27928_8_gram47_checked : box27928_8_gram47.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram46_left = true :=
  Tree.checkToFrom_close_eq box27928_8_gram47_run (by decide +kernel)

private def box27928_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram46_right.bind (run row27928Orientation.signs 3 0x924194212190))).map Grid.toRows)
private def box27928_8_gram48_run0 : Option (Grid 12) := box27928_8_gram48_run0Rows.map Grid.ofRows
private theorem box27928_8_gram48_run0_eq : (box27928_8_gram46_right.bind (run row27928Orientation.signs 3 0x924194212190)) = box27928_8_gram48_run0 := by decide +kernel

private theorem box27928_8_gram48_run : box27928_8_gram46_right.bind (run row27928Orientation.signs 3 0x924194212190) = box27928_8_gram48_run0 :=
  box27928_8_gram48_run0_eq

def box27928_8_gram48 : Tree 12 := .close 3 0x924194212190
private theorem box27928_8_gram48_checked : box27928_8_gram48.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram46_right = true :=
  Tree.checkToFrom_close_eq box27928_8_gram48_run (by decide +kernel)

def box27928_8_gram46 : Tree 12 := .split 115 0xb39842b7b186b274b983b653b253b472b932b49194a0b39842b7b186b274b983b653b253b472b932b49142b7b386b186b274b983b653b253b472b4914291409194a042b7b386b186b274b983b653b253b472b491409194a042b7b386b186b274b983b653b253b472b4914291409194a042b7b386b186b983b653b253b491409194a0b386b186b983b653409194a0b386b653409194a0b486b386b65384916491409194a0b398b165b983b95340919521532194a0b398b983b953a062526195213210b398a29621968463b9538691a29160919561946143619261526164316031952121908410 1 9 (35619943025981) box27928_8_gram47 box27928_8_gram48
private theorem box27928_8_gram46_checked : box27928_8_gram46.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram42_right = true :=
  Tree.checkToFrom_split_eq box27928_8_gram46_run box27928_8_gram46_left_eq box27928_8_gram46_right_eq box27928_8_gram47_checked box27928_8_gram48_checked

def box27928_8_gram42 : Tree 12 := .split 9 0x908380915261908380919083809181939031 1 6 (107478860192592) box27928_8_gram43 box27928_8_gram46
private theorem box27928_8_gram42_checked : box27928_8_gram42.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram41_left = true :=
  Tree.checkToFrom_split_eq box27928_8_gram42_run box27928_8_gram42_left_eq box27928_8_gram42_right_eq box27928_8_gram43_checked box27928_8_gram46_checked

private def box27928_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram41_right.bind (run row27928Orientation.signs 32 0x736476326491439194a073646491439140918521532194a063a973a48463526376a261927382a762a062a35286916491a39143918291409143619261526194a0219084103210a296a19261926092a0623291a09180919261a02160212190a296a196219681936092a29192619031))).map Grid.toRows)
private def box27928_8_gram49_run0 : Option (Grid 12) := box27928_8_gram49_run0Rows.map Grid.ofRows
private theorem box27928_8_gram49_run0_eq : (box27928_8_gram41_right.bind (run row27928Orientation.signs 32 0x736476326491439194a073646491439140918521532194a063a973a48463526376a261927382a762a062a35286916491a39143918291409143619261526194a0219084103210a296a19261926092a0623291a09180919261a02160212190a296a196219681936092a29192619031)) = box27928_8_gram49_run0 := by decide +kernel

private def box27928_8_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram49_run0.bind (run row27928Orientation.signs 23 0x736476326491439194a073646491439140918521532194a063a973a48463526376a261927382a762a062a3528691))).map Grid.toRows)
private def box27928_8_gram49_run32 : Option (Grid 12) := box27928_8_gram49_run32Rows.map Grid.ofRows
private theorem box27928_8_gram49_run32_eq : (box27928_8_gram49_run0.bind (run row27928Orientation.signs 23 0x736476326491439194a073646491439140918521532194a063a973a48463526376a261927382a762a062a3528691)) = box27928_8_gram49_run32 := by decide +kernel

private theorem box27928_8_gram49_run : box27928_8_gram41_right.bind (run row27928Orientation.signs 55 0x736476326491439194a073646491439140918521532194a063a973a48463526376a261927382a762a062a35286916491a39143918291409143619261526194a0219084103210a296a19261926092a0623291a09180919261a02160212190a296a196219681936092a29192619031) = box27928_8_gram49_run32 :=
  run_from_eq row27928Orientation.signs 32 23 0x736476326491439194a073646491439140918521532194a063a973a48463526376a261927382a762a062a35286916491a39143918291409143619261526194a0219084103210a296a19261926092a0623291a09180919261a02160212190a296a196219681936092a29192619031 box27928_8_gram49_run0_eq (box27928_8_gram49_run32_eq)

private def box27928_8_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram49_run32 0 0 1 6 (106043632558839) false).map Grid.toRows)
private def box27928_8_gram49_left : Option (Grid 12) := box27928_8_gram49_leftRows.map Grid.ofRows
private theorem box27928_8_gram49_left_eq : splitChild? row27928Orientation.signs box27928_8_gram49_run32 0 0 1 6 (106043632558839) false = box27928_8_gram49_left := by decide +kernel

private def box27928_8_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram49_run32 0 0 1 6 (106043632558839) true).map Grid.toRows)
private def box27928_8_gram49_right : Option (Grid 12) := box27928_8_gram49_rightRows.map Grid.ofRows
private theorem box27928_8_gram49_right_eq : splitChild? row27928Orientation.signs box27928_8_gram49_run32 0 0 1 6 (106043632558839) true = box27928_8_gram49_right := by decide +kernel

private def box27928_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram49_left.bind (run row27928Orientation.signs 29 0x847687b5876475b37382763275328491532194a075b8b38687b5b685736475637382a06287327632753286916391829185619261526160318621))).map Grid.toRows)
private def box27928_8_gram50_run0 : Option (Grid 12) := box27928_8_gram50_run0Rows.map Grid.ofRows
private theorem box27928_8_gram50_run0_eq : (box27928_8_gram49_left.bind (run row27928Orientation.signs 29 0x847687b5876475b37382763275328491532194a075b8b38687b5b685736475637382a06287327632753286916391829185619261526160318621)) = box27928_8_gram50_run0 := by decide +kernel

private theorem box27928_8_gram50_run : box27928_8_gram49_left.bind (run row27928Orientation.signs 29 0x847687b5876475b37382763275328491532194a075b8b38687b5b685736475637382a06287327632753286916391829185619261526160318621) = box27928_8_gram50_run0 :=
  box27928_8_gram50_run0_eq

def box27928_8_gram50 : Tree 12 := .close 29 0x847687b5876475b37382763275328491532194a075b8b38687b5b685736475637382a06287327632753286916391829185619261526160318621
private theorem box27928_8_gram50_checked : box27928_8_gram50.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram49_left = true :=
  Tree.checkToFrom_close_eq box27928_8_gram50_run (by decide +kernel)

private def box27928_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram49_right.bind (run row27928Orientation.signs 1 0x2196))).map Grid.toRows)
private def box27928_8_gram51_run0 : Option (Grid 12) := box27928_8_gram51_run0Rows.map Grid.ofRows
private theorem box27928_8_gram51_run0_eq : (box27928_8_gram49_right.bind (run row27928Orientation.signs 1 0x2196)) = box27928_8_gram51_run0 := by decide +kernel

private theorem box27928_8_gram51_run : box27928_8_gram49_right.bind (run row27928Orientation.signs 1 0x2196) = box27928_8_gram51_run0 :=
  box27928_8_gram51_run0_eq

def box27928_8_gram51 : Tree 12 := .close 1 0x2196
private theorem box27928_8_gram51_checked : box27928_8_gram51.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram49_right = true :=
  Tree.checkToFrom_close_eq box27928_8_gram51_run (by decide +kernel)

def box27928_8_gram49 : Tree 12 := .split 55 0x736476326491439194a073646491439140918521532194a063a973a48463526376a261927382a762a062a35286916491a39143918291409143619261526194a0219084103210a296a19261926092a0623291a09180919261a02160212190a296a196219681936092a29192619031 1 6 (106043632558839) box27928_8_gram50 box27928_8_gram51
private theorem box27928_8_gram49_checked : box27928_8_gram49.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram41_right = true :=
  Tree.checkToFrom_split_eq box27928_8_gram49_run box27928_8_gram49_left_eq box27928_8_gram49_right_eq box27928_8_gram50_checked box27928_8_gram51_checked

def box27928_8_gram41 : Tree 12 := .split 2 0xa1968621 1 9 (44685646454040) box27928_8_gram42 box27928_8_gram49
private theorem box27928_8_gram41_checked : box27928_8_gram41.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram40_left = true :=
  Tree.checkToFrom_split_eq box27928_8_gram41_run box27928_8_gram41_left_eq box27928_8_gram41_right_eq box27928_8_gram42_checked box27928_8_gram49_checked

private def box27928_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram40_right.bind (run row27928Orientation.signs 32 0x32b7b386b68573648693b283856376a264a273926392b382a7629762a74276428632853286916491a291829132914231632153212190912092103210a19621968193b283619291624361926152613261))).map Grid.toRows)
private def box27928_8_gram52_run0 : Option (Grid 12) := box27928_8_gram52_run0Rows.map Grid.ofRows
private theorem box27928_8_gram52_run0_eq : (box27928_8_gram40_right.bind (run row27928Orientation.signs 32 0x32b7b386b68573648693b283856376a264a273926392b382a7629762a74276428632853286916491a291829132914231632153212190912092103210a19621968193b283619291624361926152613261)) = box27928_8_gram52_run0 := by decide +kernel

private def box27928_8_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram52_run0.bind (run row27928Orientation.signs 8 0x32b7b386b68573648693b283856376a2))).map Grid.toRows)
private def box27928_8_gram52_run32 : Option (Grid 12) := box27928_8_gram52_run32Rows.map Grid.ofRows
private theorem box27928_8_gram52_run32_eq : (box27928_8_gram52_run0.bind (run row27928Orientation.signs 8 0x32b7b386b68573648693b283856376a2)) = box27928_8_gram52_run32 := by decide +kernel

private theorem box27928_8_gram52_run : box27928_8_gram40_right.bind (run row27928Orientation.signs 40 0x32b7b386b68573648693b283856376a264a273926392b382a7629762a74276428632853286916491a291829132914231632153212190912092103210a19621968193b283619291624361926152613261) = box27928_8_gram52_run32 :=
  run_from_eq row27928Orientation.signs 32 8 0x32b7b386b68573648693b283856376a264a273926392b382a7629762a74276428632853286916491a291829132914231632153212190912092103210a19621968193b283619291624361926152613261 box27928_8_gram52_run0_eq (box27928_8_gram52_run32_eq)

def box27928_8_gram52 : Tree 12 := .close 40 0x32b7b386b68573648693b283856376a264a273926392b382a7629762a74276428632853286916491a291829132914231632153212190912092103210a19621968193b283619291624361926152613261
private theorem box27928_8_gram52_checked : box27928_8_gram52.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram40_right = true :=
  Tree.checkToFrom_close_eq box27928_8_gram52_run (by decide +kernel)

def box27928_8_gram40 : Tree 12 := .split 3 0x619282912190 1 6 (122846176551904) box27928_8_gram41 box27928_8_gram52
private theorem box27928_8_gram40_checked : box27928_8_gram40.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram39_left = true :=
  Tree.checkToFrom_split_eq box27928_8_gram40_run box27928_8_gram40_left_eq box27928_8_gram40_right_eq box27928_8_gram41_checked box27928_8_gram52_checked

private def box27928_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram39_right.bind (run row27928Orientation.signs 3 0x921021969031))).map Grid.toRows)
private def box27928_8_gram53_run0 : Option (Grid 12) := box27928_8_gram53_run0Rows.map Grid.ofRows
private theorem box27928_8_gram53_run0_eq : (box27928_8_gram39_right.bind (run row27928Orientation.signs 3 0x921021969031)) = box27928_8_gram53_run0 := by decide +kernel

private theorem box27928_8_gram53_run : box27928_8_gram39_right.bind (run row27928Orientation.signs 3 0x921021969031) = box27928_8_gram53_run0 :=
  box27928_8_gram53_run0_eq

def box27928_8_gram53 : Tree 12 := .close 3 0x921021969031
private theorem box27928_8_gram53_checked : box27928_8_gram53.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram39_right = true :=
  Tree.checkToFrom_close_eq box27928_8_gram53_run (by decide +kernel)

def box27928_8_gram39 : Tree 12 := .split 3 0x91622190b165 1 9 (62817053310159) box27928_8_gram40 box27928_8_gram53
theorem box27928_8_gram39_checked : box27928_8_gram39.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box27928_8_gram39_run box27928_8_gram39_left_eq box27928_8_gram39_right_eq box27928_8_gram40_checked box27928_8_gram53_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
