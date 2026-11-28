module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.Bounds

/-! # Gram checks for row 19941 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_21_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram12_left.bind (run row19941Orientation.signs 3 0xb652b251b731))).map Grid.toRows)
private def box19941_21_gram13_run0 : Option (Grid 12) := box19941_21_gram13_run0Rows.map Grid.ofRows
private theorem box19941_21_gram13_run0_eq : (box19941_21_gram12_left.bind (run row19941Orientation.signs 3 0xb652b251b731)) = box19941_21_gram13_run0 := by decide +kernel

private theorem box19941_21_gram13_run : box19941_21_gram12_left.bind (run row19941Orientation.signs 3 0xb652b251b731) = box19941_21_gram13_run0 :=
  box19941_21_gram13_run0_eq

private def box19941_21_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram13_run0 0 0 4 11 (47813236682661) false).map Grid.toRows)
private def box19941_21_gram13_left : Option (Grid 12) := box19941_21_gram13_leftRows.map Grid.ofRows
private theorem box19941_21_gram13_left_eq : splitChild? row19941Orientation.signs box19941_21_gram13_run0 0 0 4 11 (47813236682661) false = box19941_21_gram13_left := by decide +kernel

private def box19941_21_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram13_run0 0 0 4 11 (47813236682661) true).map Grid.toRows)
private def box19941_21_gram13_right : Option (Grid 12) := box19941_21_gram13_rightRows.map Grid.ofRows
private theorem box19941_21_gram13_right_eq : splitChild? row19941Orientation.signs box19941_21_gram13_run0 0 0 4 11 (47813236682661) true = box19941_21_gram13_right := by decide +kernel

private theorem box19941_21_gram14_run : box19941_21_gram13_left.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram13_left :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram13_left

private def box19941_21_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram13_left 0 0 3 11 (-150695091889020) false).map Grid.toRows)
private def box19941_21_gram14_left : Option (Grid 12) := box19941_21_gram14_leftRows.map Grid.ofRows
private theorem box19941_21_gram14_left_eq : splitChild? row19941Orientation.signs box19941_21_gram13_left 0 0 3 11 (-150695091889020) false = box19941_21_gram14_left := by decide +kernel

private def box19941_21_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram13_left 0 0 3 11 (-150695091889020) true).map Grid.toRows)
private def box19941_21_gram14_right : Option (Grid 12) := box19941_21_gram14_rightRows.map Grid.ofRows
private theorem box19941_21_gram14_right_eq : splitChild? row19941Orientation.signs box19941_21_gram13_left 0 0 3 11 (-150695091889020) true = box19941_21_gram14_right := by decide +kernel

private def box19941_21_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram14_left.bind (run row19941Orientation.signs 12 0x60b440b1b671b07370b17183b073708187b381b3b731b031))).map Grid.toRows)
private def box19941_21_gram15_run0 : Option (Grid 12) := box19941_21_gram15_run0Rows.map Grid.ofRows
private theorem box19941_21_gram15_run0_eq : (box19941_21_gram14_left.bind (run row19941Orientation.signs 12 0x60b440b1b671b07370b17183b073708187b381b3b731b031)) = box19941_21_gram15_run0 := by decide +kernel

private theorem box19941_21_gram15_run : box19941_21_gram14_left.bind (run row19941Orientation.signs 12 0x60b440b1b671b07370b17183b073708187b381b3b731b031) = box19941_21_gram15_run0 :=
  box19941_21_gram15_run0_eq

private def box19941_21_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram15_run0 0 0 1 11 (36381919437510) false).map Grid.toRows)
private def box19941_21_gram15_left : Option (Grid 12) := box19941_21_gram15_leftRows.map Grid.ofRows
private theorem box19941_21_gram15_left_eq : splitChild? row19941Orientation.signs box19941_21_gram15_run0 0 0 1 11 (36381919437510) false = box19941_21_gram15_left := by decide +kernel

private def box19941_21_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram15_run0 0 0 1 11 (36381919437510) true).map Grid.toRows)
private def box19941_21_gram15_right : Option (Grid 12) := box19941_21_gram15_rightRows.map Grid.ofRows
private theorem box19941_21_gram15_right_eq : splitChild? row19941Orientation.signs box19941_21_gram15_run0 0 0 1 11 (36381919437510) true = box19941_21_gram15_right := by decide +kernel

private def box19941_21_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram15_left.bind (run row19941Orientation.signs 32 0x86406498849660b48694b052605264b140b1b671502186b084b02130321061b421535362b6526152b0526052653264b163b140b1b671b251502121306120321060b4b0732153b65253b170b140b1b671b251b731b0316120))).map Grid.toRows)
private def box19941_21_gram16_run0 : Option (Grid 12) := box19941_21_gram16_run0Rows.map Grid.ofRows
private theorem box19941_21_gram16_run0_eq : (box19941_21_gram15_left.bind (run row19941Orientation.signs 32 0x86406498849660b48694b052605264b140b1b671502186b084b02130321061b421535362b6526152b0526052653264b163b140b1b671b251502121306120321060b4b0732153b65253b170b140b1b671b251b731b0316120)) = box19941_21_gram16_run0 := by decide +kernel

private def box19941_21_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram16_run0.bind (run row19941Orientation.signs 12 0x86406498849660b48694b052605264b140b1b671502186b0))).map Grid.toRows)
private def box19941_21_gram16_run32 : Option (Grid 12) := box19941_21_gram16_run32Rows.map Grid.ofRows
private theorem box19941_21_gram16_run32_eq : (box19941_21_gram16_run0.bind (run row19941Orientation.signs 12 0x86406498849660b48694b052605264b140b1b671502186b0)) = box19941_21_gram16_run32 := by decide +kernel

private theorem box19941_21_gram16_run : box19941_21_gram15_left.bind (run row19941Orientation.signs 44 0x86406498849660b48694b052605264b140b1b671502186b084b02130321061b421535362b6526152b0526052653264b163b140b1b671b251502121306120321060b4b0732153b65253b170b140b1b671b251b731b0316120) = box19941_21_gram16_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x86406498849660b48694b052605264b140b1b671502186b084b02130321061b421535362b6526152b0526052653264b163b140b1b671b251502121306120321060b4b0732153b65253b170b140b1b671b251b731b0316120 box19941_21_gram16_run0_eq (box19941_21_gram16_run32_eq)

def box19941_21_gram16 : Tree 12 := .close 44 0x86406498849660b48694b052605264b140b1b671502186b084b02130321061b421535362b6526152b0526052653264b163b140b1b671b251502121306120321060b4b0732153b65253b170b140b1b671b251b731b0316120
private theorem box19941_21_gram16_checked : box19941_21_gram16.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram15_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram16_run (by decide +kernel)

private def box19941_21_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram15_right.bind (run row19941Orientation.signs 29 0x64988496869486b164b1b67184b0612061b460b421535362b6526052653264b163b140b1b671b251502121306120321081b3215353b1b731b031))).map Grid.toRows)
private def box19941_21_gram17_run0 : Option (Grid 12) := box19941_21_gram17_run0Rows.map Grid.ofRows
private theorem box19941_21_gram17_run0_eq : (box19941_21_gram15_right.bind (run row19941Orientation.signs 29 0x64988496869486b164b1b67184b0612061b460b421535362b6526052653264b163b140b1b671b251502121306120321081b3215353b1b731b031)) = box19941_21_gram17_run0 := by decide +kernel

private theorem box19941_21_gram17_run : box19941_21_gram15_right.bind (run row19941Orientation.signs 29 0x64988496869486b164b1b67184b0612061b460b421535362b6526052653264b163b140b1b671b251502121306120321081b3215353b1b731b031) = box19941_21_gram17_run0 :=
  box19941_21_gram17_run0_eq

def box19941_21_gram17 : Tree 12 := .close 29 0x64988496869486b164b1b67184b0612061b460b421535362b6526052653264b163b140b1b671b251502121306120321081b3215353b1b731b031
private theorem box19941_21_gram17_checked : box19941_21_gram17.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram15_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram17_run (by decide +kernel)

def box19941_21_gram15 : Tree 12 := .split 12 0x60b440b1b671b07370b17183b073708187b381b3b731b031 1 11 (36381919437510) box19941_21_gram16 box19941_21_gram17
private theorem box19941_21_gram15_checked : box19941_21_gram15.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram14_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram15_run box19941_21_gram15_left_eq box19941_21_gram15_right_eq box19941_21_gram16_checked box19941_21_gram17_checked

private def box19941_21_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram14_right.bind (run row19941Orientation.signs 3 0x817387b3b073))).map Grid.toRows)
private def box19941_21_gram18_run0 : Option (Grid 12) := box19941_21_gram18_run0Rows.map Grid.ofRows
private theorem box19941_21_gram18_run0_eq : (box19941_21_gram14_right.bind (run row19941Orientation.signs 3 0x817387b3b073)) = box19941_21_gram18_run0 := by decide +kernel

private theorem box19941_21_gram18_run : box19941_21_gram14_right.bind (run row19941Orientation.signs 3 0x817387b3b073) = box19941_21_gram18_run0 :=
  box19941_21_gram18_run0_eq

private def box19941_21_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram18_run0 0 0 1 11 (36381919437510) false).map Grid.toRows)
private def box19941_21_gram18_left : Option (Grid 12) := box19941_21_gram18_leftRows.map Grid.ofRows
private theorem box19941_21_gram18_left_eq : splitChild? row19941Orientation.signs box19941_21_gram18_run0 0 0 1 11 (36381919437510) false = box19941_21_gram18_left := by decide +kernel

private def box19941_21_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram18_run0 0 0 1 11 (36381919437510) true).map Grid.toRows)
private def box19941_21_gram18_right : Option (Grid 12) := box19941_21_gram18_rightRows.map Grid.ofRows
private theorem box19941_21_gram18_right_eq : splitChild? row19941Orientation.signs box19941_21_gram18_run0 0 0 1 11 (36381919437510) true = box19941_21_gram18_right := by decide +kernel

private def box19941_21_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram18_left.bind (run row19941Orientation.signs 32 0x813080949062609492439043906260b1903193b861b4b940906260b1b67191849243904184b061b061b49184425343b1b671803184b064b061b0431081b354b142b140b1b671b251b031))).map Grid.toRows)
private def box19941_21_gram19_run0 : Option (Grid 12) := box19941_21_gram19_run0Rows.map Grid.ofRows
private theorem box19941_21_gram19_run0_eq : (box19941_21_gram18_left.bind (run row19941Orientation.signs 32 0x813080949062609492439043906260b1903193b861b4b940906260b1b67191849243904184b061b061b49184425343b1b671803184b064b061b0431081b354b142b140b1b671b251b031)) = box19941_21_gram19_run0 := by decide +kernel

private def box19941_21_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram19_run0.bind (run row19941Orientation.signs 5 0x81308094906260949243))).map Grid.toRows)
private def box19941_21_gram19_run32 : Option (Grid 12) := box19941_21_gram19_run32Rows.map Grid.ofRows
private theorem box19941_21_gram19_run32_eq : (box19941_21_gram19_run0.bind (run row19941Orientation.signs 5 0x81308094906260949243)) = box19941_21_gram19_run32 := by decide +kernel

private theorem box19941_21_gram19_run : box19941_21_gram18_left.bind (run row19941Orientation.signs 37 0x813080949062609492439043906260b1903193b861b4b940906260b1b67191849243904184b061b061b49184425343b1b671803184b064b061b0431081b354b142b140b1b671b251b031) = box19941_21_gram19_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x813080949062609492439043906260b1903193b861b4b940906260b1b67191849243904184b061b061b49184425343b1b671803184b064b061b0431081b354b142b140b1b671b251b031 box19941_21_gram19_run0_eq (box19941_21_gram19_run32_eq)

def box19941_21_gram19 : Tree 12 := .close 37 0x813080949062609492439043906260b1903193b861b4b940906260b1b67191849243904184b061b061b49184425343b1b671803184b064b061b0431081b354b142b140b1b671b251b031
private theorem box19941_21_gram19_checked : box19941_21_gram19.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram18_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram19_run (by decide +kernel)

private def box19941_21_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram18_right.bind (run row19941Orientation.signs 7 0x40b1b03181b3b07370b1b731b031))).map Grid.toRows)
private def box19941_21_gram20_run0 : Option (Grid 12) := box19941_21_gram20_run0Rows.map Grid.ofRows
private theorem box19941_21_gram20_run0_eq : (box19941_21_gram18_right.bind (run row19941Orientation.signs 7 0x40b1b03181b3b07370b1b731b031)) = box19941_21_gram20_run0 := by decide +kernel

private theorem box19941_21_gram20_run : box19941_21_gram18_right.bind (run row19941Orientation.signs 7 0x40b1b03181b3b07370b1b731b031) = box19941_21_gram20_run0 :=
  box19941_21_gram20_run0_eq

private def box19941_21_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram20_run0 0 0 4 11 (36381919437510) false).map Grid.toRows)
private def box19941_21_gram20_left : Option (Grid 12) := box19941_21_gram20_leftRows.map Grid.ofRows
private theorem box19941_21_gram20_left_eq : splitChild? row19941Orientation.signs box19941_21_gram20_run0 0 0 4 11 (36381919437510) false = box19941_21_gram20_left := by decide +kernel

private def box19941_21_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram20_run0 0 0 4 11 (36381919437510) true).map Grid.toRows)
private def box19941_21_gram20_right : Option (Grid 12) := box19941_21_gram20_rightRows.map Grid.ofRows
private theorem box19941_21_gram20_right_eq : splitChild? row19941Orientation.signs box19941_21_gram20_run0 0 0 4 11 (36381919437510) true = box19941_21_gram20_right := by decide +kernel

private def box19941_21_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram20_left.bind (run row19941Orientation.signs 11 0x612061b460b464b1b671904184b04310918440b184b0))).map Grid.toRows)
private def box19941_21_gram21_run0 : Option (Grid 12) := box19941_21_gram21_run0Rows.map Grid.ofRows
private theorem box19941_21_gram21_run0_eq : (box19941_21_gram20_left.bind (run row19941Orientation.signs 11 0x612061b460b464b1b671904184b04310918440b184b0)) = box19941_21_gram21_run0 := by decide +kernel

private theorem box19941_21_gram21_run : box19941_21_gram20_left.bind (run row19941Orientation.signs 11 0x612061b460b464b1b671904184b04310918440b184b0) = box19941_21_gram21_run0 :=
  box19941_21_gram21_run0_eq

private def box19941_21_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram21_run0 0 0 1 11 (42097578060085) false).map Grid.toRows)
private def box19941_21_gram21_left : Option (Grid 12) := box19941_21_gram21_leftRows.map Grid.ofRows
private theorem box19941_21_gram21_left_eq : splitChild? row19941Orientation.signs box19941_21_gram21_run0 0 0 1 11 (42097578060085) false = box19941_21_gram21_left := by decide +kernel

private def box19941_21_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram21_run0 0 0 1 11 (42097578060085) true).map Grid.toRows)
private def box19941_21_gram21_right : Option (Grid 12) := box19941_21_gram21_rightRows.map Grid.ofRows
private theorem box19941_21_gram21_right_eq : splitChild? row19941Orientation.signs box19941_21_gram21_run0 0 0 1 11 (42097578060085) true = box19941_21_gram21_right := by decide +kernel

private def box19941_21_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram21_left.bind (run row19941Orientation.signs 18 0xb680b6408694b6526052653263b1803184b064b061b050b481b354b140b1b671b251b031))).map Grid.toRows)
private def box19941_21_gram22_run0 : Option (Grid 12) := box19941_21_gram22_run0Rows.map Grid.ofRows
private theorem box19941_21_gram22_run0_eq : (box19941_21_gram21_left.bind (run row19941Orientation.signs 18 0xb680b6408694b6526052653263b1803184b064b061b050b481b354b140b1b671b251b031)) = box19941_21_gram22_run0 := by decide +kernel

private theorem box19941_21_gram22_run : box19941_21_gram21_left.bind (run row19941Orientation.signs 18 0xb680b6408694b6526052653263b1803184b064b061b050b481b354b140b1b671b251b031) = box19941_21_gram22_run0 :=
  box19941_21_gram22_run0_eq

def box19941_21_gram22 : Tree 12 := .close 18 0xb680b6408694b6526052653263b1803184b064b061b050b481b354b140b1b671b251b031
private theorem box19941_21_gram22_checked : box19941_21_gram22.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram21_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram22_run (by decide +kernel)

private def box19941_21_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram21_right.bind (run row19941Orientation.signs 32 0x409390439062923193b860b491849084b964b652b671b25184b064b061b0b68021303210869481b321536052653264b163b153b143b150b140b1b671b731b031))).map Grid.toRows)
private def box19941_21_gram23_run0 : Option (Grid 12) := box19941_21_gram23_run0Rows.map Grid.ofRows
private theorem box19941_21_gram23_run0_eq : (box19941_21_gram21_right.bind (run row19941Orientation.signs 32 0x409390439062923193b860b491849084b964b652b671b25184b064b061b0b68021303210869481b321536052653264b163b153b143b150b140b1b671b731b031)) = box19941_21_gram23_run0 := by decide +kernel

private theorem box19941_21_gram23_run : box19941_21_gram21_right.bind (run row19941Orientation.signs 32 0x409390439062923193b860b491849084b964b652b671b25184b064b061b0b68021303210869481b321536052653264b163b153b143b150b140b1b671b731b031) = box19941_21_gram23_run0 :=
  box19941_21_gram23_run0_eq

def box19941_21_gram23 : Tree 12 := .close 32 0x409390439062923193b860b491849084b964b652b671b25184b064b061b0b68021303210869481b321536052653264b163b153b143b150b140b1b671b731b031
private theorem box19941_21_gram23_checked : box19941_21_gram23.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram21_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram23_run (by decide +kernel)

def box19941_21_gram21 : Tree 12 := .split 11 0x612061b460b464b1b671904184b04310918440b184b0 1 11 (42097578060085) box19941_21_gram22 box19941_21_gram23
private theorem box19941_21_gram21_checked : box19941_21_gram21.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram20_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram21_run box19941_21_gram21_left_eq box19941_21_gram21_right_eq box19941_21_gram22_checked box19941_21_gram23_checked

private def box19941_21_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram20_right.bind (run row19941Orientation.signs 6 0x612060b46052b67150b454b1))).map Grid.toRows)
private def box19941_21_gram24_run0 : Option (Grid 12) := box19941_21_gram24_run0Rows.map Grid.ofRows
private theorem box19941_21_gram24_run0_eq : (box19941_21_gram20_right.bind (run row19941Orientation.signs 6 0x612060b46052b67150b454b1)) = box19941_21_gram24_run0 := by decide +kernel

private theorem box19941_21_gram24_run : box19941_21_gram20_right.bind (run row19941Orientation.signs 6 0x612060b46052b67150b454b1) = box19941_21_gram24_run0 :=
  box19941_21_gram24_run0_eq

private def box19941_21_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram24_run0 0 0 1 11 (42097578060085) false).map Grid.toRows)
private def box19941_21_gram24_left : Option (Grid 12) := box19941_21_gram24_leftRows.map Grid.ofRows
private theorem box19941_21_gram24_left_eq : splitChild? row19941Orientation.signs box19941_21_gram24_run0 0 0 1 11 (42097578060085) false = box19941_21_gram24_left := by decide +kernel

private def box19941_21_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram24_run0 0 0 1 11 (42097578060085) true).map Grid.toRows)
private def box19941_21_gram24_right : Option (Grid 12) := box19941_21_gram24_rightRows.map Grid.ofRows
private theorem box19941_21_gram24_right_eq : splitChild? row19941Orientation.signs box19941_21_gram24_run0 0 0 1 11 (42097578060085) true = box19941_21_gram24_right := by decide +kernel

private def box19941_21_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram24_left.bind (run row19941Orientation.signs 20 0xb680b6408694b6526052653263b150b1803184b064b061b050b481b340b1b671b251b731b03161b0))).map Grid.toRows)
private def box19941_21_gram25_run0 : Option (Grid 12) := box19941_21_gram25_run0Rows.map Grid.ofRows
private theorem box19941_21_gram25_run0_eq : (box19941_21_gram24_left.bind (run row19941Orientation.signs 20 0xb680b6408694b6526052653263b150b1803184b064b061b050b481b340b1b671b251b731b03161b0)) = box19941_21_gram25_run0 := by decide +kernel

private theorem box19941_21_gram25_run : box19941_21_gram24_left.bind (run row19941Orientation.signs 20 0xb680b6408694b6526052653263b150b1803184b064b061b050b481b340b1b671b251b731b03161b0) = box19941_21_gram25_run0 :=
  box19941_21_gram25_run0_eq

def box19941_21_gram25 : Tree 12 := .close 20 0xb680b6408694b6526052653263b150b1803184b064b061b050b481b340b1b671b251b731b03161b0
private theorem box19941_21_gram25_checked : box19941_21_gram25.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram24_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram25_run (by decide +kernel)

private def box19941_21_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram24_right.bind (run row19941Orientation.signs 32 0x8094906260b192719761726161b0b6802130321061b48694918497642153534184b064b0431074bab6526052653274b154b163b153b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_21_gram26_run0 : Option (Grid 12) := box19941_21_gram26_run0Rows.map Grid.ofRows
private theorem box19941_21_gram26_run0_eq : (box19941_21_gram24_right.bind (run row19941Orientation.signs 32 0x8094906260b192719761726161b0b6802130321061b48694918497642153534184b064b0431074bab6526052653274b154b163b153b150b140b1b671b251b731b031)) = box19941_21_gram26_run0 := by decide +kernel

private def box19941_21_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram26_run0.bind (run row19941Orientation.signs 1 0x8094))).map Grid.toRows)
private def box19941_21_gram26_run32 : Option (Grid 12) := box19941_21_gram26_run32Rows.map Grid.ofRows
private theorem box19941_21_gram26_run32_eq : (box19941_21_gram26_run0.bind (run row19941Orientation.signs 1 0x8094)) = box19941_21_gram26_run32 := by decide +kernel

private theorem box19941_21_gram26_run : box19941_21_gram24_right.bind (run row19941Orientation.signs 33 0x8094906260b192719761726161b0b6802130321061b48694918497642153534184b064b0431074bab6526052653274b154b163b153b150b140b1b671b251b731b031) = box19941_21_gram26_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x8094906260b192719761726161b0b6802130321061b48694918497642153534184b064b0431074bab6526052653274b154b163b153b150b140b1b671b251b731b031 box19941_21_gram26_run0_eq (box19941_21_gram26_run32_eq)

def box19941_21_gram26 : Tree 12 := .close 33 0x8094906260b192719761726161b0b6802130321061b48694918497642153534184b064b0431074bab6526052653274b154b163b153b150b140b1b671b251b731b031
private theorem box19941_21_gram26_checked : box19941_21_gram26.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram24_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram26_run (by decide +kernel)

def box19941_21_gram24 : Tree 12 := .split 6 0x612060b46052b67150b454b1 1 11 (42097578060085) box19941_21_gram25 box19941_21_gram26
private theorem box19941_21_gram24_checked : box19941_21_gram24.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram20_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram24_run box19941_21_gram24_left_eq box19941_21_gram24_right_eq box19941_21_gram25_checked box19941_21_gram26_checked

def box19941_21_gram20 : Tree 12 := .split 7 0x40b1b03181b3b07370b1b731b031 4 11 (36381919437510) box19941_21_gram21 box19941_21_gram24
private theorem box19941_21_gram20_checked : box19941_21_gram20.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram18_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram20_run box19941_21_gram20_left_eq box19941_21_gram20_right_eq box19941_21_gram21_checked box19941_21_gram24_checked

def box19941_21_gram18 : Tree 12 := .split 3 0x817387b3b073 1 11 (36381919437510) box19941_21_gram19 box19941_21_gram20
private theorem box19941_21_gram18_checked : box19941_21_gram18.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram14_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram18_run box19941_21_gram18_left_eq box19941_21_gram18_right_eq box19941_21_gram19_checked box19941_21_gram20_checked

def box19941_21_gram14 : Tree 12 := .split 0 0x0 3 11 (-150695091889020) box19941_21_gram15 box19941_21_gram18
private theorem box19941_21_gram14_checked : box19941_21_gram14.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram13_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram14_run box19941_21_gram14_left_eq box19941_21_gram14_right_eq box19941_21_gram15_checked box19941_21_gram18_checked

private def box19941_21_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram13_right.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_21_gram27_run0 : Option (Grid 12) := box19941_21_gram27_run0Rows.map Grid.ofRows
private theorem box19941_21_gram27_run0_eq : (box19941_21_gram13_right.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_21_gram27_run0 := by decide +kernel

private theorem box19941_21_gram27_run : box19941_21_gram13_right.bind (run row19941Orientation.signs 1 0x74ba) = box19941_21_gram27_run0 :=
  box19941_21_gram27_run0_eq

private def box19941_21_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram27_run0 0 0 3 11 (-150695091889020) false).map Grid.toRows)
private def box19941_21_gram27_left : Option (Grid 12) := box19941_21_gram27_leftRows.map Grid.ofRows
private theorem box19941_21_gram27_left_eq : splitChild? row19941Orientation.signs box19941_21_gram27_run0 0 0 3 11 (-150695091889020) false = box19941_21_gram27_left := by decide +kernel

private def box19941_21_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram27_run0 0 0 3 11 (-150695091889020) true).map Grid.toRows)
private def box19941_21_gram27_right : Option (Grid 12) := box19941_21_gram27_rightRows.map Grid.ofRows
private theorem box19941_21_gram27_right_eq : splitChild? row19941Orientation.signs box19941_21_gram27_run0 0 0 3 11 (-150695091889020) true = box19941_21_gram27_right := by decide +kernel

private def box19941_21_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram27_left.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_21_gram28_run0 : Option (Grid 12) := box19941_21_gram28_run0Rows.map Grid.ofRows
private theorem box19941_21_gram28_run0_eq : (box19941_21_gram27_left.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_21_gram28_run0 := by decide +kernel

private theorem box19941_21_gram28_run : box19941_21_gram27_left.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_21_gram28_run0 :=
  box19941_21_gram28_run0_eq

private def box19941_21_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram28_run0 0 0 4 11 (59244553927812) false).map Grid.toRows)
private def box19941_21_gram28_left : Option (Grid 12) := box19941_21_gram28_leftRows.map Grid.ofRows
private theorem box19941_21_gram28_left_eq : splitChild? row19941Orientation.signs box19941_21_gram28_run0 0 0 4 11 (59244553927812) false = box19941_21_gram28_left := by decide +kernel

private def box19941_21_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram28_run0 0 0 4 11 (59244553927812) true).map Grid.toRows)
private def box19941_21_gram28_right : Option (Grid 12) := box19941_21_gram28_rightRows.map Grid.ofRows
private theorem box19941_21_gram28_right_eq : splitChild? row19941Orientation.signs box19941_21_gram28_run0 0 0 4 11 (59244553927812) true = box19941_21_gram28_right := by decide +kernel

private def box19941_21_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram28_left.bind (run row19941Orientation.signs 24 0xb1a7a1b471a4b174a174b17374b1b7a1b74174ba71bab7a474b174bab7a474b174ba71bab7a474b174baa1b4b7a474b1))).map Grid.toRows)
private def box19941_21_gram29_run0 : Option (Grid 12) := box19941_21_gram29_run0Rows.map Grid.ofRows
private theorem box19941_21_gram29_run0_eq : (box19941_21_gram28_left.bind (run row19941Orientation.signs 24 0xb1a7a1b471a4b174a174b17374b1b7a1b74174ba71bab7a474b174bab7a474b174ba71bab7a474b174baa1b4b7a474b1)) = box19941_21_gram29_run0 := by decide +kernel

private theorem box19941_21_gram29_run : box19941_21_gram28_left.bind (run row19941Orientation.signs 24 0xb1a7a1b471a4b174a174b17374b1b7a1b74174ba71bab7a474b174bab7a474b174ba71bab7a474b174baa1b4b7a474b1) = box19941_21_gram29_run0 :=
  box19941_21_gram29_run0_eq

def box19941_21_gram29 : Tree 12 := .close 24 0xb1a7a1b471a4b174a174b17374b1b7a1b74174ba71bab7a474b174bab7a474b174ba71bab7a474b174baa1b4b7a474b1
private theorem box19941_21_gram29_checked : box19941_21_gram29.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram28_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram29_run (by decide +kernel)

private def box19941_21_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram28_right.bind (run row19941Orientation.signs 5 0xb1a7a1b471b4b7a474b1))).map Grid.toRows)
private def box19941_21_gram30_run0 : Option (Grid 12) := box19941_21_gram30_run0Rows.map Grid.ofRows
private theorem box19941_21_gram30_run0_eq : (box19941_21_gram28_right.bind (run row19941Orientation.signs 5 0xb1a7a1b471b4b7a474b1)) = box19941_21_gram30_run0 := by decide +kernel

private theorem box19941_21_gram30_run : box19941_21_gram28_right.bind (run row19941Orientation.signs 5 0xb1a7a1b471b4b7a474b1) = box19941_21_gram30_run0 :=
  box19941_21_gram30_run0_eq

def box19941_21_gram30 : Tree 12 := .close 5 0xb1a7a1b471b4b7a474b1
private theorem box19941_21_gram30_checked : box19941_21_gram30.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram28_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram30_run (by decide +kernel)

def box19941_21_gram28 : Tree 12 := .split 2 0x74bab731 4 11 (59244553927812) box19941_21_gram29 box19941_21_gram30
private theorem box19941_21_gram28_checked : box19941_21_gram28.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram27_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram28_run box19941_21_gram28_left_eq box19941_21_gram28_right_eq box19941_21_gram29_checked box19941_21_gram30_checked

private def box19941_21_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram27_right.bind (run row19941Orientation.signs 2 0x817387b3))).map Grid.toRows)
private def box19941_21_gram31_run0 : Option (Grid 12) := box19941_21_gram31_run0Rows.map Grid.ofRows
private theorem box19941_21_gram31_run0_eq : (box19941_21_gram27_right.bind (run row19941Orientation.signs 2 0x817387b3)) = box19941_21_gram31_run0 := by decide +kernel

private theorem box19941_21_gram31_run : box19941_21_gram27_right.bind (run row19941Orientation.signs 2 0x817387b3) = box19941_21_gram31_run0 :=
  box19941_21_gram31_run0_eq

private def box19941_21_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram31_run0 0 0 4 11 (59244553927812) false).map Grid.toRows)
private def box19941_21_gram31_left : Option (Grid 12) := box19941_21_gram31_leftRows.map Grid.ofRows
private theorem box19941_21_gram31_left_eq : splitChild? row19941Orientation.signs box19941_21_gram31_run0 0 0 4 11 (59244553927812) false = box19941_21_gram31_left := by decide +kernel

private def box19941_21_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram31_run0 0 0 4 11 (59244553927812) true).map Grid.toRows)
private def box19941_21_gram31_right : Option (Grid 12) := box19941_21_gram31_rightRows.map Grid.ofRows
private theorem box19941_21_gram31_right_eq : splitChild? row19941Orientation.signs box19941_21_gram31_run0 0 0 4 11 (59244553927812) true = box19941_21_gram31_right := by decide +kernel

private def box19941_21_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram31_left.bind (run row19941Orientation.signs 3 0x71baa1b4b073))).map Grid.toRows)
private def box19941_21_gram32_run0 : Option (Grid 12) := box19941_21_gram32_run0Rows.map Grid.ofRows
private theorem box19941_21_gram32_run0_eq : (box19941_21_gram31_left.bind (run row19941Orientation.signs 3 0x71baa1b4b073)) = box19941_21_gram32_run0 := by decide +kernel

private theorem box19941_21_gram32_run : box19941_21_gram31_left.bind (run row19941Orientation.signs 3 0x71baa1b4b073) = box19941_21_gram32_run0 :=
  box19941_21_gram32_run0_eq

private def box19941_21_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram32_run0 0 0 1 11 (36381919437510) false).map Grid.toRows)
private def box19941_21_gram32_left : Option (Grid 12) := box19941_21_gram32_leftRows.map Grid.ofRows
private theorem box19941_21_gram32_left_eq : splitChild? row19941Orientation.signs box19941_21_gram32_run0 0 0 1 11 (36381919437510) false = box19941_21_gram32_left := by decide +kernel

private def box19941_21_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram32_run0 0 0 1 11 (36381919437510) true).map Grid.toRows)
private def box19941_21_gram32_right : Option (Grid 12) := box19941_21_gram32_rightRows.map Grid.ofRows
private theorem box19941_21_gram32_right_eq : splitChild? row19941Orientation.signs box19941_21_gram32_run0 0 0 1 11 (36381919437510) true = box19941_21_gram32_right := by decide +kernel

private def box19941_21_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram32_left.bind (run row19941Orientation.signs 32 0xb68363b161b0b680b640864064988496867586946052653263b160b1b671507184b064b061b0324075ba61b460b4b67487b3b0734253a5b185b174b143b170b1b7a1b671803164b043b061b074ba71baa1b4b7a481b374b154b142b140b1b671b731b031))).map Grid.toRows)
private def box19941_21_gram33_run0 : Option (Grid 12) := box19941_21_gram33_run0Rows.map Grid.ofRows
private theorem box19941_21_gram33_run0_eq : (box19941_21_gram32_left.bind (run row19941Orientation.signs 32 0xb68363b161b0b680b640864064988496867586946052653263b160b1b671507184b064b061b0324075ba61b460b4b67487b3b0734253a5b185b174b143b170b1b7a1b671803164b043b061b074ba71baa1b4b7a481b374b154b142b140b1b671b731b031)) = box19941_21_gram33_run0 := by decide +kernel

private def box19941_21_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram33_run0.bind (run row19941Orientation.signs 18 0xb68363b161b0b680b640864064988496867586946052653263b160b1b671507184b064b0))).map Grid.toRows)
private def box19941_21_gram33_run32 : Option (Grid 12) := box19941_21_gram33_run32Rows.map Grid.ofRows
private theorem box19941_21_gram33_run32_eq : (box19941_21_gram33_run0.bind (run row19941Orientation.signs 18 0xb68363b161b0b680b640864064988496867586946052653263b160b1b671507184b064b0)) = box19941_21_gram33_run32 := by decide +kernel

private theorem box19941_21_gram33_run : box19941_21_gram32_left.bind (run row19941Orientation.signs 50 0xb68363b161b0b680b640864064988496867586946052653263b160b1b671507184b064b061b0324075ba61b460b4b67487b3b0734253a5b185b174b143b170b1b7a1b671803164b043b061b074ba71baa1b4b7a481b374b154b142b140b1b671b731b031) = box19941_21_gram33_run32 :=
  run_from_eq row19941Orientation.signs 32 18 0xb68363b161b0b680b640864064988496867586946052653263b160b1b671507184b064b061b0324075ba61b460b4b67487b3b0734253a5b185b174b143b170b1b7a1b671803164b043b061b074ba71baa1b4b7a481b374b154b142b140b1b671b731b031 box19941_21_gram33_run0_eq (box19941_21_gram33_run32_eq)

def box19941_21_gram33 : Tree 12 := .close 50 0xb68363b161b0b680b640864064988496867586946052653263b160b1b671507184b064b061b0324075ba61b460b4b67487b3b0734253a5b185b174b143b170b1b7a1b671803164b043b061b074ba71baa1b4b7a481b374b154b142b140b1b671b731b031
private theorem box19941_21_gram33_checked : box19941_21_gram33.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram32_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram33_run (by decide +kernel)

private def box19941_21_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram32_right.bind (run row19941Orientation.signs 32 0x5096957690769785976595746074976487b385736052653274b164b150b140b1b7a19781b671857154715371703161b075ba74ba71ba81b7637561b450b4b7a4b674a17487b3b073653275b174b1b7a1b671637075ba74ba71ba60b4b7a491846152653274b1b67184b061b06370b7a495a4a5b160b140b1b671b031703174ba71baa1b461b481b3b07374b164b154b170b1b671b731b031))).map Grid.toRows)
private def box19941_21_gram34_run0 : Option (Grid 12) := box19941_21_gram34_run0Rows.map Grid.ofRows
private theorem box19941_21_gram34_run0_eq : (box19941_21_gram32_right.bind (run row19941Orientation.signs 32 0x5096957690769785976595746074976487b385736052653274b164b150b140b1b7a19781b671857154715371703161b075ba74ba71ba81b7637561b450b4b7a4b674a17487b3b073653275b174b1b7a1b671637075ba74ba71ba60b4b7a491846152653274b1b67184b061b06370b7a495a4a5b160b140b1b671b031703174ba71baa1b461b481b3b07374b164b154b170b1b671b731b031)) = box19941_21_gram34_run0 := by decide +kernel

private def box19941_21_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram34_run0.bind (run row19941Orientation.signs 32 0x5096957690769785976595746074976487b385736052653274b164b150b140b1b7a19781b671857154715371703161b075ba74ba71ba81b7637561b450b4b7a4b674a17487b3b073653275b174b1b7a1b671637075ba74ba))).map Grid.toRows)
private def box19941_21_gram34_run32 : Option (Grid 12) := box19941_21_gram34_run32Rows.map Grid.ofRows
private theorem box19941_21_gram34_run32_eq : (box19941_21_gram34_run0.bind (run row19941Orientation.signs 32 0x5096957690769785976595746074976487b385736052653274b164b150b140b1b7a19781b671857154715371703161b075ba74ba71ba81b7637561b450b4b7a4b674a17487b3b073653275b174b1b7a1b671637075ba74ba)) = box19941_21_gram34_run32 := by decide +kernel

private def box19941_21_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram34_run32.bind (run row19941Orientation.signs 12 0x5096957690769785976595746074976487b3857360526532))).map Grid.toRows)
private def box19941_21_gram34_run64 : Option (Grid 12) := box19941_21_gram34_run64Rows.map Grid.ofRows
private theorem box19941_21_gram34_run64_eq : (box19941_21_gram34_run32.bind (run row19941Orientation.signs 12 0x5096957690769785976595746074976487b3857360526532)) = box19941_21_gram34_run64 := by decide +kernel

private theorem box19941_21_gram34_run : box19941_21_gram32_right.bind (run row19941Orientation.signs 76 0x5096957690769785976595746074976487b385736052653274b164b150b140b1b7a19781b671857154715371703161b075ba74ba71ba81b7637561b450b4b7a4b674a17487b3b073653275b174b1b7a1b671637075ba74ba71ba60b4b7a491846152653274b1b67184b061b06370b7a495a4a5b160b140b1b671b031703174ba71baa1b461b481b3b07374b164b154b170b1b671b731b031) = box19941_21_gram34_run64 :=
  run_from_eq row19941Orientation.signs 32 44 0x5096957690769785976595746074976487b385736052653274b164b150b140b1b7a19781b671857154715371703161b075ba74ba71ba81b7637561b450b4b7a4b674a17487b3b073653275b174b1b7a1b671637075ba74ba71ba60b4b7a491846152653274b1b67184b061b06370b7a495a4a5b160b140b1b671b031703174ba71baa1b461b481b3b07374b164b154b170b1b671b731b031 box19941_21_gram34_run0_eq (run_from_eq row19941Orientation.signs 32 12 0x5096957690769785976595746074976487b385736052653274b164b150b140b1b7a19781b671857154715371703161b075ba74ba71ba81b7637561b450b4b7a4b674a17487b3b073653275b174b1b7a1b671637075ba74ba box19941_21_gram34_run32_eq (box19941_21_gram34_run64_eq))

def box19941_21_gram34 : Tree 12 := .close 76 0x5096957690769785976595746074976487b385736052653274b164b150b140b1b7a19781b671857154715371703161b075ba74ba71ba81b7637561b450b4b7a4b674a17487b3b073653275b174b1b7a1b671637075ba74ba71ba60b4b7a491846152653274b1b67184b061b06370b7a495a4a5b160b140b1b671b031703174ba71baa1b461b481b3b07374b164b154b170b1b671b731b031
private theorem box19941_21_gram34_checked : box19941_21_gram34.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram32_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram34_run (by decide +kernel)

def box19941_21_gram32 : Tree 12 := .split 3 0x71baa1b4b073 1 11 (36381919437510) box19941_21_gram33 box19941_21_gram34
private theorem box19941_21_gram32_checked : box19941_21_gram32.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram31_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram32_run box19941_21_gram32_left_eq box19941_21_gram32_right_eq box19941_21_gram33_checked box19941_21_gram34_checked

private def box19941_21_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram31_right.bind (run row19941Orientation.signs 7 0xb174b17374b1b7a174ba71baa1b4))).map Grid.toRows)
private def box19941_21_gram35_run0 : Option (Grid 12) := box19941_21_gram35_run0Rows.map Grid.ofRows
private theorem box19941_21_gram35_run0_eq : (box19941_21_gram31_right.bind (run row19941Orientation.signs 7 0xb174b17374b1b7a174ba71baa1b4)) = box19941_21_gram35_run0 := by decide +kernel

private theorem box19941_21_gram35_run : box19941_21_gram31_right.bind (run row19941Orientation.signs 7 0xb174b17374b1b7a174ba71baa1b4) = box19941_21_gram35_run0 :=
  box19941_21_gram35_run0_eq

def box19941_21_gram35 : Tree 12 := .close 7 0xb174b17374b1b7a174ba71baa1b4
private theorem box19941_21_gram35_checked : box19941_21_gram35.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram31_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram35_run (by decide +kernel)

def box19941_21_gram31 : Tree 12 := .split 2 0x817387b3 4 11 (59244553927812) box19941_21_gram32 box19941_21_gram35
private theorem box19941_21_gram31_checked : box19941_21_gram31.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram27_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram31_run box19941_21_gram31_left_eq box19941_21_gram31_right_eq box19941_21_gram32_checked box19941_21_gram35_checked

def box19941_21_gram27 : Tree 12 := .split 1 0x74ba 3 11 (-150695091889020) box19941_21_gram28 box19941_21_gram31
private theorem box19941_21_gram27_checked : box19941_21_gram27.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram13_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram27_run box19941_21_gram27_left_eq box19941_21_gram27_right_eq box19941_21_gram28_checked box19941_21_gram31_checked

def box19941_21_gram13 : Tree 12 := .split 3 0xb652b251b731 4 11 (47813236682661) box19941_21_gram14 box19941_21_gram27
theorem box19941_21_gram13_checked : box19941_21_gram13.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram12_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram13_run box19941_21_gram13_left_eq box19941_21_gram13_right_eq box19941_21_gram14_checked box19941_21_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
