module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box12.Bounds

/-! # Gram checks for row 27970 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27970_12_gram11_run : box27970_12_gram10_left.bind (run row27970Orientation.signs 0 0x0) = box27970_12_gram10_left :=
  run_from_zero row27970Orientation.signs 0 box27970_12_gram10_left

private def box27970_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram10_left 0 0 3 11 (-140339654262072) false).map Grid.toRows)
private def box27970_12_gram11_left : Option (Grid 12) := box27970_12_gram11_leftRows.map Grid.ofRows
private theorem box27970_12_gram11_left_eq : splitChild? row27970Orientation.signs box27970_12_gram10_left 0 0 3 11 (-140339654262072) false = box27970_12_gram11_left := by decide +kernel

private def box27970_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram10_left 0 0 3 11 (-140339654262072) true).map Grid.toRows)
private def box27970_12_gram11_right : Option (Grid 12) := box27970_12_gram11_rightRows.map Grid.ofRows
private theorem box27970_12_gram11_right_eq : splitChild? row27970Orientation.signs box27970_12_gram10_left 0 0 3 11 (-140339654262072) true = box27970_12_gram11_right := by decide +kernel

private def box27970_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram11_left.bind (run row27970Orientation.signs 2 0x809398b3))).map Grid.toRows)
private def box27970_12_gram12_run0 : Option (Grid 12) := box27970_12_gram12_run0Rows.map Grid.ofRows
private theorem box27970_12_gram12_run0_eq : (box27970_12_gram11_left.bind (run row27970Orientation.signs 2 0x809398b3)) = box27970_12_gram12_run0 := by decide +kernel

private theorem box27970_12_gram12_run : box27970_12_gram11_left.bind (run row27970Orientation.signs 2 0x809398b3) = box27970_12_gram12_run0 :=
  box27970_12_gram12_run0_eq

private def box27970_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram12_run0 0 0 1 11 (40139423744986) false).map Grid.toRows)
private def box27970_12_gram12_left : Option (Grid 12) := box27970_12_gram12_leftRows.map Grid.ofRows
private theorem box27970_12_gram12_left_eq : splitChild? row27970Orientation.signs box27970_12_gram12_run0 0 0 1 11 (40139423744986) false = box27970_12_gram12_left := by decide +kernel

private def box27970_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram12_run0 0 0 1 11 (40139423744986) true).map Grid.toRows)
private def box27970_12_gram12_right : Option (Grid 12) := box27970_12_gram12_rightRows.map Grid.ofRows
private theorem box27970_12_gram12_right_eq : splitChild? row27970Orientation.signs box27970_12_gram12_run0 0 0 1 11 (40139423744986) true = box27970_12_gram12_right := by decide +kernel

private def box27970_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram12_left.bind (run row27970Orientation.signs 5 0xb08380b1b083b451b031))).map Grid.toRows)
private def box27970_12_gram13_run0 : Option (Grid 12) := box27970_12_gram13_run0Rows.map Grid.ofRows
private theorem box27970_12_gram13_run0_eq : (box27970_12_gram12_left.bind (run row27970Orientation.signs 5 0xb08380b1b083b451b031)) = box27970_12_gram13_run0 := by decide +kernel

private theorem box27970_12_gram13_run : box27970_12_gram12_left.bind (run row27970Orientation.signs 5 0xb08380b1b083b451b031) = box27970_12_gram13_run0 :=
  box27970_12_gram13_run0_eq

private def box27970_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram13_run0 0 0 3 11 (-151714803539834) false).map Grid.toRows)
private def box27970_12_gram13_left : Option (Grid 12) := box27970_12_gram13_leftRows.map Grid.ofRows
private theorem box27970_12_gram13_left_eq : splitChild? row27970Orientation.signs box27970_12_gram13_run0 0 0 3 11 (-151714803539834) false = box27970_12_gram13_left := by decide +kernel

private def box27970_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram13_run0 0 0 3 11 (-151714803539834) true).map Grid.toRows)
private def box27970_12_gram13_right : Option (Grid 12) := box27970_12_gram13_rightRows.map Grid.ofRows
private theorem box27970_12_gram13_right_eq : splitChild? row27970Orientation.signs box27970_12_gram13_run0 0 0 3 11 (-151714803539834) true = box27970_12_gram13_right := by decide +kernel

private def box27970_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram13_left.bind (run row27970Orientation.signs 19 0x61b363b996a565b363b996a565b363b981939183968161b498b391b361b3b08353b180b1b031))).map Grid.toRows)
private def box27970_12_gram14_run0 : Option (Grid 12) := box27970_12_gram14_run0Rows.map Grid.ofRows
private theorem box27970_12_gram14_run0_eq : (box27970_12_gram13_left.bind (run row27970Orientation.signs 19 0x61b363b996a565b363b996a565b363b981939183968161b498b391b361b3b08353b180b1b031)) = box27970_12_gram14_run0 := by decide +kernel

private theorem box27970_12_gram14_run : box27970_12_gram13_left.bind (run row27970Orientation.signs 19 0x61b363b996a565b363b996a565b363b981939183968161b498b391b361b3b08353b180b1b031) = box27970_12_gram14_run0 :=
  box27970_12_gram14_run0_eq

private def box27970_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram14_run0 0 0 1 11 (33363792614722) false).map Grid.toRows)
private def box27970_12_gram14_left : Option (Grid 12) := box27970_12_gram14_leftRows.map Grid.ofRows
private theorem box27970_12_gram14_left_eq : splitChild? row27970Orientation.signs box27970_12_gram14_run0 0 0 1 11 (33363792614722) false = box27970_12_gram14_left := by decide +kernel

private def box27970_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram14_run0 0 0 1 11 (33363792614722) true).map Grid.toRows)
private def box27970_12_gram14_right : Option (Grid 12) := box27970_12_gram14_rightRows.map Grid.ofRows
private theorem box27970_12_gram14_right_eq : splitChild? row27970Orientation.signs box27970_12_gram14_run0 0 0 1 11 (33363792614722) true = box27970_12_gram14_right := by decide +kernel

private def box27970_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram14_left.bind (run row27970Orientation.signs 23 0x613063b960b9b08390838063607296b186b176b163b170b1b781968163b996a571b461b465b380b1b781b451b031))).map Grid.toRows)
private def box27970_12_gram15_run0 : Option (Grid 12) := box27970_12_gram15_run0Rows.map Grid.ofRows
private theorem box27970_12_gram15_run0_eq : (box27970_12_gram14_left.bind (run row27970Orientation.signs 23 0x613063b960b9b08390838063607296b186b176b163b170b1b781968163b996a571b461b465b380b1b781b451b031)) = box27970_12_gram15_run0 := by decide +kernel

private theorem box27970_12_gram15_run : box27970_12_gram14_left.bind (run row27970Orientation.signs 23 0x613063b960b9b08390838063607296b186b176b163b170b1b781968163b996a571b461b465b380b1b781b451b031) = box27970_12_gram15_run0 :=
  box27970_12_gram15_run0_eq

def box27970_12_gram15 : Tree 12 := .close 23 0x613063b960b9b08390838063607296b186b176b163b170b1b781968163b996a571b461b465b380b1b781b451b031
private theorem box27970_12_gram15_checked : box27970_12_gram15.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box27970_12_gram15_run (by decide +kernel)

private def box27970_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram14_right.bind (run row27970Orientation.signs 14 0x10636072706276b170b1b78160b963b471b461b443b1b781b451b031))).map Grid.toRows)
private def box27970_12_gram16_run0 : Option (Grid 12) := box27970_12_gram16_run0Rows.map Grid.ofRows
private theorem box27970_12_gram16_run0_eq : (box27970_12_gram14_right.bind (run row27970Orientation.signs 14 0x10636072706276b170b1b78160b963b471b461b443b1b781b451b031)) = box27970_12_gram16_run0 := by decide +kernel

private theorem box27970_12_gram16_run : box27970_12_gram14_right.bind (run row27970Orientation.signs 14 0x10636072706276b170b1b78160b963b471b461b443b1b781b451b031) = box27970_12_gram16_run0 :=
  box27970_12_gram16_run0_eq

def box27970_12_gram16 : Tree 12 := .close 14 0x10636072706276b170b1b78160b963b471b461b443b1b781b451b031
private theorem box27970_12_gram16_checked : box27970_12_gram16.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box27970_12_gram16_run (by decide +kernel)

def box27970_12_gram14 : Tree 12 := .split 19 0x61b363b996a565b363b996a565b363b981939183968161b498b391b361b3b08353b180b1b031 1 11 (33363792614722) box27970_12_gram15 box27970_12_gram16
private theorem box27970_12_gram14_checked : box27970_12_gram14.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box27970_12_gram14_run box27970_12_gram14_left_eq box27970_12_gram14_right_eq box27970_12_gram15_checked box27970_12_gram16_checked

private def box27970_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram13_right.bind (run row27970Orientation.signs 17 0x63b9968171b461b461b364b1b78163b9968161b363b961b498b391b381b380b3b031))).map Grid.toRows)
private def box27970_12_gram17_run0 : Option (Grid 12) := box27970_12_gram17_run0Rows.map Grid.ofRows
private theorem box27970_12_gram17_run0_eq : (box27970_12_gram13_right.bind (run row27970Orientation.signs 17 0x63b9968171b461b461b364b1b78163b9968161b363b961b498b391b381b380b3b031)) = box27970_12_gram17_run0 := by decide +kernel

private theorem box27970_12_gram17_run : box27970_12_gram13_right.bind (run row27970Orientation.signs 17 0x63b9968171b461b461b364b1b78163b9968161b363b961b498b391b381b380b3b031) = box27970_12_gram17_run0 :=
  box27970_12_gram17_run0_eq

private def box27970_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram17_run0 0 0 1 11 (33363792614722) false).map Grid.toRows)
private def box27970_12_gram17_left : Option (Grid 12) := box27970_12_gram17_leftRows.map Grid.ofRows
private theorem box27970_12_gram17_left_eq : splitChild? row27970Orientation.signs box27970_12_gram17_run0 0 0 1 11 (33363792614722) false = box27970_12_gram17_left := by decide +kernel

private def box27970_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram17_run0 0 0 1 11 (33363792614722) true).map Grid.toRows)
private def box27970_12_gram17_right : Option (Grid 12) := box27970_12_gram17_rightRows.map Grid.ofRows
private theorem box27970_12_gram17_right_eq : splitChild? row27970Orientation.signs box27970_12_gram17_run0 0 0 1 11 (33363792614722) true = box27970_12_gram17_right := by decide +kernel

private def box27970_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram17_left.bind (run row27970Orientation.signs 12 0x706276b170b160b1b78171b461b481b361b3b781b451b031))).map Grid.toRows)
private def box27970_12_gram18_run0 : Option (Grid 12) := box27970_12_gram18_run0Rows.map Grid.ofRows
private theorem box27970_12_gram18_run0_eq : (box27970_12_gram17_left.bind (run row27970Orientation.signs 12 0x706276b170b160b1b78171b461b481b361b3b781b451b031)) = box27970_12_gram18_run0 := by decide +kernel

private theorem box27970_12_gram18_run : box27970_12_gram17_left.bind (run row27970Orientation.signs 12 0x706276b170b160b1b78171b461b481b361b3b781b451b031) = box27970_12_gram18_run0 :=
  box27970_12_gram18_run0_eq

def box27970_12_gram18 : Tree 12 := .close 12 0x706276b170b160b1b78171b461b481b361b3b781b451b031
private theorem box27970_12_gram18_checked : box27970_12_gram18.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box27970_12_gram18_run (by decide +kernel)

private def box27970_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram17_right.bind (run row27970Orientation.signs 13 0x706276b170b1b78160b971b461b461b3908380b1b781b451b031))).map Grid.toRows)
private def box27970_12_gram19_run0 : Option (Grid 12) := box27970_12_gram19_run0Rows.map Grid.ofRows
private theorem box27970_12_gram19_run0_eq : (box27970_12_gram17_right.bind (run row27970Orientation.signs 13 0x706276b170b1b78160b971b461b461b3908380b1b781b451b031)) = box27970_12_gram19_run0 := by decide +kernel

private theorem box27970_12_gram19_run : box27970_12_gram17_right.bind (run row27970Orientation.signs 13 0x706276b170b1b78160b971b461b461b3908380b1b781b451b031) = box27970_12_gram19_run0 :=
  box27970_12_gram19_run0_eq

def box27970_12_gram19 : Tree 12 := .close 13 0x706276b170b1b78160b971b461b461b3908380b1b781b451b031
private theorem box27970_12_gram19_checked : box27970_12_gram19.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box27970_12_gram19_run (by decide +kernel)

def box27970_12_gram17 : Tree 12 := .split 17 0x63b9968171b461b461b364b1b78163b9968161b363b961b498b391b381b380b3b031 1 11 (33363792614722) box27970_12_gram18 box27970_12_gram19
private theorem box27970_12_gram17_checked : box27970_12_gram17.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box27970_12_gram17_run box27970_12_gram17_left_eq box27970_12_gram17_right_eq box27970_12_gram18_checked box27970_12_gram19_checked

def box27970_12_gram13 : Tree 12 := .split 5 0xb08380b1b083b451b031 3 11 (-151714803539834) box27970_12_gram14 box27970_12_gram17
private theorem box27970_12_gram13_checked : box27970_12_gram13.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box27970_12_gram13_run box27970_12_gram13_left_eq box27970_12_gram13_right_eq box27970_12_gram14_checked box27970_12_gram17_checked

private def box27970_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram12_right.bind (run row27970Orientation.signs 12 0x63b940b1968161b461b3b083809175b491b3b781b451b031))).map Grid.toRows)
private def box27970_12_gram20_run0 : Option (Grid 12) := box27970_12_gram20_run0Rows.map Grid.ofRows
private theorem box27970_12_gram20_run0_eq : (box27970_12_gram12_right.bind (run row27970Orientation.signs 12 0x63b940b1968161b461b3b083809175b491b3b781b451b031)) = box27970_12_gram20_run0 := by decide +kernel

private theorem box27970_12_gram20_run : box27970_12_gram12_right.bind (run row27970Orientation.signs 12 0x63b940b1968161b461b3b083809175b491b3b781b451b031) = box27970_12_gram20_run0 :=
  box27970_12_gram20_run0_eq

private def box27970_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram20_run0 0 0 3 11 (-151714803539834) false).map Grid.toRows)
private def box27970_12_gram20_left : Option (Grid 12) := box27970_12_gram20_leftRows.map Grid.ofRows
private theorem box27970_12_gram20_left_eq : splitChild? row27970Orientation.signs box27970_12_gram20_run0 0 0 3 11 (-151714803539834) false = box27970_12_gram20_left := by decide +kernel

private def box27970_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram20_run0 0 0 3 11 (-151714803539834) true).map Grid.toRows)
private def box27970_12_gram20_right : Option (Grid 12) := box27970_12_gram20_rightRows.map Grid.ofRows
private theorem box27970_12_gram20_right_eq : splitChild? row27970Orientation.signs box27970_12_gram20_run0 0 0 3 11 (-151714803539834) true = box27970_12_gram20_right := by decide +kernel

private def box27970_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram20_left.bind (run row27970Orientation.signs 32 0x90a4a053a062a2b1b2612190925092302130321060b921b692a6a19461b3ba93a25360b296b1b26194b0325021303210a3b963b952b621b661b496b365b361b3ba939683918390835273ba6350b140b1b26164513250524063b973b8a39563b498b365b352b391b361b380b39683b08363b153b143b180b150b1b031))).map Grid.toRows)
private def box27970_12_gram21_run0 : Option (Grid 12) := box27970_12_gram21_run0Rows.map Grid.ofRows
private theorem box27970_12_gram21_run0_eq : (box27970_12_gram20_left.bind (run row27970Orientation.signs 32 0x90a4a053a062a2b1b2612190925092302130321060b921b692a6a19461b3ba93a25360b296b1b26194b0325021303210a3b963b952b621b661b496b365b361b3ba939683918390835273ba6350b140b1b26164513250524063b973b8a39563b498b365b352b391b361b380b39683b08363b153b143b180b150b1b031)) = box27970_12_gram21_run0 := by decide +kernel

private def box27970_12_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram21_run0.bind (run row27970Orientation.signs 30 0x90a4a053a062a2b1b2612190925092302130321060b921b692a6a19461b3ba93a25360b296b1b26194b0325021303210a3b963b952b621b661b496b3))).map Grid.toRows)
private def box27970_12_gram21_run32 : Option (Grid 12) := box27970_12_gram21_run32Rows.map Grid.ofRows
private theorem box27970_12_gram21_run32_eq : (box27970_12_gram21_run0.bind (run row27970Orientation.signs 30 0x90a4a053a062a2b1b2612190925092302130321060b921b692a6a19461b3ba93a25360b296b1b26194b0325021303210a3b963b952b621b661b496b3)) = box27970_12_gram21_run32 := by decide +kernel

private theorem box27970_12_gram21_run : box27970_12_gram20_left.bind (run row27970Orientation.signs 62 0x90a4a053a062a2b1b2612190925092302130321060b921b692a6a19461b3ba93a25360b296b1b26194b0325021303210a3b963b952b621b661b496b365b361b3ba939683918390835273ba6350b140b1b26164513250524063b973b8a39563b498b365b352b391b361b380b39683b08363b153b143b180b150b1b031) = box27970_12_gram21_run32 :=
  run_from_eq row27970Orientation.signs 32 30 0x90a4a053a062a2b1b2612190925092302130321060b921b692a6a19461b3ba93a25360b296b1b26194b0325021303210a3b963b952b621b661b496b365b361b3ba939683918390835273ba6350b140b1b26164513250524063b973b8a39563b498b365b352b391b361b380b39683b08363b153b143b180b150b1b031 box27970_12_gram21_run0_eq (box27970_12_gram21_run32_eq)

def box27970_12_gram21 : Tree 12 := .close 62 0x90a4a053a062a2b1b2612190925092302130321060b921b692a6a19461b3ba93a25360b296b1b26194b0325021303210a3b963b952b621b661b496b365b361b3ba939683918390835273ba6350b140b1b26164513250524063b973b8a39563b498b365b352b391b361b380b39683b08363b153b143b180b150b1b031
private theorem box27970_12_gram21_checked : box27970_12_gram21.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box27970_12_gram21_run (by decide +kernel)

private def box27970_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram20_right.bind (run row27970Orientation.signs 26 0xa3b9ba63a3b9ba6394b0a3b961b4ba6364b140b161b3b083908380b1827163b98593819396839183b08380b163b498b391b343b1))).map Grid.toRows)
private def box27970_12_gram22_run0 : Option (Grid 12) := box27970_12_gram22_run0Rows.map Grid.ofRows
private theorem box27970_12_gram22_run0_eq : (box27970_12_gram20_right.bind (run row27970Orientation.signs 26 0xa3b9ba63a3b9ba6394b0a3b961b4ba6364b140b161b3b083908380b1827163b98593819396839183b08380b163b498b391b343b1)) = box27970_12_gram22_run0 := by decide +kernel

private theorem box27970_12_gram22_run : box27970_12_gram20_right.bind (run row27970Orientation.signs 26 0xa3b9ba63a3b9ba6394b0a3b961b4ba6364b140b161b3b083908380b1827163b98593819396839183b08380b163b498b391b343b1) = box27970_12_gram22_run0 :=
  box27970_12_gram22_run0_eq

private def box27970_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram22_run0 0 0 1 11 (46915054875250) false).map Grid.toRows)
private def box27970_12_gram22_left : Option (Grid 12) := box27970_12_gram22_leftRows.map Grid.ofRows
private theorem box27970_12_gram22_left_eq : splitChild? row27970Orientation.signs box27970_12_gram22_run0 0 0 1 11 (46915054875250) false = box27970_12_gram22_left := by decide +kernel

private def box27970_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram22_run0 0 0 1 11 (46915054875250) true).map Grid.toRows)
private def box27970_12_gram22_right : Option (Grid 12) := box27970_12_gram22_rightRows.map Grid.ofRows
private theorem box27970_12_gram22_right_eq : splitChild? row27970Orientation.signs box27970_12_gram22_run0 0 0 1 11 (46915054875250) true = box27970_12_gram22_right := by decide +kernel

private def box27970_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram22_left.bind (run row27970Orientation.signs 22 0x1063607276b1b7816130631063b971b470b46083607286b176b170b1b781968171b461b440b1b781b451b031))).map Grid.toRows)
private def box27970_12_gram23_run0 : Option (Grid 12) := box27970_12_gram23_run0Rows.map Grid.ofRows
private theorem box27970_12_gram23_run0_eq : (box27970_12_gram22_left.bind (run row27970Orientation.signs 22 0x1063607276b1b7816130631063b971b470b46083607286b176b170b1b781968171b461b440b1b781b451b031)) = box27970_12_gram23_run0 := by decide +kernel

private theorem box27970_12_gram23_run : box27970_12_gram22_left.bind (run row27970Orientation.signs 22 0x1063607276b1b7816130631063b971b470b46083607286b176b170b1b781968171b461b440b1b781b451b031) = box27970_12_gram23_run0 :=
  box27970_12_gram23_run0_eq

def box27970_12_gram23 : Tree 12 := .close 22 0x1063607276b1b7816130631063b971b470b46083607286b176b170b1b781968171b461b440b1b781b451b031
private theorem box27970_12_gram23_checked : box27970_12_gram23.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram22_left = true :=
  Tree.checkToFrom_close_eq box27970_12_gram23_run (by decide +kernel)

private def box27970_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram22_right.bind (run row27970Orientation.signs 32 0x105450a340a3a053a362a062a2b1b26132502130a3b963b960b952b632a6a194ba7465b390835273a763a25360b2763296b1b7817681b261534194b03250964063b960b973b843b8528752b675b463b471b461b465b391b361b380b3ba939683908360b284b164b163b153b143b180b150b140b1b781b261b451b031))).map Grid.toRows)
private def box27970_12_gram24_run0 : Option (Grid 12) := box27970_12_gram24_run0Rows.map Grid.ofRows
private theorem box27970_12_gram24_run0_eq : (box27970_12_gram22_right.bind (run row27970Orientation.signs 32 0x105450a340a3a053a362a062a2b1b26132502130a3b963b960b952b632a6a194ba7465b390835273a763a25360b2763296b1b7817681b261534194b03250964063b960b973b843b8528752b675b463b471b461b465b391b361b380b3ba939683908360b284b164b163b153b143b180b150b140b1b781b261b451b031)) = box27970_12_gram24_run0 := by decide +kernel

private def box27970_12_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram24_run0.bind (run row27970Orientation.signs 30 0x105450a340a3a053a362a062a2b1b26132502130a3b963b960b952b632a6a194ba7465b390835273a763a25360b2763296b1b7817681b261534194b0))).map Grid.toRows)
private def box27970_12_gram24_run32 : Option (Grid 12) := box27970_12_gram24_run32Rows.map Grid.ofRows
private theorem box27970_12_gram24_run32_eq : (box27970_12_gram24_run0.bind (run row27970Orientation.signs 30 0x105450a340a3a053a362a062a2b1b26132502130a3b963b960b952b632a6a194ba7465b390835273a763a25360b2763296b1b7817681b261534194b0)) = box27970_12_gram24_run32 := by decide +kernel

private theorem box27970_12_gram24_run : box27970_12_gram22_right.bind (run row27970Orientation.signs 62 0x105450a340a3a053a362a062a2b1b26132502130a3b963b960b952b632a6a194ba7465b390835273a763a25360b2763296b1b7817681b261534194b03250964063b960b973b843b8528752b675b463b471b461b465b391b361b380b3ba939683908360b284b164b163b153b143b180b150b140b1b781b261b451b031) = box27970_12_gram24_run32 :=
  run_from_eq row27970Orientation.signs 32 30 0x105450a340a3a053a362a062a2b1b26132502130a3b963b960b952b632a6a194ba7465b390835273a763a25360b2763296b1b7817681b261534194b03250964063b960b973b843b8528752b675b463b471b461b465b391b361b380b3ba939683908360b284b164b163b153b143b180b150b140b1b781b261b451b031 box27970_12_gram24_run0_eq (box27970_12_gram24_run32_eq)

def box27970_12_gram24 : Tree 12 := .close 62 0x105450a340a3a053a362a062a2b1b26132502130a3b963b960b952b632a6a194ba7465b390835273a763a25360b2763296b1b7817681b261534194b03250964063b960b973b843b8528752b675b463b471b461b465b391b361b380b3ba939683908360b284b164b163b153b143b180b150b140b1b781b261b451b031
private theorem box27970_12_gram24_checked : box27970_12_gram24.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram22_right = true :=
  Tree.checkToFrom_close_eq box27970_12_gram24_run (by decide +kernel)

def box27970_12_gram22 : Tree 12 := .split 26 0xa3b9ba63a3b9ba6394b0a3b961b4ba6364b140b161b3b083908380b1827163b98593819396839183b08380b163b498b391b343b1 1 11 (46915054875250) box27970_12_gram23 box27970_12_gram24
private theorem box27970_12_gram22_checked : box27970_12_gram22.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram20_right = true :=
  Tree.checkToFrom_split_eq box27970_12_gram22_run box27970_12_gram22_left_eq box27970_12_gram22_right_eq box27970_12_gram23_checked box27970_12_gram24_checked

def box27970_12_gram20 : Tree 12 := .split 12 0x63b940b1968161b461b3b083809175b491b3b781b451b031 3 11 (-151714803539834) box27970_12_gram21 box27970_12_gram22
private theorem box27970_12_gram20_checked : box27970_12_gram20.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box27970_12_gram20_run box27970_12_gram20_left_eq box27970_12_gram20_right_eq box27970_12_gram21_checked box27970_12_gram22_checked

def box27970_12_gram12 : Tree 12 := .split 2 0x809398b3 1 11 (40139423744986) box27970_12_gram13 box27970_12_gram20
private theorem box27970_12_gram12_checked : box27970_12_gram12.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram11_left = true :=
  Tree.checkToFrom_split_eq box27970_12_gram12_run box27970_12_gram12_left_eq box27970_12_gram12_right_eq box27970_12_gram13_checked box27970_12_gram20_checked

private def box27970_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram11_right.bind (run row27970Orientation.signs 2 0x809398b3))).map Grid.toRows)
private def box27970_12_gram25_run0 : Option (Grid 12) := box27970_12_gram25_run0Rows.map Grid.ofRows
private theorem box27970_12_gram25_run0_eq : (box27970_12_gram11_right.bind (run row27970Orientation.signs 2 0x809398b3)) = box27970_12_gram25_run0 := by decide +kernel

private theorem box27970_12_gram25_run : box27970_12_gram11_right.bind (run row27970Orientation.signs 2 0x809398b3) = box27970_12_gram25_run0 :=
  box27970_12_gram25_run0_eq

private def box27970_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram25_run0 0 0 1 11 (40139423744986) false).map Grid.toRows)
private def box27970_12_gram25_left : Option (Grid 12) := box27970_12_gram25_leftRows.map Grid.ofRows
private theorem box27970_12_gram25_left_eq : splitChild? row27970Orientation.signs box27970_12_gram25_run0 0 0 1 11 (40139423744986) false = box27970_12_gram25_left := by decide +kernel

private def box27970_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram25_run0 0 0 1 11 (40139423744986) true).map Grid.toRows)
private def box27970_12_gram25_right : Option (Grid 12) := box27970_12_gram25_rightRows.map Grid.ofRows
private theorem box27970_12_gram25_right_eq : splitChild? row27970Orientation.signs box27970_12_gram25_run0 0 0 1 11 (40139423744986) true = box27970_12_gram25_right := by decide +kernel

private def box27970_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram25_left.bind (run row27970Orientation.signs 32 0x1063607263b17681613063b960b961b396836083607276b163b161b063b9607276b170b1b781968161b071b4607276b180b170b1b781b03171b461b4b08364b1b7818031819391b361b363b991b896b4b451))).map Grid.toRows)
private def box27970_12_gram26_run0 : Option (Grid 12) := box27970_12_gram26_run0Rows.map Grid.ofRows
private theorem box27970_12_gram26_run0_eq : (box27970_12_gram25_left.bind (run row27970Orientation.signs 32 0x1063607263b17681613063b960b961b396836083607276b163b161b063b9607276b170b1b781968161b071b4607276b180b170b1b781b03171b461b4b08364b1b7818031819391b361b363b991b896b4b451)) = box27970_12_gram26_run0 := by decide +kernel

private def box27970_12_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram26_run0.bind (run row27970Orientation.signs 9 0x1063607263b17681613063b960b961b39683))).map Grid.toRows)
private def box27970_12_gram26_run32 : Option (Grid 12) := box27970_12_gram26_run32Rows.map Grid.ofRows
private theorem box27970_12_gram26_run32_eq : (box27970_12_gram26_run0.bind (run row27970Orientation.signs 9 0x1063607263b17681613063b960b961b39683)) = box27970_12_gram26_run32 := by decide +kernel

private theorem box27970_12_gram26_run : box27970_12_gram25_left.bind (run row27970Orientation.signs 41 0x1063607263b17681613063b960b961b396836083607276b163b161b063b9607276b170b1b781968161b071b4607276b180b170b1b781b03171b461b4b08364b1b7818031819391b361b363b991b896b4b451) = box27970_12_gram26_run32 :=
  run_from_eq row27970Orientation.signs 32 9 0x1063607263b17681613063b960b961b396836083607276b163b161b063b9607276b170b1b781968161b071b4607276b180b170b1b781b03171b461b4b08364b1b7818031819391b361b363b991b896b4b451 box27970_12_gram26_run0_eq (box27970_12_gram26_run32_eq)

def box27970_12_gram26 : Tree 12 := .close 41 0x1063607263b17681613063b960b961b396836083607276b163b161b063b9607276b170b1b781968161b071b4607276b180b170b1b781b03171b461b4b08364b1b7818031819391b361b363b991b896b4b451
private theorem box27970_12_gram26_checked : box27970_12_gram26.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram25_left = true :=
  Tree.checkToFrom_close_eq box27970_12_gram26_run (by decide +kernel)

private def box27970_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram25_right.bind (run row27970Orientation.signs 4 0x43b884b1b451b031))).map Grid.toRows)
private def box27970_12_gram27_run0 : Option (Grid 12) := box27970_12_gram27_run0Rows.map Grid.ofRows
private theorem box27970_12_gram27_run0_eq : (box27970_12_gram25_right.bind (run row27970Orientation.signs 4 0x43b884b1b451b031)) = box27970_12_gram27_run0 := by decide +kernel

private theorem box27970_12_gram27_run : box27970_12_gram25_right.bind (run row27970Orientation.signs 4 0x43b884b1b451b031) = box27970_12_gram27_run0 :=
  box27970_12_gram27_run0_eq

private def box27970_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram27_run0 0 0 3 11 (-128964504984311) false).map Grid.toRows)
private def box27970_12_gram27_left : Option (Grid 12) := box27970_12_gram27_leftRows.map Grid.ofRows
private theorem box27970_12_gram27_left_eq : splitChild? row27970Orientation.signs box27970_12_gram27_run0 0 0 3 11 (-128964504984311) false = box27970_12_gram27_left := by decide +kernel

private def box27970_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram27_run0 0 0 3 11 (-128964504984311) true).map Grid.toRows)
private def box27970_12_gram27_right : Option (Grid 12) := box27970_12_gram27_rightRows.map Grid.ofRows
private theorem box27970_12_gram27_right_eq : splitChild? row27970Orientation.signs box27970_12_gram27_run0 0 0 3 11 (-128964504984311) true = box27970_12_gram27_right := by decide +kernel

private def box27970_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram27_left.bind (run row27970Orientation.signs 17 0x71b461b3b78163b943b871b49683b08384b18091b78163b963b498b391b381b343b1))).map Grid.toRows)
private def box27970_12_gram28_run0 : Option (Grid 12) := box27970_12_gram28_run0Rows.map Grid.ofRows
private theorem box27970_12_gram28_run0_eq : (box27970_12_gram27_left.bind (run row27970Orientation.signs 17 0x71b461b3b78163b943b871b49683b08384b18091b78163b963b498b391b381b343b1)) = box27970_12_gram28_run0 := by decide +kernel

private theorem box27970_12_gram28_run : box27970_12_gram27_left.bind (run row27970Orientation.signs 17 0x71b461b3b78163b943b871b49683b08384b18091b78163b963b498b391b381b343b1) = box27970_12_gram28_run0 :=
  box27970_12_gram28_run0_eq

private def box27970_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram28_run0 0 0 1 11 (46915054875250) false).map Grid.toRows)
private def box27970_12_gram28_left : Option (Grid 12) := box27970_12_gram28_leftRows.map Grid.ofRows
private theorem box27970_12_gram28_left_eq : splitChild? row27970Orientation.signs box27970_12_gram28_run0 0 0 1 11 (46915054875250) false = box27970_12_gram28_left := by decide +kernel

private def box27970_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram28_run0 0 0 1 11 (46915054875250) true).map Grid.toRows)
private def box27970_12_gram28_right : Option (Grid 12) := box27970_12_gram28_rightRows.map Grid.ofRows
private theorem box27970_12_gram28_right_eq : splitChild? row27970Orientation.signs box27970_12_gram28_run0 0 0 1 11 (46915054875250) true = box27970_12_gram28_right := by decide +kernel

private def box27970_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram28_left.bind (run row27970Orientation.signs 12 0x706276b170b1b78160b971b461b481b3908380b1b451b031))).map Grid.toRows)
private def box27970_12_gram29_run0 : Option (Grid 12) := box27970_12_gram29_run0Rows.map Grid.ofRows
private theorem box27970_12_gram29_run0_eq : (box27970_12_gram28_left.bind (run row27970Orientation.signs 12 0x706276b170b1b78160b971b461b481b3908380b1b451b031)) = box27970_12_gram29_run0 := by decide +kernel

private theorem box27970_12_gram29_run : box27970_12_gram28_left.bind (run row27970Orientation.signs 12 0x706276b170b1b78160b971b461b481b3908380b1b451b031) = box27970_12_gram29_run0 :=
  box27970_12_gram29_run0_eq

def box27970_12_gram29 : Tree 12 := .close 12 0x706276b170b1b78160b971b461b481b3908380b1b451b031
private theorem box27970_12_gram29_checked : box27970_12_gram29.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram28_left = true :=
  Tree.checkToFrom_close_eq box27970_12_gram29_run (by decide +kernel)

private def box27970_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram28_right.bind (run row27970Orientation.signs 22 0x6430631063b960b996839083607276b164b180b170b1b78163b471b461b481b361b343b140b1b781b451b031))).map Grid.toRows)
private def box27970_12_gram30_run0 : Option (Grid 12) := box27970_12_gram30_run0Rows.map Grid.ofRows
private theorem box27970_12_gram30_run0_eq : (box27970_12_gram28_right.bind (run row27970Orientation.signs 22 0x6430631063b960b996839083607276b164b180b170b1b78163b471b461b481b361b343b140b1b781b451b031)) = box27970_12_gram30_run0 := by decide +kernel

private theorem box27970_12_gram30_run : box27970_12_gram28_right.bind (run row27970Orientation.signs 22 0x6430631063b960b996839083607276b164b180b170b1b78163b471b461b481b361b343b140b1b781b451b031) = box27970_12_gram30_run0 :=
  box27970_12_gram30_run0_eq

def box27970_12_gram30 : Tree 12 := .close 22 0x6430631063b960b996839083607276b164b180b170b1b78163b471b461b481b361b343b140b1b781b451b031
private theorem box27970_12_gram30_checked : box27970_12_gram30.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram28_right = true :=
  Tree.checkToFrom_close_eq box27970_12_gram30_run (by decide +kernel)

def box27970_12_gram28 : Tree 12 := .split 17 0x71b461b3b78163b943b871b49683b08384b18091b78163b963b498b391b381b343b1 1 11 (46915054875250) box27970_12_gram29 box27970_12_gram30
private theorem box27970_12_gram28_checked : box27970_12_gram28.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram27_left = true :=
  Tree.checkToFrom_split_eq box27970_12_gram28_run box27970_12_gram28_left_eq box27970_12_gram28_right_eq box27970_12_gram29_checked box27970_12_gram30_checked

private def box27970_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram27_right.bind (run row27970Orientation.signs 28 0x706276b170b160b1b78161b071b461b38193607276b170b1b78163b971b461b491b361b39683b781b03163b991b863b498b381b3b04343b1))).map Grid.toRows)
private def box27970_12_gram31_run0 : Option (Grid 12) := box27970_12_gram31_run0Rows.map Grid.ofRows
private theorem box27970_12_gram31_run0_eq : (box27970_12_gram27_right.bind (run row27970Orientation.signs 28 0x706276b170b160b1b78161b071b461b38193607276b170b1b78163b971b461b491b361b39683b781b03163b991b863b498b381b3b04343b1)) = box27970_12_gram31_run0 := by decide +kernel

private theorem box27970_12_gram31_run : box27970_12_gram27_right.bind (run row27970Orientation.signs 28 0x706276b170b160b1b78161b071b461b38193607276b170b1b78163b971b461b491b361b39683b781b03163b991b863b498b381b3b04343b1) = box27970_12_gram31_run0 :=
  box27970_12_gram31_run0_eq

def box27970_12_gram31 : Tree 12 := .close 28 0x706276b170b160b1b78161b071b461b38193607276b170b1b78163b971b461b491b361b39683b781b03163b991b863b498b381b3b04343b1
private theorem box27970_12_gram31_checked : box27970_12_gram31.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram27_right = true :=
  Tree.checkToFrom_close_eq box27970_12_gram31_run (by decide +kernel)

def box27970_12_gram27 : Tree 12 := .split 4 0x43b884b1b451b031 3 11 (-128964504984311) box27970_12_gram28 box27970_12_gram31
private theorem box27970_12_gram27_checked : box27970_12_gram27.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram25_right = true :=
  Tree.checkToFrom_split_eq box27970_12_gram27_run box27970_12_gram27_left_eq box27970_12_gram27_right_eq box27970_12_gram28_checked box27970_12_gram31_checked

def box27970_12_gram25 : Tree 12 := .split 2 0x809398b3 1 11 (40139423744986) box27970_12_gram26 box27970_12_gram27
private theorem box27970_12_gram25_checked : box27970_12_gram25.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box27970_12_gram25_run box27970_12_gram25_left_eq box27970_12_gram25_right_eq box27970_12_gram26_checked box27970_12_gram27_checked

def box27970_12_gram11 : Tree 12 := .split 0 0x0 3 11 (-140339654262072) box27970_12_gram12 box27970_12_gram25
theorem box27970_12_gram11_checked : box27970_12_gram11.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box27970_12_gram11_run box27970_12_gram11_left_eq box27970_12_gram11_right_eq box27970_12_gram12_checked box27970_12_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
