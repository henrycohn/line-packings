module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box13.Bounds

/-! # Gram checks for row 27970 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27970_13_gram11_run : box27970_13_gram10_left.bind (run row27970Orientation.signs 0 0x0) = box27970_13_gram10_left :=
  run_from_zero row27970Orientation.signs 0 box27970_13_gram10_left

private def box27970_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram10_left 0 0 3 11 (-140980850685607) false).map Grid.toRows)
private def box27970_13_gram11_left : Option (Grid 12) := box27970_13_gram11_leftRows.map Grid.ofRows
private theorem box27970_13_gram11_left_eq : splitChild? row27970Orientation.signs box27970_13_gram10_left 0 0 3 11 (-140980850685607) false = box27970_13_gram11_left := by decide +kernel

private def box27970_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram10_left 0 0 3 11 (-140980850685607) true).map Grid.toRows)
private def box27970_13_gram11_right : Option (Grid 12) := box27970_13_gram11_rightRows.map Grid.ofRows
private theorem box27970_13_gram11_right_eq : splitChild? row27970Orientation.signs box27970_13_gram10_left 0 0 3 11 (-140980850685607) true = box27970_13_gram11_right := by decide +kernel

private def box27970_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram11_left.bind (run row27970Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27970_13_gram12_run0 : Option (Grid 12) := box27970_13_gram12_run0Rows.map Grid.ofRows
private theorem box27970_13_gram12_run0_eq : (box27970_13_gram11_left.bind (run row27970Orientation.signs 1 0x98b3)) = box27970_13_gram12_run0 := by decide +kernel

private theorem box27970_13_gram12_run : box27970_13_gram11_left.bind (run row27970Orientation.signs 1 0x98b3) = box27970_13_gram12_run0 :=
  box27970_13_gram12_run0_eq

private def box27970_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram12_run0 0 0 1 11 (40926324778229) false).map Grid.toRows)
private def box27970_13_gram12_left : Option (Grid 12) := box27970_13_gram12_leftRows.map Grid.ofRows
private theorem box27970_13_gram12_left_eq : splitChild? row27970Orientation.signs box27970_13_gram12_run0 0 0 1 11 (40926324778229) false = box27970_13_gram12_left := by decide +kernel

private def box27970_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram12_run0 0 0 1 11 (40926324778229) true).map Grid.toRows)
private def box27970_13_gram12_right : Option (Grid 12) := box27970_13_gram12_rightRows.map Grid.ofRows
private theorem box27970_13_gram12_right_eq : splitChild? row27970Orientation.signs box27970_13_gram12_run0 0 0 1 11 (40926324778229) true = box27970_13_gram12_right := by decide +kernel

private theorem box27970_13_gram13_run : box27970_13_gram12_left.bind (run row27970Orientation.signs 0 0x0) = box27970_13_gram12_left :=
  run_from_zero row27970Orientation.signs 0 box27970_13_gram12_left

private def box27970_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram12_left 0 0 3 11 (-152310706543935) false).map Grid.toRows)
private def box27970_13_gram13_left : Option (Grid 12) := box27970_13_gram13_leftRows.map Grid.ofRows
private theorem box27970_13_gram13_left_eq : splitChild? row27970Orientation.signs box27970_13_gram12_left 0 0 3 11 (-152310706543935) false = box27970_13_gram13_left := by decide +kernel

private def box27970_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram12_left 0 0 3 11 (-152310706543935) true).map Grid.toRows)
private def box27970_13_gram13_right : Option (Grid 12) := box27970_13_gram13_rightRows.map Grid.ofRows
private theorem box27970_13_gram13_right_eq : splitChild? row27970Orientation.signs box27970_13_gram12_left 0 0 3 11 (-152310706543935) true = box27970_13_gram13_right := by decide +kernel

private def box27970_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram13_left.bind (run row27970Orientation.signs 14 0x63b996a565b363b996a565b363b996a565b3b083809163b998b391b3))).map Grid.toRows)
private def box27970_13_gram14_run0 : Option (Grid 12) := box27970_13_gram14_run0Rows.map Grid.ofRows
private theorem box27970_13_gram14_run0_eq : (box27970_13_gram13_left.bind (run row27970Orientation.signs 14 0x63b996a565b363b996a565b363b996a565b3b083809163b998b391b3)) = box27970_13_gram14_run0 := by decide +kernel

private theorem box27970_13_gram14_run : box27970_13_gram13_left.bind (run row27970Orientation.signs 14 0x63b996a565b363b996a565b363b996a565b3b083809163b998b391b3) = box27970_13_gram14_run0 :=
  box27970_13_gram14_run0_eq

private def box27970_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram14_run0 0 0 1 11 (34304308440278) false).map Grid.toRows)
private def box27970_13_gram14_left : Option (Grid 12) := box27970_13_gram14_leftRows.map Grid.ofRows
private theorem box27970_13_gram14_left_eq : splitChild? row27970Orientation.signs box27970_13_gram14_run0 0 0 1 11 (34304308440278) false = box27970_13_gram14_left := by decide +kernel

private def box27970_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram14_run0 0 0 1 11 (34304308440278) true).map Grid.toRows)
private def box27970_13_gram14_right : Option (Grid 12) := box27970_13_gram14_rightRows.map Grid.ofRows
private theorem box27970_13_gram14_right_eq : splitChild? row27970Orientation.signs box27970_13_gram14_run0 0 0 1 11 (34304308440278) true = box27970_13_gram14_right := by decide +kernel

private def box27970_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram14_left.bind (run row27970Orientation.signs 23 0x1063607276b170b1b7816130631071b4b0836083607286b176b163b170b1b78171b461b461b380b1b781b451b031))).map Grid.toRows)
private def box27970_13_gram15_run0 : Option (Grid 12) := box27970_13_gram15_run0Rows.map Grid.ofRows
private theorem box27970_13_gram15_run0_eq : (box27970_13_gram14_left.bind (run row27970Orientation.signs 23 0x1063607276b170b1b7816130631071b4b0836083607286b176b163b170b1b78171b461b461b380b1b781b451b031)) = box27970_13_gram15_run0 := by decide +kernel

private theorem box27970_13_gram15_run : box27970_13_gram14_left.bind (run row27970Orientation.signs 23 0x1063607276b170b1b7816130631071b4b0836083607286b176b163b170b1b78171b461b461b380b1b781b451b031) = box27970_13_gram15_run0 :=
  box27970_13_gram15_run0_eq

def box27970_13_gram15 : Tree 12 := .close 23 0x1063607276b170b1b7816130631071b4b0836083607286b176b163b170b1b78171b461b461b380b1b781b451b031
private theorem box27970_13_gram15_checked : box27970_13_gram15.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box27970_13_gram15_run (by decide +kernel)

private def box27970_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram14_right.bind (run row27970Orientation.signs 14 0x1063607276b170b1b781603163b471b461b461b343b1b781b451b031))).map Grid.toRows)
private def box27970_13_gram16_run0 : Option (Grid 12) := box27970_13_gram16_run0Rows.map Grid.ofRows
private theorem box27970_13_gram16_run0_eq : (box27970_13_gram14_right.bind (run row27970Orientation.signs 14 0x1063607276b170b1b781603163b471b461b461b343b1b781b451b031)) = box27970_13_gram16_run0 := by decide +kernel

private theorem box27970_13_gram16_run : box27970_13_gram14_right.bind (run row27970Orientation.signs 14 0x1063607276b170b1b781603163b471b461b461b343b1b781b451b031) = box27970_13_gram16_run0 :=
  box27970_13_gram16_run0_eq

def box27970_13_gram16 : Tree 12 := .close 14 0x1063607276b170b1b781603163b471b461b461b343b1b781b451b031
private theorem box27970_13_gram16_checked : box27970_13_gram16.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box27970_13_gram16_run (by decide +kernel)

def box27970_13_gram14 : Tree 12 := .split 14 0x63b996a565b363b996a565b363b996a565b3b083809163b998b391b3 1 11 (34304308440278) box27970_13_gram15 box27970_13_gram16
private theorem box27970_13_gram14_checked : box27970_13_gram14.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box27970_13_gram14_run box27970_13_gram14_left_eq box27970_13_gram14_right_eq box27970_13_gram15_checked box27970_13_gram16_checked

private def box27970_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram13_right.bind (run row27970Orientation.signs 23 0x63b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b9b083809191b381b3))).map Grid.toRows)
private def box27970_13_gram17_run0 : Option (Grid 12) := box27970_13_gram17_run0Rows.map Grid.ofRows
private theorem box27970_13_gram17_run0_eq : (box27970_13_gram13_right.bind (run row27970Orientation.signs 23 0x63b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b9b083809191b381b3)) = box27970_13_gram17_run0 := by decide +kernel

private theorem box27970_13_gram17_run : box27970_13_gram13_right.bind (run row27970Orientation.signs 23 0x63b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b9b083809191b381b3) = box27970_13_gram17_run0 :=
  box27970_13_gram17_run0_eq

private def box27970_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram17_run0 0 0 1 11 (34304308440278) false).map Grid.toRows)
private def box27970_13_gram17_left : Option (Grid 12) := box27970_13_gram17_leftRows.map Grid.ofRows
private theorem box27970_13_gram17_left_eq : splitChild? row27970Orientation.signs box27970_13_gram17_run0 0 0 1 11 (34304308440278) false = box27970_13_gram17_left := by decide +kernel

private def box27970_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram17_run0 0 0 1 11 (34304308440278) true).map Grid.toRows)
private def box27970_13_gram17_right : Option (Grid 12) := box27970_13_gram17_rightRows.map Grid.ofRows
private theorem box27970_13_gram17_right_eq : splitChild? row27970Orientation.signs box27970_13_gram17_run0 0 0 1 11 (34304308440278) true = box27970_13_gram17_right := by decide +kernel

private def box27970_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram17_left.bind (run row27970Orientation.signs 16 0x4063607276b164b163b170b1b78143b071b461b481b361b340b1b781b451b031))).map Grid.toRows)
private def box27970_13_gram18_run0 : Option (Grid 12) := box27970_13_gram18_run0Rows.map Grid.ofRows
private theorem box27970_13_gram18_run0_eq : (box27970_13_gram17_left.bind (run row27970Orientation.signs 16 0x4063607276b164b163b170b1b78143b071b461b481b361b340b1b781b451b031)) = box27970_13_gram18_run0 := by decide +kernel

private theorem box27970_13_gram18_run : box27970_13_gram17_left.bind (run row27970Orientation.signs 16 0x4063607276b164b163b170b1b78143b071b461b481b361b340b1b781b451b031) = box27970_13_gram18_run0 :=
  box27970_13_gram18_run0_eq

def box27970_13_gram18 : Tree 12 := .close 16 0x4063607276b164b163b170b1b78143b071b461b481b361b340b1b781b451b031
private theorem box27970_13_gram18_checked : box27970_13_gram18.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box27970_13_gram18_run (by decide +kernel)

private def box27970_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram17_right.bind (run row27970Orientation.signs 23 0x6043607276b164b143b170b1b78163b943b896a563b471b461b465b381b361b384b153b143b140b1b781b451b031))).map Grid.toRows)
private def box27970_13_gram19_run0 : Option (Grid 12) := box27970_13_gram19_run0Rows.map Grid.ofRows
private theorem box27970_13_gram19_run0_eq : (box27970_13_gram17_right.bind (run row27970Orientation.signs 23 0x6043607276b164b143b170b1b78163b943b896a563b471b461b465b381b361b384b153b143b140b1b781b451b031)) = box27970_13_gram19_run0 := by decide +kernel

private theorem box27970_13_gram19_run : box27970_13_gram17_right.bind (run row27970Orientation.signs 23 0x6043607276b164b143b170b1b78163b943b896a563b471b461b465b381b361b384b153b143b140b1b781b451b031) = box27970_13_gram19_run0 :=
  box27970_13_gram19_run0_eq

def box27970_13_gram19 : Tree 12 := .close 23 0x6043607276b164b143b170b1b78163b943b896a563b471b461b465b381b361b384b153b143b140b1b781b451b031
private theorem box27970_13_gram19_checked : box27970_13_gram19.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box27970_13_gram19_run (by decide +kernel)

def box27970_13_gram17 : Tree 12 := .split 23 0x63b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b996a565b363b9b083809191b381b3 1 11 (34304308440278) box27970_13_gram18 box27970_13_gram19
private theorem box27970_13_gram17_checked : box27970_13_gram17.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box27970_13_gram17_run box27970_13_gram17_left_eq box27970_13_gram17_right_eq box27970_13_gram18_checked box27970_13_gram19_checked

def box27970_13_gram13 : Tree 12 := .split 0 0x0 3 11 (-152310706543935) box27970_13_gram14 box27970_13_gram17
private theorem box27970_13_gram13_checked : box27970_13_gram13.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram12_left = true :=
  Tree.checkToFrom_split_eq box27970_13_gram13_run box27970_13_gram13_left_eq box27970_13_gram13_right_eq box27970_13_gram14_checked box27970_13_gram17_checked

private def box27970_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram12_right.bind (run row27970Orientation.signs 12 0x80b163b9b08380b1b0838091968161b491b361b3b451b031))).map Grid.toRows)
private def box27970_13_gram20_run0 : Option (Grid 12) := box27970_13_gram20_run0Rows.map Grid.ofRows
private theorem box27970_13_gram20_run0_eq : (box27970_13_gram12_right.bind (run row27970Orientation.signs 12 0x80b163b9b08380b1b0838091968161b491b361b3b451b031)) = box27970_13_gram20_run0 := by decide +kernel

private theorem box27970_13_gram20_run : box27970_13_gram12_right.bind (run row27970Orientation.signs 12 0x80b163b9b08380b1b0838091968161b491b361b3b451b031) = box27970_13_gram20_run0 :=
  box27970_13_gram20_run0_eq

private def box27970_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram20_run0 0 0 3 11 (-152310706543935) false).map Grid.toRows)
private def box27970_13_gram20_left : Option (Grid 12) := box27970_13_gram20_leftRows.map Grid.ofRows
private theorem box27970_13_gram20_left_eq : splitChild? row27970Orientation.signs box27970_13_gram20_run0 0 0 3 11 (-152310706543935) false = box27970_13_gram20_left := by decide +kernel

private def box27970_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram20_run0 0 0 3 11 (-152310706543935) true).map Grid.toRows)
private def box27970_13_gram20_right : Option (Grid 12) := box27970_13_gram20_rightRows.map Grid.ofRows
private theorem box27970_13_gram20_right_eq : splitChild? row27970Orientation.signs box27970_13_gram20_run0 0 0 3 11 (-152310706543935) true = box27970_13_gram20_right := by decide +kernel

private def box27970_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram20_left.bind (run row27970Orientation.signs 31 0x90a4a053a062a2b1ba91b26194b02130321060b9a1b621b661b3ba939183908350b140b1b26163b9a39598b391b361b380b39683b08360b263b153b1b031))).map Grid.toRows)
private def box27970_13_gram21_run0 : Option (Grid 12) := box27970_13_gram21_run0Rows.map Grid.ofRows
private theorem box27970_13_gram21_run0_eq : (box27970_13_gram20_left.bind (run row27970Orientation.signs 31 0x90a4a053a062a2b1ba91b26194b02130321060b9a1b621b661b3ba939183908350b140b1b26163b9a39598b391b361b380b39683b08360b263b153b1b031)) = box27970_13_gram21_run0 := by decide +kernel

private theorem box27970_13_gram21_run : box27970_13_gram20_left.bind (run row27970Orientation.signs 31 0x90a4a053a062a2b1ba91b26194b02130321060b9a1b621b661b3ba939183908350b140b1b26163b9a39598b391b361b380b39683b08360b263b153b1b031) = box27970_13_gram21_run0 :=
  box27970_13_gram21_run0_eq

def box27970_13_gram21 : Tree 12 := .close 31 0x90a4a053a062a2b1ba91b26194b02130321060b9a1b621b661b3ba939183908350b140b1b26163b9a39598b391b361b380b39683b08360b263b153b1b031
private theorem box27970_13_gram21_checked : box27970_13_gram21.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box27970_13_gram21_run (by decide +kernel)

private def box27970_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram20_right.bind (run row27970Orientation.signs 16 0xa3b9ba63a3b9ba63a3b961b3ba6363b981939683b08363b498b380b3b08343b1))).map Grid.toRows)
private def box27970_13_gram22_run0 : Option (Grid 12) := box27970_13_gram22_run0Rows.map Grid.ofRows
private theorem box27970_13_gram22_run0_eq : (box27970_13_gram20_right.bind (run row27970Orientation.signs 16 0xa3b9ba63a3b9ba63a3b961b3ba6363b981939683b08363b498b380b3b08343b1)) = box27970_13_gram22_run0 := by decide +kernel

private theorem box27970_13_gram22_run : box27970_13_gram20_right.bind (run row27970Orientation.signs 16 0xa3b9ba63a3b9ba63a3b961b3ba6363b981939683b08363b498b380b3b08343b1) = box27970_13_gram22_run0 :=
  box27970_13_gram22_run0_eq

private def box27970_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram22_run0 0 0 1 11 (47548341116179) false).map Grid.toRows)
private def box27970_13_gram22_left : Option (Grid 12) := box27970_13_gram22_leftRows.map Grid.ofRows
private theorem box27970_13_gram22_left_eq : splitChild? row27970Orientation.signs box27970_13_gram22_run0 0 0 1 11 (47548341116179) false = box27970_13_gram22_left := by decide +kernel

private def box27970_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram22_run0 0 0 1 11 (47548341116179) true).map Grid.toRows)
private def box27970_13_gram22_right : Option (Grid 12) := box27970_13_gram22_rightRows.map Grid.ofRows
private theorem box27970_13_gram22_right_eq : splitChild? row27970Orientation.signs box27970_13_gram22_run0 0 0 1 11 (47548341116179) true = box27970_13_gram22_right := by decide +kernel

private def box27970_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram22_left.bind (run row27970Orientation.signs 32 0x76307620732032a670b4a2536072706276b1b7813250a3b971b470b4ba7460835273a75386b175b1b78153413250524073b843b852b675b463b471b461b465b384b164b143b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_13_gram23_run0 : Option (Grid 12) := box27970_13_gram23_run0Rows.map Grid.ofRows
private theorem box27970_13_gram23_run0_eq : (box27970_13_gram22_left.bind (run row27970Orientation.signs 32 0x76307620732032a670b4a2536072706276b1b7813250a3b971b470b4ba7460835273a75386b175b1b78153413250524073b843b852b675b463b471b461b465b384b164b143b150b140b1b781b451b031)) = box27970_13_gram23_run0 := by decide +kernel

private def box27970_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram23_run0.bind (run row27970Orientation.signs 8 0x76307620732032a670b4a25360727062))).map Grid.toRows)
private def box27970_13_gram23_run32 : Option (Grid 12) := box27970_13_gram23_run32Rows.map Grid.ofRows
private theorem box27970_13_gram23_run32_eq : (box27970_13_gram23_run0.bind (run row27970Orientation.signs 8 0x76307620732032a670b4a25360727062)) = box27970_13_gram23_run32 := by decide +kernel

private theorem box27970_13_gram23_run : box27970_13_gram22_left.bind (run row27970Orientation.signs 40 0x76307620732032a670b4a2536072706276b1b7813250a3b971b470b4ba7460835273a75386b175b1b78153413250524073b843b852b675b463b471b461b465b384b164b143b150b140b1b781b451b031) = box27970_13_gram23_run32 :=
  run_from_eq row27970Orientation.signs 32 8 0x76307620732032a670b4a2536072706276b1b7813250a3b971b470b4ba7460835273a75386b175b1b78153413250524073b843b852b675b463b471b461b465b384b164b143b150b140b1b781b451b031 box27970_13_gram23_run0_eq (box27970_13_gram23_run32_eq)

def box27970_13_gram23 : Tree 12 := .close 40 0x76307620732032a670b4a2536072706276b1b7813250a3b971b470b4ba7460835273a75386b175b1b78153413250524073b843b852b675b463b471b461b465b384b164b143b150b140b1b781b451b031
private theorem box27970_13_gram23_checked : box27970_13_gram23.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box27970_13_gram23_run (by decide +kernel)

private def box27970_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram22_right.bind (run row27970Orientation.signs 27 0x40a990a49083a053a062a2b1b26194b02130321060b921b6a1b461b4a1b361b380b3ba93908360b264b180b150b140b1b261b451b031))).map Grid.toRows)
private def box27970_13_gram24_run0 : Option (Grid 12) := box27970_13_gram24_run0Rows.map Grid.ofRows
private theorem box27970_13_gram24_run0_eq : (box27970_13_gram22_right.bind (run row27970Orientation.signs 27 0x40a990a49083a053a062a2b1b26194b02130321060b921b6a1b461b4a1b361b380b3ba93908360b264b180b150b140b1b261b451b031)) = box27970_13_gram24_run0 := by decide +kernel

private theorem box27970_13_gram24_run : box27970_13_gram22_right.bind (run row27970Orientation.signs 27 0x40a990a49083a053a062a2b1b26194b02130321060b921b6a1b461b4a1b361b380b3ba93908360b264b180b150b140b1b261b451b031) = box27970_13_gram24_run0 :=
  box27970_13_gram24_run0_eq

def box27970_13_gram24 : Tree 12 := .close 27 0x40a990a49083a053a062a2b1b26194b02130321060b921b6a1b461b4a1b361b380b3ba93908360b264b180b150b140b1b261b451b031
private theorem box27970_13_gram24_checked : box27970_13_gram24.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box27970_13_gram24_run (by decide +kernel)

def box27970_13_gram22 : Tree 12 := .split 16 0xa3b9ba63a3b9ba63a3b961b3ba6363b981939683b08363b498b380b3b08343b1 1 11 (47548341116179) box27970_13_gram23 box27970_13_gram24
private theorem box27970_13_gram22_checked : box27970_13_gram22.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box27970_13_gram22_run box27970_13_gram22_left_eq box27970_13_gram22_right_eq box27970_13_gram23_checked box27970_13_gram24_checked

def box27970_13_gram20 : Tree 12 := .split 12 0x80b163b9b08380b1b0838091968161b491b361b3b451b031 3 11 (-152310706543935) box27970_13_gram21 box27970_13_gram22
private theorem box27970_13_gram20_checked : box27970_13_gram20.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box27970_13_gram20_run box27970_13_gram20_left_eq box27970_13_gram20_right_eq box27970_13_gram21_checked box27970_13_gram22_checked

def box27970_13_gram12 : Tree 12 := .split 1 0x98b3 1 11 (40926324778229) box27970_13_gram13 box27970_13_gram20
private theorem box27970_13_gram12_checked : box27970_13_gram12.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box27970_13_gram12_run box27970_13_gram12_left_eq box27970_13_gram12_right_eq box27970_13_gram13_checked box27970_13_gram20_checked

private def box27970_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram11_right.bind (run row27970Orientation.signs 2 0x809398b3))).map Grid.toRows)
private def box27970_13_gram25_run0 : Option (Grid 12) := box27970_13_gram25_run0Rows.map Grid.ofRows
private theorem box27970_13_gram25_run0_eq : (box27970_13_gram11_right.bind (run row27970Orientation.signs 2 0x809398b3)) = box27970_13_gram25_run0 := by decide +kernel

private theorem box27970_13_gram25_run : box27970_13_gram11_right.bind (run row27970Orientation.signs 2 0x809398b3) = box27970_13_gram25_run0 :=
  box27970_13_gram25_run0_eq

private def box27970_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram25_run0 0 0 1 11 (40926324778229) false).map Grid.toRows)
private def box27970_13_gram25_left : Option (Grid 12) := box27970_13_gram25_leftRows.map Grid.ofRows
private theorem box27970_13_gram25_left_eq : splitChild? row27970Orientation.signs box27970_13_gram25_run0 0 0 1 11 (40926324778229) false = box27970_13_gram25_left := by decide +kernel

private def box27970_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram25_run0 0 0 1 11 (40926324778229) true).map Grid.toRows)
private def box27970_13_gram25_right : Option (Grid 12) := box27970_13_gram25_rightRows.map Grid.ofRows
private theorem box27970_13_gram25_right_eq : splitChild? row27970Orientation.signs box27970_13_gram25_run0 0 0 1 11 (40926324778229) true = box27970_13_gram25_right := by decide +kernel

private def box27970_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram25_left.bind (run row27970Orientation.signs 20 0x71b4b78171b4b78171b4b78171b461b4b083b7818031819364b191b361b363b991b896b481b3b451))).map Grid.toRows)
private def box27970_13_gram26_run0 : Option (Grid 12) := box27970_13_gram26_run0Rows.map Grid.ofRows
private theorem box27970_13_gram26_run0_eq : (box27970_13_gram25_left.bind (run row27970Orientation.signs 20 0x71b4b78171b4b78171b4b78171b461b4b083b7818031819364b191b361b363b991b896b481b3b451)) = box27970_13_gram26_run0 := by decide +kernel

private theorem box27970_13_gram26_run : box27970_13_gram25_left.bind (run row27970Orientation.signs 20 0x71b4b78171b4b78171b4b78171b461b4b083b7818031819364b191b361b363b991b896b481b3b451) = box27970_13_gram26_run0 :=
  box27970_13_gram26_run0_eq

private def box27970_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram26_run0 0 0 3 11 (-129650994827279) false).map Grid.toRows)
private def box27970_13_gram26_left : Option (Grid 12) := box27970_13_gram26_leftRows.map Grid.ofRows
private theorem box27970_13_gram26_left_eq : splitChild? row27970Orientation.signs box27970_13_gram26_run0 0 0 3 11 (-129650994827279) false = box27970_13_gram26_left := by decide +kernel

private def box27970_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram26_run0 0 0 3 11 (-129650994827279) true).map Grid.toRows)
private def box27970_13_gram26_right : Option (Grid 12) := box27970_13_gram26_rightRows.map Grid.ofRows
private theorem box27970_13_gram26_right_eq : splitChild? row27970Orientation.signs box27970_13_gram26_run0 0 0 3 11 (-129650994827279) true = box27970_13_gram26_right := by decide +kernel

private def box27970_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram26_left.bind (run row27970Orientation.signs 24 0x706276b170b1b781603161b0631063b960b961988193607276b19681903161b0619898b391b3607276b170b1b781b031))).map Grid.toRows)
private def box27970_13_gram27_run0 : Option (Grid 12) := box27970_13_gram27_run0Rows.map Grid.ofRows
private theorem box27970_13_gram27_run0_eq : (box27970_13_gram26_left.bind (run row27970Orientation.signs 24 0x706276b170b1b781603161b0631063b960b961988193607276b19681903161b0619898b391b3607276b170b1b781b031)) = box27970_13_gram27_run0 := by decide +kernel

private theorem box27970_13_gram27_run : box27970_13_gram26_left.bind (run row27970Orientation.signs 24 0x706276b170b1b781603161b0631063b960b961988193607276b19681903161b0619898b391b3607276b170b1b781b031) = box27970_13_gram27_run0 :=
  box27970_13_gram27_run0_eq

def box27970_13_gram27 : Tree 12 := .close 24 0x706276b170b1b781603161b0631063b960b961988193607276b19681903161b0619898b391b3607276b170b1b781b031
private theorem box27970_13_gram27_checked : box27970_13_gram27.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box27970_13_gram27_run (by decide +kernel)

private def box27970_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram26_right.bind (run row27970Orientation.signs 25 0x1063607276b163b170b1b78161b063b971b461b38193607276b1b781968161b063b998b391b381b361b3607276b170b1b031))).map Grid.toRows)
private def box27970_13_gram28_run0 : Option (Grid 12) := box27970_13_gram28_run0Rows.map Grid.ofRows
private theorem box27970_13_gram28_run0_eq : (box27970_13_gram26_right.bind (run row27970Orientation.signs 25 0x1063607276b163b170b1b78161b063b971b461b38193607276b1b781968161b063b998b391b381b361b3607276b170b1b031)) = box27970_13_gram28_run0 := by decide +kernel

private theorem box27970_13_gram28_run : box27970_13_gram26_right.bind (run row27970Orientation.signs 25 0x1063607276b163b170b1b78161b063b971b461b38193607276b1b781968161b063b998b391b381b361b3607276b170b1b031) = box27970_13_gram28_run0 :=
  box27970_13_gram28_run0_eq

def box27970_13_gram28 : Tree 12 := .close 25 0x1063607276b163b170b1b78161b063b971b461b38193607276b1b781968161b063b998b391b381b361b3607276b170b1b031
private theorem box27970_13_gram28_checked : box27970_13_gram28.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box27970_13_gram28_run (by decide +kernel)

def box27970_13_gram26 : Tree 12 := .split 20 0x71b4b78171b4b78171b4b78171b461b4b083b7818031819364b191b361b363b991b896b481b3b451 3 11 (-129650994827279) box27970_13_gram27 box27970_13_gram28
private theorem box27970_13_gram26_checked : box27970_13_gram26.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram25_left = true :=
  Tree.checkToFrom_split_eq box27970_13_gram26_run box27970_13_gram26_left_eq box27970_13_gram26_right_eq box27970_13_gram27_checked box27970_13_gram28_checked

private def box27970_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram25_right.bind (run row27970Orientation.signs 4 0x43b884b1b451b031))).map Grid.toRows)
private def box27970_13_gram29_run0 : Option (Grid 12) := box27970_13_gram29_run0Rows.map Grid.ofRows
private theorem box27970_13_gram29_run0_eq : (box27970_13_gram25_right.bind (run row27970Orientation.signs 4 0x43b884b1b451b031)) = box27970_13_gram29_run0 := by decide +kernel

private theorem box27970_13_gram29_run : box27970_13_gram25_right.bind (run row27970Orientation.signs 4 0x43b884b1b451b031) = box27970_13_gram29_run0 :=
  box27970_13_gram29_run0_eq

private def box27970_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram29_run0 0 0 3 11 (-129650994827279) false).map Grid.toRows)
private def box27970_13_gram29_left : Option (Grid 12) := box27970_13_gram29_leftRows.map Grid.ofRows
private theorem box27970_13_gram29_left_eq : splitChild? row27970Orientation.signs box27970_13_gram29_run0 0 0 3 11 (-129650994827279) false = box27970_13_gram29_left := by decide +kernel

private def box27970_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram29_run0 0 0 3 11 (-129650994827279) true).map Grid.toRows)
private def box27970_13_gram29_right : Option (Grid 12) := box27970_13_gram29_rightRows.map Grid.ofRows
private theorem box27970_13_gram29_right_eq : splitChild? row27970Orientation.signs box27970_13_gram29_run0 0 0 3 11 (-129650994827279) true = box27970_13_gram29_right := by decide +kernel

private def box27970_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram29_left.bind (run row27970Orientation.signs 20 0x71b4b78171b4b78171b4b78163b943b871b461b39683b0838091b78163b963b498b391b381b343b1))).map Grid.toRows)
private def box27970_13_gram30_run0 : Option (Grid 12) := box27970_13_gram30_run0Rows.map Grid.ofRows
private theorem box27970_13_gram30_run0_eq : (box27970_13_gram29_left.bind (run row27970Orientation.signs 20 0x71b4b78171b4b78171b4b78163b943b871b461b39683b0838091b78163b963b498b391b381b343b1)) = box27970_13_gram30_run0 := by decide +kernel

private theorem box27970_13_gram30_run : box27970_13_gram29_left.bind (run row27970Orientation.signs 20 0x71b4b78171b4b78171b4b78163b943b871b461b39683b0838091b78163b963b498b391b381b343b1) = box27970_13_gram30_run0 :=
  box27970_13_gram30_run0_eq

private def box27970_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram30_run0 0 0 1 11 (47548341116179) false).map Grid.toRows)
private def box27970_13_gram30_left : Option (Grid 12) := box27970_13_gram30_leftRows.map Grid.ofRows
private theorem box27970_13_gram30_left_eq : splitChild? row27970Orientation.signs box27970_13_gram30_run0 0 0 1 11 (47548341116179) false = box27970_13_gram30_left := by decide +kernel

private def box27970_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram30_run0 0 0 1 11 (47548341116179) true).map Grid.toRows)
private def box27970_13_gram30_right : Option (Grid 12) := box27970_13_gram30_rightRows.map Grid.ofRows
private theorem box27970_13_gram30_right_eq : splitChild? row27970Orientation.signs box27970_13_gram30_run0 0 0 1 11 (47548341116179) true = box27970_13_gram30_right := by decide +kernel

private def box27970_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram30_left.bind (run row27970Orientation.signs 14 0x4063607276b164b170b1b78171b461b481b343b140b1b781b451b031))).map Grid.toRows)
private def box27970_13_gram31_run0 : Option (Grid 12) := box27970_13_gram31_run0Rows.map Grid.ofRows
private theorem box27970_13_gram31_run0_eq : (box27970_13_gram30_left.bind (run row27970Orientation.signs 14 0x4063607276b164b170b1b78171b461b481b343b140b1b781b451b031)) = box27970_13_gram31_run0 := by decide +kernel

private theorem box27970_13_gram31_run : box27970_13_gram30_left.bind (run row27970Orientation.signs 14 0x4063607276b164b170b1b78171b461b481b343b140b1b781b451b031) = box27970_13_gram31_run0 :=
  box27970_13_gram31_run0_eq

def box27970_13_gram31 : Tree 12 := .close 14 0x4063607276b164b170b1b78171b461b481b343b140b1b781b451b031
private theorem box27970_13_gram31_checked : box27970_13_gram31.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram30_left = true :=
  Tree.checkToFrom_close_eq box27970_13_gram31_run (by decide +kernel)

private def box27970_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram30_right.bind (run row27970Orientation.signs 32 0x706276b1b78161b060b971b470b461b381939083607276b1b78163b971b461b480b470b491b3968384b164b1b78191b063b471b481b361b3908343b180b140b1b781b451b031))).map Grid.toRows)
private def box27970_13_gram32_run0 : Option (Grid 12) := box27970_13_gram32_run0Rows.map Grid.ofRows
private theorem box27970_13_gram32_run0_eq : (box27970_13_gram30_right.bind (run row27970Orientation.signs 32 0x706276b1b78161b060b971b470b461b381939083607276b1b78163b971b461b480b470b491b3968384b164b1b78191b063b471b481b361b3908343b180b140b1b781b451b031)) = box27970_13_gram32_run0 := by decide +kernel

private def box27970_13_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram32_run0.bind (run row27970Orientation.signs 3 0x706276b1b781))).map Grid.toRows)
private def box27970_13_gram32_run32 : Option (Grid 12) := box27970_13_gram32_run32Rows.map Grid.ofRows
private theorem box27970_13_gram32_run32_eq : (box27970_13_gram32_run0.bind (run row27970Orientation.signs 3 0x706276b1b781)) = box27970_13_gram32_run32 := by decide +kernel

private theorem box27970_13_gram32_run : box27970_13_gram30_right.bind (run row27970Orientation.signs 35 0x706276b1b78161b060b971b470b461b381939083607276b1b78163b971b461b480b470b491b3968384b164b1b78191b063b471b481b361b3908343b180b140b1b781b451b031) = box27970_13_gram32_run32 :=
  run_from_eq row27970Orientation.signs 32 3 0x706276b1b78161b060b971b470b461b381939083607276b1b78163b971b461b480b470b491b3968384b164b1b78191b063b471b481b361b3908343b180b140b1b781b451b031 box27970_13_gram32_run0_eq (box27970_13_gram32_run32_eq)

def box27970_13_gram32 : Tree 12 := .close 35 0x706276b1b78161b060b971b470b461b381939083607276b1b78163b971b461b480b470b491b3968384b164b1b78191b063b471b481b361b3908343b180b140b1b781b451b031
private theorem box27970_13_gram32_checked : box27970_13_gram32.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box27970_13_gram32_run (by decide +kernel)

def box27970_13_gram30 : Tree 12 := .split 20 0x71b4b78171b4b78171b4b78163b943b871b461b39683b0838091b78163b963b498b391b381b343b1 1 11 (47548341116179) box27970_13_gram31 box27970_13_gram32
private theorem box27970_13_gram30_checked : box27970_13_gram30.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram29_left = true :=
  Tree.checkToFrom_split_eq box27970_13_gram30_run box27970_13_gram30_left_eq box27970_13_gram30_right_eq box27970_13_gram31_checked box27970_13_gram32_checked

private def box27970_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram29_right.bind (run row27970Orientation.signs 32 0x614064306130631063b9607276b170b160b1b781968161b071b48193607276b170b160b1b78171b461b464b391b361b340b1b781b03163b991b896b498b394b381b3b04343b1))).map Grid.toRows)
private def box27970_13_gram33_run0 : Option (Grid 12) := box27970_13_gram33_run0Rows.map Grid.ofRows
private theorem box27970_13_gram33_run0_eq : (box27970_13_gram29_right.bind (run row27970Orientation.signs 32 0x614064306130631063b9607276b170b160b1b781968161b071b48193607276b170b160b1b78171b461b464b391b361b340b1b781b03163b991b896b498b394b381b3b04343b1)) = box27970_13_gram33_run0 := by decide +kernel

private def box27970_13_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram33_run0.bind (run row27970Orientation.signs 3 0x614064306130))).map Grid.toRows)
private def box27970_13_gram33_run32 : Option (Grid 12) := box27970_13_gram33_run32Rows.map Grid.ofRows
private theorem box27970_13_gram33_run32_eq : (box27970_13_gram33_run0.bind (run row27970Orientation.signs 3 0x614064306130)) = box27970_13_gram33_run32 := by decide +kernel

private theorem box27970_13_gram33_run : box27970_13_gram29_right.bind (run row27970Orientation.signs 35 0x614064306130631063b9607276b170b160b1b781968161b071b48193607276b170b160b1b78171b461b464b391b361b340b1b781b03163b991b896b498b394b381b3b04343b1) = box27970_13_gram33_run32 :=
  run_from_eq row27970Orientation.signs 32 3 0x614064306130631063b9607276b170b160b1b781968161b071b48193607276b170b160b1b78171b461b464b391b361b340b1b781b03163b991b896b498b394b381b3b04343b1 box27970_13_gram33_run0_eq (box27970_13_gram33_run32_eq)

def box27970_13_gram33 : Tree 12 := .close 35 0x614064306130631063b9607276b170b160b1b781968161b071b48193607276b170b160b1b78171b461b464b391b361b340b1b781b03163b991b896b498b394b381b3b04343b1
private theorem box27970_13_gram33_checked : box27970_13_gram33.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box27970_13_gram33_run (by decide +kernel)

def box27970_13_gram29 : Tree 12 := .split 4 0x43b884b1b451b031 3 11 (-129650994827279) box27970_13_gram30 box27970_13_gram33
private theorem box27970_13_gram29_checked : box27970_13_gram29.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram25_right = true :=
  Tree.checkToFrom_split_eq box27970_13_gram29_run box27970_13_gram29_left_eq box27970_13_gram29_right_eq box27970_13_gram30_checked box27970_13_gram33_checked

def box27970_13_gram25 : Tree 12 := .split 2 0x809398b3 1 11 (40926324778229) box27970_13_gram26 box27970_13_gram29
private theorem box27970_13_gram25_checked : box27970_13_gram25.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box27970_13_gram25_run box27970_13_gram25_left_eq box27970_13_gram25_right_eq box27970_13_gram26_checked box27970_13_gram29_checked

def box27970_13_gram11 : Tree 12 := .split 0 0x0 3 11 (-140980850685607) box27970_13_gram12 box27970_13_gram25
theorem box27970_13_gram11_checked : box27970_13_gram11.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box27970_13_gram11_run box27970_13_gram11_left_eq box27970_13_gram11_right_eq box27970_13_gram12_checked box27970_13_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
