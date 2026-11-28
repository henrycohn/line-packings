module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box11.Bounds

/-! # Gram checks for row 27970 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27970_11_gram13_run : box27970_11_gram12_left.bind (run row27970Orientation.signs 0 0x0) = box27970_11_gram12_left :=
  run_from_zero row27970Orientation.signs 0 box27970_11_gram12_left

private def box27970_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram12_left 0 0 3 11 (-139699185165479) false).map Grid.toRows)
private def box27970_11_gram13_left : Option (Grid 12) := box27970_11_gram13_leftRows.map Grid.ofRows
private theorem box27970_11_gram13_left_eq : splitChild? row27970Orientation.signs box27970_11_gram12_left 0 0 3 11 (-139699185165479) false = box27970_11_gram13_left := by decide +kernel

private def box27970_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram12_left 0 0 3 11 (-139699185165479) true).map Grid.toRows)
private def box27970_11_gram13_right : Option (Grid 12) := box27970_11_gram13_rightRows.map Grid.ofRows
private theorem box27970_11_gram13_right_eq : splitChild? row27970Orientation.signs box27970_11_gram12_left 0 0 3 11 (-139699185165479) true = box27970_11_gram13_right := by decide +kernel

private def box27970_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram13_left.bind (run row27970Orientation.signs 2 0x809398b3))).map Grid.toRows)
private def box27970_11_gram14_run0 : Option (Grid 12) := box27970_11_gram14_run0Rows.map Grid.ofRows
private theorem box27970_11_gram14_run0_eq : (box27970_11_gram13_left.bind (run row27970Orientation.signs 2 0x809398b3)) = box27970_11_gram14_run0 := by decide +kernel

private theorem box27970_11_gram14_run : box27970_11_gram13_left.bind (run row27970Orientation.signs 2 0x809398b3) = box27970_11_gram14_run0 :=
  box27970_11_gram14_run0_eq

private def box27970_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram14_run0 0 0 1 11 (39353360803448) false).map Grid.toRows)
private def box27970_11_gram14_left : Option (Grid 12) := box27970_11_gram14_leftRows.map Grid.ofRows
private theorem box27970_11_gram14_left_eq : splitChild? row27970Orientation.signs box27970_11_gram14_run0 0 0 1 11 (39353360803448) false = box27970_11_gram14_left := by decide +kernel

private def box27970_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram14_run0 0 0 1 11 (39353360803448) true).map Grid.toRows)
private def box27970_11_gram14_right : Option (Grid 12) := box27970_11_gram14_rightRows.map Grid.ofRows
private theorem box27970_11_gram14_right_eq : splitChild? row27970Orientation.signs box27970_11_gram14_run0 0 0 1 11 (39353360803448) true = box27970_11_gram14_right := by decide +kernel

private def box27970_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram14_left.bind (run row27970Orientation.signs 4 0xb08363b961b4b451))).map Grid.toRows)
private def box27970_11_gram15_run0 : Option (Grid 12) := box27970_11_gram15_run0Rows.map Grid.ofRows
private theorem box27970_11_gram15_run0_eq : (box27970_11_gram14_left.bind (run row27970Orientation.signs 4 0xb08363b961b4b451)) = box27970_11_gram15_run0 := by decide +kernel

private theorem box27970_11_gram15_run : box27970_11_gram14_left.bind (run row27970Orientation.signs 4 0xb08363b961b4b451) = box27970_11_gram15_run0 :=
  box27970_11_gram15_run0_eq

private def box27970_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram15_run0 0 0 3 11 (-151119506641517) false).map Grid.toRows)
private def box27970_11_gram15_left : Option (Grid 12) := box27970_11_gram15_leftRows.map Grid.ofRows
private theorem box27970_11_gram15_left_eq : splitChild? row27970Orientation.signs box27970_11_gram15_run0 0 0 3 11 (-151119506641517) false = box27970_11_gram15_left := by decide +kernel

private def box27970_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram15_run0 0 0 3 11 (-151119506641517) true).map Grid.toRows)
private def box27970_11_gram15_right : Option (Grid 12) := box27970_11_gram15_rightRows.map Grid.ofRows
private theorem box27970_11_gram15_right_eq : splitChild? row27970Orientation.signs box27970_11_gram15_run0 0 0 3 11 (-151119506641517) true = box27970_11_gram15_right := by decide +kernel

private def box27970_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram15_left.bind (run row27970Orientation.signs 9 0x63b99681619898b391b361b3b08380b1b031))).map Grid.toRows)
private def box27970_11_gram16_run0 : Option (Grid 12) := box27970_11_gram16_run0Rows.map Grid.ofRows
private theorem box27970_11_gram16_run0_eq : (box27970_11_gram15_left.bind (run row27970Orientation.signs 9 0x63b99681619898b391b361b3b08380b1b031)) = box27970_11_gram16_run0 := by decide +kernel

private theorem box27970_11_gram16_run : box27970_11_gram15_left.bind (run row27970Orientation.signs 9 0x63b99681619898b391b361b3b08380b1b031) = box27970_11_gram16_run0 :=
  box27970_11_gram16_run0_eq

private def box27970_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram16_run0 0 0 1 11 (32424665604273) false).map Grid.toRows)
private def box27970_11_gram16_left : Option (Grid 12) := box27970_11_gram16_leftRows.map Grid.ofRows
private theorem box27970_11_gram16_left_eq : splitChild? row27970Orientation.signs box27970_11_gram16_run0 0 0 1 11 (32424665604273) false = box27970_11_gram16_left := by decide +kernel

private def box27970_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram16_run0 0 0 1 11 (32424665604273) true).map Grid.toRows)
private def box27970_11_gram16_right : Option (Grid 12) := box27970_11_gram16_rightRows.map Grid.ofRows
private theorem box27970_11_gram16_right_eq : splitChild? row27970Orientation.signs box27970_11_gram16_run0 0 0 1 11 (32424665604273) true = box27970_11_gram16_right := by decide +kernel

private def box27970_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram16_left.bind (run row27970Orientation.signs 20 0x4063607276b164b170b1b78163b943b896a563b471b461b465b361b384b143b140b1b781b451b031))).map Grid.toRows)
private def box27970_11_gram17_run0 : Option (Grid 12) := box27970_11_gram17_run0Rows.map Grid.ofRows
private theorem box27970_11_gram17_run0_eq : (box27970_11_gram16_left.bind (run row27970Orientation.signs 20 0x4063607276b164b170b1b78163b943b896a563b471b461b465b361b384b143b140b1b781b451b031)) = box27970_11_gram17_run0 := by decide +kernel

private theorem box27970_11_gram17_run : box27970_11_gram16_left.bind (run row27970Orientation.signs 20 0x4063607276b164b170b1b78163b943b896a563b471b461b465b361b384b143b140b1b781b451b031) = box27970_11_gram17_run0 :=
  box27970_11_gram17_run0_eq

def box27970_11_gram17 : Tree 12 := .close 20 0x4063607276b164b170b1b78163b943b896a563b471b461b465b361b384b143b140b1b781b451b031
private theorem box27970_11_gram17_checked : box27970_11_gram17.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box27970_11_gram17_run (by decide +kernel)

private def box27970_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram16_right.bind (run row27970Orientation.signs 19 0x10636072706276b170b160b1b78163b996a563b471b461b465b361b353b143b1b781b451b031))).map Grid.toRows)
private def box27970_11_gram18_run0 : Option (Grid 12) := box27970_11_gram18_run0Rows.map Grid.ofRows
private theorem box27970_11_gram18_run0_eq : (box27970_11_gram16_right.bind (run row27970Orientation.signs 19 0x10636072706276b170b160b1b78163b996a563b471b461b465b361b353b143b1b781b451b031)) = box27970_11_gram18_run0 := by decide +kernel

private theorem box27970_11_gram18_run : box27970_11_gram16_right.bind (run row27970Orientation.signs 19 0x10636072706276b170b160b1b78163b996a563b471b461b465b361b353b143b1b781b451b031) = box27970_11_gram18_run0 :=
  box27970_11_gram18_run0_eq

def box27970_11_gram18 : Tree 12 := .close 19 0x10636072706276b170b160b1b78163b996a563b471b461b465b361b353b143b1b781b451b031
private theorem box27970_11_gram18_checked : box27970_11_gram18.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box27970_11_gram18_run (by decide +kernel)

def box27970_11_gram16 : Tree 12 := .split 9 0x63b99681619898b391b361b3b08380b1b031 1 11 (32424665604273) box27970_11_gram17 box27970_11_gram18
private theorem box27970_11_gram16_checked : box27970_11_gram16.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box27970_11_gram16_run box27970_11_gram16_left_eq box27970_11_gram16_right_eq box27970_11_gram17_checked box27970_11_gram18_checked

private def box27970_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram15_right.bind (run row27970Orientation.signs 32 0x613063b960b9607276b1968161b0607276b170b1b78161b071b461b3607276b170b1b78163b971b461b461b3908364b180b1b781968163b971b461b38193b781968163b971b461b491b364b1b781968191b0619898b391b381b361b3b031))).map Grid.toRows)
private def box27970_11_gram19_run0 : Option (Grid 12) := box27970_11_gram19_run0Rows.map Grid.ofRows
private theorem box27970_11_gram19_run0_eq : (box27970_11_gram15_right.bind (run row27970Orientation.signs 32 0x613063b960b9607276b1968161b0607276b170b1b78161b071b461b3607276b170b1b78163b971b461b461b3908364b180b1b781968163b971b461b38193b781968163b971b461b491b364b1b781968191b0619898b391b381b361b3b031)) = box27970_11_gram19_run0 := by decide +kernel

private def box27970_11_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram19_run0.bind (run row27970Orientation.signs 15 0x613063b960b9607276b1968161b0607276b170b1b78161b071b461b36072))).map Grid.toRows)
private def box27970_11_gram19_run32 : Option (Grid 12) := box27970_11_gram19_run32Rows.map Grid.ofRows
private theorem box27970_11_gram19_run32_eq : (box27970_11_gram19_run0.bind (run row27970Orientation.signs 15 0x613063b960b9607276b1968161b0607276b170b1b78161b071b461b36072)) = box27970_11_gram19_run32 := by decide +kernel

private theorem box27970_11_gram19_run : box27970_11_gram15_right.bind (run row27970Orientation.signs 47 0x613063b960b9607276b1968161b0607276b170b1b78161b071b461b3607276b170b1b78163b971b461b461b3908364b180b1b781968163b971b461b38193b781968163b971b461b491b364b1b781968191b0619898b391b381b361b3b031) = box27970_11_gram19_run32 :=
  run_from_eq row27970Orientation.signs 32 15 0x613063b960b9607276b1968161b0607276b170b1b78161b071b461b3607276b170b1b78163b971b461b461b3908364b180b1b781968163b971b461b38193b781968163b971b461b491b364b1b781968191b0619898b391b381b361b3b031 box27970_11_gram19_run0_eq (box27970_11_gram19_run32_eq)

def box27970_11_gram19 : Tree 12 := .close 47 0x613063b960b9607276b1968161b0607276b170b1b78161b071b461b3607276b170b1b78163b971b461b461b3908364b180b1b781968163b971b461b38193b781968163b971b461b491b364b1b781968191b0619898b391b381b361b3b031
private theorem box27970_11_gram19_checked : box27970_11_gram19.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box27970_11_gram19_run (by decide +kernel)

def box27970_11_gram15 : Tree 12 := .split 4 0xb08363b961b4b451 3 11 (-151119506641517) box27970_11_gram16 box27970_11_gram19
private theorem box27970_11_gram15_checked : box27970_11_gram15.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box27970_11_gram15_run box27970_11_gram15_left_eq box27970_11_gram15_right_eq box27970_11_gram16_checked box27970_11_gram19_checked

private def box27970_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram14_right.bind (run row27970Orientation.signs 23 0x63b996b471b461b4b08380b140b1b78194b071b4b08380b1b78175b471b4b0838091b78171b491b3b781b451b031))).map Grid.toRows)
private def box27970_11_gram20_run0 : Option (Grid 12) := box27970_11_gram20_run0Rows.map Grid.ofRows
private theorem box27970_11_gram20_run0_eq : (box27970_11_gram14_right.bind (run row27970Orientation.signs 23 0x63b996b471b461b4b08380b140b1b78194b071b4b08380b1b78175b471b4b0838091b78171b491b3b781b451b031)) = box27970_11_gram20_run0 := by decide +kernel

private theorem box27970_11_gram20_run : box27970_11_gram14_right.bind (run row27970Orientation.signs 23 0x63b996b471b461b4b08380b140b1b78194b071b4b08380b1b78175b471b4b0838091b78171b491b3b781b451b031) = box27970_11_gram20_run0 :=
  box27970_11_gram20_run0_eq

private def box27970_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram20_run0 0 0 3 11 (-151119506641517) false).map Grid.toRows)
private def box27970_11_gram20_left : Option (Grid 12) := box27970_11_gram20_leftRows.map Grid.ofRows
private theorem box27970_11_gram20_left_eq : splitChild? row27970Orientation.signs box27970_11_gram20_run0 0 0 3 11 (-151119506641517) false = box27970_11_gram20_left := by decide +kernel

private def box27970_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram20_run0 0 0 3 11 (-151119506641517) true).map Grid.toRows)
private def box27970_11_gram20_right : Option (Grid 12) := box27970_11_gram20_rightRows.map Grid.ofRows
private theorem box27970_11_gram20_right_eq : splitChild? row27970Orientation.signs box27970_11_gram20_run0 0 0 3 11 (-151119506641517) true = box27970_11_gram20_right := by decide +kernel

private def box27970_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram20_left.bind (run row27970Orientation.signs 32 0x312021b632a661b3a2533210a3b963b921b6ba7461b3527396b1a791b7819781b2613250213063b973b852b675b471b461b497a4a19496b365b361b3ba93819396839183527364b150b1b78194b03250a740524063b997b873b863b471b470b498b352b391b381b361b39683b083a05363b153b143b180b150b1b781b031))).map Grid.toRows)
private def box27970_11_gram21_run0 : Option (Grid 12) := box27970_11_gram21_run0Rows.map Grid.ofRows
private theorem box27970_11_gram21_run0_eq : (box27970_11_gram20_left.bind (run row27970Orientation.signs 32 0x312021b632a661b3a2533210a3b963b921b6ba7461b3527396b1a791b7819781b2613250213063b973b852b675b471b461b497a4a19496b365b361b3ba93819396839183527364b150b1b78194b03250a740524063b997b873b863b471b470b498b352b391b381b361b39683b083a05363b153b143b180b150b1b781b031)) = box27970_11_gram21_run0 := by decide +kernel

private def box27970_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram21_run0.bind (run row27970Orientation.signs 31 0x312021b632a661b3a2533210a3b963b921b6ba7461b3527396b1a791b7819781b2613250213063b973b852b675b471b461b497a4a19496b365b361b3ba93))).map Grid.toRows)
private def box27970_11_gram21_run32 : Option (Grid 12) := box27970_11_gram21_run32Rows.map Grid.ofRows
private theorem box27970_11_gram21_run32_eq : (box27970_11_gram21_run0.bind (run row27970Orientation.signs 31 0x312021b632a661b3a2533210a3b963b921b6ba7461b3527396b1a791b7819781b2613250213063b973b852b675b471b461b497a4a19496b365b361b3ba93)) = box27970_11_gram21_run32 := by decide +kernel

private theorem box27970_11_gram21_run : box27970_11_gram20_left.bind (run row27970Orientation.signs 63 0x312021b632a661b3a2533210a3b963b921b6ba7461b3527396b1a791b7819781b2613250213063b973b852b675b471b461b497a4a19496b365b361b3ba93819396839183527364b150b1b78194b03250a740524063b997b873b863b471b470b498b352b391b381b361b39683b083a05363b153b143b180b150b1b781b031) = box27970_11_gram21_run32 :=
  run_from_eq row27970Orientation.signs 32 31 0x312021b632a661b3a2533210a3b963b921b6ba7461b3527396b1a791b7819781b2613250213063b973b852b675b471b461b497a4a19496b365b361b3ba93819396839183527364b150b1b78194b03250a740524063b997b873b863b471b470b498b352b391b381b361b39683b083a05363b153b143b180b150b1b781b031 box27970_11_gram21_run0_eq (box27970_11_gram21_run32_eq)

def box27970_11_gram21 : Tree 12 := .close 63 0x312021b632a661b3a2533210a3b963b921b6ba7461b3527396b1a791b7819781b2613250213063b973b852b675b471b461b497a4a19496b365b361b3ba93819396839183527364b150b1b78194b03250a740524063b997b873b863b471b470b498b352b391b381b361b39683b083a05363b153b143b180b150b1b781b031
private theorem box27970_11_gram21_checked : box27970_11_gram21.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box27970_11_gram21_run (by decide +kernel)

private def box27970_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram20_right.bind (run row27970Orientation.signs 17 0xa3b973b871b4ba63b78163b961b38193968363b963b471b498b391b3b08343b1b781))).map Grid.toRows)
private def box27970_11_gram22_run0 : Option (Grid 12) := box27970_11_gram22_run0Rows.map Grid.ofRows
private theorem box27970_11_gram22_run0_eq : (box27970_11_gram20_right.bind (run row27970Orientation.signs 17 0xa3b973b871b4ba63b78163b961b38193968363b963b471b498b391b3b08343b1b781)) = box27970_11_gram22_run0 := by decide +kernel

private theorem box27970_11_gram22_run : box27970_11_gram20_right.bind (run row27970Orientation.signs 17 0xa3b973b871b4ba63b78163b961b38193968363b963b471b498b391b3b08343b1b781) = box27970_11_gram22_run0 :=
  box27970_11_gram22_run0_eq

private def box27970_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram22_run0 0 0 1 11 (46282056002623) false).map Grid.toRows)
private def box27970_11_gram22_left : Option (Grid 12) := box27970_11_gram22_leftRows.map Grid.ofRows
private theorem box27970_11_gram22_left_eq : splitChild? row27970Orientation.signs box27970_11_gram22_run0 0 0 1 11 (46282056002623) false = box27970_11_gram22_left := by decide +kernel

private def box27970_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram22_run0 0 0 1 11 (46282056002623) true).map Grid.toRows)
private def box27970_11_gram22_right : Option (Grid 12) := box27970_11_gram22_rightRows.map Grid.ofRows
private theorem box27970_11_gram22_right_eq : splitChild? row27970Orientation.signs box27970_11_gram22_run0 0 0 1 11 (46282056002623) true = box27970_11_gram22_right := by decide +kernel

private def box27970_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram22_left.bind (run row27970Orientation.signs 32 0x40a9a0b690b6ba74ba939683b08390838063a7536072706276b175b170b1b781534194b0a3b960b943b863b471b461b49083ba6384b164b143b180b140b1b781b451b031))).map Grid.toRows)
private def box27970_11_gram23_run0 : Option (Grid 12) := box27970_11_gram23_run0Rows.map Grid.ofRows
private theorem box27970_11_gram23_run0_eq : (box27970_11_gram22_left.bind (run row27970Orientation.signs 32 0x40a9a0b690b6ba74ba939683b08390838063a7536072706276b175b170b1b781534194b0a3b960b943b863b471b461b49083ba6384b164b143b180b140b1b781b451b031)) = box27970_11_gram23_run0 := by decide +kernel

private def box27970_11_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram23_run0.bind (run row27970Orientation.signs 2 0x40a9a0b6))).map Grid.toRows)
private def box27970_11_gram23_run32 : Option (Grid 12) := box27970_11_gram23_run32Rows.map Grid.ofRows
private theorem box27970_11_gram23_run32_eq : (box27970_11_gram23_run0.bind (run row27970Orientation.signs 2 0x40a9a0b6)) = box27970_11_gram23_run32 := by decide +kernel

private theorem box27970_11_gram23_run : box27970_11_gram22_left.bind (run row27970Orientation.signs 34 0x40a9a0b690b6ba74ba939683b08390838063a7536072706276b175b170b1b781534194b0a3b960b943b863b471b461b49083ba6384b164b143b180b140b1b781b451b031) = box27970_11_gram23_run32 :=
  run_from_eq row27970Orientation.signs 32 2 0x40a9a0b690b6ba74ba939683b08390838063a7536072706276b175b170b1b781534194b0a3b960b943b863b471b461b49083ba6384b164b143b180b140b1b781b451b031 box27970_11_gram23_run0_eq (box27970_11_gram23_run32_eq)

def box27970_11_gram23 : Tree 12 := .close 34 0x40a9a0b690b6ba74ba939683b08390838063a7536072706276b175b170b1b781534194b0a3b960b943b863b471b461b49083ba6384b164b143b180b140b1b781b451b031
private theorem box27970_11_gram23_checked : box27970_11_gram23.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box27970_11_gram23_run (by decide +kernel)

private def box27970_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram22_right.bind (run row27970Orientation.signs 32 0x312032b92197b2a692a671b497a4ba74ba93a763a263a253763297813250a3b963b952b697a4ba7496b365b396835273b781534194b03250a74073b843b852b675b463b471b470b465b391b35273a05376b175b184b153b143b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_11_gram24_run0 : Option (Grid 12) := box27970_11_gram24_run0Rows.map Grid.ofRows
private theorem box27970_11_gram24_run0_eq : (box27970_11_gram22_right.bind (run row27970Orientation.signs 32 0x312032b92197b2a692a671b497a4ba74ba93a763a263a253763297813250a3b963b952b697a4ba7496b365b396835273b781534194b03250a74073b843b852b675b463b471b470b465b391b35273a05376b175b184b153b143b150b140b1b781b451b031)) = box27970_11_gram24_run0 := by decide +kernel

private def box27970_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram24_run0.bind (run row27970Orientation.signs 18 0x312032b92197b2a692a671b497a4ba74ba93a763a263a253763297813250a3b963b952b6))).map Grid.toRows)
private def box27970_11_gram24_run32 : Option (Grid 12) := box27970_11_gram24_run32Rows.map Grid.ofRows
private theorem box27970_11_gram24_run32_eq : (box27970_11_gram24_run0.bind (run row27970Orientation.signs 18 0x312032b92197b2a692a671b497a4ba74ba93a763a263a253763297813250a3b963b952b6)) = box27970_11_gram24_run32 := by decide +kernel

private theorem box27970_11_gram24_run : box27970_11_gram22_right.bind (run row27970Orientation.signs 50 0x312032b92197b2a692a671b497a4ba74ba93a763a263a253763297813250a3b963b952b697a4ba7496b365b396835273b781534194b03250a74073b843b852b675b463b471b470b465b391b35273a05376b175b184b153b143b150b140b1b781b451b031) = box27970_11_gram24_run32 :=
  run_from_eq row27970Orientation.signs 32 18 0x312032b92197b2a692a671b497a4ba74ba93a763a263a253763297813250a3b963b952b697a4ba7496b365b396835273b781534194b03250a74073b843b852b675b463b471b470b465b391b35273a05376b175b184b153b143b150b140b1b781b451b031 box27970_11_gram24_run0_eq (box27970_11_gram24_run32_eq)

def box27970_11_gram24 : Tree 12 := .close 50 0x312032b92197b2a692a671b497a4ba74ba93a763a263a253763297813250a3b963b952b697a4ba7496b365b396835273b781534194b03250a74073b843b852b675b463b471b470b465b391b35273a05376b175b184b153b143b150b140b1b781b451b031
private theorem box27970_11_gram24_checked : box27970_11_gram24.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box27970_11_gram24_run (by decide +kernel)

def box27970_11_gram22 : Tree 12 := .split 17 0xa3b973b871b4ba63b78163b961b38193968363b963b471b498b391b3b08343b1b781 1 11 (46282056002623) box27970_11_gram23 box27970_11_gram24
private theorem box27970_11_gram22_checked : box27970_11_gram22.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box27970_11_gram22_run box27970_11_gram22_left_eq box27970_11_gram22_right_eq box27970_11_gram23_checked box27970_11_gram24_checked

def box27970_11_gram20 : Tree 12 := .split 23 0x63b996b471b461b4b08380b140b1b78194b071b4b08380b1b78175b471b4b0838091b78171b491b3b781b451b031 3 11 (-151119506641517) box27970_11_gram21 box27970_11_gram22
private theorem box27970_11_gram20_checked : box27970_11_gram20.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box27970_11_gram20_run box27970_11_gram20_left_eq box27970_11_gram20_right_eq box27970_11_gram21_checked box27970_11_gram22_checked

def box27970_11_gram14 : Tree 12 := .split 2 0x809398b3 1 11 (39353360803448) box27970_11_gram15 box27970_11_gram20
private theorem box27970_11_gram14_checked : box27970_11_gram14.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box27970_11_gram14_run box27970_11_gram14_left_eq box27970_11_gram14_right_eq box27970_11_gram15_checked box27970_11_gram20_checked

private def box27970_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram13_right.bind (run row27970Orientation.signs 3 0xb083809398b3))).map Grid.toRows)
private def box27970_11_gram25_run0 : Option (Grid 12) := box27970_11_gram25_run0Rows.map Grid.ofRows
private theorem box27970_11_gram25_run0_eq : (box27970_11_gram13_right.bind (run row27970Orientation.signs 3 0xb083809398b3)) = box27970_11_gram25_run0 := by decide +kernel

private theorem box27970_11_gram25_run : box27970_11_gram13_right.bind (run row27970Orientation.signs 3 0xb083809398b3) = box27970_11_gram25_run0 :=
  box27970_11_gram25_run0_eq

private def box27970_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram25_run0 0 0 1 11 (39353360803448) false).map Grid.toRows)
private def box27970_11_gram25_left : Option (Grid 12) := box27970_11_gram25_leftRows.map Grid.ofRows
private theorem box27970_11_gram25_left_eq : splitChild? row27970Orientation.signs box27970_11_gram25_run0 0 0 1 11 (39353360803448) false = box27970_11_gram25_left := by decide +kernel

private def box27970_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram25_run0 0 0 1 11 (39353360803448) true).map Grid.toRows)
private def box27970_11_gram25_right : Option (Grid 12) := box27970_11_gram25_rightRows.map Grid.ofRows
private theorem box27970_11_gram25_right_eq : splitChild? row27970Orientation.signs box27970_11_gram25_run0 0 0 1 11 (39353360803448) true = box27970_11_gram25_right := by decide +kernel

private def box27970_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram25_left.bind (run row27970Orientation.signs 32 0x31606130631063b960b961b39683607263b1768161b063b9607276b170b1b781968161b071b4607276b170b1b78171b461b48193b78171b491b361b3b78163b991b896b481b3b451b031))).map Grid.toRows)
private def box27970_11_gram26_run0 : Option (Grid 12) := box27970_11_gram26_run0Rows.map Grid.ofRows
private theorem box27970_11_gram26_run0_eq : (box27970_11_gram25_left.bind (run row27970Orientation.signs 32 0x31606130631063b960b961b39683607263b1768161b063b9607276b170b1b781968161b071b4607276b170b1b78171b461b48193b78171b491b361b3b78163b991b896b481b3b451b031)) = box27970_11_gram26_run0 := by decide +kernel

private def box27970_11_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram26_run0.bind (run row27970Orientation.signs 5 0x31606130631063b960b9))).map Grid.toRows)
private def box27970_11_gram26_run32 : Option (Grid 12) := box27970_11_gram26_run32Rows.map Grid.ofRows
private theorem box27970_11_gram26_run32_eq : (box27970_11_gram26_run0.bind (run row27970Orientation.signs 5 0x31606130631063b960b9)) = box27970_11_gram26_run32 := by decide +kernel

private theorem box27970_11_gram26_run : box27970_11_gram25_left.bind (run row27970Orientation.signs 37 0x31606130631063b960b961b39683607263b1768161b063b9607276b170b1b781968161b071b4607276b170b1b78171b461b48193b78171b491b361b3b78163b991b896b481b3b451b031) = box27970_11_gram26_run32 :=
  run_from_eq row27970Orientation.signs 32 5 0x31606130631063b960b961b39683607263b1768161b063b9607276b170b1b781968161b071b4607276b170b1b78171b461b48193b78171b491b361b3b78163b991b896b481b3b451b031 box27970_11_gram26_run0_eq (box27970_11_gram26_run32_eq)

def box27970_11_gram26 : Tree 12 := .close 37 0x31606130631063b960b961b39683607263b1768161b063b9607276b170b1b781968161b071b4607276b170b1b78171b461b48193b78171b491b361b3b78163b991b896b481b3b451b031
private theorem box27970_11_gram26_checked : box27970_11_gram26.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box27970_11_gram26_run (by decide +kernel)

private def box27970_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram25_right.bind (run row27970Orientation.signs 3 0x63b943b8b451))).map Grid.toRows)
private def box27970_11_gram27_run0 : Option (Grid 12) := box27970_11_gram27_run0Rows.map Grid.ofRows
private theorem box27970_11_gram27_run0_eq : (box27970_11_gram25_right.bind (run row27970Orientation.signs 3 0x63b943b8b451)) = box27970_11_gram27_run0 := by decide +kernel

private theorem box27970_11_gram27_run : box27970_11_gram25_right.bind (run row27970Orientation.signs 3 0x63b943b8b451) = box27970_11_gram27_run0 :=
  box27970_11_gram27_run0_eq

private def box27970_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram27_run0 0 0 3 11 (-128278863689441) false).map Grid.toRows)
private def box27970_11_gram27_left : Option (Grid 12) := box27970_11_gram27_leftRows.map Grid.ofRows
private theorem box27970_11_gram27_left_eq : splitChild? row27970Orientation.signs box27970_11_gram27_run0 0 0 3 11 (-128278863689441) false = box27970_11_gram27_left := by decide +kernel

private def box27970_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram27_run0 0 0 3 11 (-128278863689441) true).map Grid.toRows)
private def box27970_11_gram27_right : Option (Grid 12) := box27970_11_gram27_rightRows.map Grid.ofRows
private theorem box27970_11_gram27_right_eq : splitChild? row27970Orientation.signs box27970_11_gram27_run0 0 0 3 11 (-128278863689441) true = box27970_11_gram27_right := by decide +kernel

private def box27970_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram27_left.bind (run row27970Orientation.signs 32 0x4063607276b170b1b78161b0634060b971b49083607276b164b180b170b1b78171b461b3819343b140b1b781b03163b943b871b461b491b39683b08384b164b18091b78191b8619863b498b391b381b361b343b1))).map Grid.toRows)
private def box27970_11_gram28_run0 : Option (Grid 12) := box27970_11_gram28_run0Rows.map Grid.ofRows
private theorem box27970_11_gram28_run0_eq : (box27970_11_gram27_left.bind (run row27970Orientation.signs 32 0x4063607276b170b1b78161b0634060b971b49083607276b164b180b170b1b78171b461b3819343b140b1b781b03163b943b871b461b491b39683b08384b164b18091b78191b8619863b498b391b381b361b343b1)) = box27970_11_gram28_run0 := by decide +kernel

private def box27970_11_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram28_run0.bind (run row27970Orientation.signs 10 0x4063607276b170b1b78161b0634060b971b49083))).map Grid.toRows)
private def box27970_11_gram28_run32 : Option (Grid 12) := box27970_11_gram28_run32Rows.map Grid.ofRows
private theorem box27970_11_gram28_run32_eq : (box27970_11_gram28_run0.bind (run row27970Orientation.signs 10 0x4063607276b170b1b78161b0634060b971b49083)) = box27970_11_gram28_run32 := by decide +kernel

private theorem box27970_11_gram28_run : box27970_11_gram27_left.bind (run row27970Orientation.signs 42 0x4063607276b170b1b78161b0634060b971b49083607276b164b180b170b1b78171b461b3819343b140b1b781b03163b943b871b461b491b39683b08384b164b18091b78191b8619863b498b391b381b361b343b1) = box27970_11_gram28_run32 :=
  run_from_eq row27970Orientation.signs 32 10 0x4063607276b170b1b78161b0634060b971b49083607276b164b180b170b1b78171b461b3819343b140b1b781b03163b943b871b461b491b39683b08384b164b18091b78191b8619863b498b391b381b361b343b1 box27970_11_gram28_run0_eq (box27970_11_gram28_run32_eq)

def box27970_11_gram28 : Tree 12 := .close 42 0x4063607276b170b1b78161b0634060b971b49083607276b164b180b170b1b78171b461b3819343b140b1b781b03163b943b871b461b491b39683b08384b164b18091b78191b8619863b498b391b381b361b343b1
private theorem box27970_11_gram28_checked : box27970_11_gram28.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box27970_11_gram28_run (by decide +kernel)

private def box27970_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram27_right.bind (run row27970Orientation.signs 25 0x706276b1b781603161b08193607276b170b1b78171b461b491b361b3b781b03163b991b896b463b498b394b381b3b04343b1))).map Grid.toRows)
private def box27970_11_gram29_run0 : Option (Grid 12) := box27970_11_gram29_run0Rows.map Grid.ofRows
private theorem box27970_11_gram29_run0_eq : (box27970_11_gram27_right.bind (run row27970Orientation.signs 25 0x706276b1b781603161b08193607276b170b1b78171b461b491b361b3b781b03163b991b896b463b498b394b381b3b04343b1)) = box27970_11_gram29_run0 := by decide +kernel

private theorem box27970_11_gram29_run : box27970_11_gram27_right.bind (run row27970Orientation.signs 25 0x706276b1b781603161b08193607276b170b1b78171b461b491b361b3b781b03163b991b896b463b498b394b381b3b04343b1) = box27970_11_gram29_run0 :=
  box27970_11_gram29_run0_eq

def box27970_11_gram29 : Tree 12 := .close 25 0x706276b1b781603161b08193607276b170b1b78171b461b491b361b3b781b03163b991b896b463b498b394b381b3b04343b1
private theorem box27970_11_gram29_checked : box27970_11_gram29.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box27970_11_gram29_run (by decide +kernel)

def box27970_11_gram27 : Tree 12 := .split 3 0x63b943b8b451 3 11 (-128278863689441) box27970_11_gram28 box27970_11_gram29
private theorem box27970_11_gram27_checked : box27970_11_gram27.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram25_right = true :=
  Tree.checkToFrom_split_eq box27970_11_gram27_run box27970_11_gram27_left_eq box27970_11_gram27_right_eq box27970_11_gram28_checked box27970_11_gram29_checked

def box27970_11_gram25 : Tree 12 := .split 3 0xb083809398b3 1 11 (39353360803448) box27970_11_gram26 box27970_11_gram27
private theorem box27970_11_gram25_checked : box27970_11_gram25.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box27970_11_gram25_run box27970_11_gram25_left_eq box27970_11_gram25_right_eq box27970_11_gram26_checked box27970_11_gram27_checked

def box27970_11_gram13 : Tree 12 := .split 0 0x0 3 11 (-139699185165479) box27970_11_gram14 box27970_11_gram25
theorem box27970_11_gram13_checked : box27970_11_gram13.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box27970_11_gram13_run box27970_11_gram13_left_eq box27970_11_gram13_right_eq box27970_11_gram14_checked box27970_11_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
