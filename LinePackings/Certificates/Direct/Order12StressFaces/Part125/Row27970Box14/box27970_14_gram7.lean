module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box14.Bounds

/-! # Gram checks for row 27970 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27970_14_gram7_run : box27970_14_gram6_left.bind (run row27970Orientation.signs 0 0x0) = box27970_14_gram6_left :=
  run_from_zero row27970Orientation.signs 0 box27970_14_gram6_left

private def box27970_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram6_left 0 0 3 11 (-141622774436083) false).map Grid.toRows)
private def box27970_14_gram7_left : Option (Grid 12) := box27970_14_gram7_leftRows.map Grid.ofRows
private theorem box27970_14_gram7_left_eq : splitChild? row27970Orientation.signs box27970_14_gram6_left 0 0 3 11 (-141622774436083) false = box27970_14_gram7_left := by decide +kernel

private def box27970_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram6_left 0 0 3 11 (-141622774436083) true).map Grid.toRows)
private def box27970_14_gram7_right : Option (Grid 12) := box27970_14_gram7_rightRows.map Grid.ofRows
private theorem box27970_14_gram7_right_eq : splitChild? row27970Orientation.signs box27970_14_gram6_left 0 0 3 11 (-141622774436083) true = box27970_14_gram7_right := by decide +kernel

private def box27970_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram7_left.bind (run row27970Orientation.signs 2 0x809398b3))).map Grid.toRows)
private def box27970_14_gram8_run0 : Option (Grid 12) := box27970_14_gram8_run0Rows.map Grid.ofRows
private theorem box27970_14_gram8_run0_eq : (box27970_14_gram7_left.bind (run row27970Orientation.signs 2 0x809398b3)) = box27970_14_gram8_run0 := by decide +kernel

private theorem box27970_14_gram8_run : box27970_14_gram7_left.bind (run row27970Orientation.signs 2 0x809398b3) = box27970_14_gram8_run0 :=
  box27970_14_gram8_run0_eq

private def box27970_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram8_run0 0 0 1 11 (41714063093940) false).map Grid.toRows)
private def box27970_14_gram8_left : Option (Grid 12) := box27970_14_gram8_leftRows.map Grid.ofRows
private theorem box27970_14_gram8_left_eq : splitChild? row27970Orientation.signs box27970_14_gram8_run0 0 0 1 11 (41714063093940) false = box27970_14_gram8_left := by decide +kernel

private def box27970_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram8_run0 0 0 1 11 (41714063093940) true).map Grid.toRows)
private def box27970_14_gram8_right : Option (Grid 12) := box27970_14_gram8_rightRows.map Grid.ofRows
private theorem box27970_14_gram8_right_eq : splitChild? row27970Orientation.signs box27970_14_gram8_run0 0 0 1 11 (41714063093940) true = box27970_14_gram8_right := by decide +kernel

private def box27970_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram8_left.bind (run row27970Orientation.signs 2 0x63b9b451))).map Grid.toRows)
private def box27970_14_gram9_run0 : Option (Grid 12) := box27970_14_gram9_run0Rows.map Grid.ofRows
private theorem box27970_14_gram9_run0_eq : (box27970_14_gram8_left.bind (run row27970Orientation.signs 2 0x63b9b451)) = box27970_14_gram9_run0 := by decide +kernel

private theorem box27970_14_gram9_run : box27970_14_gram8_left.bind (run row27970Orientation.signs 2 0x63b9b451) = box27970_14_gram9_run0 :=
  box27970_14_gram9_run0_eq

private def box27970_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram9_run0 0 0 3 11 (-152907215653820) false).map Grid.toRows)
private def box27970_14_gram9_left : Option (Grid 12) := box27970_14_gram9_leftRows.map Grid.ofRows
private theorem box27970_14_gram9_left_eq : splitChild? row27970Orientation.signs box27970_14_gram9_run0 0 0 3 11 (-152907215653820) false = box27970_14_gram9_left := by decide +kernel

private def box27970_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram9_run0 0 0 3 11 (-152907215653820) true).map Grid.toRows)
private def box27970_14_gram9_right : Option (Grid 12) := box27970_14_gram9_rightRows.map Grid.ofRows
private theorem box27970_14_gram9_right_eq : splitChild? row27970Orientation.signs box27970_14_gram9_run0 0 0 3 11 (-152907215653820) true = box27970_14_gram9_right := by decide +kernel

private def box27970_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram9_left.bind (run row27970Orientation.signs 32 0xa3b963b9b26196ba61b461b3ba63ba53a3b963b964b196baba63ba53a3b963b961b3ba6396baa3b963b9ba63ba5396baa3b9ba63ba53a3b973b8ba63ba53b78163b996a565b381939183b08380b163b980b996a5a39561b498b365b391b3b08353b1b031))).map Grid.toRows)
private def box27970_14_gram10_run0 : Option (Grid 12) := box27970_14_gram10_run0Rows.map Grid.ofRows
private theorem box27970_14_gram10_run0_eq : (box27970_14_gram9_left.bind (run row27970Orientation.signs 32 0xa3b963b9b26196ba61b461b3ba63ba53a3b963b964b196baba63ba53a3b963b961b3ba6396baa3b963b9ba63ba5396baa3b9ba63ba53a3b973b8ba63ba53b78163b996a565b381939183b08380b163b980b996a5a39561b498b365b391b3b08353b1b031)) = box27970_14_gram10_run0 := by decide +kernel

private def box27970_14_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram10_run0.bind (run row27970Orientation.signs 18 0xa3b963b9b26196ba61b461b3ba63ba53a3b963b964b196baba63ba53a3b963b961b3ba63))).map Grid.toRows)
private def box27970_14_gram10_run32 : Option (Grid 12) := box27970_14_gram10_run32Rows.map Grid.ofRows
private theorem box27970_14_gram10_run32_eq : (box27970_14_gram10_run0.bind (run row27970Orientation.signs 18 0xa3b963b9b26196ba61b461b3ba63ba53a3b963b964b196baba63ba53a3b963b961b3ba63)) = box27970_14_gram10_run32 := by decide +kernel

private theorem box27970_14_gram10_run : box27970_14_gram9_left.bind (run row27970Orientation.signs 50 0xa3b963b9b26196ba61b461b3ba63ba53a3b963b964b196baba63ba53a3b963b961b3ba6396baa3b963b9ba63ba5396baa3b9ba63ba53a3b973b8ba63ba53b78163b996a565b381939183b08380b163b980b996a5a39561b498b365b391b3b08353b1b031) = box27970_14_gram10_run32 :=
  run_from_eq row27970Orientation.signs 32 18 0xa3b963b9b26196ba61b461b3ba63ba53a3b963b964b196baba63ba53a3b963b961b3ba6396baa3b963b9ba63ba5396baa3b9ba63ba53a3b973b8ba63ba53b78163b996a565b381939183b08380b163b980b996a5a39561b498b365b391b3b08353b1b031 box27970_14_gram10_run0_eq (box27970_14_gram10_run32_eq)

private def box27970_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram10_run32 0 0 1 11 (35246212676325) false).map Grid.toRows)
private def box27970_14_gram10_left : Option (Grid 12) := box27970_14_gram10_leftRows.map Grid.ofRows
private theorem box27970_14_gram10_left_eq : splitChild? row27970Orientation.signs box27970_14_gram10_run32 0 0 1 11 (35246212676325) false = box27970_14_gram10_left := by decide +kernel

private def box27970_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram10_run32 0 0 1 11 (35246212676325) true).map Grid.toRows)
private def box27970_14_gram10_right : Option (Grid 12) := box27970_14_gram10_rightRows.map Grid.ofRows
private theorem box27970_14_gram10_right_eq : splitChild? row27970Orientation.signs box27970_14_gram10_run32 0 0 1 11 (35246212676325) true = box27970_14_gram10_right := by decide +kernel

private def box27970_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram10_left.bind (run row27970Orientation.signs 32 0x321032b9219792a671b4976496b164b1a2b192b1b78197819281b261762194a02130321091b692a632a671b497a461b39083a753a053a06296b176b175b163b1a2b1b781b261603194b021b0a3b963b9a1b6a1b471b461b461b380b39083ba63ba5360b296b153b180b150b140b1b781b261b451b03121b0))).map Grid.toRows)
private def box27970_14_gram11_run0 : Option (Grid 12) := box27970_14_gram11_run0Rows.map Grid.ofRows
private theorem box27970_14_gram11_run0_eq : (box27970_14_gram10_left.bind (run row27970Orientation.signs 32 0x321032b9219792a671b4976496b164b1a2b192b1b78197819281b261762194a02130321091b692a632a671b497a461b39083a753a053a06296b176b175b163b1a2b1b781b261603194b021b0a3b963b9a1b6a1b471b461b461b380b39083ba63ba5360b296b153b180b150b140b1b781b261b451b03121b0)) = box27970_14_gram11_run0 := by decide +kernel

private def box27970_14_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram11_run0.bind (run row27970Orientation.signs 28 0x321032b9219792a671b4976496b164b1a2b192b1b78197819281b261762194a02130321091b692a632a671b497a461b39083a753a053a062))).map Grid.toRows)
private def box27970_14_gram11_run32 : Option (Grid 12) := box27970_14_gram11_run32Rows.map Grid.ofRows
private theorem box27970_14_gram11_run32_eq : (box27970_14_gram11_run0.bind (run row27970Orientation.signs 28 0x321032b9219792a671b4976496b164b1a2b192b1b78197819281b261762194a02130321091b692a632a671b497a461b39083a753a053a062)) = box27970_14_gram11_run32 := by decide +kernel

private theorem box27970_14_gram11_run : box27970_14_gram10_left.bind (run row27970Orientation.signs 60 0x321032b9219792a671b4976496b164b1a2b192b1b78197819281b261762194a02130321091b692a632a671b497a461b39083a753a053a06296b176b175b163b1a2b1b781b261603194b021b0a3b963b9a1b6a1b471b461b461b380b39083ba63ba5360b296b153b180b150b140b1b781b261b451b03121b0) = box27970_14_gram11_run32 :=
  run_from_eq row27970Orientation.signs 32 28 0x321032b9219792a671b4976496b164b1a2b192b1b78197819281b261762194a02130321091b692a632a671b497a461b39083a753a053a06296b176b175b163b1a2b1b781b261603194b021b0a3b963b9a1b6a1b471b461b461b380b39083ba63ba5360b296b153b180b150b140b1b781b261b451b03121b0 box27970_14_gram11_run0_eq (box27970_14_gram11_run32_eq)

def box27970_14_gram11 : Tree 12 := .close 60 0x321032b9219792a671b4976496b164b1a2b192b1b78197819281b261762194a02130321091b692a632a671b497a461b39083a753a053a06296b176b175b163b1a2b1b781b261603194b021b0a3b963b9a1b6a1b471b461b461b380b39083ba63ba5360b296b153b180b150b140b1b781b261b451b03121b0
private theorem box27970_14_gram11_checked : box27970_14_gram11.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box27970_14_gram11_run (by decide +kernel)

private def box27970_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram10_right.bind (run row27970Orientation.signs 12 0x1063607276b163b170b1b781603171b461b461b3b451b031))).map Grid.toRows)
private def box27970_14_gram12_run0 : Option (Grid 12) := box27970_14_gram12_run0Rows.map Grid.ofRows
private theorem box27970_14_gram12_run0_eq : (box27970_14_gram10_right.bind (run row27970Orientation.signs 12 0x1063607276b163b170b1b781603171b461b461b3b451b031)) = box27970_14_gram12_run0 := by decide +kernel

private theorem box27970_14_gram12_run : box27970_14_gram10_right.bind (run row27970Orientation.signs 12 0x1063607276b163b170b1b781603171b461b461b3b451b031) = box27970_14_gram12_run0 :=
  box27970_14_gram12_run0_eq

def box27970_14_gram12 : Tree 12 := .close 12 0x1063607276b163b170b1b781603171b461b461b3b451b031
private theorem box27970_14_gram12_checked : box27970_14_gram12.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box27970_14_gram12_run (by decide +kernel)

def box27970_14_gram10 : Tree 12 := .split 50 0xa3b963b9b26196ba61b461b3ba63ba53a3b963b964b196baba63ba53a3b963b961b3ba6396baa3b963b9ba63ba5396baa3b9ba63ba53a3b973b8ba63ba53b78163b996a565b381939183b08380b163b980b996a5a39561b498b365b391b3b08353b1b031 1 11 (35246212676325) box27970_14_gram11 box27970_14_gram12
private theorem box27970_14_gram10_checked : box27970_14_gram10.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box27970_14_gram10_run box27970_14_gram10_left_eq box27970_14_gram10_right_eq box27970_14_gram11_checked box27970_14_gram12_checked

private def box27970_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram9_right.bind (run row27970Orientation.signs 15 0x63b996a565b361b363b996a565b363b9b0838091968161b498b391b361b3))).map Grid.toRows)
private def box27970_14_gram13_run0 : Option (Grid 12) := box27970_14_gram13_run0Rows.map Grid.ofRows
private theorem box27970_14_gram13_run0_eq : (box27970_14_gram9_right.bind (run row27970Orientation.signs 15 0x63b996a565b361b363b996a565b363b9b0838091968161b498b391b361b3)) = box27970_14_gram13_run0 := by decide +kernel

private theorem box27970_14_gram13_run : box27970_14_gram9_right.bind (run row27970Orientation.signs 15 0x63b996a565b361b363b996a565b363b9b0838091968161b498b391b361b3) = box27970_14_gram13_run0 :=
  box27970_14_gram13_run0_eq

private def box27970_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram13_run0 0 0 1 11 (35246212676325) false).map Grid.toRows)
private def box27970_14_gram13_left : Option (Grid 12) := box27970_14_gram13_leftRows.map Grid.ofRows
private theorem box27970_14_gram13_left_eq : splitChild? row27970Orientation.signs box27970_14_gram13_run0 0 0 1 11 (35246212676325) false = box27970_14_gram13_left := by decide +kernel

private def box27970_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram13_run0 0 0 1 11 (35246212676325) true).map Grid.toRows)
private def box27970_14_gram13_right : Option (Grid 12) := box27970_14_gram13_rightRows.map Grid.ofRows
private theorem box27970_14_gram13_right_eq : splitChild? row27970Orientation.signs box27970_14_gram13_run0 0 0 1 11 (35246212676325) true = box27970_14_gram13_right := by decide +kernel

private def box27970_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram13_left.bind (run row27970Orientation.signs 22 0x4063607276b164b163b170b1b78163b960b943b696a571b461b465b381b361b364b143b140b1b781b451b031))).map Grid.toRows)
private def box27970_14_gram14_run0 : Option (Grid 12) := box27970_14_gram14_run0Rows.map Grid.ofRows
private theorem box27970_14_gram14_run0_eq : (box27970_14_gram13_left.bind (run row27970Orientation.signs 22 0x4063607276b164b163b170b1b78163b960b943b696a571b461b465b381b361b364b143b140b1b781b451b031)) = box27970_14_gram14_run0 := by decide +kernel

private theorem box27970_14_gram14_run : box27970_14_gram13_left.bind (run row27970Orientation.signs 22 0x4063607276b164b163b170b1b78163b960b943b696a571b461b465b381b361b364b143b140b1b781b451b031) = box27970_14_gram14_run0 :=
  box27970_14_gram14_run0_eq

def box27970_14_gram14 : Tree 12 := .close 22 0x4063607276b164b163b170b1b78163b960b943b696a571b461b465b381b361b364b143b140b1b781b451b031
private theorem box27970_14_gram14_checked : box27970_14_gram14.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box27970_14_gram14_run (by decide +kernel)

private def box27970_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram13_right.bind (run row27970Orientation.signs 20 0x613063b960b9b08390838063607286b176b170b1b781968163b471b461b461b380b1b781b451b031))).map Grid.toRows)
private def box27970_14_gram15_run0 : Option (Grid 12) := box27970_14_gram15_run0Rows.map Grid.ofRows
private theorem box27970_14_gram15_run0_eq : (box27970_14_gram13_right.bind (run row27970Orientation.signs 20 0x613063b960b9b08390838063607286b176b170b1b781968163b471b461b461b380b1b781b451b031)) = box27970_14_gram15_run0 := by decide +kernel

private theorem box27970_14_gram15_run : box27970_14_gram13_right.bind (run row27970Orientation.signs 20 0x613063b960b9b08390838063607286b176b170b1b781968163b471b461b461b380b1b781b451b031) = box27970_14_gram15_run0 :=
  box27970_14_gram15_run0_eq

def box27970_14_gram15 : Tree 12 := .close 20 0x613063b960b9b08390838063607286b176b170b1b781968163b471b461b461b380b1b781b451b031
private theorem box27970_14_gram15_checked : box27970_14_gram15.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box27970_14_gram15_run (by decide +kernel)

def box27970_14_gram13 : Tree 12 := .split 15 0x63b996a565b361b363b996a565b363b9b0838091968161b498b391b361b3 1 11 (35246212676325) box27970_14_gram14 box27970_14_gram15
private theorem box27970_14_gram13_checked : box27970_14_gram13.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box27970_14_gram13_run box27970_14_gram13_left_eq box27970_14_gram13_right_eq box27970_14_gram14_checked box27970_14_gram15_checked

def box27970_14_gram9 : Tree 12 := .split 2 0x63b9b451 3 11 (-152907215653820) box27970_14_gram10 box27970_14_gram13
private theorem box27970_14_gram9_checked : box27970_14_gram9.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box27970_14_gram9_run box27970_14_gram9_left_eq box27970_14_gram9_right_eq box27970_14_gram10_checked box27970_14_gram13_checked

private def box27970_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram8_right.bind (run row27970Orientation.signs 25 0x63b961b3968163b961b461b3b08364b180b140b1968163b961b38193a093b0838091968163b961b491b361b353b1b451b031))).map Grid.toRows)
private def box27970_14_gram16_run0 : Option (Grid 12) := box27970_14_gram16_run0Rows.map Grid.ofRows
private theorem box27970_14_gram16_run0_eq : (box27970_14_gram8_right.bind (run row27970Orientation.signs 25 0x63b961b3968163b961b461b3b08364b180b140b1968163b961b38193a093b0838091968163b961b491b361b353b1b451b031)) = box27970_14_gram16_run0 := by decide +kernel

private theorem box27970_14_gram16_run : box27970_14_gram8_right.bind (run row27970Orientation.signs 25 0x63b961b3968163b961b461b3b08364b180b140b1968163b961b38193a093b0838091968163b961b491b361b353b1b451b031) = box27970_14_gram16_run0 :=
  box27970_14_gram16_run0_eq

private def box27970_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram16_run0 0 0 3 11 (-152907215653820) false).map Grid.toRows)
private def box27970_14_gram16_left : Option (Grid 12) := box27970_14_gram16_leftRows.map Grid.ofRows
private theorem box27970_14_gram16_left_eq : splitChild? row27970Orientation.signs box27970_14_gram16_run0 0 0 3 11 (-152907215653820) false = box27970_14_gram16_left := by decide +kernel

private def box27970_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram16_run0 0 0 3 11 (-152907215653820) true).map Grid.toRows)
private def box27970_14_gram16_right : Option (Grid 12) := box27970_14_gram16_rightRows.map Grid.ofRows
private theorem box27970_14_gram16_right_eq : splitChild? row27970Orientation.signs box27970_14_gram16_run0 0 0 3 11 (-152907215653820) true = box27970_14_gram16_right := by decide +kernel

private def box27970_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram16_left.bind (run row27970Orientation.signs 32 0x312032b921b692a661b3a253925396b192818271b2613250524092302130321063b952b621b6a39561b498b396b365b364b391b361b390b350b39683b08363b153b143b180b150b1b261b031))).map Grid.toRows)
private def box27970_14_gram17_run0 : Option (Grid 12) := box27970_14_gram17_run0Rows.map Grid.ofRows
private theorem box27970_14_gram17_run0_eq : (box27970_14_gram16_left.bind (run row27970Orientation.signs 32 0x312032b921b692a661b3a253925396b192818271b2613250524092302130321063b952b621b6a39561b498b396b365b364b391b361b390b350b39683b08363b153b143b180b150b1b261b031)) = box27970_14_gram17_run0 := by decide +kernel

private def box27970_14_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram17_run0.bind (run row27970Orientation.signs 6 0x312032b921b692a661b3a253))).map Grid.toRows)
private def box27970_14_gram17_run32 : Option (Grid 12) := box27970_14_gram17_run32Rows.map Grid.ofRows
private theorem box27970_14_gram17_run32_eq : (box27970_14_gram17_run0.bind (run row27970Orientation.signs 6 0x312032b921b692a661b3a253)) = box27970_14_gram17_run32 := by decide +kernel

private theorem box27970_14_gram17_run : box27970_14_gram16_left.bind (run row27970Orientation.signs 38 0x312032b921b692a661b3a253925396b192818271b2613250524092302130321063b952b621b6a39561b498b396b365b364b391b361b390b350b39683b08363b153b143b180b150b1b261b031) = box27970_14_gram17_run32 :=
  run_from_eq row27970Orientation.signs 32 6 0x312032b921b692a661b3a253925396b192818271b2613250524092302130321063b952b621b6a39561b498b396b365b364b391b361b390b350b39683b08363b153b143b180b150b1b261b031 box27970_14_gram17_run0_eq (box27970_14_gram17_run32_eq)

def box27970_14_gram17 : Tree 12 := .close 38 0x312032b921b692a661b3a253925396b192818271b2613250524092302130321063b952b621b6a39561b498b396b365b364b391b361b390b350b39683b08363b153b143b180b150b1b261b031
private theorem box27970_14_gram17_checked : box27970_14_gram17.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box27970_14_gram17_run (by decide +kernel)

private def box27970_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram16_right.bind (run row27970Orientation.signs 26 0xa3b95273ba633250a3b95273ba633250a3b9527373b852b675b465b361b3ba63b78163b98193968350b163b498b391b3b08343b1))).map Grid.toRows)
private def box27970_14_gram18_run0 : Option (Grid 12) := box27970_14_gram18_run0Rows.map Grid.ofRows
private theorem box27970_14_gram18_run0_eq : (box27970_14_gram16_right.bind (run row27970Orientation.signs 26 0xa3b95273ba633250a3b95273ba633250a3b9527373b852b675b465b361b3ba63b78163b98193968350b163b498b391b3b08343b1)) = box27970_14_gram18_run0 := by decide +kernel

private theorem box27970_14_gram18_run : box27970_14_gram16_right.bind (run row27970Orientation.signs 26 0xa3b95273ba633250a3b95273ba633250a3b9527373b852b675b465b361b3ba63b78163b98193968350b163b498b391b3b08343b1) = box27970_14_gram18_run0 :=
  box27970_14_gram18_run0_eq

private def box27970_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram18_run0 0 0 1 11 (48181913511555) false).map Grid.toRows)
private def box27970_14_gram18_left : Option (Grid 12) := box27970_14_gram18_leftRows.map Grid.ofRows
private theorem box27970_14_gram18_left_eq : splitChild? row27970Orientation.signs box27970_14_gram18_run0 0 0 1 11 (48181913511555) false = box27970_14_gram18_left := by decide +kernel

private def box27970_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram18_run0 0 0 1 11 (48181913511555) true).map Grid.toRows)
private def box27970_14_gram18_right : Option (Grid 12) := box27970_14_gram18_rightRows.map Grid.ofRows
private theorem box27970_14_gram18_right_eq : splitChild? row27970Orientation.signs box27970_14_gram18_run0 0 0 1 11 (48181913511555) true = box27970_14_gram18_right := by decide +kernel

private def box27970_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram18_left.bind (run row27970Orientation.signs 32 0x541040a990a450a3a06294b0a2b0ba90a3b9ba7490836083a763a253a062763286b176b1b781b26160313250213063b471b461b480b35273a253a05360b264b153b143b150b140b1b261b451b0313250))).map Grid.toRows)
private def box27970_14_gram19_run0 : Option (Grid 12) := box27970_14_gram19_run0Rows.map Grid.ofRows
private theorem box27970_14_gram19_run0_eq : (box27970_14_gram18_left.bind (run row27970Orientation.signs 32 0x541040a990a450a3a06294b0a2b0ba90a3b9ba7490836083a763a253a062763286b176b1b781b26160313250213063b471b461b480b35273a253a05360b264b153b143b150b140b1b261b451b0313250)) = box27970_14_gram19_run0 := by decide +kernel

private def box27970_14_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram19_run0.bind (run row27970Orientation.signs 8 0x541040a990a450a3a06294b0a2b0ba90))).map Grid.toRows)
private def box27970_14_gram19_run32 : Option (Grid 12) := box27970_14_gram19_run32Rows.map Grid.ofRows
private theorem box27970_14_gram19_run32_eq : (box27970_14_gram19_run0.bind (run row27970Orientation.signs 8 0x541040a990a450a3a06294b0a2b0ba90)) = box27970_14_gram19_run32 := by decide +kernel

private theorem box27970_14_gram19_run : box27970_14_gram18_left.bind (run row27970Orientation.signs 40 0x541040a990a450a3a06294b0a2b0ba90a3b9ba7490836083a763a253a062763286b176b1b781b26160313250213063b471b461b480b35273a253a05360b264b153b143b150b140b1b261b451b0313250) = box27970_14_gram19_run32 :=
  run_from_eq row27970Orientation.signs 32 8 0x541040a990a450a3a06294b0a2b0ba90a3b9ba7490836083a763a253a062763286b176b1b781b26160313250213063b471b461b480b35273a253a05360b264b153b143b150b140b1b261b451b0313250 box27970_14_gram19_run0_eq (box27970_14_gram19_run32_eq)

def box27970_14_gram19 : Tree 12 := .close 40 0x541040a990a450a3a06294b0a2b0ba90a3b9ba7490836083a763a253a062763286b176b1b781b26160313250213063b471b461b480b35273a253a05360b264b153b143b150b140b1b261b451b0313250
private theorem box27970_14_gram19_checked : box27970_14_gram19.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box27970_14_gram19_run (by decide +kernel)

private def box27970_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram18_right.bind (run row27970Orientation.signs 21 0x90a4a053a062a2b1b26194b02130321060b921b6a1b4a1b361b3ba93908360b280b140b1b261b451b031))).map Grid.toRows)
private def box27970_14_gram20_run0 : Option (Grid 12) := box27970_14_gram20_run0Rows.map Grid.ofRows
private theorem box27970_14_gram20_run0_eq : (box27970_14_gram18_right.bind (run row27970Orientation.signs 21 0x90a4a053a062a2b1b26194b02130321060b921b6a1b4a1b361b3ba93908360b280b140b1b261b451b031)) = box27970_14_gram20_run0 := by decide +kernel

private theorem box27970_14_gram20_run : box27970_14_gram18_right.bind (run row27970Orientation.signs 21 0x90a4a053a062a2b1b26194b02130321060b921b6a1b4a1b361b3ba93908360b280b140b1b261b451b031) = box27970_14_gram20_run0 :=
  box27970_14_gram20_run0_eq

def box27970_14_gram20 : Tree 12 := .close 21 0x90a4a053a062a2b1b26194b02130321060b921b6a1b4a1b361b3ba93908360b280b140b1b261b451b031
private theorem box27970_14_gram20_checked : box27970_14_gram20.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box27970_14_gram20_run (by decide +kernel)

def box27970_14_gram18 : Tree 12 := .split 26 0xa3b95273ba633250a3b95273ba633250a3b9527373b852b675b465b361b3ba63b78163b98193968350b163b498b391b3b08343b1 1 11 (48181913511555) box27970_14_gram19 box27970_14_gram20
private theorem box27970_14_gram18_checked : box27970_14_gram18.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram16_right = true :=
  Tree.checkToFrom_split_eq box27970_14_gram18_run box27970_14_gram18_left_eq box27970_14_gram18_right_eq box27970_14_gram19_checked box27970_14_gram20_checked

def box27970_14_gram16 : Tree 12 := .split 25 0x63b961b3968163b961b461b3b08364b180b140b1968163b961b38193a093b0838091968163b961b491b361b353b1b451b031 3 11 (-152907215653820) box27970_14_gram17 box27970_14_gram18
private theorem box27970_14_gram16_checked : box27970_14_gram16.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box27970_14_gram16_run box27970_14_gram16_left_eq box27970_14_gram16_right_eq box27970_14_gram17_checked box27970_14_gram18_checked

def box27970_14_gram8 : Tree 12 := .split 2 0x809398b3 1 11 (41714063093940) box27970_14_gram9 box27970_14_gram16
private theorem box27970_14_gram8_checked : box27970_14_gram8.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box27970_14_gram8_run box27970_14_gram8_left_eq box27970_14_gram8_right_eq box27970_14_gram9_checked box27970_14_gram16_checked

private def box27970_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram7_right.bind (run row27970Orientation.signs 3 0xb083809398b3))).map Grid.toRows)
private def box27970_14_gram21_run0 : Option (Grid 12) := box27970_14_gram21_run0Rows.map Grid.ofRows
private theorem box27970_14_gram21_run0_eq : (box27970_14_gram7_right.bind (run row27970Orientation.signs 3 0xb083809398b3)) = box27970_14_gram21_run0 := by decide +kernel

private theorem box27970_14_gram21_run : box27970_14_gram7_right.bind (run row27970Orientation.signs 3 0xb083809398b3) = box27970_14_gram21_run0 :=
  box27970_14_gram21_run0_eq

private def box27970_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram21_run0 0 0 1 11 (41714063093940) false).map Grid.toRows)
private def box27970_14_gram21_left : Option (Grid 12) := box27970_14_gram21_leftRows.map Grid.ofRows
private theorem box27970_14_gram21_left_eq : splitChild? row27970Orientation.signs box27970_14_gram21_run0 0 0 1 11 (41714063093940) false = box27970_14_gram21_left := by decide +kernel

private def box27970_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram21_run0 0 0 1 11 (41714063093940) true).map Grid.toRows)
private def box27970_14_gram21_right : Option (Grid 12) := box27970_14_gram21_rightRows.map Grid.ofRows
private theorem box27970_14_gram21_right_eq : splitChild? row27970Orientation.signs box27970_14_gram21_run0 0 0 1 11 (41714063093940) true = box27970_14_gram21_right := by decide +kernel

private def box27970_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram21_left.bind (run row27970Orientation.signs 5 0xb78163b991b896b4b451))).map Grid.toRows)
private def box27970_14_gram22_run0 : Option (Grid 12) := box27970_14_gram22_run0Rows.map Grid.ofRows
private theorem box27970_14_gram22_run0_eq : (box27970_14_gram21_left.bind (run row27970Orientation.signs 5 0xb78163b991b896b4b451)) = box27970_14_gram22_run0 := by decide +kernel

private theorem box27970_14_gram22_run : box27970_14_gram21_left.bind (run row27970Orientation.signs 5 0xb78163b991b896b4b451) = box27970_14_gram22_run0 :=
  box27970_14_gram22_run0_eq

private def box27970_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram22_run0 0 0 3 11 (-130338333218346) false).map Grid.toRows)
private def box27970_14_gram22_left : Option (Grid 12) := box27970_14_gram22_leftRows.map Grid.ofRows
private theorem box27970_14_gram22_left_eq : splitChild? row27970Orientation.signs box27970_14_gram22_run0 0 0 3 11 (-130338333218346) false = box27970_14_gram22_left := by decide +kernel

private def box27970_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram22_run0 0 0 3 11 (-130338333218346) true).map Grid.toRows)
private def box27970_14_gram22_right : Option (Grid 12) := box27970_14_gram22_rightRows.map Grid.ofRows
private theorem box27970_14_gram22_right_eq : splitChild? row27970Orientation.signs box27970_14_gram22_run0 0 0 3 11 (-130338333218346) true = box27970_14_gram22_right := by decide +kernel

private def box27970_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram22_left.bind (run row27970Orientation.signs 30 0x6130631063b960b961b3607276b170b1b781968161b063b971b49083607276b180b170b1b7819681b03171b461b461b38193b091b78198b391b381b3))).map Grid.toRows)
private def box27970_14_gram23_run0 : Option (Grid 12) := box27970_14_gram23_run0Rows.map Grid.ofRows
private theorem box27970_14_gram23_run0_eq : (box27970_14_gram22_left.bind (run row27970Orientation.signs 30 0x6130631063b960b961b3607276b170b1b781968161b063b971b49083607276b180b170b1b7819681b03171b461b461b38193b091b78198b391b381b3)) = box27970_14_gram23_run0 := by decide +kernel

private theorem box27970_14_gram23_run : box27970_14_gram22_left.bind (run row27970Orientation.signs 30 0x6130631063b960b961b3607276b170b1b781968161b063b971b49083607276b180b170b1b7819681b03171b461b461b38193b091b78198b391b381b3) = box27970_14_gram23_run0 :=
  box27970_14_gram23_run0_eq

def box27970_14_gram23 : Tree 12 := .close 30 0x6130631063b960b961b3607276b170b1b781968161b063b971b49083607276b180b170b1b7819681b03171b461b461b38193b091b78198b391b381b3
private theorem box27970_14_gram23_checked : box27970_14_gram23.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box27970_14_gram23_run (by decide +kernel)

private def box27970_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram22_right.bind (run row27970Orientation.signs 32 0x10636372607276b170b1b78161b0321063b973b871b4607276b170b160b1b781968121b071b461b461b3819364b1b781b27121b063b998b391b381b361b3b271b031))).map Grid.toRows)
private def box27970_14_gram24_run0 : Option (Grid 12) := box27970_14_gram24_run0Rows.map Grid.ofRows
private theorem box27970_14_gram24_run0_eq : (box27970_14_gram22_right.bind (run row27970Orientation.signs 32 0x10636372607276b170b1b78161b0321063b973b871b4607276b170b160b1b781968121b071b461b461b3819364b1b781b27121b063b998b391b381b361b3b271b031)) = box27970_14_gram24_run0 := by decide +kernel

private def box27970_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram24_run0.bind (run row27970Orientation.signs 1 0x1063))).map Grid.toRows)
private def box27970_14_gram24_run32 : Option (Grid 12) := box27970_14_gram24_run32Rows.map Grid.ofRows
private theorem box27970_14_gram24_run32_eq : (box27970_14_gram24_run0.bind (run row27970Orientation.signs 1 0x1063)) = box27970_14_gram24_run32 := by decide +kernel

private theorem box27970_14_gram24_run : box27970_14_gram22_right.bind (run row27970Orientation.signs 33 0x10636372607276b170b1b78161b0321063b973b871b4607276b170b160b1b781968121b071b461b461b3819364b1b781b27121b063b998b391b381b361b3b271b031) = box27970_14_gram24_run32 :=
  run_from_eq row27970Orientation.signs 32 1 0x10636372607276b170b1b78161b0321063b973b871b4607276b170b160b1b781968121b071b461b461b3819364b1b781b27121b063b998b391b381b361b3b271b031 box27970_14_gram24_run0_eq (box27970_14_gram24_run32_eq)

def box27970_14_gram24 : Tree 12 := .close 33 0x10636372607276b170b1b78161b0321063b973b871b4607276b170b160b1b781968121b071b461b461b3819364b1b781b27121b063b998b391b381b361b3b271b031
private theorem box27970_14_gram24_checked : box27970_14_gram24.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box27970_14_gram24_run (by decide +kernel)

def box27970_14_gram22 : Tree 12 := .split 5 0xb78163b991b896b4b451 3 11 (-130338333218346) box27970_14_gram23 box27970_14_gram24
private theorem box27970_14_gram22_checked : box27970_14_gram22.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram21_left = true :=
  Tree.checkToFrom_split_eq box27970_14_gram22_run box27970_14_gram22_left_eq box27970_14_gram22_right_eq box27970_14_gram23_checked box27970_14_gram24_checked

private def box27970_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram21_right.bind (run row27970Orientation.signs 2 0x84b1b451))).map Grid.toRows)
private def box27970_14_gram25_run0 : Option (Grid 12) := box27970_14_gram25_run0Rows.map Grid.ofRows
private theorem box27970_14_gram25_run0_eq : (box27970_14_gram21_right.bind (run row27970Orientation.signs 2 0x84b1b451)) = box27970_14_gram25_run0 := by decide +kernel

private theorem box27970_14_gram25_run : box27970_14_gram21_right.bind (run row27970Orientation.signs 2 0x84b1b451) = box27970_14_gram25_run0 :=
  box27970_14_gram25_run0_eq

private def box27970_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram25_run0 0 0 3 11 (-130338333218346) false).map Grid.toRows)
private def box27970_14_gram25_left : Option (Grid 12) := box27970_14_gram25_leftRows.map Grid.ofRows
private theorem box27970_14_gram25_left_eq : splitChild? row27970Orientation.signs box27970_14_gram25_run0 0 0 3 11 (-130338333218346) false = box27970_14_gram25_left := by decide +kernel

private def box27970_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram25_run0 0 0 3 11 (-130338333218346) true).map Grid.toRows)
private def box27970_14_gram25_right : Option (Grid 12) := box27970_14_gram25_rightRows.map Grid.ofRows
private theorem box27970_14_gram25_right_eq : splitChild? row27970Orientation.signs box27970_14_gram25_run0 0 0 3 11 (-130338333218346) true = box27970_14_gram25_right := by decide +kernel

private def box27970_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram25_left.bind (run row27970Orientation.signs 16 0xa3b9a093b083ba63a3b961b3ba63809163b99683918363b963b498b391b343b1))).map Grid.toRows)
private def box27970_14_gram26_run0 : Option (Grid 12) := box27970_14_gram26_run0Rows.map Grid.ofRows
private theorem box27970_14_gram26_run0_eq : (box27970_14_gram25_left.bind (run row27970Orientation.signs 16 0xa3b9a093b083ba63a3b961b3ba63809163b99683918363b963b498b391b343b1)) = box27970_14_gram26_run0 := by decide +kernel

private theorem box27970_14_gram26_run : box27970_14_gram25_left.bind (run row27970Orientation.signs 16 0xa3b9a093b083ba63a3b961b3ba63809163b99683918363b963b498b391b343b1) = box27970_14_gram26_run0 :=
  box27970_14_gram26_run0_eq

private def box27970_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram26_run0 0 0 1 11 (48181913511555) false).map Grid.toRows)
private def box27970_14_gram26_left : Option (Grid 12) := box27970_14_gram26_leftRows.map Grid.ofRows
private theorem box27970_14_gram26_left_eq : splitChild? row27970Orientation.signs box27970_14_gram26_run0 0 0 1 11 (48181913511555) false = box27970_14_gram26_left := by decide +kernel

private def box27970_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram26_run0 0 0 1 11 (48181913511555) true).map Grid.toRows)
private def box27970_14_gram26_right : Option (Grid 12) := box27970_14_gram26_rightRows.map Grid.ofRows
private theorem box27970_14_gram26_right_eq : splitChild? row27970Orientation.signs box27970_14_gram26_run0 0 0 1 11 (48181913511555) true = box27970_14_gram26_right := by decide +kernel

private def box27970_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram26_left.bind (run row27970Orientation.signs 21 0x6430631063b960b99083607276b164b143b180b170b1b781968143b071b461b481b340b1b781b451b031))).map Grid.toRows)
private def box27970_14_gram27_run0 : Option (Grid 12) := box27970_14_gram27_run0Rows.map Grid.ofRows
private theorem box27970_14_gram27_run0_eq : (box27970_14_gram26_left.bind (run row27970Orientation.signs 21 0x6430631063b960b99083607276b164b143b180b170b1b781968143b071b461b481b340b1b781b451b031)) = box27970_14_gram27_run0 := by decide +kernel

private theorem box27970_14_gram27_run : box27970_14_gram26_left.bind (run row27970Orientation.signs 21 0x6430631063b960b99083607276b164b143b180b170b1b781968143b071b461b481b340b1b781b451b031) = box27970_14_gram27_run0 :=
  box27970_14_gram27_run0_eq

def box27970_14_gram27 : Tree 12 := .close 21 0x6430631063b960b99083607276b164b143b180b170b1b781968143b071b461b481b340b1b781b451b031
private theorem box27970_14_gram27_checked : box27970_14_gram27.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box27970_14_gram27_run (by decide +kernel)

private def box27970_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram26_right.bind (run row27970Orientation.signs 32 0x90a4a06294b0a2b0ba90908360b2a062a2b1b26121b060b9a194a09460b2b26194b021b09681b26161b480b491b381b361b3ba939083a05384b164b180b150b140b1b451b031))).map Grid.toRows)
private def box27970_14_gram28_run0 : Option (Grid 12) := box27970_14_gram28_run0Rows.map Grid.ofRows
private theorem box27970_14_gram28_run0_eq : (box27970_14_gram26_right.bind (run row27970Orientation.signs 32 0x90a4a06294b0a2b0ba90908360b2a062a2b1b26121b060b9a194a09460b2b26194b021b09681b26161b480b491b381b361b3ba939083a05384b164b180b150b140b1b451b031)) = box27970_14_gram28_run0 := by decide +kernel

private def box27970_14_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram28_run0.bind (run row27970Orientation.signs 3 0x90a4a06294b0))).map Grid.toRows)
private def box27970_14_gram28_run32 : Option (Grid 12) := box27970_14_gram28_run32Rows.map Grid.ofRows
private theorem box27970_14_gram28_run32_eq : (box27970_14_gram28_run0.bind (run row27970Orientation.signs 3 0x90a4a06294b0)) = box27970_14_gram28_run32 := by decide +kernel

private theorem box27970_14_gram28_run : box27970_14_gram26_right.bind (run row27970Orientation.signs 35 0x90a4a06294b0a2b0ba90908360b2a062a2b1b26121b060b9a194a09460b2b26194b021b09681b26161b480b491b381b361b3ba939083a05384b164b180b150b140b1b451b031) = box27970_14_gram28_run32 :=
  run_from_eq row27970Orientation.signs 32 3 0x90a4a06294b0a2b0ba90908360b2a062a2b1b26121b060b9a194a09460b2b26194b021b09681b26161b480b491b381b361b3ba939083a05384b164b180b150b140b1b451b031 box27970_14_gram28_run0_eq (box27970_14_gram28_run32_eq)

def box27970_14_gram28 : Tree 12 := .close 35 0x90a4a06294b0a2b0ba90908360b2a062a2b1b26121b060b9a194a09460b2b26194b021b09681b26161b480b491b381b361b3ba939083a05384b164b180b150b140b1b451b031
private theorem box27970_14_gram28_checked : box27970_14_gram28.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box27970_14_gram28_run (by decide +kernel)

def box27970_14_gram26 : Tree 12 := .split 16 0xa3b9a093b083ba63a3b961b3ba63809163b99683918363b963b498b391b343b1 1 11 (48181913511555) box27970_14_gram27 box27970_14_gram28
private theorem box27970_14_gram26_checked : box27970_14_gram26.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box27970_14_gram26_run box27970_14_gram26_left_eq box27970_14_gram26_right_eq box27970_14_gram27_checked box27970_14_gram28_checked

private def box27970_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram25_right.bind (run row27970Orientation.signs 32 0x706276b170b1b781603161b071b4607276b170b1b78171b461b464b361b38193b781b03163b971b491b39683b04343b1b78163b943b891b863b498b381b343b1))).map Grid.toRows)
private def box27970_14_gram29_run0 : Option (Grid 12) := box27970_14_gram29_run0Rows.map Grid.ofRows
private theorem box27970_14_gram29_run0_eq : (box27970_14_gram25_right.bind (run row27970Orientation.signs 32 0x706276b170b1b781603161b071b4607276b170b1b78171b461b464b361b38193b781b03163b971b491b39683b04343b1b78163b943b891b863b498b381b343b1)) = box27970_14_gram29_run0 := by decide +kernel

private theorem box27970_14_gram29_run : box27970_14_gram25_right.bind (run row27970Orientation.signs 32 0x706276b170b1b781603161b071b4607276b170b1b78171b461b464b361b38193b781b03163b971b491b39683b04343b1b78163b943b891b863b498b381b343b1) = box27970_14_gram29_run0 :=
  box27970_14_gram29_run0_eq

def box27970_14_gram29 : Tree 12 := .close 32 0x706276b170b1b781603161b071b4607276b170b1b78171b461b464b361b38193b781b03163b971b491b39683b04343b1b78163b943b891b863b498b381b343b1
private theorem box27970_14_gram29_checked : box27970_14_gram29.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box27970_14_gram29_run (by decide +kernel)

def box27970_14_gram25 : Tree 12 := .split 2 0x84b1b451 3 11 (-130338333218346) box27970_14_gram26 box27970_14_gram29
private theorem box27970_14_gram25_checked : box27970_14_gram25.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram21_right = true :=
  Tree.checkToFrom_split_eq box27970_14_gram25_run box27970_14_gram25_left_eq box27970_14_gram25_right_eq box27970_14_gram26_checked box27970_14_gram29_checked

def box27970_14_gram21 : Tree 12 := .split 3 0xb083809398b3 1 11 (41714063093940) box27970_14_gram22 box27970_14_gram25
private theorem box27970_14_gram21_checked : box27970_14_gram21.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box27970_14_gram21_run box27970_14_gram21_left_eq box27970_14_gram21_right_eq box27970_14_gram22_checked box27970_14_gram25_checked

def box27970_14_gram7 : Tree 12 := .split 0 0x0 3 11 (-141622774436083) box27970_14_gram8 box27970_14_gram21
theorem box27970_14_gram7_checked : box27970_14_gram7.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box27970_14_gram7_run box27970_14_gram7_left_eq box27970_14_gram7_right_eq box27970_14_gram8_checked box27970_14_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
