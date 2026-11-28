module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.Bounds

/-! # Gram checks for row 30328 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_2_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram166_right.bind (run row30328Orientation.signs 4 0xa152b052b2512150))).map Grid.toRows)
private def box30328_2_gram178_run0 : Option (Grid 12) := box30328_2_gram178_run0Rows.map Grid.ofRows
private theorem box30328_2_gram178_run0_eq : (box30328_2_gram166_right.bind (run row30328Orientation.signs 4 0xa152b052b2512150)) = box30328_2_gram178_run0 := by decide +kernel

private theorem box30328_2_gram178_run : box30328_2_gram166_right.bind (run row30328Orientation.signs 4 0xa152b052b2512150) = box30328_2_gram178_run0 :=
  box30328_2_gram178_run0_eq

private def box30328_2_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram178_run0 0 0 0 7 (85803722768117) false).map Grid.toRows)
private def box30328_2_gram178_left : Option (Grid 12) := box30328_2_gram178_leftRows.map Grid.ofRows
private theorem box30328_2_gram178_left_eq : splitChild? row30328Orientation.signs box30328_2_gram178_run0 0 0 0 7 (85803722768117) false = box30328_2_gram178_left := by decide +kernel

private def box30328_2_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram178_run0 0 0 0 7 (85803722768117) true).map Grid.toRows)
private def box30328_2_gram178_right : Option (Grid 12) := box30328_2_gram178_rightRows.map Grid.ofRows
private theorem box30328_2_gram178_right_eq : splitChild? row30328Orientation.signs box30328_2_gram178_run0 0 0 0 7 (85803722768117) true = box30328_2_gram178_right := by decide +kernel

private def box30328_2_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram178_left.bind (run row30328Orientation.signs 1 0x6120))).map Grid.toRows)
private def box30328_2_gram179_run0 : Option (Grid 12) := box30328_2_gram179_run0Rows.map Grid.ofRows
private theorem box30328_2_gram179_run0_eq : (box30328_2_gram178_left.bind (run row30328Orientation.signs 1 0x6120)) = box30328_2_gram179_run0 := by decide +kernel

private theorem box30328_2_gram179_run : box30328_2_gram178_left.bind (run row30328Orientation.signs 1 0x6120) = box30328_2_gram179_run0 :=
  box30328_2_gram179_run0_eq

private def box30328_2_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram179_run0 0 0 5 7 (-135273902871945) false).map Grid.toRows)
private def box30328_2_gram179_left : Option (Grid 12) := box30328_2_gram179_leftRows.map Grid.ofRows
private theorem box30328_2_gram179_left_eq : splitChild? row30328Orientation.signs box30328_2_gram179_run0 0 0 5 7 (-135273902871945) false = box30328_2_gram179_left := by decide +kernel

private def box30328_2_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram179_run0 0 0 5 7 (-135273902871945) true).map Grid.toRows)
private def box30328_2_gram179_right : Option (Grid 12) := box30328_2_gram179_rightRows.map Grid.ofRows
private theorem box30328_2_gram179_right_eq : splitChild? row30328Orientation.signs box30328_2_gram179_run0 0 0 5 7 (-135273902871945) true = box30328_2_gram179_right := by decide +kernel

private def box30328_2_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram179_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_2_gram180_run0 : Option (Grid 12) := box30328_2_gram180_run0Rows.map Grid.ofRows
private theorem box30328_2_gram180_run0_eq : (box30328_2_gram179_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_2_gram180_run0 := by decide +kernel

private theorem box30328_2_gram180_run : box30328_2_gram179_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_2_gram180_run0 :=
  box30328_2_gram180_run0_eq

private def box30328_2_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram180_run0 0 0 0 5 (192488205575832) false).map Grid.toRows)
private def box30328_2_gram180_left : Option (Grid 12) := box30328_2_gram180_leftRows.map Grid.ofRows
private theorem box30328_2_gram180_left_eq : splitChild? row30328Orientation.signs box30328_2_gram180_run0 0 0 0 5 (192488205575832) false = box30328_2_gram180_left := by decide +kernel

private def box30328_2_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram180_run0 0 0 0 5 (192488205575832) true).map Grid.toRows)
private def box30328_2_gram180_right : Option (Grid 12) := box30328_2_gram180_rightRows.map Grid.ofRows
private theorem box30328_2_gram180_right_eq : splitChild? row30328Orientation.signs box30328_2_gram180_run0 0 0 0 5 (192488205575832) true = box30328_2_gram180_right := by decide +kernel

private def box30328_2_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram180_left.bind (run row30328Orientation.signs 32 0x7630761061a963b88673a17291726072a6b071b072a0b3706370b31063b8a2b5b1a58675876597a2a6726572a172a0726072b052b271b071a051a1b071b06520b310721092a6a2b572b5b1a571a56372a1723172a0726072b052b271b071a05132707120721072b571a5b0a5a1b2b2a12150))).map Grid.toRows)
private def box30328_2_gram181_run0 : Option (Grid 12) := box30328_2_gram181_run0Rows.map Grid.ofRows
private theorem box30328_2_gram181_run0_eq : (box30328_2_gram180_left.bind (run row30328Orientation.signs 32 0x7630761061a963b88673a17291726072a6b071b072a0b3706370b31063b8a2b5b1a58675876597a2a6726572a172a0726072b052b271b071a051a1b071b06520b310721092a6a2b572b5b1a571a56372a1723172a0726072b052b271b071a05132707120721072b571a5b0a5a1b2b2a12150)) = box30328_2_gram181_run0 := by decide +kernel

private def box30328_2_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram181_run0.bind (run row30328Orientation.signs 25 0x7630761061a963b88673a17291726072a6b071b072a0b3706370b31063b8a2b5b1a58675876597a2a6726572a172a0726072))).map Grid.toRows)
private def box30328_2_gram181_run32 : Option (Grid 12) := box30328_2_gram181_run32Rows.map Grid.ofRows
private theorem box30328_2_gram181_run32_eq : (box30328_2_gram181_run0.bind (run row30328Orientation.signs 25 0x7630761061a963b88673a17291726072a6b071b072a0b3706370b31063b8a2b5b1a58675876597a2a6726572a172a0726072)) = box30328_2_gram181_run32 := by decide +kernel

private theorem box30328_2_gram181_run : box30328_2_gram180_left.bind (run row30328Orientation.signs 57 0x7630761061a963b88673a17291726072a6b071b072a0b3706370b31063b8a2b5b1a58675876597a2a6726572a172a0726072b052b271b071a051a1b071b06520b310721092a6a2b572b5b1a571a56372a1723172a0726072b052b271b071a05132707120721072b571a5b0a5a1b2b2a12150) = box30328_2_gram181_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x7630761061a963b88673a17291726072a6b071b072a0b3706370b31063b8a2b5b1a58675876597a2a6726572a172a0726072b052b271b071a051a1b071b06520b310721092a6a2b572b5b1a571a56372a1723172a0726072b052b271b071a05132707120721072b571a5b0a5a1b2b2a12150 box30328_2_gram181_run0_eq (box30328_2_gram181_run32_eq)

def box30328_2_gram181 : Tree 12 := .close 57 0x7630761061a963b88673a17291726072a6b071b072a0b3706370b31063b8a2b5b1a58675876597a2a6726572a172a0726072b052b271b071a051a1b071b06520b310721092a6a2b572b5b1a571a56372a1723172a0726072b052b271b071a05132707120721072b571a5b0a5a1b2b2a12150
private theorem box30328_2_gram181_checked : box30328_2_gram181.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram180_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram181_run (by decide +kernel)

private def box30328_2_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram180_right.bind (run row30328Orientation.signs 32 0x865353828532653263b882b686538253657282a063706520b3105310321063b8a8b782b6b3a5b1a586738073a853a0726072b052b0717251a051a1b0b2a063703170b310531063b8a2b5b1a5867587653172a07260727152b052b271b0717251a051ba21a1b0327071306520b310721072b5a0b571a5b0a56372a172317260727152b052b2717251a05132707120721072b571a5a152b2512150))).map Grid.toRows)
private def box30328_2_gram182_run0 : Option (Grid 12) := box30328_2_gram182_run0Rows.map Grid.ofRows
private theorem box30328_2_gram182_run0_eq : (box30328_2_gram180_right.bind (run row30328Orientation.signs 32 0x865353828532653263b882b686538253657282a063706520b3105310321063b8a8b782b6b3a5b1a586738073a853a0726072b052b0717251a051a1b0b2a063703170b310531063b8a2b5b1a5867587653172a07260727152b052b271b0717251a051ba21a1b0327071306520b310721072b5a0b571a5b0a56372a172317260727152b052b2717251a05132707120721072b571a5a152b2512150)) = box30328_2_gram182_run0 := by decide +kernel

private def box30328_2_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram182_run0.bind (run row30328Orientation.signs 32 0x865353828532653263b882b686538253657282a063706520b3105310321063b8a8b782b6b3a5b1a586738073a853a0726072b052b0717251a051a1b0b2a063703170b310531063b8a2b5b1a5867587653172a07260727152b052))).map Grid.toRows)
private def box30328_2_gram182_run32 : Option (Grid 12) := box30328_2_gram182_run32Rows.map Grid.ofRows
private theorem box30328_2_gram182_run32_eq : (box30328_2_gram182_run0.bind (run row30328Orientation.signs 32 0x865353828532653263b882b686538253657282a063706520b3105310321063b8a8b782b6b3a5b1a586738073a853a0726072b052b0717251a051a1b0b2a063703170b310531063b8a2b5b1a5867587653172a07260727152b052)) = box30328_2_gram182_run32 := by decide +kernel

private def box30328_2_gram182_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram182_run32.bind (run row30328Orientation.signs 13 0x865353828532653263b882b686538253657282a063706520b310))).map Grid.toRows)
private def box30328_2_gram182_run64 : Option (Grid 12) := box30328_2_gram182_run64Rows.map Grid.ofRows
private theorem box30328_2_gram182_run64_eq : (box30328_2_gram182_run32.bind (run row30328Orientation.signs 13 0x865353828532653263b882b686538253657282a063706520b310)) = box30328_2_gram182_run64 := by decide +kernel

private theorem box30328_2_gram182_run : box30328_2_gram180_right.bind (run row30328Orientation.signs 77 0x865353828532653263b882b686538253657282a063706520b3105310321063b8a8b782b6b3a5b1a586738073a853a0726072b052b0717251a051a1b0b2a063703170b310531063b8a2b5b1a5867587653172a07260727152b052b271b0717251a051ba21a1b0327071306520b310721072b5a0b571a5b0a56372a172317260727152b052b2717251a05132707120721072b571a5a152b2512150) = box30328_2_gram182_run64 :=
  run_from_eq row30328Orientation.signs 32 45 0x865353828532653263b882b686538253657282a063706520b3105310321063b8a8b782b6b3a5b1a586738073a853a0726072b052b0717251a051a1b0b2a063703170b310531063b8a2b5b1a5867587653172a07260727152b052b271b0717251a051ba21a1b0327071306520b310721072b5a0b571a5b0a56372a172317260727152b052b2717251a05132707120721072b571a5a152b2512150 box30328_2_gram182_run0_eq (run_from_eq row30328Orientation.signs 32 13 0x865353828532653263b882b686538253657282a063706520b3105310321063b8a8b782b6b3a5b1a586738073a853a0726072b052b0717251a051a1b0b2a063703170b310531063b8a2b5b1a5867587653172a07260727152b052 box30328_2_gram182_run32_eq (box30328_2_gram182_run64_eq))

def box30328_2_gram182 : Tree 12 := .close 77 0x865353828532653263b882b686538253657282a063706520b3105310321063b8a8b782b6b3a5b1a586738073a853a0726072b052b0717251a051a1b0b2a063703170b310531063b8a2b5b1a5867587653172a07260727152b052b271b0717251a051ba21a1b0327071306520b310721072b5a0b571a5b0a56372a172317260727152b052b2717251a05132707120721072b571a5a152b2512150
private theorem box30328_2_gram182_checked : box30328_2_gram182.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram180_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram182_run (by decide +kernel)

def box30328_2_gram180 : Tree 12 := .split 1 0xba75 0 5 (192488205575832) box30328_2_gram181 box30328_2_gram182
private theorem box30328_2_gram180_checked : box30328_2_gram180.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram179_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram180_run box30328_2_gram180_left_eq box30328_2_gram180_right_eq box30328_2_gram181_checked box30328_2_gram182_checked

private def box30328_2_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram179_right.bind (run row30328Orientation.signs 10 0x713031203270807372a065b7b3a787b572b5ba75))).map Grid.toRows)
private def box30328_2_gram183_run0 : Option (Grid 12) := box30328_2_gram183_run0Rows.map Grid.ofRows
private theorem box30328_2_gram183_run0_eq : (box30328_2_gram179_right.bind (run row30328Orientation.signs 10 0x713031203270807372a065b7b3a787b572b5ba75)) = box30328_2_gram183_run0 := by decide +kernel

private theorem box30328_2_gram183_run : box30328_2_gram179_right.bind (run row30328Orientation.signs 10 0x713031203270807372a065b7b3a787b572b5ba75) = box30328_2_gram183_run0 :=
  box30328_2_gram183_run0_eq

private def box30328_2_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram183_run0 0 0 0 5 (192488205575832) false).map Grid.toRows)
private def box30328_2_gram183_left : Option (Grid 12) := box30328_2_gram183_leftRows.map Grid.ofRows
private theorem box30328_2_gram183_left_eq : splitChild? row30328Orientation.signs box30328_2_gram183_run0 0 0 0 5 (192488205575832) false = box30328_2_gram183_left := by decide +kernel

private def box30328_2_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram183_run0 0 0 0 5 (192488205575832) true).map Grid.toRows)
private def box30328_2_gram183_right : Option (Grid 12) := box30328_2_gram183_rightRows.map Grid.ofRows
private theorem box30328_2_gram183_right_eq : splitChild? row30328Orientation.signs box30328_2_gram183_run0 0 0 0 5 (192488205575832) true = box30328_2_gram183_right := by decide +kernel

private def box30328_2_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram183_left.bind (run row30328Orientation.signs 32 0x87657683658385726572873282a06370327087305310721063b8a8b782b680b672b571a586758765b3a26572a3726372a1723172a0726072b052b27132707120721072b571a5a152b2512150))).map Grid.toRows)
private def box30328_2_gram184_run0 : Option (Grid 12) := box30328_2_gram184_run0Rows.map Grid.ofRows
private theorem box30328_2_gram184_run0_eq : (box30328_2_gram183_left.bind (run row30328Orientation.signs 32 0x87657683658385726572873282a06370327087305310721063b8a8b782b680b672b571a586758765b3a26572a3726372a1723172a0726072b052b27132707120721072b571a5a152b2512150)) = box30328_2_gram184_run0 := by decide +kernel

private def box30328_2_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram184_run0.bind (run row30328Orientation.signs 6 0x876576836583857265728732))).map Grid.toRows)
private def box30328_2_gram184_run32 : Option (Grid 12) := box30328_2_gram184_run32Rows.map Grid.ofRows
private theorem box30328_2_gram184_run32_eq : (box30328_2_gram184_run0.bind (run row30328Orientation.signs 6 0x876576836583857265728732)) = box30328_2_gram184_run32 := by decide +kernel

private theorem box30328_2_gram184_run : box30328_2_gram183_left.bind (run row30328Orientation.signs 38 0x87657683658385726572873282a06370327087305310721063b8a8b782b680b672b571a586758765b3a26572a3726372a1723172a0726072b052b27132707120721072b571a5a152b2512150) = box30328_2_gram184_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x87657683658385726572873282a06370327087305310721063b8a8b782b680b672b571a586758765b3a26572a3726372a1723172a0726072b052b27132707120721072b571a5a152b2512150 box30328_2_gram184_run0_eq (box30328_2_gram184_run32_eq)

def box30328_2_gram184 : Tree 12 := .close 38 0x87657683658385726572873282a06370327087305310721063b8a8b782b680b672b571a586758765b3a26572a3726372a1723172a0726072b052b27132707120721072b571a5a152b2512150
private theorem box30328_2_gram184_checked : box30328_2_gram184.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram183_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram184_run (by decide +kernel)

private def box30328_2_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram183_right.bind (run row30328Orientation.signs 32 0x658386738563653263705310321063b886736072637031707130b310721063b872b5b1a571a586758765b3a26572a3726372a17231726072b052b271327065207120721072b571a5b0a5a1526052b2512150))).map Grid.toRows)
private def box30328_2_gram185_run0 : Option (Grid 12) := box30328_2_gram185_run0Rows.map Grid.ofRows
private theorem box30328_2_gram185_run0_eq : (box30328_2_gram183_right.bind (run row30328Orientation.signs 32 0x658386738563653263705310321063b886736072637031707130b310721063b872b5b1a571a586758765b3a26572a3726372a17231726072b052b271327065207120721072b571a5b0a5a1526052b2512150)) = box30328_2_gram185_run0 := by decide +kernel

private def box30328_2_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram185_run0.bind (run row30328Orientation.signs 9 0x658386738563653263705310321063b88673))).map Grid.toRows)
private def box30328_2_gram185_run32 : Option (Grid 12) := box30328_2_gram185_run32Rows.map Grid.ofRows
private theorem box30328_2_gram185_run32_eq : (box30328_2_gram185_run0.bind (run row30328Orientation.signs 9 0x658386738563653263705310321063b88673)) = box30328_2_gram185_run32 := by decide +kernel

private theorem box30328_2_gram185_run : box30328_2_gram183_right.bind (run row30328Orientation.signs 41 0x658386738563653263705310321063b886736072637031707130b310721063b872b5b1a571a586758765b3a26572a3726372a17231726072b052b271327065207120721072b571a5b0a5a1526052b2512150) = box30328_2_gram185_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x658386738563653263705310321063b886736072637031707130b310721063b872b5b1a571a586758765b3a26572a3726372a17231726072b052b271327065207120721072b571a5b0a5a1526052b2512150 box30328_2_gram185_run0_eq (box30328_2_gram185_run32_eq)

def box30328_2_gram185 : Tree 12 := .close 41 0x658386738563653263705310321063b886736072637031707130b310721063b872b5b1a571a586758765b3a26572a3726372a17231726072b052b271327065207120721072b571a5b0a5a1526052b2512150
private theorem box30328_2_gram185_checked : box30328_2_gram185.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram183_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram185_run (by decide +kernel)

def box30328_2_gram183 : Tree 12 := .split 10 0x713031203270807372a065b7b3a787b572b5ba75 0 5 (192488205575832) box30328_2_gram184 box30328_2_gram185
private theorem box30328_2_gram183_checked : box30328_2_gram183.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram179_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram183_run box30328_2_gram183_left_eq box30328_2_gram183_right_eq box30328_2_gram184_checked box30328_2_gram185_checked

def box30328_2_gram179 : Tree 12 := .split 1 0x6120 5 7 (-135273902871945) box30328_2_gram180 box30328_2_gram183
private theorem box30328_2_gram179_checked : box30328_2_gram179.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram178_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram179_run box30328_2_gram179_left_eq box30328_2_gram179_right_eq box30328_2_gram180_checked box30328_2_gram183_checked

private def box30328_2_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram178_right.bind (run row30328Orientation.signs 2 0x72a0a073))).map Grid.toRows)
private def box30328_2_gram186_run0 : Option (Grid 12) := box30328_2_gram186_run0Rows.map Grid.ofRows
private theorem box30328_2_gram186_run0_eq : (box30328_2_gram178_right.bind (run row30328Orientation.signs 2 0x72a0a073)) = box30328_2_gram186_run0 := by decide +kernel

private theorem box30328_2_gram186_run : box30328_2_gram178_right.bind (run row30328Orientation.signs 2 0x72a0a073) = box30328_2_gram186_run0 :=
  box30328_2_gram186_run0_eq

private def box30328_2_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram186_run0 0 0 5 7 (-135273902871945) false).map Grid.toRows)
private def box30328_2_gram186_left : Option (Grid 12) := box30328_2_gram186_leftRows.map Grid.ofRows
private theorem box30328_2_gram186_left_eq : splitChild? row30328Orientation.signs box30328_2_gram186_run0 0 0 5 7 (-135273902871945) false = box30328_2_gram186_left := by decide +kernel

private def box30328_2_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram186_run0 0 0 5 7 (-135273902871945) true).map Grid.toRows)
private def box30328_2_gram186_right : Option (Grid 12) := box30328_2_gram186_rightRows.map Grid.ofRows
private theorem box30328_2_gram186_right_eq : splitChild? row30328Orientation.signs box30328_2_gram186_run0 0 0 5 7 (-135273902871945) true = box30328_2_gram186_right := by decide +kernel

private def box30328_2_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram186_left.bind (run row30328Orientation.signs 29 0x317263b8a8b7b37663b8b376867063703270823071a580736372607287b0a1b072a072b5a0b58073b05287b0b2a0327072b5a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_2_gram187_run0 : Option (Grid 12) := box30328_2_gram187_run0Rows.map Grid.ofRows
private theorem box30328_2_gram187_run0_eq : (box30328_2_gram186_left.bind (run row30328Orientation.signs 29 0x317263b8a8b7b37663b8b376867063703270823071a580736372607287b0a1b072a072b5a0b58073b05287b0b2a0327072b5a0b5b0a5ba75b075)) = box30328_2_gram187_run0 := by decide +kernel

private theorem box30328_2_gram187_run : box30328_2_gram186_left.bind (run row30328Orientation.signs 29 0x317263b8a8b7b37663b8b376867063703270823071a580736372607287b0a1b072a072b5a0b58073b05287b0b2a0327072b5a0b5b0a5ba75b075) = box30328_2_gram187_run0 :=
  box30328_2_gram187_run0_eq

private def box30328_2_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram187_run0 0 0 0 5 (192488205575832) false).map Grid.toRows)
private def box30328_2_gram187_left : Option (Grid 12) := box30328_2_gram187_leftRows.map Grid.ofRows
private theorem box30328_2_gram187_left_eq : splitChild? row30328Orientation.signs box30328_2_gram187_run0 0 0 0 5 (192488205575832) false = box30328_2_gram187_left := by decide +kernel

private def box30328_2_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram187_run0 0 0 0 5 (192488205575832) true).map Grid.toRows)
private def box30328_2_gram187_right : Option (Grid 12) := box30328_2_gram187_rightRows.map Grid.ofRows
private theorem box30328_2_gram187_right_eq : splitChild? row30328Orientation.signs box30328_2_gram187_run0 0 0 0 5 (192488205575832) true = box30328_2_gram187_right := by decide +kernel

private def box30328_2_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram187_left.bind (run row30328Orientation.signs 32 0x85638653538285326532652063b882b6b3a58673875382536370b3105310321063b86072b0527251b2a082a0867031707130b310a0b5a853a37231726072b0527251a051215071305310))).map Grid.toRows)
private def box30328_2_gram188_run0 : Option (Grid 12) := box30328_2_gram188_run0Rows.map Grid.ofRows
private theorem box30328_2_gram188_run0_eq : (box30328_2_gram187_left.bind (run row30328Orientation.signs 32 0x85638653538285326532652063b882b6b3a58673875382536370b3105310321063b86072b0527251b2a082a0867031707130b310a0b5a853a37231726072b0527251a051215071305310)) = box30328_2_gram188_run0 := by decide +kernel

private def box30328_2_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram188_run0.bind (run row30328Orientation.signs 5 0x85638653538285326532))).map Grid.toRows)
private def box30328_2_gram188_run32 : Option (Grid 12) := box30328_2_gram188_run32Rows.map Grid.ofRows
private theorem box30328_2_gram188_run32_eq : (box30328_2_gram188_run0.bind (run row30328Orientation.signs 5 0x85638653538285326532)) = box30328_2_gram188_run32 := by decide +kernel

private theorem box30328_2_gram188_run : box30328_2_gram187_left.bind (run row30328Orientation.signs 37 0x85638653538285326532652063b882b6b3a58673875382536370b3105310321063b86072b0527251b2a082a0867031707130b310a0b5a853a37231726072b0527251a051215071305310) = box30328_2_gram188_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x85638653538285326532652063b882b6b3a58673875382536370b3105310321063b86072b0527251b2a082a0867031707130b310a0b5a853a37231726072b0527251a051215071305310 box30328_2_gram188_run0_eq (box30328_2_gram188_run32_eq)

def box30328_2_gram188 : Tree 12 := .close 37 0x85638653538285326532652063b882b6b3a58673875382536370b3105310321063b86072b0527251b2a082a0867031707130b310a0b5a853a37231726072b0527251a051215071305310
private theorem box30328_2_gram188_checked : box30328_2_gram188.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram187_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram188_run (by decide +kernel)

private def box30328_2_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram187_right.bind (run row30328Orientation.signs 32 0x807380528760763063b882b680b6b3a58673807387538253b052b27182a06370b310531063b8a0b5b1a5b0a58673a8538753b3a2a372a17231726072b052b27153703270725071502150))).map Grid.toRows)
private def box30328_2_gram189_run0 : Option (Grid 12) := box30328_2_gram189_run0Rows.map Grid.ofRows
private theorem box30328_2_gram189_run0_eq : (box30328_2_gram187_right.bind (run row30328Orientation.signs 32 0x807380528760763063b882b680b6b3a58673807387538253b052b27182a06370b310531063b8a0b5b1a5b0a58673a8538753b3a2a372a17231726072b052b27153703270725071502150)) = box30328_2_gram189_run0 := by decide +kernel

private def box30328_2_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram189_run0.bind (run row30328Orientation.signs 5 0x807380528760763063b8))).map Grid.toRows)
private def box30328_2_gram189_run32 : Option (Grid 12) := box30328_2_gram189_run32Rows.map Grid.ofRows
private theorem box30328_2_gram189_run32_eq : (box30328_2_gram189_run0.bind (run row30328Orientation.signs 5 0x807380528760763063b8)) = box30328_2_gram189_run32 := by decide +kernel

private theorem box30328_2_gram189_run : box30328_2_gram187_right.bind (run row30328Orientation.signs 37 0x807380528760763063b882b680b6b3a58673807387538253b052b27182a06370b310531063b8a0b5b1a5b0a58673a8538753b3a2a372a17231726072b052b27153703270725071502150) = box30328_2_gram189_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x807380528760763063b882b680b6b3a58673807387538253b052b27182a06370b310531063b8a0b5b1a5b0a58673a8538753b3a2a372a17231726072b052b27153703270725071502150 box30328_2_gram189_run0_eq (box30328_2_gram189_run32_eq)

def box30328_2_gram189 : Tree 12 := .close 37 0x807380528760763063b882b680b6b3a58673807387538253b052b27182a06370b310531063b8a0b5b1a5b0a58673a8538753b3a2a372a17231726072b052b27153703270725071502150
private theorem box30328_2_gram189_checked : box30328_2_gram189.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram187_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram189_run (by decide +kernel)

def box30328_2_gram187 : Tree 12 := .split 29 0x317263b8a8b7b37663b8b376867063703270823071a580736372607287b0a1b072a072b5a0b58073b05287b0b2a0327072b5a0b5b0a5ba75b075 0 5 (192488205575832) box30328_2_gram188 box30328_2_gram189
private theorem box30328_2_gram187_checked : box30328_2_gram187.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram186_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram187_run box30328_2_gram187_left_eq box30328_2_gram187_right_eq box30328_2_gram188_checked box30328_2_gram189_checked

private def box30328_2_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram186_right.bind (run row30328Orientation.signs 32 0x63b8b376a2b572b5867331726072b27172a0637032708230713063b8b376a2b572b5a0b56072b052b271b07172b5b1a571a5a17586733172b27172a063703270713063b8a1b7b37672b5a0b5b1a571a531726072b052b27172a0637032707130a1b772b5a0b571a531726072b052b271713063b8a1b771a5a172317232707130b37672b571a58675a1723172b2a072a0637032707130652072b5a0b571a5a17231726072b052b2a072a03270713072b5a0b571a5b0a5a1723172b052b2a072a032707130312072b5a0b5b052b2a0327072b5a0b5b0a580736372b052b2a072a0327065b7b3a7b0a787b572b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_2_gram190_run0 : Option (Grid 12) := box30328_2_gram190_run0Rows.map Grid.ofRows
private theorem box30328_2_gram190_run0_eq : (box30328_2_gram186_right.bind (run row30328Orientation.signs 32 0x63b8b376a2b572b5867331726072b27172a0637032708230713063b8b376a2b572b5a0b56072b052b271b07172b5b1a571a5a17586733172b27172a063703270713063b8a1b7b37672b5a0b5b1a571a531726072b052b27172a0637032707130a1b772b5a0b571a531726072b052b271713063b8a1b771a5a172317232707130b37672b571a58675a1723172b2a072a0637032707130652072b5a0b571a5a17231726072b052b2a072a03270713072b5a0b571a5b0a5a1723172b052b2a072a032707130312072b5a0b5b052b2a0327072b5a0b5b0a580736372b052b2a072a0327065b7b3a7b0a787b572b5a0b571a5b0a5ba75)) = box30328_2_gram190_run0 := by decide +kernel

private def box30328_2_gram190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram190_run0.bind (run row30328Orientation.signs 32 0x63b8b376a2b572b5867331726072b27172a0637032708230713063b8b376a2b572b5a0b56072b052b271b07172b5b1a571a5a17586733172b27172a063703270713063b8a1b7b37672b5a0b5b1a571a531726072b052b27172a0637032707130a1b772b5a0b571a531726072b052b271713063b8a1b771a5a172317232707130b37672b571a58675a1723172b2a072a0637032707130652072b5a0b571a5a17231726072b052b2a072a03270713072b5a0b571a5))).map Grid.toRows)
private def box30328_2_gram190_run32 : Option (Grid 12) := box30328_2_gram190_run32Rows.map Grid.ofRows
private theorem box30328_2_gram190_run32_eq : (box30328_2_gram190_run0.bind (run row30328Orientation.signs 32 0x63b8b376a2b572b5867331726072b27172a0637032708230713063b8b376a2b572b5a0b56072b052b271b07172b5b1a571a5a17586733172b27172a063703270713063b8a1b7b37672b5a0b5b1a571a531726072b052b27172a0637032707130a1b772b5a0b571a531726072b052b271713063b8a1b771a5a172317232707130b37672b571a58675a1723172b2a072a0637032707130652072b5a0b571a5a17231726072b052b2a072a03270713072b5a0b571a5)) = box30328_2_gram190_run32 := by decide +kernel

private def box30328_2_gram190_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram190_run32.bind (run row30328Orientation.signs 32 0x63b8b376a2b572b5867331726072b27172a0637032708230713063b8b376a2b572b5a0b56072b052b271b07172b5b1a571a5a17586733172b27172a063703270713063b8a1b7b37672b5a0b5b1a571a531726072b052b27172a0637032707130a1b772b5a0b571a531726072b052b271713063b8))).map Grid.toRows)
private def box30328_2_gram190_run64 : Option (Grid 12) := box30328_2_gram190_run64Rows.map Grid.ofRows
private theorem box30328_2_gram190_run64_eq : (box30328_2_gram190_run32.bind (run row30328Orientation.signs 32 0x63b8b376a2b572b5867331726072b27172a0637032708230713063b8b376a2b572b5a0b56072b052b271b07172b5b1a571a5a17586733172b27172a063703270713063b8a1b7b37672b5a0b5b1a571a531726072b052b27172a0637032707130a1b772b5a0b571a531726072b052b271713063b8)) = box30328_2_gram190_run64 := by decide +kernel

private def box30328_2_gram190_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram190_run64.bind (run row30328Orientation.signs 26 0x63b8b376a2b572b5867331726072b27172a0637032708230713063b8b376a2b572b5a0b56072b052b271b07172b5b1a571a5a175))).map Grid.toRows)
private def box30328_2_gram190_run96 : Option (Grid 12) := box30328_2_gram190_run96Rows.map Grid.ofRows
private theorem box30328_2_gram190_run96_eq : (box30328_2_gram190_run64.bind (run row30328Orientation.signs 26 0x63b8b376a2b572b5867331726072b27172a0637032708230713063b8b376a2b572b5a0b56072b052b271b07172b5b1a571a5a175)) = box30328_2_gram190_run96 := by decide +kernel

private theorem box30328_2_gram190_run : box30328_2_gram186_right.bind (run row30328Orientation.signs 122 0x63b8b376a2b572b5867331726072b27172a0637032708230713063b8b376a2b572b5a0b56072b052b271b07172b5b1a571a5a17586733172b27172a063703270713063b8a1b7b37672b5a0b5b1a571a531726072b052b27172a0637032707130a1b772b5a0b571a531726072b052b271713063b8a1b771a5a172317232707130b37672b571a58675a1723172b2a072a0637032707130652072b5a0b571a5a17231726072b052b2a072a03270713072b5a0b571a5b0a5a1723172b052b2a072a032707130312072b5a0b5b052b2a0327072b5a0b5b0a580736372b052b2a072a0327065b7b3a7b0a787b572b5a0b571a5b0a5ba75) = box30328_2_gram190_run96 :=
  run_from_eq row30328Orientation.signs 32 90 0x63b8b376a2b572b5867331726072b27172a0637032708230713063b8b376a2b572b5a0b56072b052b271b07172b5b1a571a5a17586733172b27172a063703270713063b8a1b7b37672b5a0b5b1a571a531726072b052b27172a0637032707130a1b772b5a0b571a531726072b052b271713063b8a1b771a5a172317232707130b37672b571a58675a1723172b2a072a0637032707130652072b5a0b571a5a17231726072b052b2a072a03270713072b5a0b571a5b0a5a1723172b052b2a072a032707130312072b5a0b5b052b2a0327072b5a0b5b0a580736372b052b2a072a0327065b7b3a7b0a787b572b5a0b571a5b0a5ba75 box30328_2_gram190_run0_eq (run_from_eq row30328Orientation.signs 32 58 0x63b8b376a2b572b5867331726072b27172a0637032708230713063b8b376a2b572b5a0b56072b052b271b07172b5b1a571a5a17586733172b27172a063703270713063b8a1b7b37672b5a0b5b1a571a531726072b052b27172a0637032707130a1b772b5a0b571a531726072b052b271713063b8a1b771a5a172317232707130b37672b571a58675a1723172b2a072a0637032707130652072b5a0b571a5a17231726072b052b2a072a03270713072b5a0b571a5 box30328_2_gram190_run32_eq (run_from_eq row30328Orientation.signs 32 26 0x63b8b376a2b572b5867331726072b27172a0637032708230713063b8b376a2b572b5a0b56072b052b271b07172b5b1a571a5a17586733172b27172a063703270713063b8a1b7b37672b5a0b5b1a571a531726072b052b27172a0637032707130a1b772b5a0b571a531726072b052b271713063b8 box30328_2_gram190_run64_eq (box30328_2_gram190_run96_eq)))

private def box30328_2_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram190_run96 0 0 0 5 (192488205575832) false).map Grid.toRows)
private def box30328_2_gram190_left : Option (Grid 12) := box30328_2_gram190_leftRows.map Grid.ofRows
private theorem box30328_2_gram190_left_eq : splitChild? row30328Orientation.signs box30328_2_gram190_run96 0 0 0 5 (192488205575832) false = box30328_2_gram190_left := by decide +kernel

private def box30328_2_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram190_run96 0 0 0 5 (192488205575832) true).map Grid.toRows)
private def box30328_2_gram190_right : Option (Grid 12) := box30328_2_gram190_rightRows.map Grid.ofRows
private theorem box30328_2_gram190_right_eq : splitChild? row30328Orientation.signs box30328_2_gram190_run96 0 0 0 5 (192488205575832) true = box30328_2_gram190_right := by decide +kernel

private def box30328_2_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram190_left.bind (run row30328Orientation.signs 23 0x763063b8607386536072653272a0b3105310321063b8b376b1a5a1758673b052b071b251a0516370317021507130))).map Grid.toRows)
private def box30328_2_gram191_run0 : Option (Grid 12) := box30328_2_gram191_run0Rows.map Grid.ofRows
private theorem box30328_2_gram191_run0_eq : (box30328_2_gram190_left.bind (run row30328Orientation.signs 23 0x763063b8607386536072653272a0b3105310321063b8b376b1a5a1758673b052b071b251a0516370317021507130)) = box30328_2_gram191_run0 := by decide +kernel

private theorem box30328_2_gram191_run : box30328_2_gram190_left.bind (run row30328Orientation.signs 23 0x763063b8607386536072653272a0b3105310321063b8b376b1a5a1758673b052b071b251a0516370317021507130) = box30328_2_gram191_run0 :=
  box30328_2_gram191_run0_eq

def box30328_2_gram191 : Tree 12 := .close 23 0x763063b8607386536072653272a0b3105310321063b8b376b1a5a1758673b052b071b251a0516370317021507130
private theorem box30328_2_gram191_checked : box30328_2_gram191.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram190_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram191_run (by decide +kernel)

private def box30328_2_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram190_right.bind (run row30328Orientation.signs 32 0x8532852082b680b63276638580736073865382536072b0526532b25182a072a063705310321063b8a8b7b376a2b5a0b5b1a58675a17587656072b052b25172a063703170215071306520))).map Grid.toRows)
private def box30328_2_gram192_run0 : Option (Grid 12) := box30328_2_gram192_run0Rows.map Grid.ofRows
private theorem box30328_2_gram192_run0_eq : (box30328_2_gram190_right.bind (run row30328Orientation.signs 32 0x8532852082b680b63276638580736073865382536072b0526532b25182a072a063705310321063b8a8b7b376a2b5a0b5b1a58675a17587656072b052b25172a063703170215071306520)) = box30328_2_gram192_run0 := by decide +kernel

private def box30328_2_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram192_run0.bind (run row30328Orientation.signs 5 0x8532852082b680b63276))).map Grid.toRows)
private def box30328_2_gram192_run32 : Option (Grid 12) := box30328_2_gram192_run32Rows.map Grid.ofRows
private theorem box30328_2_gram192_run32_eq : (box30328_2_gram192_run0.bind (run row30328Orientation.signs 5 0x8532852082b680b63276)) = box30328_2_gram192_run32 := by decide +kernel

private theorem box30328_2_gram192_run : box30328_2_gram190_right.bind (run row30328Orientation.signs 37 0x8532852082b680b63276638580736073865382536072b0526532b25182a072a063705310321063b8a8b7b376a2b5a0b5b1a58675a17587656072b052b25172a063703170215071306520) = box30328_2_gram192_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x8532852082b680b63276638580736073865382536072b0526532b25182a072a063705310321063b8a8b7b376a2b5a0b5b1a58675a17587656072b052b25172a063703170215071306520 box30328_2_gram192_run0_eq (box30328_2_gram192_run32_eq)

def box30328_2_gram192 : Tree 12 := .close 37 0x8532852082b680b63276638580736073865382536072b0526532b25182a072a063705310321063b8a8b7b376a2b5a0b5b1a58675a17587656072b052b25172a063703170215071306520
private theorem box30328_2_gram192_checked : box30328_2_gram192.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram190_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram192_run (by decide +kernel)

def box30328_2_gram190 : Tree 12 := .split 122 0x63b8b376a2b572b5867331726072b27172a0637032708230713063b8b376a2b572b5a0b56072b052b271b07172b5b1a571a5a17586733172b27172a063703270713063b8a1b7b37672b5a0b5b1a571a531726072b052b27172a0637032707130a1b772b5a0b571a531726072b052b271713063b8a1b771a5a172317232707130b37672b571a58675a1723172b2a072a0637032707130652072b5a0b571a5a17231726072b052b2a072a03270713072b5a0b571a5b0a5a1723172b052b2a072a032707130312072b5a0b5b052b2a0327072b5a0b5b0a580736372b052b2a072a0327065b7b3a7b0a787b572b5a0b571a5b0a5ba75 0 5 (192488205575832) box30328_2_gram191 box30328_2_gram192
private theorem box30328_2_gram190_checked : box30328_2_gram190.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram186_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram190_run box30328_2_gram190_left_eq box30328_2_gram190_right_eq box30328_2_gram191_checked box30328_2_gram192_checked

def box30328_2_gram186 : Tree 12 := .split 2 0x72a0a073 5 7 (-135273902871945) box30328_2_gram187 box30328_2_gram190
private theorem box30328_2_gram186_checked : box30328_2_gram186.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram178_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram186_run box30328_2_gram186_left_eq box30328_2_gram186_right_eq box30328_2_gram187_checked box30328_2_gram190_checked

def box30328_2_gram178 : Tree 12 := .split 4 0xa152b052b2512150 0 7 (85803722768117) box30328_2_gram179 box30328_2_gram186
theorem box30328_2_gram178_checked : box30328_2_gram178.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram166_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram178_run box30328_2_gram178_left_eq box30328_2_gram178_right_eq box30328_2_gram179_checked box30328_2_gram186_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
