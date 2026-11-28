module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.Bounds

/-! # Gram checks for row 30328 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_1_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram158_right.bind (run row30328Orientation.signs 5 0xa152b052a052b2512150))).map Grid.toRows)
private def box30328_1_gram170_run0 : Option (Grid 12) := box30328_1_gram170_run0Rows.map Grid.ofRows
private theorem box30328_1_gram170_run0_eq : (box30328_1_gram158_right.bind (run row30328Orientation.signs 5 0xa152b052a052b2512150)) = box30328_1_gram170_run0 := by decide +kernel

private theorem box30328_1_gram170_run : box30328_1_gram158_right.bind (run row30328Orientation.signs 5 0xa152b052a052b2512150) = box30328_1_gram170_run0 :=
  box30328_1_gram170_run0_eq

private def box30328_1_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram170_run0 0 0 0 7 (85399659460456) false).map Grid.toRows)
private def box30328_1_gram170_left : Option (Grid 12) := box30328_1_gram170_leftRows.map Grid.ofRows
private theorem box30328_1_gram170_left_eq : splitChild? row30328Orientation.signs box30328_1_gram170_run0 0 0 0 7 (85399659460456) false = box30328_1_gram170_left := by decide +kernel

private def box30328_1_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram170_run0 0 0 0 7 (85399659460456) true).map Grid.toRows)
private def box30328_1_gram170_right : Option (Grid 12) := box30328_1_gram170_rightRows.map Grid.ofRows
private theorem box30328_1_gram170_right_eq : splitChild? row30328Orientation.signs box30328_1_gram170_run0 0 0 0 7 (85399659460456) true = box30328_1_gram170_right := by decide +kernel

private def box30328_1_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram170_left.bind (run row30328Orientation.signs 1 0x6120))).map Grid.toRows)
private def box30328_1_gram171_run0 : Option (Grid 12) := box30328_1_gram171_run0Rows.map Grid.ofRows
private theorem box30328_1_gram171_run0_eq : (box30328_1_gram170_left.bind (run row30328Orientation.signs 1 0x6120)) = box30328_1_gram171_run0 := by decide +kernel

private theorem box30328_1_gram171_run : box30328_1_gram170_left.bind (run row30328Orientation.signs 1 0x6120) = box30328_1_gram171_run0 :=
  box30328_1_gram171_run0_eq

private def box30328_1_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram171_run0 0 0 5 7 (-134823739128203) false).map Grid.toRows)
private def box30328_1_gram171_left : Option (Grid 12) := box30328_1_gram171_leftRows.map Grid.ofRows
private theorem box30328_1_gram171_left_eq : splitChild? row30328Orientation.signs box30328_1_gram171_run0 0 0 5 7 (-134823739128203) false = box30328_1_gram171_left := by decide +kernel

private def box30328_1_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram171_run0 0 0 5 7 (-134823739128203) true).map Grid.toRows)
private def box30328_1_gram171_right : Option (Grid 12) := box30328_1_gram171_rightRows.map Grid.ofRows
private theorem box30328_1_gram171_right_eq : splitChild? row30328Orientation.signs box30328_1_gram171_run0 0 0 5 7 (-134823739128203) true = box30328_1_gram171_right := by decide +kernel

private def box30328_1_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram171_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_1_gram172_run0 : Option (Grid 12) := box30328_1_gram172_run0Rows.map Grid.ofRows
private theorem box30328_1_gram172_run0_eq : (box30328_1_gram171_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_1_gram172_run0 := by decide +kernel

private theorem box30328_1_gram172_run : box30328_1_gram171_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_1_gram172_run0 :=
  box30328_1_gram172_run0_eq

private def box30328_1_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram172_run0 0 0 0 5 (192281553086947) false).map Grid.toRows)
private def box30328_1_gram172_left : Option (Grid 12) := box30328_1_gram172_leftRows.map Grid.ofRows
private theorem box30328_1_gram172_left_eq : splitChild? row30328Orientation.signs box30328_1_gram172_run0 0 0 0 5 (192281553086947) false = box30328_1_gram172_left := by decide +kernel

private def box30328_1_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram172_run0 0 0 0 5 (192281553086947) true).map Grid.toRows)
private def box30328_1_gram172_right : Option (Grid 12) := box30328_1_gram172_rightRows.map Grid.ofRows
private theorem box30328_1_gram172_right_eq : splitChild? row30328Orientation.signs box30328_1_gram172_run0 0 0 0 5 (192281553086947) true = box30328_1_gram172_right := by decide +kernel

private def box30328_1_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram172_left.bind (run row30328Orientation.signs 32 0x61a9a672a17291726172a6b071b072a0a2b597a2a0726072b052b271b071a05171b0721092a672b5b1a571a5a172b052b2717120721072b571a5b0a5a1b2b2a12150))).map Grid.toRows)
private def box30328_1_gram173_run0 : Option (Grid 12) := box30328_1_gram173_run0Rows.map Grid.ofRows
private theorem box30328_1_gram173_run0_eq : (box30328_1_gram172_left.bind (run row30328Orientation.signs 32 0x61a9a672a17291726172a6b071b072a0a2b597a2a0726072b052b271b071a05171b0721092a672b5b1a571a5a172b052b2717120721072b571a5b0a5a1b2b2a12150)) = box30328_1_gram173_run0 := by decide +kernel

private def box30328_1_gram173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram173_run0.bind (run row30328Orientation.signs 1 0x61a9))).map Grid.toRows)
private def box30328_1_gram173_run32 : Option (Grid 12) := box30328_1_gram173_run32Rows.map Grid.ofRows
private theorem box30328_1_gram173_run32_eq : (box30328_1_gram173_run0.bind (run row30328Orientation.signs 1 0x61a9)) = box30328_1_gram173_run32 := by decide +kernel

private theorem box30328_1_gram173_run : box30328_1_gram172_left.bind (run row30328Orientation.signs 33 0x61a9a672a17291726172a6b071b072a0a2b597a2a0726072b052b271b071a05171b0721092a672b5b1a571a5a172b052b2717120721072b571a5b0a5a1b2b2a12150) = box30328_1_gram173_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x61a9a672a17291726172a6b071b072a0a2b597a2a0726072b052b271b071a05171b0721092a672b5b1a571a5a172b052b2717120721072b571a5b0a5a1b2b2a12150 box30328_1_gram173_run0_eq (box30328_1_gram173_run32_eq)

def box30328_1_gram173 : Tree 12 := .close 33 0x61a9a672a17291726172a6b071b072a0a2b597a2a0726072b052b271b071a05171b0721092a672b5b1a571a5a172b052b2717120721072b571a5b0a5a1b2b2a12150
private theorem box30328_1_gram173_checked : box30328_1_gram173.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram172_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram173_run (by decide +kernel)

private def box30328_1_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram172_right.bind (run row30328Orientation.signs 32 0x763063b8b3a586536072653272a0b3105310321063b8a2b5b3a5b1a58673b052b071a051ba21a1b071b0b2a063703170b310531063b8b1a586758765a1723172a07260727152b052b271b0717251a051ba21a1b0327071306520b310721072b5a0b571a56372a17231726072b052b271b07132707120721072b571a5b0a5a152b2512150))).map Grid.toRows)
private def box30328_1_gram174_run0 : Option (Grid 12) := box30328_1_gram174_run0Rows.map Grid.ofRows
private theorem box30328_1_gram174_run0_eq : (box30328_1_gram172_right.bind (run row30328Orientation.signs 32 0x763063b8b3a586536072653272a0b3105310321063b8a2b5b3a5b1a58673b052b071a051ba21a1b071b0b2a063703170b310531063b8b1a586758765a1723172a07260727152b052b271b0717251a051ba21a1b0327071306520b310721072b5a0b571a56372a17231726072b052b271b07132707120721072b571a5b0a5a152b2512150)) = box30328_1_gram174_run0 := by decide +kernel

private def box30328_1_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram174_run0.bind (run row30328Orientation.signs 32 0x763063b8b3a586536072653272a0b3105310321063b8a2b5b3a5b1a58673b052b071a051ba21a1b071b0b2a063703170b310531063b8b1a586758765a1723172a0726072))).map Grid.toRows)
private def box30328_1_gram174_run32 : Option (Grid 12) := box30328_1_gram174_run32Rows.map Grid.ofRows
private theorem box30328_1_gram174_run32_eq : (box30328_1_gram174_run0.bind (run row30328Orientation.signs 32 0x763063b8b3a586536072653272a0b3105310321063b8a2b5b3a5b1a58673b052b071a051ba21a1b071b0b2a063703170b310531063b8b1a586758765a1723172a0726072)) = box30328_1_gram174_run32 := by decide +kernel

private def box30328_1_gram174_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram174_run32.bind (run row30328Orientation.signs 2 0x763063b8))).map Grid.toRows)
private def box30328_1_gram174_run64 : Option (Grid 12) := box30328_1_gram174_run64Rows.map Grid.ofRows
private theorem box30328_1_gram174_run64_eq : (box30328_1_gram174_run32.bind (run row30328Orientation.signs 2 0x763063b8)) = box30328_1_gram174_run64 := by decide +kernel

private theorem box30328_1_gram174_run : box30328_1_gram172_right.bind (run row30328Orientation.signs 66 0x763063b8b3a586536072653272a0b3105310321063b8a2b5b3a5b1a58673b052b071a051ba21a1b071b0b2a063703170b310531063b8b1a586758765a1723172a07260727152b052b271b0717251a051ba21a1b0327071306520b310721072b5a0b571a56372a17231726072b052b271b07132707120721072b571a5b0a5a152b2512150) = box30328_1_gram174_run64 :=
  run_from_eq row30328Orientation.signs 32 34 0x763063b8b3a586536072653272a0b3105310321063b8a2b5b3a5b1a58673b052b071a051ba21a1b071b0b2a063703170b310531063b8b1a586758765a1723172a07260727152b052b271b0717251a051ba21a1b0327071306520b310721072b5a0b571a56372a17231726072b052b271b07132707120721072b571a5b0a5a152b2512150 box30328_1_gram174_run0_eq (run_from_eq row30328Orientation.signs 32 2 0x763063b8b3a586536072653272a0b3105310321063b8a2b5b3a5b1a58673b052b071a051ba21a1b071b0b2a063703170b310531063b8b1a586758765a1723172a0726072 box30328_1_gram174_run32_eq (box30328_1_gram174_run64_eq))

def box30328_1_gram174 : Tree 12 := .close 66 0x763063b8b3a586536072653272a0b3105310321063b8a2b5b3a5b1a58673b052b071a051ba21a1b071b0b2a063703170b310531063b8b1a586758765a1723172a07260727152b052b271b0717251a051ba21a1b0327071306520b310721072b5a0b571a56372a17231726072b052b271b07132707120721072b571a5b0a5a152b2512150
private theorem box30328_1_gram174_checked : box30328_1_gram174.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram172_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram174_run (by decide +kernel)

def box30328_1_gram172 : Tree 12 := .split 1 0xba75 0 5 (192281553086947) box30328_1_gram173 box30328_1_gram174
private theorem box30328_1_gram172_checked : box30328_1_gram172.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram171_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram172_run box30328_1_gram172_left_eq box30328_1_gram172_right_eq box30328_1_gram173_checked box30328_1_gram174_checked

private def box30328_1_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram171_right.bind (run row30328Orientation.signs 8 0x71303120327072a065b7b3a772b5ba75))).map Grid.toRows)
private def box30328_1_gram175_run0 : Option (Grid 12) := box30328_1_gram175_run0Rows.map Grid.ofRows
private theorem box30328_1_gram175_run0_eq : (box30328_1_gram171_right.bind (run row30328Orientation.signs 8 0x71303120327072a065b7b3a772b5ba75)) = box30328_1_gram175_run0 := by decide +kernel

private theorem box30328_1_gram175_run : box30328_1_gram171_right.bind (run row30328Orientation.signs 8 0x71303120327072a065b7b3a772b5ba75) = box30328_1_gram175_run0 :=
  box30328_1_gram175_run0_eq

private def box30328_1_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram175_run0 0 0 0 5 (192281553086947) false).map Grid.toRows)
private def box30328_1_gram175_left : Option (Grid 12) := box30328_1_gram175_leftRows.map Grid.ofRows
private theorem box30328_1_gram175_left_eq : splitChild? row30328Orientation.signs box30328_1_gram175_run0 0 0 0 5 (192281553086947) false = box30328_1_gram175_left := by decide +kernel

private def box30328_1_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram175_run0 0 0 0 5 (192281553086947) true).map Grid.toRows)
private def box30328_1_gram175_right : Option (Grid 12) := box30328_1_gram175_rightRows.map Grid.ofRows
private theorem box30328_1_gram175_right_eq : splitChild? row30328Orientation.signs box30328_1_gram175_run0 0 0 0 5 (192281553086947) true = box30328_1_gram175_right := by decide +kernel

private def box30328_1_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram175_left.bind (run row30328Orientation.signs 32 0x706576836583708380a285726572a8328732a0516370327087305310721063b8a8b782b680b6a2b572b571a58675b275a1758765b3a26572a3726372a1723172a0726072b052b27132707120721072b571a5a152b2512150))).map Grid.toRows)
private def box30328_1_gram176_run0 : Option (Grid 12) := box30328_1_gram176_run0Rows.map Grid.ofRows
private theorem box30328_1_gram176_run0_eq : (box30328_1_gram175_left.bind (run row30328Orientation.signs 32 0x706576836583708380a285726572a8328732a0516370327087305310721063b8a8b782b680b6a2b572b571a58675b275a1758765b3a26572a3726372a1723172a0726072b052b27132707120721072b571a5a152b2512150)) = box30328_1_gram176_run0 := by decide +kernel

private def box30328_1_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram176_run0.bind (run row30328Orientation.signs 12 0x706576836583708380a285726572a8328732a05163703270))).map Grid.toRows)
private def box30328_1_gram176_run32 : Option (Grid 12) := box30328_1_gram176_run32Rows.map Grid.ofRows
private theorem box30328_1_gram176_run32_eq : (box30328_1_gram176_run0.bind (run row30328Orientation.signs 12 0x706576836583708380a285726572a8328732a05163703270)) = box30328_1_gram176_run32 := by decide +kernel

private theorem box30328_1_gram176_run : box30328_1_gram175_left.bind (run row30328Orientation.signs 44 0x706576836583708380a285726572a8328732a0516370327087305310721063b8a8b782b680b6a2b572b571a58675b275a1758765b3a26572a3726372a1723172a0726072b052b27132707120721072b571a5a152b2512150) = box30328_1_gram176_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x706576836583708380a285726572a8328732a0516370327087305310721063b8a8b782b680b6a2b572b571a58675b275a1758765b3a26572a3726372a1723172a0726072b052b27132707120721072b571a5a152b2512150 box30328_1_gram176_run0_eq (box30328_1_gram176_run32_eq)

def box30328_1_gram176 : Tree 12 := .close 44 0x706576836583708380a285726572a8328732a0516370327087305310721063b8a8b782b680b6a2b572b571a58675b275a1758765b3a26572a3726372a1723172a0726072b052b27132707120721072b571a5a152b2512150
private theorem box30328_1_gram176_checked : box30328_1_gram176.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram175_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram176_run (by decide +kernel)

private def box30328_1_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram175_right.bind (run row30328Orientation.signs 32 0x76535382857287326532827087608730321063b882b680b6807386536072b052b271b071637031706520b3105310721063b872b5b1a571a586758765b3a26572a3726372a17231726072b052b271327065207120721072b571a5a1526052b2512150))).map Grid.toRows)
private def box30328_1_gram177_run0 : Option (Grid 12) := box30328_1_gram177_run0Rows.map Grid.ofRows
private theorem box30328_1_gram177_run0_eq : (box30328_1_gram175_right.bind (run row30328Orientation.signs 32 0x76535382857287326532827087608730321063b882b680b6807386536072b052b271b071637031706520b3105310721063b872b5b1a571a586758765b3a26572a3726372a17231726072b052b271327065207120721072b571a5a1526052b2512150)) = box30328_1_gram177_run0 := by decide +kernel

private def box30328_1_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram177_run0.bind (run row30328Orientation.signs 17 0x76535382857287326532827087608730321063b882b680b6807386536072b052b271))).map Grid.toRows)
private def box30328_1_gram177_run32 : Option (Grid 12) := box30328_1_gram177_run32Rows.map Grid.ofRows
private theorem box30328_1_gram177_run32_eq : (box30328_1_gram177_run0.bind (run row30328Orientation.signs 17 0x76535382857287326532827087608730321063b882b680b6807386536072b052b271)) = box30328_1_gram177_run32 := by decide +kernel

private theorem box30328_1_gram177_run : box30328_1_gram175_right.bind (run row30328Orientation.signs 49 0x76535382857287326532827087608730321063b882b680b6807386536072b052b271b071637031706520b3105310721063b872b5b1a571a586758765b3a26572a3726372a17231726072b052b271327065207120721072b571a5a1526052b2512150) = box30328_1_gram177_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x76535382857287326532827087608730321063b882b680b6807386536072b052b271b071637031706520b3105310721063b872b5b1a571a586758765b3a26572a3726372a17231726072b052b271327065207120721072b571a5a1526052b2512150 box30328_1_gram177_run0_eq (box30328_1_gram177_run32_eq)

def box30328_1_gram177 : Tree 12 := .close 49 0x76535382857287326532827087608730321063b882b680b6807386536072b052b271b071637031706520b3105310721063b872b5b1a571a586758765b3a26572a3726372a17231726072b052b271327065207120721072b571a5a1526052b2512150
private theorem box30328_1_gram177_checked : box30328_1_gram177.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram175_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram177_run (by decide +kernel)

def box30328_1_gram175 : Tree 12 := .split 8 0x71303120327072a065b7b3a772b5ba75 0 5 (192281553086947) box30328_1_gram176 box30328_1_gram177
private theorem box30328_1_gram175_checked : box30328_1_gram175.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram171_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram175_run box30328_1_gram175_left_eq box30328_1_gram175_right_eq box30328_1_gram176_checked box30328_1_gram177_checked

def box30328_1_gram171 : Tree 12 := .split 1 0x6120 5 7 (-134823739128203) box30328_1_gram172 box30328_1_gram175
private theorem box30328_1_gram171_checked : box30328_1_gram171.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram170_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram171_run box30328_1_gram171_left_eq box30328_1_gram171_right_eq box30328_1_gram172_checked box30328_1_gram175_checked

private def box30328_1_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram170_right.bind (run row30328Orientation.signs 2 0x72a0a073))).map Grid.toRows)
private def box30328_1_gram178_run0 : Option (Grid 12) := box30328_1_gram178_run0Rows.map Grid.ofRows
private theorem box30328_1_gram178_run0_eq : (box30328_1_gram170_right.bind (run row30328Orientation.signs 2 0x72a0a073)) = box30328_1_gram178_run0 := by decide +kernel

private theorem box30328_1_gram178_run : box30328_1_gram170_right.bind (run row30328Orientation.signs 2 0x72a0a073) = box30328_1_gram178_run0 :=
  box30328_1_gram178_run0_eq

private def box30328_1_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram178_run0 0 0 5 7 (-134823739128203) false).map Grid.toRows)
private def box30328_1_gram178_left : Option (Grid 12) := box30328_1_gram178_leftRows.map Grid.ofRows
private theorem box30328_1_gram178_left_eq : splitChild? row30328Orientation.signs box30328_1_gram178_run0 0 0 5 7 (-134823739128203) false = box30328_1_gram178_left := by decide +kernel

private def box30328_1_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram178_run0 0 0 5 7 (-134823739128203) true).map Grid.toRows)
private def box30328_1_gram178_right : Option (Grid 12) := box30328_1_gram178_rightRows.map Grid.ofRows
private theorem box30328_1_gram178_right_eq : splitChild? row30328Orientation.signs box30328_1_gram178_run0 0 0 5 7 (-134823739128203) true = box30328_1_gram178_right := by decide +kernel

private def box30328_1_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram178_left.bind (run row30328Orientation.signs 32 0x60727251a1b0713063b8b3103172b052b2a072a08670327082307130a0b571a58073637231726072b05287b0a1b0b2a072a032707130312072b5a0b571a58073b05287b0a1b0b2a03270b0a772b5a0b5b0a5ba75))).map Grid.toRows)
private def box30328_1_gram179_run0 : Option (Grid 12) := box30328_1_gram179_run0Rows.map Grid.ofRows
private theorem box30328_1_gram179_run0_eq : (box30328_1_gram178_left.bind (run row30328Orientation.signs 32 0x60727251a1b0713063b8b3103172b052b2a072a08670327082307130a0b571a58073637231726072b05287b0a1b0b2a072a032707130312072b5a0b571a58073b05287b0a1b0b2a03270b0a772b5a0b5b0a5ba75)) = box30328_1_gram179_run0 := by decide +kernel

private def box30328_1_gram179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram179_run0.bind (run row30328Orientation.signs 10 0x60727251a1b0713063b8b3103172b052b2a072a0))).map Grid.toRows)
private def box30328_1_gram179_run32 : Option (Grid 12) := box30328_1_gram179_run32Rows.map Grid.ofRows
private theorem box30328_1_gram179_run32_eq : (box30328_1_gram179_run0.bind (run row30328Orientation.signs 10 0x60727251a1b0713063b8b3103172b052b2a072a0)) = box30328_1_gram179_run32 := by decide +kernel

private theorem box30328_1_gram179_run : box30328_1_gram178_left.bind (run row30328Orientation.signs 42 0x60727251a1b0713063b8b3103172b052b2a072a08670327082307130a0b571a58073637231726072b05287b0a1b0b2a072a032707130312072b5a0b571a58073b05287b0a1b0b2a03270b0a772b5a0b5b0a5ba75) = box30328_1_gram179_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x60727251a1b0713063b8b3103172b052b2a072a08670327082307130a0b571a58073637231726072b05287b0a1b0b2a072a032707130312072b5a0b571a58073b05287b0a1b0b2a03270b0a772b5a0b5b0a5ba75 box30328_1_gram179_run0_eq (box30328_1_gram179_run32_eq)

private def box30328_1_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram179_run32 0 0 0 5 (192281553086947) false).map Grid.toRows)
private def box30328_1_gram179_left : Option (Grid 12) := box30328_1_gram179_leftRows.map Grid.ofRows
private theorem box30328_1_gram179_left_eq : splitChild? row30328Orientation.signs box30328_1_gram179_run32 0 0 0 5 (192281553086947) false = box30328_1_gram179_left := by decide +kernel

private def box30328_1_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram179_run32 0 0 0 5 (192281553086947) true).map Grid.toRows)
private def box30328_1_gram179_right : Option (Grid 12) := box30328_1_gram179_rightRows.map Grid.ofRows
private theorem box30328_1_gram179_right_eq : splitChild? row30328Orientation.signs box30328_1_gram179_run32 0 0 0 5 (192281553086947) true = box30328_1_gram179_right := by decide +kernel

private def box30328_1_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram179_left.bind (run row30328Orientation.signs 29 0x8563865365825382853263b882b6b3a586738753825382a065205310321063b8a8b7a0b5867063703170b310a85331726072b052725121505310))).map Grid.toRows)
private def box30328_1_gram180_run0 : Option (Grid 12) := box30328_1_gram180_run0Rows.map Grid.ofRows
private theorem box30328_1_gram180_run0_eq : (box30328_1_gram179_left.bind (run row30328Orientation.signs 29 0x8563865365825382853263b882b6b3a586738753825382a065205310321063b8a8b7a0b5867063703170b310a85331726072b052725121505310)) = box30328_1_gram180_run0 := by decide +kernel

private theorem box30328_1_gram180_run : box30328_1_gram179_left.bind (run row30328Orientation.signs 29 0x8563865365825382853263b882b6b3a586738753825382a065205310321063b8a8b7a0b5867063703170b310a85331726072b052725121505310) = box30328_1_gram180_run0 :=
  box30328_1_gram180_run0_eq

def box30328_1_gram180 : Tree 12 := .close 29 0x8563865365825382853263b882b6b3a586738753825382a065205310321063b8a8b7a0b5867063703170b310a85331726072b052725121505310
private theorem box30328_1_gram180_checked : box30328_1_gram180.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram179_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram180_run (by decide +kernel)

private def box30328_1_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram179_right.bind (run row30328Orientation.signs 32 0x60b880b6b0868073607386538762b0526532b2a032a0531063b882b6a0b5b3a5867387538253a372b052b2a082a0637031706520b310531063b8a8b7a2b5a0b5b1a5b0a58673a8538753b3a26572a372a17231726072b052b271ba21637053703270725071502150))).map Grid.toRows)
private def box30328_1_gram181_run0 : Option (Grid 12) := box30328_1_gram181_run0Rows.map Grid.ofRows
private theorem box30328_1_gram181_run0_eq : (box30328_1_gram179_right.bind (run row30328Orientation.signs 32 0x60b880b6b0868073607386538762b0526532b2a032a0531063b882b6a0b5b3a5867387538253a372b052b2a082a0637031706520b310531063b8a8b7a2b5a0b5b1a5b0a58673a8538753b3a26572a372a17231726072b052b271ba21637053703270725071502150)) = box30328_1_gram181_run0 := by decide +kernel

private def box30328_1_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram181_run0.bind (run row30328Orientation.signs 20 0x60b880b6b0868073607386538762b0526532b2a032a0531063b882b6a0b5b3a5867387538253a372))).map Grid.toRows)
private def box30328_1_gram181_run32 : Option (Grid 12) := box30328_1_gram181_run32Rows.map Grid.ofRows
private theorem box30328_1_gram181_run32_eq : (box30328_1_gram181_run0.bind (run row30328Orientation.signs 20 0x60b880b6b0868073607386538762b0526532b2a032a0531063b882b6a0b5b3a5867387538253a372)) = box30328_1_gram181_run32 := by decide +kernel

private theorem box30328_1_gram181_run : box30328_1_gram179_right.bind (run row30328Orientation.signs 52 0x60b880b6b0868073607386538762b0526532b2a032a0531063b882b6a0b5b3a5867387538253a372b052b2a082a0637031706520b310531063b8a8b7a2b5a0b5b1a5b0a58673a8538753b3a26572a372a17231726072b052b271ba21637053703270725071502150) = box30328_1_gram181_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x60b880b6b0868073607386538762b0526532b2a032a0531063b882b6a0b5b3a5867387538253a372b052b2a082a0637031706520b310531063b8a8b7a2b5a0b5b1a5b0a58673a8538753b3a26572a372a17231726072b052b271ba21637053703270725071502150 box30328_1_gram181_run0_eq (box30328_1_gram181_run32_eq)

def box30328_1_gram181 : Tree 12 := .close 52 0x60b880b6b0868073607386538762b0526532b2a032a0531063b882b6a0b5b3a5867387538253a372b052b2a082a0637031706520b310531063b8a8b7a2b5a0b5b1a5b0a58673a8538753b3a26572a372a17231726072b052b271ba21637053703270725071502150
private theorem box30328_1_gram181_checked : box30328_1_gram181.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram179_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram181_run (by decide +kernel)

def box30328_1_gram179 : Tree 12 := .split 42 0x60727251a1b0713063b8b3103172b052b2a072a08670327082307130a0b571a58073637231726072b05287b0a1b0b2a072a032707130312072b5a0b571a58073b05287b0a1b0b2a03270b0a772b5a0b5b0a5ba75 0 5 (192281553086947) box30328_1_gram180 box30328_1_gram181
private theorem box30328_1_gram179_checked : box30328_1_gram179.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram178_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram179_run box30328_1_gram179_left_eq box30328_1_gram179_right_eq box30328_1_gram180_checked box30328_1_gram181_checked

private def box30328_1_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram178_right.bind (run row30328Orientation.signs 32 0x63b8a2b560738653a0726072b27172a0637071306520b310531063b8b376a2b5b1a5a17586736073a0726072b052b271b07172a063703170713063b8b376a2b572b5a0b5b1a5a175867331726072b052b271b07172a063703270713063b8b376a2b572b5a0b5b1a571a5a175867331726072b052b271b07172a063703270713063b8b37672b5a0b5b1a571a5867331726072b052b27172a063703270713063b8a1b7b37672b5a0b571a5867331726072b052b27172a063703270713063b8a1b7b37672b5a0b571a5a17231726072b052b27172a063703270713072b5a0b571a58675a17231726072b052b2a072a032707130652072b5a0b571a5b0a5a17231726072b052b2a072a032707130312063b8b37672b5a0b571a5b0a58675a172b052b2a072a06370327071306520312072b5a0b5b0a563726072b052b2a072a0327065b7b3a7b0a787b572b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_1_gram182_run0 : Option (Grid 12) := box30328_1_gram182_run0Rows.map Grid.ofRows
private theorem box30328_1_gram182_run0_eq : (box30328_1_gram178_right.bind (run row30328Orientation.signs 32 0x63b8a2b560738653a0726072b27172a0637071306520b310531063b8b376a2b5b1a5a17586736073a0726072b052b271b07172a063703170713063b8b376a2b572b5a0b5b1a5a175867331726072b052b271b07172a063703270713063b8b376a2b572b5a0b5b1a571a5a175867331726072b052b271b07172a063703270713063b8b37672b5a0b5b1a571a5867331726072b052b27172a063703270713063b8a1b7b37672b5a0b571a5867331726072b052b27172a063703270713063b8a1b7b37672b5a0b571a5a17231726072b052b27172a063703270713072b5a0b571a58675a17231726072b052b2a072a032707130652072b5a0b571a5b0a5a17231726072b052b2a072a032707130312063b8b37672b5a0b571a5b0a58675a172b052b2a072a06370327071306520312072b5a0b5b0a563726072b052b2a072a0327065b7b3a7b0a787b572b5a0b571a5b0a5ba75)) = box30328_1_gram182_run0 := by decide +kernel

private def box30328_1_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram182_run0.bind (run row30328Orientation.signs 32 0x63b8a2b560738653a0726072b27172a0637071306520b310531063b8b376a2b5b1a5a17586736073a0726072b052b271b07172a063703170713063b8b376a2b572b5a0b5b1a5a175867331726072b052b271b07172a063703270713063b8b376a2b572b5a0b5b1a571a5a175867331726072b052b271b07172a063703270713063b8b37672b5a0b5b1a571a5867331726072b052b27172a063703270713063b8a1b7b37672b5a0b571a5867331726072b052b27172a063703270713063b8a1b7b37672b5a0b571a5a17231726072b052b27172a063703270713072b5a0b571a58675a17231726072b052b2a072a032707130652072b5a0b571a5b0a5a17231726072b052b2a072a032707130312063b8b376))).map Grid.toRows)
private def box30328_1_gram182_run32 : Option (Grid 12) := box30328_1_gram182_run32Rows.map Grid.ofRows
private theorem box30328_1_gram182_run32_eq : (box30328_1_gram182_run0.bind (run row30328Orientation.signs 32 0x63b8a2b560738653a0726072b27172a0637071306520b310531063b8b376a2b5b1a5a17586736073a0726072b052b271b07172a063703170713063b8b376a2b572b5a0b5b1a5a175867331726072b052b271b07172a063703270713063b8b376a2b572b5a0b5b1a571a5a175867331726072b052b271b07172a063703270713063b8b37672b5a0b5b1a571a5867331726072b052b27172a063703270713063b8a1b7b37672b5a0b571a5867331726072b052b27172a063703270713063b8a1b7b37672b5a0b571a5a17231726072b052b27172a063703270713072b5a0b571a58675a17231726072b052b2a072a032707130652072b5a0b571a5b0a5a17231726072b052b2a072a032707130312063b8b376)) = box30328_1_gram182_run32 := by decide +kernel

private def box30328_1_gram182_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram182_run32.bind (run row30328Orientation.signs 32 0x63b8a2b560738653a0726072b27172a0637071306520b310531063b8b376a2b5b1a5a17586736073a0726072b052b271b07172a063703170713063b8b376a2b572b5a0b5b1a5a175867331726072b052b271b07172a063703270713063b8b376a2b572b5a0b5b1a571a5a175867331726072b052b271b07172a063703270713063b8b37672b5a0b5b1a571a5867331726072b052b27172a063703270713063b8a1b7b37672b5a0b571a5867331726072b052b27172a063703270713063b8a1b7b37672b5a0b571a5a17231726072b052b271))).map Grid.toRows)
private def box30328_1_gram182_run64 : Option (Grid 12) := box30328_1_gram182_run64Rows.map Grid.ofRows
private theorem box30328_1_gram182_run64_eq : (box30328_1_gram182_run32.bind (run row30328Orientation.signs 32 0x63b8a2b560738653a0726072b27172a0637071306520b310531063b8b376a2b5b1a5a17586736073a0726072b052b271b07172a063703170713063b8b376a2b572b5a0b5b1a5a175867331726072b052b271b07172a063703270713063b8b376a2b572b5a0b5b1a571a5a175867331726072b052b271b07172a063703270713063b8b37672b5a0b5b1a571a5867331726072b052b27172a063703270713063b8a1b7b37672b5a0b571a5867331726072b052b27172a063703270713063b8a1b7b37672b5a0b571a5a17231726072b052b271)) = box30328_1_gram182_run64 := by decide +kernel

private def box30328_1_gram182_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram182_run64.bind (run row30328Orientation.signs 32 0x63b8a2b560738653a0726072b27172a0637071306520b310531063b8b376a2b5b1a5a17586736073a0726072b052b271b07172a063703170713063b8b376a2b572b5a0b5b1a5a175867331726072b052b271b07172a063703270713063b8b376a2b572b5a0b5b1a571a5a175867331726072b052b271b07172a063703270713063b8b37672b5a0b5b1a571a5867331726072))).map Grid.toRows)
private def box30328_1_gram182_run96 : Option (Grid 12) := box30328_1_gram182_run96Rows.map Grid.ofRows
private theorem box30328_1_gram182_run96_eq : (box30328_1_gram182_run64.bind (run row30328Orientation.signs 32 0x63b8a2b560738653a0726072b27172a0637071306520b310531063b8b376a2b5b1a5a17586736073a0726072b052b271b07172a063703170713063b8b376a2b572b5a0b5b1a5a175867331726072b052b271b07172a063703270713063b8b376a2b572b5a0b5b1a571a5a175867331726072b052b271b07172a063703270713063b8b37672b5a0b5b1a571a5867331726072)) = box30328_1_gram182_run96 := by decide +kernel

private def box30328_1_gram182_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram182_run96.bind (run row30328Orientation.signs 32 0x63b8a2b560738653a0726072b27172a0637071306520b310531063b8b376a2b5b1a5a17586736073a0726072b052b271b07172a063703170713063b8b376a2b572b5a0b5b1a5a175867331726072b052b271))).map Grid.toRows)
private def box30328_1_gram182_run128 : Option (Grid 12) := box30328_1_gram182_run128Rows.map Grid.ofRows
private theorem box30328_1_gram182_run128_eq : (box30328_1_gram182_run96.bind (run row30328Orientation.signs 32 0x63b8a2b560738653a0726072b27172a0637071306520b310531063b8b376a2b5b1a5a17586736073a0726072b052b271b07172a063703170713063b8b376a2b572b5a0b5b1a5a175867331726072b052b271)) = box30328_1_gram182_run128 := by decide +kernel

private def box30328_1_gram182_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram182_run128.bind (run row30328Orientation.signs 9 0x63b8a2b560738653a0726072b27172a06370))).map Grid.toRows)
private def box30328_1_gram182_run160 : Option (Grid 12) := box30328_1_gram182_run160Rows.map Grid.ofRows
private theorem box30328_1_gram182_run160_eq : (box30328_1_gram182_run128.bind (run row30328Orientation.signs 9 0x63b8a2b560738653a0726072b27172a06370)) = box30328_1_gram182_run160 := by decide +kernel

private theorem box30328_1_gram182_run : box30328_1_gram178_right.bind (run row30328Orientation.signs 169 0x63b8a2b560738653a0726072b27172a0637071306520b310531063b8b376a2b5b1a5a17586736073a0726072b052b271b07172a063703170713063b8b376a2b572b5a0b5b1a5a175867331726072b052b271b07172a063703270713063b8b376a2b572b5a0b5b1a571a5a175867331726072b052b271b07172a063703270713063b8b37672b5a0b5b1a571a5867331726072b052b27172a063703270713063b8a1b7b37672b5a0b571a5867331726072b052b27172a063703270713063b8a1b7b37672b5a0b571a5a17231726072b052b27172a063703270713072b5a0b571a58675a17231726072b052b2a072a032707130652072b5a0b571a5b0a5a17231726072b052b2a072a032707130312063b8b37672b5a0b571a5b0a58675a172b052b2a072a06370327071306520312072b5a0b5b0a563726072b052b2a072a0327065b7b3a7b0a787b572b5a0b571a5b0a5ba75) = box30328_1_gram182_run160 :=
  run_from_eq row30328Orientation.signs 32 137 0x63b8a2b560738653a0726072b27172a0637071306520b310531063b8b376a2b5b1a5a17586736073a0726072b052b271b07172a063703170713063b8b376a2b572b5a0b5b1a5a175867331726072b052b271b07172a063703270713063b8b376a2b572b5a0b5b1a571a5a175867331726072b052b271b07172a063703270713063b8b37672b5a0b5b1a571a5867331726072b052b27172a063703270713063b8a1b7b37672b5a0b571a5867331726072b052b27172a063703270713063b8a1b7b37672b5a0b571a5a17231726072b052b27172a063703270713072b5a0b571a58675a17231726072b052b2a072a032707130652072b5a0b571a5b0a5a17231726072b052b2a072a032707130312063b8b37672b5a0b571a5b0a58675a172b052b2a072a06370327071306520312072b5a0b5b0a563726072b052b2a072a0327065b7b3a7b0a787b572b5a0b571a5b0a5ba75 box30328_1_gram182_run0_eq (run_from_eq row30328Orientation.signs 32 105 0x63b8a2b560738653a0726072b27172a0637071306520b310531063b8b376a2b5b1a5a17586736073a0726072b052b271b07172a063703170713063b8b376a2b572b5a0b5b1a5a175867331726072b052b271b07172a063703270713063b8b376a2b572b5a0b5b1a571a5a175867331726072b052b271b07172a063703270713063b8b37672b5a0b5b1a571a5867331726072b052b27172a063703270713063b8a1b7b37672b5a0b571a5867331726072b052b27172a063703270713063b8a1b7b37672b5a0b571a5a17231726072b052b27172a063703270713072b5a0b571a58675a17231726072b052b2a072a032707130652072b5a0b571a5b0a5a17231726072b052b2a072a032707130312063b8b376 box30328_1_gram182_run32_eq (run_from_eq row30328Orientation.signs 32 73 0x63b8a2b560738653a0726072b27172a0637071306520b310531063b8b376a2b5b1a5a17586736073a0726072b052b271b07172a063703170713063b8b376a2b572b5a0b5b1a5a175867331726072b052b271b07172a063703270713063b8b376a2b572b5a0b5b1a571a5a175867331726072b052b271b07172a063703270713063b8b37672b5a0b5b1a571a5867331726072b052b27172a063703270713063b8a1b7b37672b5a0b571a5867331726072b052b27172a063703270713063b8a1b7b37672b5a0b571a5a17231726072b052b271 box30328_1_gram182_run64_eq (run_from_eq row30328Orientation.signs 32 41 0x63b8a2b560738653a0726072b27172a0637071306520b310531063b8b376a2b5b1a5a17586736073a0726072b052b271b07172a063703170713063b8b376a2b572b5a0b5b1a5a175867331726072b052b271b07172a063703270713063b8b376a2b572b5a0b5b1a571a5a175867331726072b052b271b07172a063703270713063b8b37672b5a0b5b1a571a5867331726072 box30328_1_gram182_run96_eq (run_from_eq row30328Orientation.signs 32 9 0x63b8a2b560738653a0726072b27172a0637071306520b310531063b8b376a2b5b1a5a17586736073a0726072b052b271b07172a063703170713063b8b376a2b572b5a0b5b1a5a175867331726072b052b271 box30328_1_gram182_run128_eq (box30328_1_gram182_run160_eq)))))

private def box30328_1_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram182_run160 0 0 0 5 (192281553086947) false).map Grid.toRows)
private def box30328_1_gram182_left : Option (Grid 12) := box30328_1_gram182_leftRows.map Grid.ofRows
private theorem box30328_1_gram182_left_eq : splitChild? row30328Orientation.signs box30328_1_gram182_run160 0 0 0 5 (192281553086947) false = box30328_1_gram182_left := by decide +kernel

private def box30328_1_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram182_run160 0 0 0 5 (192281553086947) true).map Grid.toRows)
private def box30328_1_gram182_right : Option (Grid 12) := box30328_1_gram182_rightRows.map Grid.ofRows
private theorem box30328_1_gram182_right_eq : splitChild? row30328Orientation.signs box30328_1_gram182_run160 0 0 0 5 (192281553086947) true = box30328_1_gram182_right := by decide +kernel

private def box30328_1_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram182_left.bind (run row30328Orientation.signs 4 0x6073607272a07630))).map Grid.toRows)
private def box30328_1_gram183_run0 : Option (Grid 12) := box30328_1_gram183_run0Rows.map Grid.ofRows
private theorem box30328_1_gram183_run0_eq : (box30328_1_gram182_left.bind (run row30328Orientation.signs 4 0x6073607272a07630)) = box30328_1_gram183_run0 := by decide +kernel

private theorem box30328_1_gram183_run : box30328_1_gram182_left.bind (run row30328Orientation.signs 4 0x6073607272a07630) = box30328_1_gram183_run0 :=
  box30328_1_gram183_run0_eq

def box30328_1_gram183 : Tree 12 := .close 4 0x6073607272a07630
private theorem box30328_1_gram183_checked : box30328_1_gram183.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram182_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram183_run (by decide +kernel)

private def box30328_1_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram182_right.bind (run row30328Orientation.signs 4 0x6073607272a07630))).map Grid.toRows)
private def box30328_1_gram184_run0 : Option (Grid 12) := box30328_1_gram184_run0Rows.map Grid.ofRows
private theorem box30328_1_gram184_run0_eq : (box30328_1_gram182_right.bind (run row30328Orientation.signs 4 0x6073607272a07630)) = box30328_1_gram184_run0 := by decide +kernel

private theorem box30328_1_gram184_run : box30328_1_gram182_right.bind (run row30328Orientation.signs 4 0x6073607272a07630) = box30328_1_gram184_run0 :=
  box30328_1_gram184_run0_eq

def box30328_1_gram184 : Tree 12 := .close 4 0x6073607272a07630
private theorem box30328_1_gram184_checked : box30328_1_gram184.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram182_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram184_run (by decide +kernel)

def box30328_1_gram182 : Tree 12 := .split 169 0x63b8a2b560738653a0726072b27172a0637071306520b310531063b8b376a2b5b1a5a17586736073a0726072b052b271b07172a063703170713063b8b376a2b572b5a0b5b1a5a175867331726072b052b271b07172a063703270713063b8b376a2b572b5a0b5b1a571a5a175867331726072b052b271b07172a063703270713063b8b37672b5a0b5b1a571a5867331726072b052b27172a063703270713063b8a1b7b37672b5a0b571a5867331726072b052b27172a063703270713063b8a1b7b37672b5a0b571a5a17231726072b052b27172a063703270713072b5a0b571a58675a17231726072b052b2a072a032707130652072b5a0b571a5b0a5a17231726072b052b2a072a032707130312063b8b37672b5a0b571a5b0a58675a172b052b2a072a06370327071306520312072b5a0b5b0a563726072b052b2a072a0327065b7b3a7b0a787b572b5a0b571a5b0a5ba75 0 5 (192281553086947) box30328_1_gram183 box30328_1_gram184
private theorem box30328_1_gram182_checked : box30328_1_gram182.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram178_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram182_run box30328_1_gram182_left_eq box30328_1_gram182_right_eq box30328_1_gram183_checked box30328_1_gram184_checked

def box30328_1_gram178 : Tree 12 := .split 2 0x72a0a073 5 7 (-134823739128203) box30328_1_gram179 box30328_1_gram182
private theorem box30328_1_gram178_checked : box30328_1_gram178.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram170_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram178_run box30328_1_gram178_left_eq box30328_1_gram178_right_eq box30328_1_gram179_checked box30328_1_gram182_checked

def box30328_1_gram170 : Tree 12 := .split 5 0xa152b052a052b2512150 0 7 (85399659460456) box30328_1_gram171 box30328_1_gram178
theorem box30328_1_gram170_checked : box30328_1_gram170.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram158_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram170_run box30328_1_gram170_left_eq box30328_1_gram170_right_eq box30328_1_gram171_checked box30328_1_gram178_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
