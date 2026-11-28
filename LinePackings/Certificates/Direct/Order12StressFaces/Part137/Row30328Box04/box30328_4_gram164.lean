module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.Bounds

/-! # Gram checks for row 30328 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_4_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram152_right.bind (run row30328Orientation.signs 4 0xa152b052b2512150))).map Grid.toRows)
private def box30328_4_gram164_run0 : Option (Grid 12) := box30328_4_gram164_run0Rows.map Grid.ofRows
private theorem box30328_4_gram164_run0_eq : (box30328_4_gram152_right.bind (run row30328Orientation.signs 4 0xa152b052b2512150)) = box30328_4_gram164_run0 := by decide +kernel

private theorem box30328_4_gram164_run : box30328_4_gram152_right.bind (run row30328Orientation.signs 4 0xa152b052b2512150) = box30328_4_gram164_run0 :=
  box30328_4_gram164_run0_eq

private def box30328_4_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram164_run0 0 0 0 7 (86612758542120) false).map Grid.toRows)
private def box30328_4_gram164_left : Option (Grid 12) := box30328_4_gram164_leftRows.map Grid.ofRows
private theorem box30328_4_gram164_left_eq : splitChild? row30328Orientation.signs box30328_4_gram164_run0 0 0 0 7 (86612758542120) false = box30328_4_gram164_left := by decide +kernel

private def box30328_4_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram164_run0 0 0 0 7 (86612758542120) true).map Grid.toRows)
private def box30328_4_gram164_right : Option (Grid 12) := box30328_4_gram164_rightRows.map Grid.ofRows
private theorem box30328_4_gram164_right_eq : splitChild? row30328Orientation.signs box30328_4_gram164_run0 0 0 0 7 (86612758542120) true = box30328_4_gram164_right := by decide +kernel

private def box30328_4_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram164_left.bind (run row30328Orientation.signs 1 0x6120))).map Grid.toRows)
private def box30328_4_gram165_run0 : Option (Grid 12) := box30328_4_gram165_run0Rows.map Grid.ofRows
private theorem box30328_4_gram165_run0_eq : (box30328_4_gram164_left.bind (run row30328Orientation.signs 1 0x6120)) = box30328_4_gram165_run0 := by decide +kernel

private theorem box30328_4_gram165_run : box30328_4_gram164_left.bind (run row30328Orientation.signs 1 0x6120) = box30328_4_gram165_run0 :=
  box30328_4_gram165_run0_eq

private def box30328_4_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram165_run0 0 0 5 7 (-136189205807270) false).map Grid.toRows)
private def box30328_4_gram165_left : Option (Grid 12) := box30328_4_gram165_leftRows.map Grid.ofRows
private theorem box30328_4_gram165_left_eq : splitChild? row30328Orientation.signs box30328_4_gram165_run0 0 0 5 7 (-136189205807270) false = box30328_4_gram165_left := by decide +kernel

private def box30328_4_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram165_run0 0 0 5 7 (-136189205807270) true).map Grid.toRows)
private def box30328_4_gram165_right : Option (Grid 12) := box30328_4_gram165_rightRows.map Grid.ofRows
private theorem box30328_4_gram165_right_eq : splitChild? row30328Orientation.signs box30328_4_gram165_run0 0 0 5 7 (-136189205807270) true = box30328_4_gram165_right := by decide +kernel

private def box30328_4_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram165_left.bind (run row30328Orientation.signs 3 0xa1b2b2a1ba75))).map Grid.toRows)
private def box30328_4_gram166_run0 : Option (Grid 12) := box30328_4_gram166_run0Rows.map Grid.ofRows
private theorem box30328_4_gram166_run0_eq : (box30328_4_gram165_left.bind (run row30328Orientation.signs 3 0xa1b2b2a1ba75)) = box30328_4_gram166_run0 := by decide +kernel

private theorem box30328_4_gram166_run : box30328_4_gram165_left.bind (run row30328Orientation.signs 3 0xa1b2b2a1ba75) = box30328_4_gram166_run0 :=
  box30328_4_gram166_run0_eq

private def box30328_4_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram166_run0 0 0 0 5 (192901601469472) false).map Grid.toRows)
private def box30328_4_gram166_left : Option (Grid 12) := box30328_4_gram166_leftRows.map Grid.ofRows
private theorem box30328_4_gram166_left_eq : splitChild? row30328Orientation.signs box30328_4_gram166_run0 0 0 0 5 (192901601469472) false = box30328_4_gram166_left := by decide +kernel

private def box30328_4_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram166_run0 0 0 0 5 (192901601469472) true).map Grid.toRows)
private def box30328_4_gram166_right : Option (Grid 12) := box30328_4_gram166_rightRows.map Grid.ofRows
private theorem box30328_4_gram166_right_eq : splitChild? row30328Orientation.signs box30328_4_gram166_run0 0 0 0 5 (192901601469472) true = box30328_4_gram166_right := by decide +kernel

private def box30328_4_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram166_left.bind (run row30328Orientation.signs 32 0x82656583865382536572637265327261762172a032a0531061a963b882b6a2b582a386738273a8538753a372a17291726172a072a051a6b0a1b071b0b2a072a032a0b37063703170b310531063b8a8b7a2b5b1a5867597a2a6726572a372a1723172a0726072b052b271b071a051a1b071b032706520b310721092a672b571a5a6726372a1723172a0726072b052b271b071a051a1b032707120721072b5a0b571a5b0a5a1b2b052b2a1a0512150))).map Grid.toRows)
private def box30328_4_gram167_run0 : Option (Grid 12) := box30328_4_gram167_run0Rows.map Grid.ofRows
private theorem box30328_4_gram167_run0_eq : (box30328_4_gram166_left.bind (run row30328Orientation.signs 32 0x82656583865382536572637265327261762172a032a0531061a963b882b6a2b582a386738273a8538753a372a17291726172a072a051a6b0a1b071b0b2a072a032a0b37063703170b310531063b8a8b7a2b5b1a5867597a2a6726572a372a1723172a0726072b052b271b071a051a1b071b032706520b310721092a672b571a5a6726372a1723172a0726072b052b271b071a051a1b032707120721072b5a0b571a5b0a5a1b2b052b2a1a0512150)) = box30328_4_gram167_run0 := by decide +kernel

private def box30328_4_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram167_run0.bind (run row30328Orientation.signs 32 0x82656583865382536572637265327261762172a032a0531061a963b882b6a2b582a386738273a8538753a372a17291726172a072a051a6b0a1b071b0b2a072a032a0b37063703170b310531063b8a8b7a2b5b1a5867597a2a6726572a372a1723172a0726072b052b271b071a051))).map Grid.toRows)
private def box30328_4_gram167_run32 : Option (Grid 12) := box30328_4_gram167_run32Rows.map Grid.ofRows
private theorem box30328_4_gram167_run32_eq : (box30328_4_gram167_run0.bind (run row30328Orientation.signs 32 0x82656583865382536572637265327261762172a032a0531061a963b882b6a2b582a386738273a8538753a372a17291726172a072a051a6b0a1b071b0b2a072a032a0b37063703170b310531063b8a8b7a2b5b1a5867597a2a6726572a372a1723172a0726072b052b271b071a051)) = box30328_4_gram167_run32 := by decide +kernel

private def box30328_4_gram167_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram167_run32.bind (run row30328Orientation.signs 23 0x82656583865382536572637265327261762172a032a0531061a963b882b6a2b582a386738273a8538753a372a172))).map Grid.toRows)
private def box30328_4_gram167_run64 : Option (Grid 12) := box30328_4_gram167_run64Rows.map Grid.ofRows
private theorem box30328_4_gram167_run64_eq : (box30328_4_gram167_run32.bind (run row30328Orientation.signs 23 0x82656583865382536572637265327261762172a032a0531061a963b882b6a2b582a386738273a8538753a372a172)) = box30328_4_gram167_run64 := by decide +kernel

private theorem box30328_4_gram167_run : box30328_4_gram166_left.bind (run row30328Orientation.signs 87 0x82656583865382536572637265327261762172a032a0531061a963b882b6a2b582a386738273a8538753a372a17291726172a072a051a6b0a1b071b0b2a072a032a0b37063703170b310531063b8a8b7a2b5b1a5867597a2a6726572a372a1723172a0726072b052b271b071a051a1b071b032706520b310721092a672b571a5a6726372a1723172a0726072b052b271b071a051a1b032707120721072b5a0b571a5b0a5a1b2b052b2a1a0512150) = box30328_4_gram167_run64 :=
  run_from_eq row30328Orientation.signs 32 55 0x82656583865382536572637265327261762172a032a0531061a963b882b6a2b582a386738273a8538753a372a17291726172a072a051a6b0a1b071b0b2a072a032a0b37063703170b310531063b8a8b7a2b5b1a5867597a2a6726572a372a1723172a0726072b052b271b071a051a1b071b032706520b310721092a672b571a5a6726372a1723172a0726072b052b271b071a051a1b032707120721072b5a0b571a5b0a5a1b2b052b2a1a0512150 box30328_4_gram167_run0_eq (run_from_eq row30328Orientation.signs 32 23 0x82656583865382536572637265327261762172a032a0531061a963b882b6a2b582a386738273a8538753a372a17291726172a072a051a6b0a1b071b0b2a072a032a0b37063703170b310531063b8a8b7a2b5b1a5867597a2a6726572a372a1723172a0726072b052b271b071a051 box30328_4_gram167_run32_eq (box30328_4_gram167_run64_eq))

def box30328_4_gram167 : Tree 12 := .close 87 0x82656583865382536572637265327261762172a032a0531061a963b882b6a2b582a386738273a8538753a372a17291726172a072a051a6b0a1b071b0b2a072a032a0b37063703170b310531063b8a8b7a2b5b1a5867597a2a6726572a372a1723172a0726072b052b271b071a051a1b071b032706520b310721092a672b571a5a6726372a1723172a0726072b052b271b071a051a1b032707120721072b5a0b571a5b0a5a1b2b052b2a1a0512150
private theorem box30328_4_gram167_checked : box30328_4_gram167.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram166_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram167_run (by decide +kernel)

private def box30328_4_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram166_right.bind (run row30328Orientation.signs 32 0x708680767685867587658073876387538732653287305310321063b882b680b680738653825382a086706370327031706520b310531063b8a2b5a0b5b3a58765867382738073a85331726072b0527251b2a06370327071306520b310531063b8a8b7b376b0a5867587653172a07260727152b0527251a051a1b0b2a06370327065207120721072b5a0b571a5b0a56372a1726072b052b2717251a0513270712072b571a5a152b2512150))).map Grid.toRows)
private def box30328_4_gram168_run0 : Option (Grid 12) := box30328_4_gram168_run0Rows.map Grid.ofRows
private theorem box30328_4_gram168_run0_eq : (box30328_4_gram166_right.bind (run row30328Orientation.signs 32 0x708680767685867587658073876387538732653287305310321063b882b680b680738653825382a086706370327031706520b310531063b8a2b5a0b5b3a58765867382738073a85331726072b0527251b2a06370327071306520b310531063b8a8b7b376b0a5867587653172a07260727152b0527251a051a1b0b2a06370327065207120721072b5a0b571a5b0a56372a1726072b052b2717251a0513270712072b571a5a152b2512150)) = box30328_4_gram168_run0 := by decide +kernel

private def box30328_4_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram168_run0.bind (run row30328Orientation.signs 32 0x708680767685867587658073876387538732653287305310321063b882b680b680738653825382a086706370327031706520b310531063b8a2b5a0b5b3a58765867382738073a85331726072b0527251b2a06370327071306520b310531063b8a8b7b376b0a586758765))).map Grid.toRows)
private def box30328_4_gram168_run32 : Option (Grid 12) := box30328_4_gram168_run32Rows.map Grid.ofRows
private theorem box30328_4_gram168_run32_eq : (box30328_4_gram168_run0.bind (run row30328Orientation.signs 32 0x708680767685867587658073876387538732653287305310321063b882b680b680738653825382a086706370327031706520b310531063b8a2b5a0b5b3a58765867382738073a85331726072b0527251b2a06370327071306520b310531063b8a8b7b376b0a586758765)) = box30328_4_gram168_run32 := by decide +kernel

private def box30328_4_gram168_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram168_run32.bind (run row30328Orientation.signs 21 0x708680767685867587658073876387538732653287305310321063b882b680b680738653825382a08670))).map Grid.toRows)
private def box30328_4_gram168_run64 : Option (Grid 12) := box30328_4_gram168_run64Rows.map Grid.ofRows
private theorem box30328_4_gram168_run64_eq : (box30328_4_gram168_run32.bind (run row30328Orientation.signs 21 0x708680767685867587658073876387538732653287305310321063b882b680b680738653825382a08670)) = box30328_4_gram168_run64 := by decide +kernel

private theorem box30328_4_gram168_run : box30328_4_gram166_right.bind (run row30328Orientation.signs 85 0x708680767685867587658073876387538732653287305310321063b882b680b680738653825382a086706370327031706520b310531063b8a2b5a0b5b3a58765867382738073a85331726072b0527251b2a06370327071306520b310531063b8a8b7b376b0a5867587653172a07260727152b0527251a051a1b0b2a06370327065207120721072b5a0b571a5b0a56372a1726072b052b2717251a0513270712072b571a5a152b2512150) = box30328_4_gram168_run64 :=
  run_from_eq row30328Orientation.signs 32 53 0x708680767685867587658073876387538732653287305310321063b882b680b680738653825382a086706370327031706520b310531063b8a2b5a0b5b3a58765867382738073a85331726072b0527251b2a06370327071306520b310531063b8a8b7b376b0a5867587653172a07260727152b0527251a051a1b0b2a06370327065207120721072b5a0b571a5b0a56372a1726072b052b2717251a0513270712072b571a5a152b2512150 box30328_4_gram168_run0_eq (run_from_eq row30328Orientation.signs 32 21 0x708680767685867587658073876387538732653287305310321063b882b680b680738653825382a086706370327031706520b310531063b8a2b5a0b5b3a58765867382738073a85331726072b0527251b2a06370327071306520b310531063b8a8b7b376b0a586758765 box30328_4_gram168_run32_eq (box30328_4_gram168_run64_eq))

def box30328_4_gram168 : Tree 12 := .close 85 0x708680767685867587658073876387538732653287305310321063b882b680b680738653825382a086706370327031706520b310531063b8a2b5a0b5b3a58765867382738073a85331726072b0527251b2a06370327071306520b310531063b8a8b7b376b0a5867587653172a07260727152b0527251a051a1b0b2a06370327065207120721072b5a0b571a5b0a56372a1726072b052b2717251a0513270712072b571a5a152b2512150
private theorem box30328_4_gram168_checked : box30328_4_gram168.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram166_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram168_run (by decide +kernel)

def box30328_4_gram166 : Tree 12 := .split 3 0xa1b2b2a1ba75 0 5 (192901601469472) box30328_4_gram167 box30328_4_gram168
private theorem box30328_4_gram166_checked : box30328_4_gram166.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram165_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram166_run box30328_4_gram166_left_eq box30328_4_gram166_right_eq box30328_4_gram167_checked box30328_4_gram168_checked

private def box30328_4_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram165_right.bind (run row30328Orientation.signs 7 0x71303120327072a0b3a772b5ba75))).map Grid.toRows)
private def box30328_4_gram169_run0 : Option (Grid 12) := box30328_4_gram169_run0Rows.map Grid.ofRows
private theorem box30328_4_gram169_run0_eq : (box30328_4_gram165_right.bind (run row30328Orientation.signs 7 0x71303120327072a0b3a772b5ba75)) = box30328_4_gram169_run0 := by decide +kernel

private theorem box30328_4_gram169_run : box30328_4_gram165_right.bind (run row30328Orientation.signs 7 0x71303120327072a0b3a772b5ba75) = box30328_4_gram169_run0 :=
  box30328_4_gram169_run0_eq

private def box30328_4_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram169_run0 0 0 0 5 (192901601469472) false).map Grid.toRows)
private def box30328_4_gram169_left : Option (Grid 12) := box30328_4_gram169_leftRows.map Grid.ofRows
private theorem box30328_4_gram169_left_eq : splitChild? row30328Orientation.signs box30328_4_gram169_run0 0 0 0 5 (192901601469472) false = box30328_4_gram169_left := by decide +kernel

private def box30328_4_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram169_run0 0 0 0 5 (192901601469472) true).map Grid.toRows)
private def box30328_4_gram169_right : Option (Grid 12) := box30328_4_gram169_rightRows.map Grid.ofRows
private theorem box30328_4_gram169_right_eq : splitChild? row30328Orientation.signs box30328_4_gram169_run0 0 0 0 5 (192901601469472) true = box30328_4_gram169_right := by decide +kernel

private def box30328_4_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram169_left.bind (run row30328Orientation.signs 32 0x60b880b68073865365726072b052b271b07171b063705310721063b872b5b1a571a58675a1758765b3a26572a3726372a17231726072b052b271327065207120721072b571a5a1526052b2512150))).map Grid.toRows)
private def box30328_4_gram170_run0 : Option (Grid 12) := box30328_4_gram170_run0Rows.map Grid.ofRows
private theorem box30328_4_gram170_run0_eq : (box30328_4_gram169_left.bind (run row30328Orientation.signs 32 0x60b880b68073865365726072b052b271b07171b063705310721063b872b5b1a571a58675a1758765b3a26572a3726372a17231726072b052b271327065207120721072b571a5a1526052b2512150)) = box30328_4_gram170_run0 := by decide +kernel

private def box30328_4_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram170_run0.bind (run row30328Orientation.signs 7 0x60b880b68073865365726072b052))).map Grid.toRows)
private def box30328_4_gram170_run32 : Option (Grid 12) := box30328_4_gram170_run32Rows.map Grid.ofRows
private theorem box30328_4_gram170_run32_eq : (box30328_4_gram170_run0.bind (run row30328Orientation.signs 7 0x60b880b68073865365726072b052)) = box30328_4_gram170_run32 := by decide +kernel

private theorem box30328_4_gram170_run : box30328_4_gram169_left.bind (run row30328Orientation.signs 39 0x60b880b68073865365726072b052b271b07171b063705310721063b872b5b1a571a58675a1758765b3a26572a3726372a17231726072b052b271327065207120721072b571a5a1526052b2512150) = box30328_4_gram170_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x60b880b68073865365726072b052b271b07171b063705310721063b872b5b1a571a58675a1758765b3a26572a3726372a17231726072b052b271327065207120721072b571a5a1526052b2512150 box30328_4_gram170_run0_eq (box30328_4_gram170_run32_eq)

def box30328_4_gram170 : Tree 12 := .close 39 0x60b880b68073865365726072b052b271b07171b063705310721063b872b5b1a571a58675a1758765b3a26572a3726372a17231726072b052b271327065207120721072b571a5a1526052b2512150
private theorem box30328_4_gram170_checked : box30328_4_gram170.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram169_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram170_run (by decide +kernel)

private def box30328_4_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram169_right.bind (run row30328Orientation.signs 32 0x80636072805286706370827087608730763063b882b680b6867380736370b31063b88675876531726072b052b27165207120b310721072b5b1a571a56372a17231726072b052b271b07132707120721072b571a5a152b052b2512150))).map Grid.toRows)
private def box30328_4_gram171_run0 : Option (Grid 12) := box30328_4_gram171_run0Rows.map Grid.ofRows
private theorem box30328_4_gram171_run0_eq : (box30328_4_gram169_right.bind (run row30328Orientation.signs 32 0x80636072805286706370827087608730763063b882b680b6867380736370b31063b88675876531726072b052b27165207120b310721072b5b1a571a56372a17231726072b052b271b07132707120721072b571a5a152b052b2512150)) = box30328_4_gram171_run0 := by decide +kernel

private def box30328_4_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram171_run0.bind (run row30328Orientation.signs 14 0x80636072805286706370827087608730763063b882b680b686738073))).map Grid.toRows)
private def box30328_4_gram171_run32 : Option (Grid 12) := box30328_4_gram171_run32Rows.map Grid.ofRows
private theorem box30328_4_gram171_run32_eq : (box30328_4_gram171_run0.bind (run row30328Orientation.signs 14 0x80636072805286706370827087608730763063b882b680b686738073)) = box30328_4_gram171_run32 := by decide +kernel

private theorem box30328_4_gram171_run : box30328_4_gram169_right.bind (run row30328Orientation.signs 46 0x80636072805286706370827087608730763063b882b680b6867380736370b31063b88675876531726072b052b27165207120b310721072b5b1a571a56372a17231726072b052b271b07132707120721072b571a5a152b052b2512150) = box30328_4_gram171_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x80636072805286706370827087608730763063b882b680b6867380736370b31063b88675876531726072b052b27165207120b310721072b5b1a571a56372a17231726072b052b271b07132707120721072b571a5a152b052b2512150 box30328_4_gram171_run0_eq (box30328_4_gram171_run32_eq)

def box30328_4_gram171 : Tree 12 := .close 46 0x80636072805286706370827087608730763063b882b680b6867380736370b31063b88675876531726072b052b27165207120b310721072b5b1a571a56372a17231726072b052b271b07132707120721072b571a5a152b052b2512150
private theorem box30328_4_gram171_checked : box30328_4_gram171.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram169_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram171_run (by decide +kernel)

def box30328_4_gram169 : Tree 12 := .split 7 0x71303120327072a0b3a772b5ba75 0 5 (192901601469472) box30328_4_gram170 box30328_4_gram171
private theorem box30328_4_gram169_checked : box30328_4_gram169.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram165_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram169_run box30328_4_gram169_left_eq box30328_4_gram169_right_eq box30328_4_gram170_checked box30328_4_gram171_checked

def box30328_4_gram165 : Tree 12 := .split 1 0x6120 5 7 (-136189205807270) box30328_4_gram166 box30328_4_gram169
private theorem box30328_4_gram165_checked : box30328_4_gram165.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram164_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram165_run box30328_4_gram165_left_eq box30328_4_gram165_right_eq box30328_4_gram166_checked box30328_4_gram169_checked

private def box30328_4_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram164_right.bind (run row30328Orientation.signs 2 0x72a0a073))).map Grid.toRows)
private def box30328_4_gram172_run0 : Option (Grid 12) := box30328_4_gram172_run0Rows.map Grid.ofRows
private theorem box30328_4_gram172_run0_eq : (box30328_4_gram164_right.bind (run row30328Orientation.signs 2 0x72a0a073)) = box30328_4_gram172_run0 := by decide +kernel

private theorem box30328_4_gram172_run : box30328_4_gram164_right.bind (run row30328Orientation.signs 2 0x72a0a073) = box30328_4_gram172_run0 :=
  box30328_4_gram172_run0_eq

private def box30328_4_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram172_run0 0 0 5 7 (-136189205807270) false).map Grid.toRows)
private def box30328_4_gram172_left : Option (Grid 12) := box30328_4_gram172_leftRows.map Grid.ofRows
private theorem box30328_4_gram172_left_eq : splitChild? row30328Orientation.signs box30328_4_gram172_run0 0 0 5 7 (-136189205807270) false = box30328_4_gram172_left := by decide +kernel

private def box30328_4_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram172_run0 0 0 5 7 (-136189205807270) true).map Grid.toRows)
private def box30328_4_gram172_right : Option (Grid 12) := box30328_4_gram172_rightRows.map Grid.ofRows
private theorem box30328_4_gram172_right_eq : splitChild? row30328Orientation.signs box30328_4_gram172_run0 0 0 5 7 (-136189205807270) true = box30328_4_gram172_right := by decide +kernel

private def box30328_4_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram172_left.bind (run row30328Orientation.signs 27 0x3270713072b571a563723172a1b0b2a0327082307130312072b5a0b571a58073b05287b0a1b0b2a072a0327072b5a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_4_gram173_run0 : Option (Grid 12) := box30328_4_gram173_run0Rows.map Grid.ofRows
private theorem box30328_4_gram173_run0_eq : (box30328_4_gram172_left.bind (run row30328Orientation.signs 27 0x3270713072b571a563723172a1b0b2a0327082307130312072b5a0b571a58073b05287b0a1b0b2a072a0327072b5a0b5b0a5ba75b075)) = box30328_4_gram173_run0 := by decide +kernel

private theorem box30328_4_gram173_run : box30328_4_gram172_left.bind (run row30328Orientation.signs 27 0x3270713072b571a563723172a1b0b2a0327082307130312072b5a0b571a58073b05287b0a1b0b2a072a0327072b5a0b5b0a5ba75b075) = box30328_4_gram173_run0 :=
  box30328_4_gram173_run0_eq

private def box30328_4_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram173_run0 0 0 0 5 (192901601469472) false).map Grid.toRows)
private def box30328_4_gram173_left : Option (Grid 12) := box30328_4_gram173_leftRows.map Grid.ofRows
private theorem box30328_4_gram173_left_eq : splitChild? row30328Orientation.signs box30328_4_gram173_run0 0 0 0 5 (192901601469472) false = box30328_4_gram173_left := by decide +kernel

private def box30328_4_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram173_run0 0 0 0 5 (192901601469472) true).map Grid.toRows)
private def box30328_4_gram173_right : Option (Grid 12) := box30328_4_gram173_rightRows.map Grid.ofRows
private theorem box30328_4_gram173_right_eq : splitChild? row30328Orientation.signs box30328_4_gram173_run0 0 0 0 5 (192901601469472) true = box30328_4_gram173_right := by decide +kernel

private def box30328_4_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram173_left.bind (run row30328Orientation.signs 32 0x807387628052853282b686738753825382a063705310321063b8a8b7a2b560727251a051a1b0b2a0867031707130b310a0b5a853a37231726072b052725121505310))).map Grid.toRows)
private def box30328_4_gram174_run0 : Option (Grid 12) := box30328_4_gram174_run0Rows.map Grid.ofRows
private theorem box30328_4_gram174_run0_eq : (box30328_4_gram173_left.bind (run row30328Orientation.signs 32 0x807387628052853282b686738753825382a063705310321063b8a8b7a2b560727251a051a1b0b2a0867031707130b310a0b5a853a37231726072b052725121505310)) = box30328_4_gram174_run0 := by decide +kernel

private def box30328_4_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram174_run0.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
private def box30328_4_gram174_run32 : Option (Grid 12) := box30328_4_gram174_run32Rows.map Grid.ofRows
private theorem box30328_4_gram174_run32_eq : (box30328_4_gram174_run0.bind (run row30328Orientation.signs 1 0x8073)) = box30328_4_gram174_run32 := by decide +kernel

private theorem box30328_4_gram174_run : box30328_4_gram173_left.bind (run row30328Orientation.signs 33 0x807387628052853282b686738753825382a063705310321063b8a8b7a2b560727251a051a1b0b2a0867031707130b310a0b5a853a37231726072b052725121505310) = box30328_4_gram174_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x807387628052853282b686738753825382a063705310321063b8a8b7a2b560727251a051a1b0b2a0867031707130b310a0b5a853a37231726072b052725121505310 box30328_4_gram174_run0_eq (box30328_4_gram174_run32_eq)

def box30328_4_gram174 : Tree 12 := .close 33 0x807387628052853282b686738753825382a063705310321063b8a8b7a2b560727251a051a1b0b2a0867031707130b310a0b5a853a37231726072b052725121505310
private theorem box30328_4_gram174_checked : box30328_4_gram174.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram173_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram174_run (by decide +kernel)

private def box30328_4_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram173_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_4_gram175_run0 : Option (Grid 12) := box30328_4_gram175_run0Rows.map Grid.ofRows
private theorem box30328_4_gram175_run0_eq : (box30328_4_gram173_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_4_gram175_run0 := by decide +kernel

private theorem box30328_4_gram175_run : box30328_4_gram173_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_4_gram175_run0 :=
  box30328_4_gram175_run0_eq

def box30328_4_gram175 : Tree 12 := .close 1 0x7150
private theorem box30328_4_gram175_checked : box30328_4_gram175.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram173_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram175_run (by decide +kernel)

def box30328_4_gram173 : Tree 12 := .split 27 0x3270713072b571a563723172a1b0b2a0327082307130312072b5a0b571a58073b05287b0a1b0b2a072a0327072b5a0b5b0a5ba75b075 0 5 (192901601469472) box30328_4_gram174 box30328_4_gram175
private theorem box30328_4_gram173_checked : box30328_4_gram173.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram172_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram173_run box30328_4_gram173_left_eq box30328_4_gram173_right_eq box30328_4_gram174_checked box30328_4_gram175_checked

private def box30328_4_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram172_right.bind (run row30328Orientation.signs 32 0x63b871a531726072a1b7b37672b5a0b571a5b2a07130a1b7b0a53172b052b2a072a03270713072b5a0b571a53172b052b2a072a063b8a1b7b37672b5a0b571a5b0a58675a172713065203172b052b2a072a063703270713072b5a0b571a5b0a5a17231726072b052b2a072a03270713072b5a0b571a5b0a5a1723172b052b2a072a0327072b5a0b571a5a172b052b2a072a071303120b052b2a0327072b5a0b5b0a580736372b052b2a072a0327065b7b3a7b0a772b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_4_gram176_run0 : Option (Grid 12) := box30328_4_gram176_run0Rows.map Grid.ofRows
private theorem box30328_4_gram176_run0_eq : (box30328_4_gram172_right.bind (run row30328Orientation.signs 32 0x63b871a531726072a1b7b37672b5a0b571a5b2a07130a1b7b0a53172b052b2a072a03270713072b5a0b571a53172b052b2a072a063b8a1b7b37672b5a0b571a5b0a58675a172713065203172b052b2a072a063703270713072b5a0b571a5b0a5a17231726072b052b2a072a03270713072b5a0b571a5b0a5a1723172b052b2a072a0327072b5a0b571a5a172b052b2a072a071303120b052b2a0327072b5a0b5b0a580736372b052b2a072a0327065b7b3a7b0a772b5a0b571a5b0a5ba75)) = box30328_4_gram176_run0 := by decide +kernel

private def box30328_4_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram176_run0.bind (run row30328Orientation.signs 32 0x63b871a531726072a1b7b37672b5a0b571a5b2a07130a1b7b0a53172b052b2a072a03270713072b5a0b571a53172b052b2a072a063b8a1b7b37672b5a0b571a5b0a58675a172713065203172b052b2a072a063703270713072b5a0b571a5b0a5a17231726072b052b2a072a03270713072b5a0b571a5b0a5a1723172b052))).map Grid.toRows)
private def box30328_4_gram176_run32 : Option (Grid 12) := box30328_4_gram176_run32Rows.map Grid.ofRows
private theorem box30328_4_gram176_run32_eq : (box30328_4_gram176_run0.bind (run row30328Orientation.signs 32 0x63b871a531726072a1b7b37672b5a0b571a5b2a07130a1b7b0a53172b052b2a072a03270713072b5a0b571a53172b052b2a072a063b8a1b7b37672b5a0b571a5b0a58675a172713065203172b052b2a072a063703270713072b5a0b571a5b0a5a17231726072b052b2a072a03270713072b5a0b571a5b0a5a1723172b052)) = box30328_4_gram176_run32 := by decide +kernel

private def box30328_4_gram176_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram176_run32.bind (run row30328Orientation.signs 31 0x63b871a531726072a1b7b37672b5a0b571a5b2a07130a1b7b0a53172b052b2a072a03270713072b5a0b571a53172b052b2a072a063b8a1b7b37672b5a0b5))).map Grid.toRows)
private def box30328_4_gram176_run64 : Option (Grid 12) := box30328_4_gram176_run64Rows.map Grid.ofRows
private theorem box30328_4_gram176_run64_eq : (box30328_4_gram176_run32.bind (run row30328Orientation.signs 31 0x63b871a531726072a1b7b37672b5a0b571a5b2a07130a1b7b0a53172b052b2a072a03270713072b5a0b571a53172b052b2a072a063b8a1b7b37672b5a0b5)) = box30328_4_gram176_run64 := by decide +kernel

private theorem box30328_4_gram176_run : box30328_4_gram172_right.bind (run row30328Orientation.signs 95 0x63b871a531726072a1b7b37672b5a0b571a5b2a07130a1b7b0a53172b052b2a072a03270713072b5a0b571a53172b052b2a072a063b8a1b7b37672b5a0b571a5b0a58675a172713065203172b052b2a072a063703270713072b5a0b571a5b0a5a17231726072b052b2a072a03270713072b5a0b571a5b0a5a1723172b052b2a072a0327072b5a0b571a5a172b052b2a072a071303120b052b2a0327072b5a0b5b0a580736372b052b2a072a0327065b7b3a7b0a772b5a0b571a5b0a5ba75) = box30328_4_gram176_run64 :=
  run_from_eq row30328Orientation.signs 32 63 0x63b871a531726072a1b7b37672b5a0b571a5b2a07130a1b7b0a53172b052b2a072a03270713072b5a0b571a53172b052b2a072a063b8a1b7b37672b5a0b571a5b0a58675a172713065203172b052b2a072a063703270713072b5a0b571a5b0a5a17231726072b052b2a072a03270713072b5a0b571a5b0a5a1723172b052b2a072a0327072b5a0b571a5a172b052b2a072a071303120b052b2a0327072b5a0b5b0a580736372b052b2a072a0327065b7b3a7b0a772b5a0b571a5b0a5ba75 box30328_4_gram176_run0_eq (run_from_eq row30328Orientation.signs 32 31 0x63b871a531726072a1b7b37672b5a0b571a5b2a07130a1b7b0a53172b052b2a072a03270713072b5a0b571a53172b052b2a072a063b8a1b7b37672b5a0b571a5b0a58675a172713065203172b052b2a072a063703270713072b5a0b571a5b0a5a17231726072b052b2a072a03270713072b5a0b571a5b0a5a1723172b052 box30328_4_gram176_run32_eq (box30328_4_gram176_run64_eq))

private def box30328_4_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram176_run64 0 0 0 5 (192901601469472) false).map Grid.toRows)
private def box30328_4_gram176_left : Option (Grid 12) := box30328_4_gram176_leftRows.map Grid.ofRows
private theorem box30328_4_gram176_left_eq : splitChild? row30328Orientation.signs box30328_4_gram176_run64 0 0 0 5 (192901601469472) false = box30328_4_gram176_left := by decide +kernel

private def box30328_4_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram176_run64 0 0 0 5 (192901601469472) true).map Grid.toRows)
private def box30328_4_gram176_right : Option (Grid 12) := box30328_4_gram176_rightRows.map Grid.ofRows
private theorem box30328_4_gram176_right_eq : splitChild? row30328Orientation.signs box30328_4_gram176_run64 0 0 0 5 (192901601469472) true = box30328_4_gram176_right := by decide +kernel

private def box30328_4_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram176_left.bind (run row30328Orientation.signs 32 0x7630638560738653607265325310321063b8867363703170b31063b872b5b1a58675a175876531726072b052b271b071327071306520b310721072b5b1a571a5a175a17231726072b052b27172a03270713072b5a0b571a5b0a5a1723172b052b27172a0327021507130))).map Grid.toRows)
private def box30328_4_gram177_run0 : Option (Grid 12) := box30328_4_gram177_run0Rows.map Grid.ofRows
private theorem box30328_4_gram177_run0_eq : (box30328_4_gram176_left.bind (run row30328Orientation.signs 32 0x7630638560738653607265325310321063b8867363703170b31063b872b5b1a58675a175876531726072b052b271b071327071306520b310721072b5b1a571a5a175a17231726072b052b27172a03270713072b5a0b571a5b0a5a1723172b052b27172a0327021507130)) = box30328_4_gram177_run0 := by decide +kernel

private def box30328_4_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram177_run0.bind (run row30328Orientation.signs 21 0x7630638560738653607265325310321063b8867363703170b31063b872b5b1a58675a175876531726072))).map Grid.toRows)
private def box30328_4_gram177_run32 : Option (Grid 12) := box30328_4_gram177_run32Rows.map Grid.ofRows
private theorem box30328_4_gram177_run32_eq : (box30328_4_gram177_run0.bind (run row30328Orientation.signs 21 0x7630638560738653607265325310321063b8867363703170b31063b872b5b1a58675a175876531726072)) = box30328_4_gram177_run32 := by decide +kernel

private theorem box30328_4_gram177_run : box30328_4_gram176_left.bind (run row30328Orientation.signs 53 0x7630638560738653607265325310321063b8867363703170b31063b872b5b1a58675a175876531726072b052b271b071327071306520b310721072b5b1a571a5a175a17231726072b052b27172a03270713072b5a0b571a5b0a5a1723172b052b27172a0327021507130) = box30328_4_gram177_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x7630638560738653607265325310321063b8867363703170b31063b872b5b1a58675a175876531726072b052b271b071327071306520b310721072b5b1a571a5a175a17231726072b052b27172a03270713072b5a0b571a5b0a5a1723172b052b27172a0327021507130 box30328_4_gram177_run0_eq (box30328_4_gram177_run32_eq)

def box30328_4_gram177 : Tree 12 := .close 53 0x7630638560738653607265325310321063b8867363703170b31063b872b5b1a58675a175876531726072b052b271b071327071306520b310721072b5b1a571a5a175a17231726072b052b27172a03270713072b5a0b571a5b0a5a1723172b052b27172a0327021507130
private theorem box30328_4_gram177_checked : box30328_4_gram177.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram176_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram177_run (by decide +kernel)

private def box30328_4_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram176_right.bind (run row30328Orientation.signs 32 0x65206587876560738730652063b8b376607386536072805282a072a063706520531063b882b6b376a2b572b586738073a85331726072b2a072a06370327082307130531063b8a8b7b376a2b572b5a0b571a5b0a586758765a1723172b052b271215071306520))).map Grid.toRows)
private def box30328_4_gram178_run0 : Option (Grid 12) := box30328_4_gram178_run0Rows.map Grid.ofRows
private theorem box30328_4_gram178_run0_eq : (box30328_4_gram176_right.bind (run row30328Orientation.signs 32 0x65206587876560738730652063b8b376607386536072805282a072a063706520531063b882b6b376a2b572b586738073a85331726072b2a072a06370327082307130531063b8a8b7b376a2b572b5a0b571a5b0a586758765a1723172b052b271215071306520)) = box30328_4_gram178_run0 := by decide +kernel

private def box30328_4_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram178_run0.bind (run row30328Orientation.signs 19 0x65206587876560738730652063b8b376607386536072805282a072a063706520531063b882b6))).map Grid.toRows)
private def box30328_4_gram178_run32 : Option (Grid 12) := box30328_4_gram178_run32Rows.map Grid.ofRows
private theorem box30328_4_gram178_run32_eq : (box30328_4_gram178_run0.bind (run row30328Orientation.signs 19 0x65206587876560738730652063b8b376607386536072805282a072a063706520531063b882b6)) = box30328_4_gram178_run32 := by decide +kernel

private theorem box30328_4_gram178_run : box30328_4_gram176_right.bind (run row30328Orientation.signs 51 0x65206587876560738730652063b8b376607386536072805282a072a063706520531063b882b6b376a2b572b586738073a85331726072b2a072a06370327082307130531063b8a8b7b376a2b572b5a0b571a5b0a586758765a1723172b052b271215071306520) = box30328_4_gram178_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x65206587876560738730652063b8b376607386536072805282a072a063706520531063b882b6b376a2b572b586738073a85331726072b2a072a06370327082307130531063b8a8b7b376a2b572b5a0b571a5b0a586758765a1723172b052b271215071306520 box30328_4_gram178_run0_eq (box30328_4_gram178_run32_eq)

def box30328_4_gram178 : Tree 12 := .close 51 0x65206587876560738730652063b8b376607386536072805282a072a063706520531063b882b6b376a2b572b586738073a85331726072b2a072a06370327082307130531063b8a8b7b376a2b572b5a0b571a5b0a586758765a1723172b052b271215071306520
private theorem box30328_4_gram178_checked : box30328_4_gram178.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram176_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram178_run (by decide +kernel)

def box30328_4_gram176 : Tree 12 := .split 95 0x63b871a531726072a1b7b37672b5a0b571a5b2a07130a1b7b0a53172b052b2a072a03270713072b5a0b571a53172b052b2a072a063b8a1b7b37672b5a0b571a5b0a58675a172713065203172b052b2a072a063703270713072b5a0b571a5b0a5a17231726072b052b2a072a03270713072b5a0b571a5b0a5a1723172b052b2a072a0327072b5a0b571a5a172b052b2a072a071303120b052b2a0327072b5a0b5b0a580736372b052b2a072a0327065b7b3a7b0a772b5a0b571a5b0a5ba75 0 5 (192901601469472) box30328_4_gram177 box30328_4_gram178
private theorem box30328_4_gram176_checked : box30328_4_gram176.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram172_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram176_run box30328_4_gram176_left_eq box30328_4_gram176_right_eq box30328_4_gram177_checked box30328_4_gram178_checked

def box30328_4_gram172 : Tree 12 := .split 2 0x72a0a073 5 7 (-136189205807270) box30328_4_gram173 box30328_4_gram176
private theorem box30328_4_gram172_checked : box30328_4_gram172.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram164_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram172_run box30328_4_gram172_left_eq box30328_4_gram172_right_eq box30328_4_gram173_checked box30328_4_gram176_checked

def box30328_4_gram164 : Tree 12 := .split 4 0xa152b052b2512150 0 7 (86612758542120) box30328_4_gram165 box30328_4_gram172
theorem box30328_4_gram164_checked : box30328_4_gram164.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram152_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram164_run box30328_4_gram164_left_eq box30328_4_gram164_right_eq box30328_4_gram165_checked box30328_4_gram172_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
