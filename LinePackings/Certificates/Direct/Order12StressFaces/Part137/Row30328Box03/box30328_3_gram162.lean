module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.Bounds

/-! # Gram checks for row 30328 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_3_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram150_right.bind (run row30328Orientation.signs 4 0xa152b052b2512150))).map Grid.toRows)
private def box30328_3_gram162_run0 : Option (Grid 12) := box30328_3_gram162_run0Rows.map Grid.ofRows
private theorem box30328_3_gram162_run0_eq : (box30328_3_gram150_right.bind (run row30328Orientation.signs 4 0xa152b052b2512150)) = box30328_3_gram162_run0 := by decide +kernel

private theorem box30328_3_gram162_run : box30328_3_gram150_right.bind (run row30328Orientation.signs 4 0xa152b052b2512150) = box30328_3_gram162_run0 :=
  box30328_3_gram162_run0_eq

private def box30328_3_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram162_run0 0 0 0 7 (86208089128671) false).map Grid.toRows)
private def box30328_3_gram162_left : Option (Grid 12) := box30328_3_gram162_leftRows.map Grid.ofRows
private theorem box30328_3_gram162_left_eq : splitChild? row30328Orientation.signs box30328_3_gram162_run0 0 0 0 7 (86208089128671) false = box30328_3_gram162_left := by decide +kernel

private def box30328_3_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram162_run0 0 0 0 7 (86208089128671) true).map Grid.toRows)
private def box30328_3_gram162_right : Option (Grid 12) := box30328_3_gram162_rightRows.map Grid.ofRows
private theorem box30328_3_gram162_right_eq : splitChild? row30328Orientation.signs box30328_3_gram162_run0 0 0 0 7 (86208089128671) true = box30328_3_gram162_right := by decide +kernel

private def box30328_3_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram162_left.bind (run row30328Orientation.signs 1 0x6120))).map Grid.toRows)
private def box30328_3_gram163_run0 : Option (Grid 12) := box30328_3_gram163_run0Rows.map Grid.ofRows
private theorem box30328_3_gram163_run0_eq : (box30328_3_gram162_left.bind (run row30328Orientation.signs 1 0x6120)) = box30328_3_gram163_run0 := by decide +kernel

private theorem box30328_3_gram163_run : box30328_3_gram162_left.bind (run row30328Orientation.signs 1 0x6120) = box30328_3_gram163_run0 :=
  box30328_3_gram163_run0_eq

private def box30328_3_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram163_run0 0 0 5 7 (-135729048382044) false).map Grid.toRows)
private def box30328_3_gram163_left : Option (Grid 12) := box30328_3_gram163_leftRows.map Grid.ofRows
private theorem box30328_3_gram163_left_eq : splitChild? row30328Orientation.signs box30328_3_gram163_run0 0 0 5 7 (-135729048382044) false = box30328_3_gram163_left := by decide +kernel

private def box30328_3_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram163_run0 0 0 5 7 (-135729048382044) true).map Grid.toRows)
private def box30328_3_gram163_right : Option (Grid 12) := box30328_3_gram163_rightRows.map Grid.ofRows
private theorem box30328_3_gram163_right_eq : splitChild? row30328Orientation.signs box30328_3_gram163_run0 0 0 5 7 (-135729048382044) true = box30328_3_gram163_right := by decide +kernel

private def box30328_3_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram163_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_3_gram164_run0 : Option (Grid 12) := box30328_3_gram164_run0Rows.map Grid.ofRows
private theorem box30328_3_gram164_run0_eq : (box30328_3_gram163_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_3_gram164_run0 := by decide +kernel

private theorem box30328_3_gram164_run : box30328_3_gram163_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_3_gram164_run0 :=
  box30328_3_gram164_run0_eq

private def box30328_3_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram164_run0 0 0 0 5 (192694888370008) false).map Grid.toRows)
private def box30328_3_gram164_left : Option (Grid 12) := box30328_3_gram164_leftRows.map Grid.ofRows
private theorem box30328_3_gram164_left_eq : splitChild? row30328Orientation.signs box30328_3_gram164_run0 0 0 0 5 (192694888370008) false = box30328_3_gram164_left := by decide +kernel

private def box30328_3_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram164_run0 0 0 0 5 (192694888370008) true).map Grid.toRows)
private def box30328_3_gram164_right : Option (Grid 12) := box30328_3_gram164_rightRows.map Grid.ofRows
private theorem box30328_3_gram164_right_eq : splitChild? row30328Orientation.signs box30328_3_gram164_run0 0 0 0 5 (192694888370008) true = box30328_3_gram164_right := by decide +kernel

private def box30328_3_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram164_left.bind (run row30328Orientation.signs 32 0x76327261762172a032a061a963b88673a672a372a17291726172a072a051a6b0a1b071b072a032a0b3706370b31063b8a2b5b1a58675876597a26572a372a1723172a0726072b052b271b071a05171b06520b310721092a672b571a5a6726372a17231726072b052b271b07132707120721072b571a5b0a5a1b2b2512150))).map Grid.toRows)
private def box30328_3_gram165_run0 : Option (Grid 12) := box30328_3_gram165_run0Rows.map Grid.ofRows
private theorem box30328_3_gram165_run0_eq : (box30328_3_gram164_left.bind (run row30328Orientation.signs 32 0x76327261762172a032a061a963b88673a672a372a17291726172a072a051a6b0a1b071b072a032a0b3706370b31063b8a2b5b1a58675876597a26572a372a1723172a0726072b052b271b071a05171b06520b310721092a672b571a5a6726372a17231726072b052b271b07132707120721072b571a5b0a5a1b2b2512150)) = box30328_3_gram165_run0 := by decide +kernel

private def box30328_3_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram165_run0.bind (run row30328Orientation.signs 31 0x76327261762172a032a061a963b88673a672a372a17291726172a072a051a6b0a1b071b072a032a0b3706370b31063b8a2b5b1a58675876597a26572a372))).map Grid.toRows)
private def box30328_3_gram165_run32 : Option (Grid 12) := box30328_3_gram165_run32Rows.map Grid.ofRows
private theorem box30328_3_gram165_run32_eq : (box30328_3_gram165_run0.bind (run row30328Orientation.signs 31 0x76327261762172a032a061a963b88673a672a372a17291726172a072a051a6b0a1b071b072a032a0b3706370b31063b8a2b5b1a58675876597a26572a372)) = box30328_3_gram165_run32 := by decide +kernel

private theorem box30328_3_gram165_run : box30328_3_gram164_left.bind (run row30328Orientation.signs 63 0x76327261762172a032a061a963b88673a672a372a17291726172a072a051a6b0a1b071b072a032a0b3706370b31063b8a2b5b1a58675876597a26572a372a1723172a0726072b052b271b071a05171b06520b310721092a672b571a5a6726372a17231726072b052b271b07132707120721072b571a5b0a5a1b2b2512150) = box30328_3_gram165_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x76327261762172a032a061a963b88673a672a372a17291726172a072a051a6b0a1b071b072a032a0b3706370b31063b8a2b5b1a58675876597a26572a372a1723172a0726072b052b271b071a05171b06520b310721092a672b571a5a6726372a17231726072b052b271b07132707120721072b571a5b0a5a1b2b2512150 box30328_3_gram165_run0_eq (box30328_3_gram165_run32_eq)

def box30328_3_gram165 : Tree 12 := .close 63 0x76327261762172a032a061a963b88673a672a372a17291726172a072a051a6b0a1b071b072a032a0b3706370b31063b8a2b5b1a58675876597a26572a372a1723172a0726072b052b271b071a05171b06520b310721092a672b571a5a6726372a17231726072b052b271b07132707120721072b571a5b0a5a1b2b2512150
private theorem box30328_3_gram165_checked : box30328_3_gram165.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram164_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram165_run (by decide +kernel)

private def box30328_3_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram164_right.bind (run row30328Orientation.signs 32 0x86535382853265326370763063b882b6b3a58653825382a08670637065205310321063b8a8b7867382738073a85331707130b310531063b8b376b1a5b0a5867587656572a1723172a07260727152b052b2717251a051ba216370327065207120721072b571a56372a1726072b27172513270712072b571a5a152b2512150))).map Grid.toRows)
private def box30328_3_gram166_run0 : Option (Grid 12) := box30328_3_gram166_run0Rows.map Grid.ofRows
private theorem box30328_3_gram166_run0_eq : (box30328_3_gram164_right.bind (run row30328Orientation.signs 32 0x86535382853265326370763063b882b6b3a58653825382a08670637065205310321063b8a8b7867382738073a85331707130b310531063b8b376b1a5b0a5867587656572a1723172a07260727152b052b2717251a051ba216370327065207120721072b571a56372a1726072b27172513270712072b571a5a152b2512150)) = box30328_3_gram166_run0 := by decide +kernel

private def box30328_3_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram166_run0.bind (run row30328Orientation.signs 31 0x86535382853265326370763063b882b6b3a58653825382a08670637065205310321063b8a8b7867382738073a85331707130b310531063b8b376b1a5b0a5))).map Grid.toRows)
private def box30328_3_gram166_run32 : Option (Grid 12) := box30328_3_gram166_run32Rows.map Grid.ofRows
private theorem box30328_3_gram166_run32_eq : (box30328_3_gram166_run0.bind (run row30328Orientation.signs 31 0x86535382853265326370763063b882b6b3a58653825382a08670637065205310321063b8a8b7867382738073a85331707130b310531063b8b376b1a5b0a5)) = box30328_3_gram166_run32 := by decide +kernel

private theorem box30328_3_gram166_run : box30328_3_gram164_right.bind (run row30328Orientation.signs 63 0x86535382853265326370763063b882b6b3a58653825382a08670637065205310321063b8a8b7867382738073a85331707130b310531063b8b376b1a5b0a5867587656572a1723172a07260727152b052b2717251a051ba216370327065207120721072b571a56372a1726072b27172513270712072b571a5a152b2512150) = box30328_3_gram166_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x86535382853265326370763063b882b6b3a58653825382a08670637065205310321063b8a8b7867382738073a85331707130b310531063b8b376b1a5b0a5867587656572a1723172a07260727152b052b2717251a051ba216370327065207120721072b571a56372a1726072b27172513270712072b571a5a152b2512150 box30328_3_gram166_run0_eq (box30328_3_gram166_run32_eq)

def box30328_3_gram166 : Tree 12 := .close 63 0x86535382853265326370763063b882b6b3a58653825382a08670637065205310321063b8a8b7867382738073a85331707130b310531063b8b376b1a5b0a5867587656572a1723172a07260727152b052b2717251a051ba216370327065207120721072b571a56372a1726072b27172513270712072b571a5a152b2512150
private theorem box30328_3_gram166_checked : box30328_3_gram166.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram164_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram166_run (by decide +kernel)

def box30328_3_gram164 : Tree 12 := .split 1 0xba75 0 5 (192694888370008) box30328_3_gram165 box30328_3_gram166
private theorem box30328_3_gram164_checked : box30328_3_gram164.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram163_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram164_run box30328_3_gram164_left_eq box30328_3_gram164_right_eq box30328_3_gram165_checked box30328_3_gram166_checked

private def box30328_3_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram163_right.bind (run row30328Orientation.signs 10 0x713031203270807372a065b7b3a787b572b5ba75))).map Grid.toRows)
private def box30328_3_gram167_run0 : Option (Grid 12) := box30328_3_gram167_run0Rows.map Grid.ofRows
private theorem box30328_3_gram167_run0_eq : (box30328_3_gram163_right.bind (run row30328Orientation.signs 10 0x713031203270807372a065b7b3a787b572b5ba75)) = box30328_3_gram167_run0 := by decide +kernel

private theorem box30328_3_gram167_run : box30328_3_gram163_right.bind (run row30328Orientation.signs 10 0x713031203270807372a065b7b3a787b572b5ba75) = box30328_3_gram167_run0 :=
  box30328_3_gram167_run0_eq

private def box30328_3_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram167_run0 0 0 0 5 (192694888370008) false).map Grid.toRows)
private def box30328_3_gram167_left : Option (Grid 12) := box30328_3_gram167_leftRows.map Grid.ofRows
private theorem box30328_3_gram167_left_eq : splitChild? row30328Orientation.signs box30328_3_gram167_run0 0 0 0 5 (192694888370008) false = box30328_3_gram167_left := by decide +kernel

private def box30328_3_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram167_run0 0 0 0 5 (192694888370008) true).map Grid.toRows)
private def box30328_3_gram167_right : Option (Grid 12) := box30328_3_gram167_rightRows.map Grid.ofRows
private theorem box30328_3_gram167_right_eq : splitChild? row30328Orientation.signs box30328_3_gram167_run0 0 0 0 5 (192694888370008) true = box30328_3_gram167_right := by decide +kernel

private def box30328_3_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram167_left.bind (run row30328Orientation.signs 32 0x307676856385608587657683658370838673807380a2a87285726572a072607287528732a051823182a063703270317087305310721063b8a8b781b782b680b6a2b572b5b1a571a58675b275a1758765b3a26572a3726372a1723172a0726072b052b271b071a051327065207120721072b571a5b0a5a1526052b2512150))).map Grid.toRows)
private def box30328_3_gram168_run0 : Option (Grid 12) := box30328_3_gram168_run0Rows.map Grid.ofRows
private theorem box30328_3_gram168_run0_eq : (box30328_3_gram167_left.bind (run row30328Orientation.signs 32 0x307676856385608587657683658370838673807380a2a87285726572a072607287528732a051823182a063703270317087305310721063b8a8b781b782b680b6a2b572b5b1a571a58675b275a1758765b3a26572a3726372a1723172a0726072b052b271b071a051327065207120721072b571a5b0a5a1526052b2512150)) = box30328_3_gram168_run0 := by decide +kernel

private def box30328_3_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram168_run0.bind (run row30328Orientation.signs 31 0x307676856385608587657683658370838673807380a2a87285726572a072607287528732a051823182a063703270317087305310721063b8a8b781b782b6))).map Grid.toRows)
private def box30328_3_gram168_run32 : Option (Grid 12) := box30328_3_gram168_run32Rows.map Grid.ofRows
private theorem box30328_3_gram168_run32_eq : (box30328_3_gram168_run0.bind (run row30328Orientation.signs 31 0x307676856385608587657683658370838673807380a2a87285726572a072607287528732a051823182a063703270317087305310721063b8a8b781b782b6)) = box30328_3_gram168_run32 := by decide +kernel

private theorem box30328_3_gram168_run : box30328_3_gram167_left.bind (run row30328Orientation.signs 63 0x307676856385608587657683658370838673807380a2a87285726572a072607287528732a051823182a063703270317087305310721063b8a8b781b782b680b6a2b572b5b1a571a58675b275a1758765b3a26572a3726372a1723172a0726072b052b271b071a051327065207120721072b571a5b0a5a1526052b2512150) = box30328_3_gram168_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x307676856385608587657683658370838673807380a2a87285726572a072607287528732a051823182a063703270317087305310721063b8a8b781b782b680b6a2b572b5b1a571a58675b275a1758765b3a26572a3726372a1723172a0726072b052b271b071a051327065207120721072b571a5b0a5a1526052b2512150 box30328_3_gram168_run0_eq (box30328_3_gram168_run32_eq)

def box30328_3_gram168 : Tree 12 := .close 63 0x307676856385608587657683658370838673807380a2a87285726572a072607287528732a051823182a063703270317087305310721063b8a8b781b782b680b6a2b572b5b1a571a58675b275a1758765b3a26572a3726372a1723172a0726072b052b271b071a051327065207120721072b571a5b0a5a1526052b2512150
private theorem box30328_3_gram168_checked : box30328_3_gram168.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram167_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram168_run (by decide +kernel)

private def box30328_3_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram167_right.bind (run row30328Orientation.signs 32 0x853282708760873076305310321063b882b680b63276638586738073b052b271b0716370317071306520531063b887653172607265207120b310721072b5b1a571a5867565726372a17231726072b052b271b071327065207120721072b571a5b0a5a1526052b2512150))).map Grid.toRows)
private def box30328_3_gram169_run0 : Option (Grid 12) := box30328_3_gram169_run0Rows.map Grid.ofRows
private theorem box30328_3_gram169_run0_eq : (box30328_3_gram167_right.bind (run row30328Orientation.signs 32 0x853282708760873076305310321063b882b680b63276638586738073b052b271b0716370317071306520531063b887653172607265207120b310721072b5b1a571a5867565726372a17231726072b052b271b071327065207120721072b571a5b0a5a1526052b2512150)) = box30328_3_gram169_run0 := by decide +kernel

private def box30328_3_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram169_run0.bind (run row30328Orientation.signs 21 0x853282708760873076305310321063b882b680b63276638586738073b052b271b0716370317071306520))).map Grid.toRows)
private def box30328_3_gram169_run32 : Option (Grid 12) := box30328_3_gram169_run32Rows.map Grid.ofRows
private theorem box30328_3_gram169_run32_eq : (box30328_3_gram169_run0.bind (run row30328Orientation.signs 21 0x853282708760873076305310321063b882b680b63276638586738073b052b271b0716370317071306520)) = box30328_3_gram169_run32 := by decide +kernel

private theorem box30328_3_gram169_run : box30328_3_gram167_right.bind (run row30328Orientation.signs 53 0x853282708760873076305310321063b882b680b63276638586738073b052b271b0716370317071306520531063b887653172607265207120b310721072b5b1a571a5867565726372a17231726072b052b271b071327065207120721072b571a5b0a5a1526052b2512150) = box30328_3_gram169_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x853282708760873076305310321063b882b680b63276638586738073b052b271b0716370317071306520531063b887653172607265207120b310721072b5b1a571a5867565726372a17231726072b052b271b071327065207120721072b571a5b0a5a1526052b2512150 box30328_3_gram169_run0_eq (box30328_3_gram169_run32_eq)

def box30328_3_gram169 : Tree 12 := .close 53 0x853282708760873076305310321063b882b680b63276638586738073b052b271b0716370317071306520531063b887653172607265207120b310721072b5b1a571a5867565726372a17231726072b052b271b071327065207120721072b571a5b0a5a1526052b2512150
private theorem box30328_3_gram169_checked : box30328_3_gram169.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram167_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram169_run (by decide +kernel)

def box30328_3_gram167 : Tree 12 := .split 10 0x713031203270807372a065b7b3a787b572b5ba75 0 5 (192694888370008) box30328_3_gram168 box30328_3_gram169
private theorem box30328_3_gram167_checked : box30328_3_gram167.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram163_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram167_run box30328_3_gram167_left_eq box30328_3_gram167_right_eq box30328_3_gram168_checked box30328_3_gram169_checked

def box30328_3_gram163 : Tree 12 := .split 1 0x6120 5 7 (-135729048382044) box30328_3_gram164 box30328_3_gram167
private theorem box30328_3_gram163_checked : box30328_3_gram163.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram162_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram163_run box30328_3_gram163_left_eq box30328_3_gram163_right_eq box30328_3_gram164_checked box30328_3_gram167_checked

private def box30328_3_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram162_right.bind (run row30328Orientation.signs 2 0x72a0a073))).map Grid.toRows)
private def box30328_3_gram170_run0 : Option (Grid 12) := box30328_3_gram170_run0Rows.map Grid.ofRows
private theorem box30328_3_gram170_run0_eq : (box30328_3_gram162_right.bind (run row30328Orientation.signs 2 0x72a0a073)) = box30328_3_gram170_run0 := by decide +kernel

private theorem box30328_3_gram170_run : box30328_3_gram162_right.bind (run row30328Orientation.signs 2 0x72a0a073) = box30328_3_gram170_run0 :=
  box30328_3_gram170_run0_eq

private def box30328_3_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram170_run0 0 0 5 7 (-135729048382044) false).map Grid.toRows)
private def box30328_3_gram170_left : Option (Grid 12) := box30328_3_gram170_leftRows.map Grid.ofRows
private theorem box30328_3_gram170_left_eq : splitChild? row30328Orientation.signs box30328_3_gram170_run0 0 0 5 7 (-135729048382044) false = box30328_3_gram170_left := by decide +kernel

private def box30328_3_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram170_run0 0 0 5 7 (-135729048382044) true).map Grid.toRows)
private def box30328_3_gram170_right : Option (Grid 12) := box30328_3_gram170_rightRows.map Grid.ofRows
private theorem box30328_3_gram170_right_eq : splitChild? row30328Orientation.signs box30328_3_gram170_run0 0 0 5 7 (-135729048382044) true = box30328_3_gram170_right := by decide +kernel

private def box30328_3_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram170_left.bind (run row30328Orientation.signs 32 0x63b88073317287b08670637032708230713072b571a58073b3a2a37263723172607287b0a1b0b2a0327072b5a0b571a5b052a1b0b2a072a0b0a7a0b5b0a5ba75))).map Grid.toRows)
private def box30328_3_gram171_run0 : Option (Grid 12) := box30328_3_gram171_run0Rows.map Grid.ofRows
private theorem box30328_3_gram171_run0_eq : (box30328_3_gram170_left.bind (run row30328Orientation.signs 32 0x63b88073317287b08670637032708230713072b571a58073b3a2a37263723172607287b0a1b0b2a0327072b5a0b571a5b052a1b0b2a072a0b0a7a0b5b0a5ba75)) = box30328_3_gram171_run0 := by decide +kernel

private theorem box30328_3_gram171_run : box30328_3_gram170_left.bind (run row30328Orientation.signs 32 0x63b88073317287b08670637032708230713072b571a58073b3a2a37263723172607287b0a1b0b2a0327072b5a0b571a5b052a1b0b2a072a0b0a7a0b5b0a5ba75) = box30328_3_gram171_run0 :=
  box30328_3_gram171_run0_eq

private def box30328_3_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram171_run0 0 0 0 5 (192694888370008) false).map Grid.toRows)
private def box30328_3_gram171_left : Option (Grid 12) := box30328_3_gram171_leftRows.map Grid.ofRows
private theorem box30328_3_gram171_left_eq : splitChild? row30328Orientation.signs box30328_3_gram171_run0 0 0 0 5 (192694888370008) false = box30328_3_gram171_left := by decide +kernel

private def box30328_3_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram171_run0 0 0 0 5 (192694888370008) true).map Grid.toRows)
private def box30328_3_gram171_right : Option (Grid 12) := box30328_3_gram171_rightRows.map Grid.ofRows
private theorem box30328_3_gram171_right_eq : splitChild? row30328Orientation.signs box30328_3_gram171_run0 0 0 0 5 (192694888370008) true = box30328_3_gram171_right := by decide +kernel

private def box30328_3_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram171_left.bind (run row30328Orientation.signs 32 0x85638653538285326532637063b882b6b3a58673875382536072725182a0637071306520b3105310321063b8a8b7b1a56072b0527251a1b0b2a0867031707130b310a0b5a85331726072b0527251a05121505310))).map Grid.toRows)
private def box30328_3_gram172_run0 : Option (Grid 12) := box30328_3_gram172_run0Rows.map Grid.ofRows
private theorem box30328_3_gram172_run0_eq : (box30328_3_gram171_left.bind (run row30328Orientation.signs 32 0x85638653538285326532637063b882b6b3a58673875382536072725182a0637071306520b3105310321063b8a8b7b1a56072b0527251a1b0b2a0867031707130b310a0b5a85331726072b0527251a05121505310)) = box30328_3_gram172_run0 := by decide +kernel

private def box30328_3_gram172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram172_run0.bind (run row30328Orientation.signs 10 0x85638653538285326532637063b882b6b3a58673))).map Grid.toRows)
private def box30328_3_gram172_run32 : Option (Grid 12) := box30328_3_gram172_run32Rows.map Grid.ofRows
private theorem box30328_3_gram172_run32_eq : (box30328_3_gram172_run0.bind (run row30328Orientation.signs 10 0x85638653538285326532637063b882b6b3a58673)) = box30328_3_gram172_run32 := by decide +kernel

private theorem box30328_3_gram172_run : box30328_3_gram171_left.bind (run row30328Orientation.signs 42 0x85638653538285326532637063b882b6b3a58673875382536072725182a0637071306520b3105310321063b8a8b7b1a56072b0527251a1b0b2a0867031707130b310a0b5a85331726072b0527251a05121505310) = box30328_3_gram172_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x85638653538285326532637063b882b6b3a58673875382536072725182a0637071306520b3105310321063b8a8b7b1a56072b0527251a1b0b2a0867031707130b310a0b5a85331726072b0527251a05121505310 box30328_3_gram172_run0_eq (box30328_3_gram172_run32_eq)

def box30328_3_gram172 : Tree 12 := .close 42 0x85638653538285326532637063b882b6b3a58673875382536072725182a0637071306520b3105310321063b8a8b7b1a56072b0527251a1b0b2a0867031707130b310a0b5a85331726072b0527251a05121505310
private theorem box30328_3_gram172_checked : box30328_3_gram172.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram171_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram172_run (by decide +kernel)

private def box30328_3_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram171_right.bind (run row30328Orientation.signs 31 0x652060b880b66583807387538653b052b27186706370531063b8b3a5b1a5867380738753b3a26572a372a1726072ba215370327031707250715021506520))).map Grid.toRows)
private def box30328_3_gram173_run0 : Option (Grid 12) := box30328_3_gram173_run0Rows.map Grid.ofRows
private theorem box30328_3_gram173_run0_eq : (box30328_3_gram171_right.bind (run row30328Orientation.signs 31 0x652060b880b66583807387538653b052b27186706370531063b8b3a5b1a5867380738753b3a26572a372a1726072ba215370327031707250715021506520)) = box30328_3_gram173_run0 := by decide +kernel

private theorem box30328_3_gram173_run : box30328_3_gram171_right.bind (run row30328Orientation.signs 31 0x652060b880b66583807387538653b052b27186706370531063b8b3a5b1a5867380738753b3a26572a372a1726072ba215370327031707250715021506520) = box30328_3_gram173_run0 :=
  box30328_3_gram173_run0_eq

def box30328_3_gram173 : Tree 12 := .close 31 0x652060b880b66583807387538653b052b27186706370531063b8b3a5b1a5867380738753b3a26572a372a1726072ba215370327031707250715021506520
private theorem box30328_3_gram173_checked : box30328_3_gram173.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram171_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram173_run (by decide +kernel)

def box30328_3_gram171 : Tree 12 := .split 32 0x63b88073317287b08670637032708230713072b571a58073b3a2a37263723172607287b0a1b0b2a0327072b5a0b571a5b052a1b0b2a072a0b0a7a0b5b0a5ba75 0 5 (192694888370008) box30328_3_gram172 box30328_3_gram173
private theorem box30328_3_gram171_checked : box30328_3_gram171.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram170_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram171_run box30328_3_gram171_left_eq box30328_3_gram171_right_eq box30328_3_gram172_checked box30328_3_gram173_checked

private def box30328_3_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram170_right.bind (run row30328Orientation.signs 32 0x63b8b37672b5a0b5b1a571a5867331726072b052b27172a063703270713063b8a1b7b37672b5a0b5b1a571a531726072b052b27172a063703270713063b8a1b7b37672b5a0b571a531726072b052b27172a0713063b8a1b7b37672b5a0b571a586753172b052b2a072a06370327071306520a1b772b5a0b571a5b0a5a17231726072b052b2a072a07130a0b571a5b0a5a1723172b0523270713072b571a5a1723172b2a072a03270713072b5a0b571a5b0a5a1723172b052b2a072a0327072b5a0b571a5a172b052b2a072a07130312072b5a0b5b052b2a0327072b5a0b5b0a56372b052b2a072a0327065b7b3a7b0a787b572b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_3_gram174_run0 : Option (Grid 12) := box30328_3_gram174_run0Rows.map Grid.ofRows
private theorem box30328_3_gram174_run0_eq : (box30328_3_gram170_right.bind (run row30328Orientation.signs 32 0x63b8b37672b5a0b5b1a571a5867331726072b052b27172a063703270713063b8a1b7b37672b5a0b5b1a571a531726072b052b27172a063703270713063b8a1b7b37672b5a0b571a531726072b052b27172a0713063b8a1b7b37672b5a0b571a586753172b052b2a072a06370327071306520a1b772b5a0b571a5b0a5a17231726072b052b2a072a07130a0b571a5b0a5a1723172b0523270713072b571a5a1723172b2a072a03270713072b5a0b571a5b0a5a1723172b052b2a072a0327072b5a0b571a5a172b052b2a072a07130312072b5a0b5b052b2a0327072b5a0b5b0a56372b052b2a072a0327065b7b3a7b0a787b572b5a0b571a5b0a5ba75)) = box30328_3_gram174_run0 := by decide +kernel

private def box30328_3_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram174_run0.bind (run row30328Orientation.signs 32 0x63b8b37672b5a0b5b1a571a5867331726072b052b27172a063703270713063b8a1b7b37672b5a0b5b1a571a531726072b052b27172a063703270713063b8a1b7b37672b5a0b571a531726072b052b27172a0713063b8a1b7b37672b5a0b571a586753172b052b2a072a06370327071306520a1b772b5a0b571a5b0a5a17231726072b052b2a072a07130a0b571a5b0a5a1723172b0523270713072b571a5a1723172b2a072a03270713072b5a0b571a5b0a5a1723172b052b2a072a0))).map Grid.toRows)
private def box30328_3_gram174_run32 : Option (Grid 12) := box30328_3_gram174_run32Rows.map Grid.ofRows
private theorem box30328_3_gram174_run32_eq : (box30328_3_gram174_run0.bind (run row30328Orientation.signs 32 0x63b8b37672b5a0b5b1a571a5867331726072b052b27172a063703270713063b8a1b7b37672b5a0b5b1a571a531726072b052b27172a063703270713063b8a1b7b37672b5a0b571a531726072b052b27172a0713063b8a1b7b37672b5a0b571a586753172b052b2a072a06370327071306520a1b772b5a0b571a5b0a5a17231726072b052b2a072a07130a0b571a5b0a5a1723172b0523270713072b571a5a1723172b2a072a03270713072b5a0b571a5b0a5a1723172b052b2a072a0)) = box30328_3_gram174_run32 := by decide +kernel

private def box30328_3_gram174_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram174_run32.bind (run row30328Orientation.signs 32 0x63b8b37672b5a0b5b1a571a5867331726072b052b27172a063703270713063b8a1b7b37672b5a0b5b1a571a531726072b052b27172a063703270713063b8a1b7b37672b5a0b571a531726072b052b27172a0713063b8a1b7b37672b5a0b571a586753172b052b2a072a06370327071306520a1b772b5a0b571a5b0a5))).map Grid.toRows)
private def box30328_3_gram174_run64 : Option (Grid 12) := box30328_3_gram174_run64Rows.map Grid.ofRows
private theorem box30328_3_gram174_run64_eq : (box30328_3_gram174_run32.bind (run row30328Orientation.signs 32 0x63b8b37672b5a0b5b1a571a5867331726072b052b27172a063703270713063b8a1b7b37672b5a0b5b1a571a531726072b052b27172a063703270713063b8a1b7b37672b5a0b571a531726072b052b27172a0713063b8a1b7b37672b5a0b571a586753172b052b2a072a06370327071306520a1b772b5a0b571a5b0a5)) = box30328_3_gram174_run64 := by decide +kernel

private def box30328_3_gram174_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram174_run64.bind (run row30328Orientation.signs 30 0x63b8b37672b5a0b5b1a571a5867331726072b052b27172a063703270713063b8a1b7b37672b5a0b5b1a571a531726072b052b27172a0637032707130))).map Grid.toRows)
private def box30328_3_gram174_run96 : Option (Grid 12) := box30328_3_gram174_run96Rows.map Grid.ofRows
private theorem box30328_3_gram174_run96_eq : (box30328_3_gram174_run64.bind (run row30328Orientation.signs 30 0x63b8b37672b5a0b5b1a571a5867331726072b052b27172a063703270713063b8a1b7b37672b5a0b5b1a571a531726072b052b27172a0637032707130)) = box30328_3_gram174_run96 := by decide +kernel

private theorem box30328_3_gram174_run : box30328_3_gram170_right.bind (run row30328Orientation.signs 126 0x63b8b37672b5a0b5b1a571a5867331726072b052b27172a063703270713063b8a1b7b37672b5a0b5b1a571a531726072b052b27172a063703270713063b8a1b7b37672b5a0b571a531726072b052b27172a0713063b8a1b7b37672b5a0b571a586753172b052b2a072a06370327071306520a1b772b5a0b571a5b0a5a17231726072b052b2a072a07130a0b571a5b0a5a1723172b0523270713072b571a5a1723172b2a072a03270713072b5a0b571a5b0a5a1723172b052b2a072a0327072b5a0b571a5a172b052b2a072a07130312072b5a0b5b052b2a0327072b5a0b5b0a56372b052b2a072a0327065b7b3a7b0a787b572b5a0b571a5b0a5ba75) = box30328_3_gram174_run96 :=
  run_from_eq row30328Orientation.signs 32 94 0x63b8b37672b5a0b5b1a571a5867331726072b052b27172a063703270713063b8a1b7b37672b5a0b5b1a571a531726072b052b27172a063703270713063b8a1b7b37672b5a0b571a531726072b052b27172a0713063b8a1b7b37672b5a0b571a586753172b052b2a072a06370327071306520a1b772b5a0b571a5b0a5a17231726072b052b2a072a07130a0b571a5b0a5a1723172b0523270713072b571a5a1723172b2a072a03270713072b5a0b571a5b0a5a1723172b052b2a072a0327072b5a0b571a5a172b052b2a072a07130312072b5a0b5b052b2a0327072b5a0b5b0a56372b052b2a072a0327065b7b3a7b0a787b572b5a0b571a5b0a5ba75 box30328_3_gram174_run0_eq (run_from_eq row30328Orientation.signs 32 62 0x63b8b37672b5a0b5b1a571a5867331726072b052b27172a063703270713063b8a1b7b37672b5a0b5b1a571a531726072b052b27172a063703270713063b8a1b7b37672b5a0b571a531726072b052b27172a0713063b8a1b7b37672b5a0b571a586753172b052b2a072a06370327071306520a1b772b5a0b571a5b0a5a17231726072b052b2a072a07130a0b571a5b0a5a1723172b0523270713072b571a5a1723172b2a072a03270713072b5a0b571a5b0a5a1723172b052b2a072a0 box30328_3_gram174_run32_eq (run_from_eq row30328Orientation.signs 32 30 0x63b8b37672b5a0b5b1a571a5867331726072b052b27172a063703270713063b8a1b7b37672b5a0b5b1a571a531726072b052b27172a063703270713063b8a1b7b37672b5a0b571a531726072b052b27172a0713063b8a1b7b37672b5a0b571a586753172b052b2a072a06370327071306520a1b772b5a0b571a5b0a5 box30328_3_gram174_run64_eq (box30328_3_gram174_run96_eq)))

private def box30328_3_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram174_run96 0 0 0 5 (192694888370008) false).map Grid.toRows)
private def box30328_3_gram174_left : Option (Grid 12) := box30328_3_gram174_leftRows.map Grid.ofRows
private theorem box30328_3_gram174_left_eq : splitChild? row30328Orientation.signs box30328_3_gram174_run96 0 0 0 5 (192694888370008) false = box30328_3_gram174_left := by decide +kernel

private def box30328_3_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram174_run96 0 0 0 5 (192694888370008) true).map Grid.toRows)
private def box30328_3_gram174_right : Option (Grid 12) := box30328_3_gram174_rightRows.map Grid.ofRows
private theorem box30328_3_gram174_right_eq : splitChild? row30328Orientation.signs box30328_3_gram174_run96 0 0 0 5 (192694888370008) true = box30328_3_gram174_right := by decide +kernel

private def box30328_3_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram174_left.bind (run row30328Orientation.signs 32 0x706360726370763063b886536520b310531063b8b1a5a175867331726072b052b271b071637032707130b310721063b8b37672b5b1a571a58675a175876531726072b052b2716370215071306520))).map Grid.toRows)
private def box30328_3_gram175_run0 : Option (Grid 12) := box30328_3_gram175_run0Rows.map Grid.ofRows
private theorem box30328_3_gram175_run0_eq : (box30328_3_gram174_left.bind (run row30328Orientation.signs 32 0x706360726370763063b886536520b310531063b8b1a5a175867331726072b052b271b071637032707130b310721063b8b37672b5b1a571a58675a175876531726072b052b2716370215071306520)) = box30328_3_gram175_run0 := by decide +kernel

private def box30328_3_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram175_run0.bind (run row30328Orientation.signs 7 0x706360726370763063b886536520))).map Grid.toRows)
private def box30328_3_gram175_run32 : Option (Grid 12) := box30328_3_gram175_run32Rows.map Grid.ofRows
private theorem box30328_3_gram175_run32_eq : (box30328_3_gram175_run0.bind (run row30328Orientation.signs 7 0x706360726370763063b886536520)) = box30328_3_gram175_run32 := by decide +kernel

private theorem box30328_3_gram175_run : box30328_3_gram174_left.bind (run row30328Orientation.signs 39 0x706360726370763063b886536520b310531063b8b1a5a175867331726072b052b271b071637032707130b310721063b8b37672b5b1a571a58675a175876531726072b052b2716370215071306520) = box30328_3_gram175_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x706360726370763063b886536520b310531063b8b1a5a175867331726072b052b271b071637032707130b310721063b8b37672b5b1a571a58675a175876531726072b052b2716370215071306520 box30328_3_gram175_run0_eq (box30328_3_gram175_run32_eq)

def box30328_3_gram175 : Tree 12 := .close 39 0x706360726370763063b886536520b310531063b8b1a5a175867331726072b052b271b071637032707130b310721063b8b37672b5b1a571a58675a175876531726072b052b2716370215071306520
private theorem box30328_3_gram175_checked : box30328_3_gram175.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram174_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram175_run (by decide +kernel)

private def box30328_3_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram174_right.bind (run row30328Orientation.signs 32 0x87628732867087307630723063b882b6b3a532858765807360737263875386538253a37260728052653282a072a06370b3105310321063b8a8b782b6b376a2b572b5a0b5b1a5b0a5a17586738073a8536072b052b25172a0637031707130531063b8b376a2b572b5a0b5b1a571a5b0a58675a175876531726072b052b27172a063703270215071306520))).map Grid.toRows)
private def box30328_3_gram176_run0 : Option (Grid 12) := box30328_3_gram176_run0Rows.map Grid.ofRows
private theorem box30328_3_gram176_run0_eq : (box30328_3_gram174_right.bind (run row30328Orientation.signs 32 0x87628732867087307630723063b882b6b3a532858765807360737263875386538253a37260728052653282a072a06370b3105310321063b8a8b782b6b376a2b572b5a0b5b1a5b0a5a17586738073a8536072b052b25172a0637031707130531063b8b376a2b572b5a0b5b1a571a5b0a58675a175876531726072b052b27172a063703270215071306520)) = box30328_3_gram176_run0 := by decide +kernel

private def box30328_3_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram176_run0.bind (run row30328Orientation.signs 32 0x87628732867087307630723063b882b6b3a532858765807360737263875386538253a37260728052653282a072a06370b3105310321063b8a8b782b6b376a2b572b5a0b5b1a5b0a5a175))).map Grid.toRows)
private def box30328_3_gram176_run32 : Option (Grid 12) := box30328_3_gram176_run32Rows.map Grid.ofRows
private theorem box30328_3_gram176_run32_eq : (box30328_3_gram176_run0.bind (run row30328Orientation.signs 32 0x87628732867087307630723063b882b6b3a532858765807360737263875386538253a37260728052653282a072a06370b3105310321063b8a8b782b6b376a2b572b5a0b5b1a5b0a5a175)) = box30328_3_gram176_run32 := by decide +kernel

private def box30328_3_gram176_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram176_run32.bind (run row30328Orientation.signs 5 0x87628732867087307630))).map Grid.toRows)
private def box30328_3_gram176_run64 : Option (Grid 12) := box30328_3_gram176_run64Rows.map Grid.ofRows
private theorem box30328_3_gram176_run64_eq : (box30328_3_gram176_run32.bind (run row30328Orientation.signs 5 0x87628732867087307630)) = box30328_3_gram176_run64 := by decide +kernel

private theorem box30328_3_gram176_run : box30328_3_gram174_right.bind (run row30328Orientation.signs 69 0x87628732867087307630723063b882b6b3a532858765807360737263875386538253a37260728052653282a072a06370b3105310321063b8a8b782b6b376a2b572b5a0b5b1a5b0a5a17586738073a8536072b052b25172a0637031707130531063b8b376a2b572b5a0b5b1a571a5b0a58675a175876531726072b052b27172a063703270215071306520) = box30328_3_gram176_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x87628732867087307630723063b882b6b3a532858765807360737263875386538253a37260728052653282a072a06370b3105310321063b8a8b782b6b376a2b572b5a0b5b1a5b0a5a17586738073a8536072b052b25172a0637031707130531063b8b376a2b572b5a0b5b1a571a5b0a58675a175876531726072b052b27172a063703270215071306520 box30328_3_gram176_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x87628732867087307630723063b882b6b3a532858765807360737263875386538253a37260728052653282a072a06370b3105310321063b8a8b782b6b376a2b572b5a0b5b1a5b0a5a175 box30328_3_gram176_run32_eq (box30328_3_gram176_run64_eq))

def box30328_3_gram176 : Tree 12 := .close 69 0x87628732867087307630723063b882b6b3a532858765807360737263875386538253a37260728052653282a072a06370b3105310321063b8a8b782b6b376a2b572b5a0b5b1a5b0a5a17586738073a8536072b052b25172a0637031707130531063b8b376a2b572b5a0b5b1a571a5b0a58675a175876531726072b052b27172a063703270215071306520
private theorem box30328_3_gram176_checked : box30328_3_gram176.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram174_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram176_run (by decide +kernel)

def box30328_3_gram174 : Tree 12 := .split 126 0x63b8b37672b5a0b5b1a571a5867331726072b052b27172a063703270713063b8a1b7b37672b5a0b5b1a571a531726072b052b27172a063703270713063b8a1b7b37672b5a0b571a531726072b052b27172a0713063b8a1b7b37672b5a0b571a586753172b052b2a072a06370327071306520a1b772b5a0b571a5b0a5a17231726072b052b2a072a07130a0b571a5b0a5a1723172b0523270713072b571a5a1723172b2a072a03270713072b5a0b571a5b0a5a1723172b052b2a072a0327072b5a0b571a5a172b052b2a072a07130312072b5a0b5b052b2a0327072b5a0b5b0a56372b052b2a072a0327065b7b3a7b0a787b572b5a0b571a5b0a5ba75 0 5 (192694888370008) box30328_3_gram175 box30328_3_gram176
private theorem box30328_3_gram174_checked : box30328_3_gram174.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram170_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram174_run box30328_3_gram174_left_eq box30328_3_gram174_right_eq box30328_3_gram175_checked box30328_3_gram176_checked

def box30328_3_gram170 : Tree 12 := .split 2 0x72a0a073 5 7 (-135729048382044) box30328_3_gram171 box30328_3_gram174
private theorem box30328_3_gram170_checked : box30328_3_gram170.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram162_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram170_run box30328_3_gram170_left_eq box30328_3_gram170_right_eq box30328_3_gram171_checked box30328_3_gram174_checked

def box30328_3_gram162 : Tree 12 := .split 4 0xa152b052b2512150 0 7 (86208089128671) box30328_3_gram163 box30328_3_gram170
theorem box30328_3_gram162_checked : box30328_3_gram162.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram150_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram162_run box30328_3_gram162_left_eq box30328_3_gram162_right_eq box30328_3_gram163_checked box30328_3_gram170_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
