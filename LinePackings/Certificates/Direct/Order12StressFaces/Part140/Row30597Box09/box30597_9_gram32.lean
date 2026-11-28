module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box09.Bounds

/-! # Gram checks for row 30597 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30597_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram28_right.bind (run row30597Orientation.signs 1 0x3210))).map Grid.toRows)
private def box30597_9_gram32_run0 : Option (Grid 12) := box30597_9_gram32_run0Rows.map Grid.ofRows
private theorem box30597_9_gram32_run0_eq : (box30597_9_gram28_right.bind (run row30597Orientation.signs 1 0x3210)) = box30597_9_gram32_run0 := by decide +kernel

private theorem box30597_9_gram32_run : box30597_9_gram28_right.bind (run row30597Orientation.signs 1 0x3210) = box30597_9_gram32_run0 :=
  box30597_9_gram32_run0_eq

private def box30597_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram32_run0 0 0 1 10 (171934326791403) false).map Grid.toRows)
private def box30597_9_gram32_left : Option (Grid 12) := box30597_9_gram32_leftRows.map Grid.ofRows
private theorem box30597_9_gram32_left_eq : splitChild? row30597Orientation.signs box30597_9_gram32_run0 0 0 1 10 (171934326791403) false = box30597_9_gram32_left := by decide +kernel

private def box30597_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram32_run0 0 0 1 10 (171934326791403) true).map Grid.toRows)
private def box30597_9_gram32_right : Option (Grid 12) := box30597_9_gram32_rightRows.map Grid.ofRows
private theorem box30597_9_gram32_right_eq : splitChild? row30597Orientation.signs box30597_9_gram32_run0 0 0 1 10 (171934326791403) true = box30597_9_gram32_right := by decide +kernel

private theorem box30597_9_gram33_run : box30597_9_gram32_left.bind (run row30597Orientation.signs 0 0x0) = box30597_9_gram32_left :=
  run_from_zero row30597Orientation.signs 0 box30597_9_gram32_left

private def box30597_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram32_left 0 0 1 2 (143178775136977) false).map Grid.toRows)
private def box30597_9_gram33_left : Option (Grid 12) := box30597_9_gram33_leftRows.map Grid.ofRows
private theorem box30597_9_gram33_left_eq : splitChild? row30597Orientation.signs box30597_9_gram32_left 0 0 1 2 (143178775136977) false = box30597_9_gram33_left := by decide +kernel

private def box30597_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram32_left 0 0 1 2 (143178775136977) true).map Grid.toRows)
private def box30597_9_gram33_right : Option (Grid 12) := box30597_9_gram33_rightRows.map Grid.ofRows
private theorem box30597_9_gram33_right_eq : splitChild? row30597Orientation.signs box30597_9_gram32_left 0 0 1 2 (143178775136977) true = box30597_9_gram33_right := by decide +kernel

private def box30597_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram33_left.bind (run row30597Orientation.signs 4 0x64525471b0627152))).map Grid.toRows)
private def box30597_9_gram34_run0 : Option (Grid 12) := box30597_9_gram34_run0Rows.map Grid.ofRows
private theorem box30597_9_gram34_run0_eq : (box30597_9_gram33_left.bind (run row30597Orientation.signs 4 0x64525471b0627152)) = box30597_9_gram34_run0 := by decide +kernel

private theorem box30597_9_gram34_run : box30597_9_gram33_left.bind (run row30597Orientation.signs 4 0x64525471b0627152) = box30597_9_gram34_run0 :=
  box30597_9_gram34_run0_eq

private def box30597_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram34_run0 0 0 1 10 (154160369083184) false).map Grid.toRows)
private def box30597_9_gram34_left : Option (Grid 12) := box30597_9_gram34_leftRows.map Grid.ofRows
private theorem box30597_9_gram34_left_eq : splitChild? row30597Orientation.signs box30597_9_gram34_run0 0 0 1 10 (154160369083184) false = box30597_9_gram34_left := by decide +kernel

private def box30597_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram34_run0 0 0 1 10 (154160369083184) true).map Grid.toRows)
private def box30597_9_gram34_right : Option (Grid 12) := box30597_9_gram34_rightRows.map Grid.ofRows
private theorem box30597_9_gram34_right_eq : splitChild? row30597Orientation.signs box30597_9_gram34_run0 0 0 1 10 (154160369083184) true = box30597_9_gram34_right := by decide +kernel

private theorem box30597_9_gram35_run : box30597_9_gram34_left.bind (run row30597Orientation.signs 0 0x0) = box30597_9_gram34_left :=
  run_from_zero row30597Orientation.signs 0 box30597_9_gram34_left

private def box30597_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram34_left 0 0 1 2 (128069674173527) false).map Grid.toRows)
private def box30597_9_gram35_left : Option (Grid 12) := box30597_9_gram35_leftRows.map Grid.ofRows
private theorem box30597_9_gram35_left_eq : splitChild? row30597Orientation.signs box30597_9_gram34_left 0 0 1 2 (128069674173527) false = box30597_9_gram35_left := by decide +kernel

private def box30597_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram34_left 0 0 1 2 (128069674173527) true).map Grid.toRows)
private def box30597_9_gram35_right : Option (Grid 12) := box30597_9_gram35_rightRows.map Grid.ofRows
private theorem box30597_9_gram35_right_eq : splitChild? row30597Orientation.signs box30597_9_gram34_left 0 0 1 2 (128069674173527) true = box30597_9_gram35_right := by decide +kernel

private def box30597_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram35_left.bind (run row30597Orientation.signs 32 0x40b9b061904140b991b7b1a2b761b261b0619041b16040b9b093904191b79764b4a2a421b32131204076647542755471b761b0613270a475a765b1a27152615270526052a251a6215021))).map Grid.toRows)
private def box30597_9_gram36_run0 : Option (Grid 12) := box30597_9_gram36_run0Rows.map Grid.ofRows
private theorem box30597_9_gram36_run0_eq : (box30597_9_gram35_left.bind (run row30597Orientation.signs 32 0x40b9b061904140b991b7b1a2b761b261b0619041b16040b9b093904191b79764b4a2a421b32131204076647542755471b761b0613270a475a765b1a27152615270526052a251a6215021)) = box30597_9_gram36_run0 := by decide +kernel

private def box30597_9_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram36_run0.bind (run row30597Orientation.signs 5 0x40b9b061904140b991b7))).map Grid.toRows)
private def box30597_9_gram36_run32 : Option (Grid 12) := box30597_9_gram36_run32Rows.map Grid.ofRows
private theorem box30597_9_gram36_run32_eq : (box30597_9_gram36_run0.bind (run row30597Orientation.signs 5 0x40b9b061904140b991b7)) = box30597_9_gram36_run32 := by decide +kernel

private theorem box30597_9_gram36_run : box30597_9_gram35_left.bind (run row30597Orientation.signs 37 0x40b9b061904140b991b7b1a2b761b261b0619041b16040b9b093904191b79764b4a2a421b32131204076647542755471b761b0613270a475a765b1a27152615270526052a251a6215021) = box30597_9_gram36_run32 :=
  run_from_eq row30597Orientation.signs 32 5 0x40b9b061904140b991b7b1a2b761b261b0619041b16040b9b093904191b79764b4a2a421b32131204076647542755471b761b0613270a475a765b1a27152615270526052a251a6215021 box30597_9_gram36_run0_eq (box30597_9_gram36_run32_eq)

def box30597_9_gram36 : Tree 12 := .close 37 0x40b9b061904140b991b7b1a2b761b261b0619041b16040b9b093904191b79764b4a2a421b32131204076647542755471b761b0613270a475a765b1a27152615270526052a251a6215021
private theorem box30597_9_gram36_checked : box30597_9_gram36.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram35_left = true :=
  Tree.checkToFrom_close_eq box30597_9_gram36_run (by decide +kernel)

private def box30597_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram35_right.bind (run row30597Orientation.signs 32 0x70a8a087806363b13170b16073a8b093b361a3706370317073a8637163519041b321a370537073a891b79764a37031204076647573545471b761b061a751537032705310b1a27152615270526052a251a05150213120))).map Grid.toRows)
private def box30597_9_gram37_run0 : Option (Grid 12) := box30597_9_gram37_run0Rows.map Grid.ofRows
private theorem box30597_9_gram37_run0_eq : (box30597_9_gram35_right.bind (run row30597Orientation.signs 32 0x70a8a087806363b13170b16073a8b093b361a3706370317073a8637163519041b321a370537073a891b79764a37031204076647573545471b761b061a751537032705310b1a27152615270526052a251a05150213120)) = box30597_9_gram37_run0 := by decide +kernel

private def box30597_9_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram37_run0.bind (run row30597Orientation.signs 11 0x70a8a087806363b13170b16073a8b093b361a3706370))).map Grid.toRows)
private def box30597_9_gram37_run32 : Option (Grid 12) := box30597_9_gram37_run32Rows.map Grid.ofRows
private theorem box30597_9_gram37_run32_eq : (box30597_9_gram37_run0.bind (run row30597Orientation.signs 11 0x70a8a087806363b13170b16073a8b093b361a3706370)) = box30597_9_gram37_run32 := by decide +kernel

private theorem box30597_9_gram37_run : box30597_9_gram35_right.bind (run row30597Orientation.signs 43 0x70a8a087806363b13170b16073a8b093b361a3706370317073a8637163519041b321a370537073a891b79764a37031204076647573545471b761b061a751537032705310b1a27152615270526052a251a05150213120) = box30597_9_gram37_run32 :=
  run_from_eq row30597Orientation.signs 32 11 0x70a8a087806363b13170b16073a8b093b361a3706370317073a8637163519041b321a370537073a891b79764a37031204076647573545471b761b061a751537032705310b1a27152615270526052a251a05150213120 box30597_9_gram37_run0_eq (box30597_9_gram37_run32_eq)

def box30597_9_gram37 : Tree 12 := .close 43 0x70a8a087806363b13170b16073a8b093b361a3706370317073a8637163519041b321a370537073a891b79764a37031204076647573545471b761b061a751537032705310b1a27152615270526052a251a05150213120
private theorem box30597_9_gram37_checked : box30597_9_gram37.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram35_right = true :=
  Tree.checkToFrom_close_eq box30597_9_gram37_run (by decide +kernel)

def box30597_9_gram35 : Tree 12 := .split 0 0x0 1 2 (128069674173527) box30597_9_gram36 box30597_9_gram37
private theorem box30597_9_gram35_checked : box30597_9_gram35.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram34_left = true :=
  Tree.checkToFrom_split_eq box30597_9_gram35_run box30597_9_gram35_left_eq box30597_9_gram35_right_eq box30597_9_gram36_checked box30597_9_gram37_checked

private theorem box30597_9_gram38_run : box30597_9_gram34_right.bind (run row30597Orientation.signs 0 0x0) = box30597_9_gram34_right :=
  run_from_zero row30597Orientation.signs 0 box30597_9_gram34_right

private def box30597_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram34_right 0 0 1 2 (128069674173527) false).map Grid.toRows)
private def box30597_9_gram38_left : Option (Grid 12) := box30597_9_gram38_leftRows.map Grid.ofRows
private theorem box30597_9_gram38_left_eq : splitChild? row30597Orientation.signs box30597_9_gram34_right 0 0 1 2 (128069674173527) false = box30597_9_gram38_left := by decide +kernel

private def box30597_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram34_right 0 0 1 2 (128069674173527) true).map Grid.toRows)
private def box30597_9_gram38_right : Option (Grid 12) := box30597_9_gram38_rightRows.map Grid.ofRows
private theorem box30597_9_gram38_right_eq : splitChild? row30597Orientation.signs box30597_9_gram34_right 0 0 1 2 (128069674173527) true = box30597_9_gram38_right := by decide +kernel

private def box30597_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram38_left.bind (run row30597Orientation.signs 32 0xb7a0a780b76070a880a7a0b6a765b093806363b1a6b0b3706370b760b16073a890b7b0936321b370a370635073a890b7b0939041a370537073a891b79764b321a32053203120407664755471b761b061a7513270b1a27152615270526052a251a051a6215021))).map Grid.toRows)
private def box30597_9_gram39_run0 : Option (Grid 12) := box30597_9_gram39_run0Rows.map Grid.ofRows
private theorem box30597_9_gram39_run0_eq : (box30597_9_gram38_left.bind (run row30597Orientation.signs 32 0xb7a0a780b76070a880a7a0b6a765b093806363b1a6b0b3706370b760b16073a890b7b0936321b370a370635073a890b7b0939041a370537073a891b79764b321a32053203120407664755471b761b061a7513270b1a27152615270526052a251a051a6215021)) = box30597_9_gram39_run0 := by decide +kernel

private def box30597_9_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram39_run0.bind (run row30597Orientation.signs 19 0xb7a0a780b76070a880a7a0b6a765b093806363b1a6b0b3706370b760b16073a890b7b0936321))).map Grid.toRows)
private def box30597_9_gram39_run32 : Option (Grid 12) := box30597_9_gram39_run32Rows.map Grid.ofRows
private theorem box30597_9_gram39_run32_eq : (box30597_9_gram39_run0.bind (run row30597Orientation.signs 19 0xb7a0a780b76070a880a7a0b6a765b093806363b1a6b0b3706370b760b16073a890b7b0936321)) = box30597_9_gram39_run32 := by decide +kernel

private theorem box30597_9_gram39_run : box30597_9_gram38_left.bind (run row30597Orientation.signs 51 0xb7a0a780b76070a880a7a0b6a765b093806363b1a6b0b3706370b760b16073a890b7b0936321b370a370635073a890b7b0939041a370537073a891b79764b321a32053203120407664755471b761b061a7513270b1a27152615270526052a251a051a6215021) = box30597_9_gram39_run32 :=
  run_from_eq row30597Orientation.signs 32 19 0xb7a0a780b76070a880a7a0b6a765b093806363b1a6b0b3706370b760b16073a890b7b0936321b370a370635073a890b7b0939041a370537073a891b79764b321a32053203120407664755471b761b061a7513270b1a27152615270526052a251a051a6215021 box30597_9_gram39_run0_eq (box30597_9_gram39_run32_eq)

def box30597_9_gram39 : Tree 12 := .close 51 0xb7a0a780b76070a880a7a0b6a765b093806363b1a6b0b3706370b760b16073a890b7b0936321b370a370635073a890b7b0939041a370537073a891b79764b321a32053203120407664755471b761b061a7513270b1a27152615270526052a251a051a6215021
private theorem box30597_9_gram39_checked : box30597_9_gram39.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram38_left = true :=
  Tree.checkToFrom_close_eq box30597_9_gram39_run (by decide +kernel)

private def box30597_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram38_right.bind (run row30597Orientation.signs 32 0xb36131606130631031b663b1b370637073a8b093b361a3706370317073a8637163519041a370537073a891b79764a37031204076647573545471b761b061a751537032705310b1a27152615270526052a251a05150213120))).map Grid.toRows)
private def box30597_9_gram40_run0 : Option (Grid 12) := box30597_9_gram40_run0Rows.map Grid.ofRows
private theorem box30597_9_gram40_run0_eq : (box30597_9_gram38_right.bind (run row30597Orientation.signs 32 0xb36131606130631031b663b1b370637073a8b093b361a3706370317073a8637163519041a370537073a891b79764a37031204076647573545471b761b061a751537032705310b1a27152615270526052a251a05150213120)) = box30597_9_gram40_run0 := by decide +kernel

private def box30597_9_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram40_run0.bind (run row30597Orientation.signs 12 0xb36131606130631031b663b1b370637073a8b093b361a370))).map Grid.toRows)
private def box30597_9_gram40_run32 : Option (Grid 12) := box30597_9_gram40_run32Rows.map Grid.ofRows
private theorem box30597_9_gram40_run32_eq : (box30597_9_gram40_run0.bind (run row30597Orientation.signs 12 0xb36131606130631031b663b1b370637073a8b093b361a370)) = box30597_9_gram40_run32 := by decide +kernel

private theorem box30597_9_gram40_run : box30597_9_gram38_right.bind (run row30597Orientation.signs 44 0xb36131606130631031b663b1b370637073a8b093b361a3706370317073a8637163519041a370537073a891b79764a37031204076647573545471b761b061a751537032705310b1a27152615270526052a251a05150213120) = box30597_9_gram40_run32 :=
  run_from_eq row30597Orientation.signs 32 12 0xb36131606130631031b663b1b370637073a8b093b361a3706370317073a8637163519041a370537073a891b79764a37031204076647573545471b761b061a751537032705310b1a27152615270526052a251a05150213120 box30597_9_gram40_run0_eq (box30597_9_gram40_run32_eq)

def box30597_9_gram40 : Tree 12 := .close 44 0xb36131606130631031b663b1b370637073a8b093b361a3706370317073a8637163519041a370537073a891b79764a37031204076647573545471b761b061a751537032705310b1a27152615270526052a251a05150213120
private theorem box30597_9_gram40_checked : box30597_9_gram40.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram38_right = true :=
  Tree.checkToFrom_close_eq box30597_9_gram40_run (by decide +kernel)

def box30597_9_gram38 : Tree 12 := .split 0 0x0 1 2 (128069674173527) box30597_9_gram39 box30597_9_gram40
private theorem box30597_9_gram38_checked : box30597_9_gram38.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram34_right = true :=
  Tree.checkToFrom_split_eq box30597_9_gram38_run box30597_9_gram38_left_eq box30597_9_gram38_right_eq box30597_9_gram39_checked box30597_9_gram40_checked

def box30597_9_gram34 : Tree 12 := .split 4 0x64525471b0627152 1 10 (154160369083184) box30597_9_gram35 box30597_9_gram38
private theorem box30597_9_gram34_checked : box30597_9_gram34.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram33_left = true :=
  Tree.checkToFrom_split_eq box30597_9_gram34_run box30597_9_gram34_left_eq box30597_9_gram34_right_eq box30597_9_gram35_checked box30597_9_gram38_checked

private def box30597_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram33_right.bind (run row30597Orientation.signs 4 0xb062715231203210))).map Grid.toRows)
private def box30597_9_gram41_run0 : Option (Grid 12) := box30597_9_gram41_run0Rows.map Grid.ofRows
private theorem box30597_9_gram41_run0_eq : (box30597_9_gram33_right.bind (run row30597Orientation.signs 4 0xb062715231203210)) = box30597_9_gram41_run0 := by decide +kernel

private theorem box30597_9_gram41_run : box30597_9_gram33_right.bind (run row30597Orientation.signs 4 0xb062715231203210) = box30597_9_gram41_run0 :=
  box30597_9_gram41_run0_eq

private def box30597_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram41_run0 0 0 1 10 (154160369083184) false).map Grid.toRows)
private def box30597_9_gram41_left : Option (Grid 12) := box30597_9_gram41_leftRows.map Grid.ofRows
private theorem box30597_9_gram41_left_eq : splitChild? row30597Orientation.signs box30597_9_gram41_run0 0 0 1 10 (154160369083184) false = box30597_9_gram41_left := by decide +kernel

private def box30597_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram41_run0 0 0 1 10 (154160369083184) true).map Grid.toRows)
private def box30597_9_gram41_right : Option (Grid 12) := box30597_9_gram41_rightRows.map Grid.ofRows
private theorem box30597_9_gram41_right_eq : splitChild? row30597Orientation.signs box30597_9_gram41_run0 0 0 1 10 (154160369083184) true = box30597_9_gram41_right := by decide +kernel

private theorem box30597_9_gram42_run : box30597_9_gram41_left.bind (run row30597Orientation.signs 0 0x0) = box30597_9_gram41_left :=
  run_from_zero row30597Orientation.signs 0 box30597_9_gram41_left

private def box30597_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram41_left 0 0 1 2 (158287876100427) false).map Grid.toRows)
private def box30597_9_gram42_left : Option (Grid 12) := box30597_9_gram42_leftRows.map Grid.ofRows
private theorem box30597_9_gram42_left_eq : splitChild? row30597Orientation.signs box30597_9_gram41_left 0 0 1 2 (158287876100427) false = box30597_9_gram42_left := by decide +kernel

private def box30597_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram41_left 0 0 1 2 (158287876100427) true).map Grid.toRows)
private def box30597_9_gram42_right : Option (Grid 12) := box30597_9_gram42_rightRows.map Grid.ofRows
private theorem box30597_9_gram42_right_eq : splitChild? row30597Orientation.signs box30597_9_gram41_left 0 0 1 2 (158287876100427) true = box30597_9_gram42_right := by decide +kernel

private def box30597_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram42_left.bind (run row30597Orientation.signs 32 0xb73131b0b370b760b12073a8b08373b1b3718061a370317073a8b8718671b861a37081a781757354a061537085a773545471b761b061a751537073205310b1a27152615270526052a251a051a6215021))).map Grid.toRows)
private def box30597_9_gram43_run0 : Option (Grid 12) := box30597_9_gram43_run0Rows.map Grid.ofRows
private theorem box30597_9_gram43_run0_eq : (box30597_9_gram42_left.bind (run row30597Orientation.signs 32 0xb73131b0b370b760b12073a8b08373b1b3718061a370317073a8b8718671b861a37081a781757354a061537085a773545471b761b061a751537073205310b1a27152615270526052a251a051a6215021)) = box30597_9_gram43_run0 := by decide +kernel

private def box30597_9_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram43_run0.bind (run row30597Orientation.signs 8 0xb73131b0b370b760b12073a8b08373b1))).map Grid.toRows)
private def box30597_9_gram43_run32 : Option (Grid 12) := box30597_9_gram43_run32Rows.map Grid.ofRows
private theorem box30597_9_gram43_run32_eq : (box30597_9_gram43_run0.bind (run row30597Orientation.signs 8 0xb73131b0b370b760b12073a8b08373b1)) = box30597_9_gram43_run32 := by decide +kernel

private theorem box30597_9_gram43_run : box30597_9_gram42_left.bind (run row30597Orientation.signs 40 0xb73131b0b370b760b12073a8b08373b1b3718061a370317073a8b8718671b861a37081a781757354a061537085a773545471b761b061a751537073205310b1a27152615270526052a251a051a6215021) = box30597_9_gram43_run32 :=
  run_from_eq row30597Orientation.signs 32 8 0xb73131b0b370b760b12073a8b08373b1b3718061a370317073a8b8718671b861a37081a781757354a061537085a773545471b761b061a751537073205310b1a27152615270526052a251a051a6215021 box30597_9_gram43_run0_eq (box30597_9_gram43_run32_eq)

def box30597_9_gram43 : Tree 12 := .close 40 0xb73131b0b370b760b12073a8b08373b1b3718061a370317073a8b8718671b861a37081a781757354a061537085a773545471b761b061a751537073205310b1a27152615270526052a251a051a6215021
private theorem box30597_9_gram43_checked : box30597_9_gram43.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram42_left = true :=
  Tree.checkToFrom_close_eq box30597_9_gram43_run (by decide +kernel)

private def box30597_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram42_right.bind (run row30597Orientation.signs 32 0x90b690b3b0839083b0a2b371b861a0618061984196a0317073a881a7a6759083a781867184718061a37081a781757354a061537085a7735470526052a942a47154714271b7615061a751a6515370532092106175b1a271527052a251a0515021))).map Grid.toRows)
private def box30597_9_gram44_run0 : Option (Grid 12) := box30597_9_gram44_run0Rows.map Grid.ofRows
private theorem box30597_9_gram44_run0_eq : (box30597_9_gram42_right.bind (run row30597Orientation.signs 32 0x90b690b3b0839083b0a2b371b861a0618061984196a0317073a881a7a6759083a781867184718061a37081a781757354a061537085a7735470526052a942a47154714271b7615061a751a6515370532092106175b1a271527052a251a0515021)) = box30597_9_gram44_run0 := by decide +kernel

private def box30597_9_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram44_run0.bind (run row30597Orientation.signs 16 0x90b690b3b0839083b0a2b371b861a0618061984196a0317073a881a7a6759083))).map Grid.toRows)
private def box30597_9_gram44_run32 : Option (Grid 12) := box30597_9_gram44_run32Rows.map Grid.ofRows
private theorem box30597_9_gram44_run32_eq : (box30597_9_gram44_run0.bind (run row30597Orientation.signs 16 0x90b690b3b0839083b0a2b371b861a0618061984196a0317073a881a7a6759083)) = box30597_9_gram44_run32 := by decide +kernel

private theorem box30597_9_gram44_run : box30597_9_gram42_right.bind (run row30597Orientation.signs 48 0x90b690b3b0839083b0a2b371b861a0618061984196a0317073a881a7a6759083a781867184718061a37081a781757354a061537085a7735470526052a942a47154714271b7615061a751a6515370532092106175b1a271527052a251a0515021) = box30597_9_gram44_run32 :=
  run_from_eq row30597Orientation.signs 32 16 0x90b690b3b0839083b0a2b371b861a0618061984196a0317073a881a7a6759083a781867184718061a37081a781757354a061537085a7735470526052a942a47154714271b7615061a751a6515370532092106175b1a271527052a251a0515021 box30597_9_gram44_run0_eq (box30597_9_gram44_run32_eq)

def box30597_9_gram44 : Tree 12 := .close 48 0x90b690b3b0839083b0a2b371b861a0618061984196a0317073a881a7a6759083a781867184718061a37081a781757354a061537085a7735470526052a942a47154714271b7615061a751a6515370532092106175b1a271527052a251a0515021
private theorem box30597_9_gram44_checked : box30597_9_gram44.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram42_right = true :=
  Tree.checkToFrom_close_eq box30597_9_gram44_run (by decide +kernel)

def box30597_9_gram42 : Tree 12 := .split 0 0x0 1 2 (158287876100427) box30597_9_gram43 box30597_9_gram44
private theorem box30597_9_gram42_checked : box30597_9_gram42.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram41_left = true :=
  Tree.checkToFrom_split_eq box30597_9_gram42_run box30597_9_gram42_left_eq box30597_9_gram42_right_eq box30597_9_gram43_checked box30597_9_gram44_checked

private def box30597_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram41_right.bind (run row30597Orientation.signs 4 0x85a781a5a675a751))).map Grid.toRows)
private def box30597_9_gram45_run0 : Option (Grid 12) := box30597_9_gram45_run0Rows.map Grid.ofRows
private theorem box30597_9_gram45_run0_eq : (box30597_9_gram41_right.bind (run row30597Orientation.signs 4 0x85a781a5a675a751)) = box30597_9_gram45_run0 := by decide +kernel

private theorem box30597_9_gram45_run : box30597_9_gram41_right.bind (run row30597Orientation.signs 4 0x85a781a5a675a751) = box30597_9_gram45_run0 :=
  box30597_9_gram45_run0_eq

private def box30597_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram45_run0 0 0 1 2 (158287876100427) false).map Grid.toRows)
private def box30597_9_gram45_left : Option (Grid 12) := box30597_9_gram45_leftRows.map Grid.ofRows
private theorem box30597_9_gram45_left_eq : splitChild? row30597Orientation.signs box30597_9_gram45_run0 0 0 1 2 (158287876100427) false = box30597_9_gram45_left := by decide +kernel

private def box30597_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram45_run0 0 0 1 2 (158287876100427) true).map Grid.toRows)
private def box30597_9_gram45_right : Option (Grid 12) := box30597_9_gram45_rightRows.map Grid.ofRows
private theorem box30597_9_gram45_right_eq : splitChild? row30597Orientation.signs box30597_9_gram45_run0 0 0 1 2 (158287876100427) true = box30597_9_gram45_right := by decide +kernel

private def box30597_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram45_left.bind (run row30597Orientation.signs 32 0x60b3b0737063b37273b163b163703120321073a832b731b6b173b371a3706370317073a86351a370537073a8a3707354b0a25471b761a061a751537073205310a6b2b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_9_gram46_run0 : Option (Grid 12) := box30597_9_gram46_run0Rows.map Grid.ofRows
private theorem box30597_9_gram46_run0_eq : (box30597_9_gram45_left.bind (run row30597Orientation.signs 32 0x60b3b0737063b37273b163b163703120321073a832b731b6b173b371a3706370317073a86351a370537073a8a3707354b0a25471b761a061a751537073205310a6b2b1a27152615270526052a251a0515021)) = box30597_9_gram46_run0 := by decide +kernel

private def box30597_9_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram46_run0.bind (run row30597Orientation.signs 9 0x60b3b0737063b37273b163b1637031203210))).map Grid.toRows)
private def box30597_9_gram46_run32 : Option (Grid 12) := box30597_9_gram46_run32Rows.map Grid.ofRows
private theorem box30597_9_gram46_run32_eq : (box30597_9_gram46_run0.bind (run row30597Orientation.signs 9 0x60b3b0737063b37273b163b1637031203210)) = box30597_9_gram46_run32 := by decide +kernel

private theorem box30597_9_gram46_run : box30597_9_gram45_left.bind (run row30597Orientation.signs 41 0x60b3b0737063b37273b163b163703120321073a832b731b6b173b371a3706370317073a86351a370537073a8a3707354b0a25471b761a061a751537073205310a6b2b1a27152615270526052a251a0515021) = box30597_9_gram46_run32 :=
  run_from_eq row30597Orientation.signs 32 9 0x60b3b0737063b37273b163b163703120321073a832b731b6b173b371a3706370317073a86351a370537073a8a3707354b0a25471b761a061a751537073205310a6b2b1a27152615270526052a251a0515021 box30597_9_gram46_run0_eq (box30597_9_gram46_run32_eq)

def box30597_9_gram46 : Tree 12 := .close 41 0x60b3b0737063b37273b163b163703120321073a832b731b6b173b371a3706370317073a86351a370537073a8a3707354b0a25471b761a061a751537073205310a6b2b1a27152615270526052a251a0515021
private theorem box30597_9_gram46_checked : box30597_9_gram46.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram45_left = true :=
  Tree.checkToFrom_close_eq box30597_9_gram46_run (by decide +kernel)

private def box30597_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram45_right.bind (run row30597Orientation.signs 11 0xa18585a1857181a781a6a675a751a651817571526152))).map Grid.toRows)
private def box30597_9_gram47_run0 : Option (Grid 12) := box30597_9_gram47_run0Rows.map Grid.ofRows
private theorem box30597_9_gram47_run0_eq : (box30597_9_gram45_right.bind (run row30597Orientation.signs 11 0xa18585a1857181a781a6a675a751a651817571526152)) = box30597_9_gram47_run0 := by decide +kernel

private theorem box30597_9_gram47_run : box30597_9_gram45_right.bind (run row30597Orientation.signs 11 0xa18585a1857181a781a6a675a751a651817571526152) = box30597_9_gram47_run0 :=
  box30597_9_gram47_run0_eq

def box30597_9_gram47 : Tree 12 := .close 11 0xa18585a1857181a781a6a675a751a651817571526152
private theorem box30597_9_gram47_checked : box30597_9_gram47.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram45_right = true :=
  Tree.checkToFrom_close_eq box30597_9_gram47_run (by decide +kernel)

def box30597_9_gram45 : Tree 12 := .split 4 0x85a781a5a675a751 1 2 (158287876100427) box30597_9_gram46 box30597_9_gram47
private theorem box30597_9_gram45_checked : box30597_9_gram45.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram41_right = true :=
  Tree.checkToFrom_split_eq box30597_9_gram45_run box30597_9_gram45_left_eq box30597_9_gram45_right_eq box30597_9_gram46_checked box30597_9_gram47_checked

def box30597_9_gram41 : Tree 12 := .split 4 0xb062715231203210 1 10 (154160369083184) box30597_9_gram42 box30597_9_gram45
private theorem box30597_9_gram41_checked : box30597_9_gram41.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram33_right = true :=
  Tree.checkToFrom_split_eq box30597_9_gram41_run box30597_9_gram41_left_eq box30597_9_gram41_right_eq box30597_9_gram42_checked box30597_9_gram45_checked

def box30597_9_gram33 : Tree 12 := .split 0 0x0 1 2 (143178775136977) box30597_9_gram34 box30597_9_gram41
private theorem box30597_9_gram33_checked : box30597_9_gram33.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram32_left = true :=
  Tree.checkToFrom_split_eq box30597_9_gram33_run box30597_9_gram33_left_eq box30597_9_gram33_right_eq box30597_9_gram34_checked box30597_9_gram41_checked

private theorem box30597_9_gram48_run : box30597_9_gram32_right.bind (run row30597Orientation.signs 0 0x0) = box30597_9_gram32_right :=
  run_from_zero row30597Orientation.signs 0 box30597_9_gram32_right

private def box30597_9_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram32_right 0 0 1 2 (143178775136977) false).map Grid.toRows)
private def box30597_9_gram48_left : Option (Grid 12) := box30597_9_gram48_leftRows.map Grid.ofRows
private theorem box30597_9_gram48_left_eq : splitChild? row30597Orientation.signs box30597_9_gram32_right 0 0 1 2 (143178775136977) false = box30597_9_gram48_left := by decide +kernel

private def box30597_9_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram32_right 0 0 1 2 (143178775136977) true).map Grid.toRows)
private def box30597_9_gram48_right : Option (Grid 12) := box30597_9_gram48_rightRows.map Grid.ofRows
private theorem box30597_9_gram48_right_eq : splitChild? row30597Orientation.signs box30597_9_gram32_right 0 0 1 2 (143178775136977) true = box30597_9_gram48_right := by decide +kernel

private def box30597_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram48_left.bind (run row30597Orientation.signs 4 0x64755471b0627152))).map Grid.toRows)
private def box30597_9_gram49_run0 : Option (Grid 12) := box30597_9_gram49_run0Rows.map Grid.ofRows
private theorem box30597_9_gram49_run0_eq : (box30597_9_gram48_left.bind (run row30597Orientation.signs 4 0x64755471b0627152)) = box30597_9_gram49_run0 := by decide +kernel

private theorem box30597_9_gram49_run : box30597_9_gram48_left.bind (run row30597Orientation.signs 4 0x64755471b0627152) = box30597_9_gram49_run0 :=
  box30597_9_gram49_run0_eq

private def box30597_9_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram49_run0 0 0 1 10 (189708284499622) false).map Grid.toRows)
private def box30597_9_gram49_left : Option (Grid 12) := box30597_9_gram49_leftRows.map Grid.ofRows
private theorem box30597_9_gram49_left_eq : splitChild? row30597Orientation.signs box30597_9_gram49_run0 0 0 1 10 (189708284499622) false = box30597_9_gram49_left := by decide +kernel

private def box30597_9_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram49_run0 0 0 1 10 (189708284499622) true).map Grid.toRows)
private def box30597_9_gram49_right : Option (Grid 12) := box30597_9_gram49_rightRows.map Grid.ofRows
private theorem box30597_9_gram49_right_eq : splitChild? row30597Orientation.signs box30597_9_gram49_run0 0 0 1 10 (189708284499622) true = box30597_9_gram49_right := by decide +kernel

private theorem box30597_9_gram50_run : box30597_9_gram49_left.bind (run row30597Orientation.signs 0 0x0) = box30597_9_gram49_left :=
  run_from_zero row30597Orientation.signs 0 box30597_9_gram49_left

private def box30597_9_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram49_left 0 0 1 2 (128069674173527) false).map Grid.toRows)
private def box30597_9_gram50_left : Option (Grid 12) := box30597_9_gram50_leftRows.map Grid.ofRows
private theorem box30597_9_gram50_left_eq : splitChild? row30597Orientation.signs box30597_9_gram49_left 0 0 1 2 (128069674173527) false = box30597_9_gram50_left := by decide +kernel

private def box30597_9_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram49_left 0 0 1 2 (128069674173527) true).map Grid.toRows)
private def box30597_9_gram50_right : Option (Grid 12) := box30597_9_gram50_rightRows.map Grid.ofRows
private theorem box30597_9_gram50_right_eq : splitChild? row30597Orientation.signs box30597_9_gram49_left 0 0 1 2 (128069674173527) true = box30597_9_gram50_right := by decide +kernel

private def box30597_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram50_left.bind (run row30597Orientation.signs 32 0x70a8806363b18670b1603160b0938063904363b1b361316043b963b1b361637073a863716351a370537073a8b4a2a421a320312042754075a4b2b4715471b761a7513270b1a2a7627152615270526052a251a051a6215021))).map Grid.toRows)
private def box30597_9_gram51_run0 : Option (Grid 12) := box30597_9_gram51_run0Rows.map Grid.ofRows
private theorem box30597_9_gram51_run0_eq : (box30597_9_gram50_left.bind (run row30597Orientation.signs 32 0x70a8806363b18670b1603160b0938063904363b1b361316043b963b1b361637073a863716351a370537073a8b4a2a421a320312042754075a4b2b4715471b761a7513270b1a2a7627152615270526052a251a051a6215021)) = box30597_9_gram51_run0 := by decide +kernel

private def box30597_9_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram51_run0.bind (run row30597Orientation.signs 12 0x70a8806363b18670b1603160b0938063904363b1b3613160))).map Grid.toRows)
private def box30597_9_gram51_run32 : Option (Grid 12) := box30597_9_gram51_run32Rows.map Grid.ofRows
private theorem box30597_9_gram51_run32_eq : (box30597_9_gram51_run0.bind (run row30597Orientation.signs 12 0x70a8806363b18670b1603160b0938063904363b1b3613160)) = box30597_9_gram51_run32 := by decide +kernel

private theorem box30597_9_gram51_run : box30597_9_gram50_left.bind (run row30597Orientation.signs 44 0x70a8806363b18670b1603160b0938063904363b1b361316043b963b1b361637073a863716351a370537073a8b4a2a421a320312042754075a4b2b4715471b761a7513270b1a2a7627152615270526052a251a051a6215021) = box30597_9_gram51_run32 :=
  run_from_eq row30597Orientation.signs 32 12 0x70a8806363b18670b1603160b0938063904363b1b361316043b963b1b361637073a863716351a370537073a8b4a2a421a320312042754075a4b2b4715471b761a7513270b1a2a7627152615270526052a251a051a6215021 box30597_9_gram51_run0_eq (box30597_9_gram51_run32_eq)

def box30597_9_gram51 : Tree 12 := .close 44 0x70a8806363b18670b1603160b0938063904363b1b361316043b963b1b361637073a863716351a370537073a8b4a2a421a320312042754075a4b2b4715471b761a7513270b1a2a7627152615270526052a251a051a6215021
private theorem box30597_9_gram51_checked : box30597_9_gram51.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram50_left = true :=
  Tree.checkToFrom_close_eq box30597_9_gram51_run (by decide +kernel)

private def box30597_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram50_right.bind (run row30597Orientation.signs 32 0x70b3b0a2b372b761a061a6b073b0b120b21073a8b073b370a370327073a8a785b083b8618061b370a37073a885a781a781a5a785a37085ba73a8b8618160a32080a7b576b761b061a7513270b1a27152615270526052a251a05150213210))).map Grid.toRows)
private def box30597_9_gram52_run0 : Option (Grid 12) := box30597_9_gram52_run0Rows.map Grid.ofRows
private theorem box30597_9_gram52_run0_eq : (box30597_9_gram50_right.bind (run row30597Orientation.signs 32 0x70b3b0a2b372b761a061a6b073b0b120b21073a8b073b370a370327073a8a785b083b8618061b370a37073a885a781a781a5a785a37085ba73a8b8618160a32080a7b576b761b061a7513270b1a27152615270526052a251a05150213210)) = box30597_9_gram52_run0 := by decide +kernel

private def box30597_9_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram52_run0.bind (run row30597Orientation.signs 15 0x70b3b0a2b372b761a061a6b073b0b120b21073a8b073b370a370327073a8))).map Grid.toRows)
private def box30597_9_gram52_run32 : Option (Grid 12) := box30597_9_gram52_run32Rows.map Grid.ofRows
private theorem box30597_9_gram52_run32_eq : (box30597_9_gram52_run0.bind (run row30597Orientation.signs 15 0x70b3b0a2b372b761a061a6b073b0b120b21073a8b073b370a370327073a8)) = box30597_9_gram52_run32 := by decide +kernel

private theorem box30597_9_gram52_run : box30597_9_gram50_right.bind (run row30597Orientation.signs 47 0x70b3b0a2b372b761a061a6b073b0b120b21073a8b073b370a370327073a8a785b083b8618061b370a37073a885a781a781a5a785a37085ba73a8b8618160a32080a7b576b761b061a7513270b1a27152615270526052a251a05150213210) = box30597_9_gram52_run32 :=
  run_from_eq row30597Orientation.signs 32 15 0x70b3b0a2b372b761a061a6b073b0b120b21073a8b073b370a370327073a8a785b083b8618061b370a37073a885a781a781a5a785a37085ba73a8b8618160a32080a7b576b761b061a7513270b1a27152615270526052a251a05150213210 box30597_9_gram52_run0_eq (box30597_9_gram52_run32_eq)

def box30597_9_gram52 : Tree 12 := .close 47 0x70b3b0a2b372b761a061a6b073b0b120b21073a8b073b370a370327073a8a785b083b8618061b370a37073a885a781a781a5a785a37085ba73a8b8618160a32080a7b576b761b061a7513270b1a27152615270526052a251a05150213210
private theorem box30597_9_gram52_checked : box30597_9_gram52.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram50_right = true :=
  Tree.checkToFrom_close_eq box30597_9_gram52_run (by decide +kernel)

def box30597_9_gram50 : Tree 12 := .split 0 0x0 1 2 (128069674173527) box30597_9_gram51 box30597_9_gram52
private theorem box30597_9_gram50_checked : box30597_9_gram50.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram49_left = true :=
  Tree.checkToFrom_split_eq box30597_9_gram50_run box30597_9_gram50_left_eq box30597_9_gram50_right_eq box30597_9_gram51_checked box30597_9_gram52_checked

private theorem box30597_9_gram53_run : box30597_9_gram49_right.bind (run row30597Orientation.signs 0 0x0) = box30597_9_gram49_right :=
  run_from_zero row30597Orientation.signs 0 box30597_9_gram49_right

private def box30597_9_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram49_right 0 0 1 2 (128069674173527) false).map Grid.toRows)
private def box30597_9_gram53_left : Option (Grid 12) := box30597_9_gram53_leftRows.map Grid.ofRows
private theorem box30597_9_gram53_left_eq : splitChild? row30597Orientation.signs box30597_9_gram49_right 0 0 1 2 (128069674173527) false = box30597_9_gram53_left := by decide +kernel

private def box30597_9_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram49_right 0 0 1 2 (128069674173527) true).map Grid.toRows)
private def box30597_9_gram53_right : Option (Grid 12) := box30597_9_gram53_rightRows.map Grid.ofRows
private theorem box30597_9_gram53_right_eq : splitChild? row30597Orientation.signs box30597_9_gram49_right 0 0 1 2 (128069674173527) true = box30597_9_gram53_right := by decide +kernel

private def box30597_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram53_left.bind (run row30597Orientation.signs 32 0x85ba43b973a895b7a3b753b7b8a7b5a6a386b8a5a78597857385a6758475a765a265958495749754b07398538453b4a2a6b073b0b370a3705370b760b560973085ba43b973a895b753b7b5a6a386b8a5a7857385a6758675a4758475a765a2659574975490b3b093b0a2b492b87263b1b261a6b073b0b370a37063705370b760b560b16031609730923085ba73a895b753b792b732b7b8a5a7857385a6758275a765a265975490b3b093b1a2b0a2b87263b1b261a6b073b0b370a37053703270b760b560b16031609730923085ba73a895b7a785a6758275975490b3b093b1a2b0a2b87263b1b26173b0a670b370a370b760b560b1603160973085ba73a895b790b7b8a5a785b47582759754b093b1a2b0a263b1b861b26173b0b370a370b760b560b1603160973085ba82ba73a895b790b781a781a5a7859754b093b1a2b0a263b1b861b261b370a3703170b760b560b16085ba73a895b790b781a781a5a7858175b093b861b370a3706370b760b560b16085ba73a890b781a5b093b861b761b370a370b560b160816073a890b780a7a78595749764b093b370a37085ba73a896b790b7a7859764b8618160a320312085ba96b780a7b57664754275976464715471b861b761b061a7513270816064104075b1a2b0a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_9_gram54_run0 : Option (Grid 12) := box30597_9_gram54_run0Rows.map Grid.ofRows
private theorem box30597_9_gram54_run0_eq : (box30597_9_gram53_left.bind (run row30597Orientation.signs 32 0x85ba43b973a895b7a3b753b7b8a7b5a6a386b8a5a78597857385a6758475a765a265958495749754b07398538453b4a2a6b073b0b370a3705370b760b560973085ba43b973a895b753b7b5a6a386b8a5a7857385a6758675a4758475a765a2659574975490b3b093b0a2b492b87263b1b261a6b073b0b370a37063705370b760b560b16031609730923085ba73a895b753b792b732b7b8a5a7857385a6758275a765a265975490b3b093b1a2b0a2b87263b1b261a6b073b0b370a37053703270b760b560b16031609730923085ba73a895b7a785a6758275975490b3b093b1a2b0a2b87263b1b26173b0a670b370a370b760b560b1603160973085ba73a895b790b7b8a5a785b47582759754b093b1a2b0a263b1b861b26173b0b370a370b760b560b1603160973085ba82ba73a895b790b781a781a5a7859754b093b1a2b0a263b1b861b261b370a3703170b760b560b16085ba73a895b790b781a781a5a7858175b093b861b370a3706370b760b560b16085ba73a890b781a5b093b861b761b370a370b560b160816073a890b780a7a78595749764b093b370a37085ba73a896b790b7a7859764b8618160a320312085ba96b780a7b57664754275976464715471b861b761b061a7513270816064104075b1a2b0a27152615270526052a251a0515021)) = box30597_9_gram54_run0 := by decide +kernel

private def box30597_9_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram54_run0.bind (run row30597Orientation.signs 32 0x85ba43b973a895b7a3b753b7b8a7b5a6a386b8a5a78597857385a6758475a765a265958495749754b07398538453b4a2a6b073b0b370a3705370b760b560973085ba43b973a895b753b7b5a6a386b8a5a7857385a6758675a4758475a765a2659574975490b3b093b0a2b492b87263b1b261a6b073b0b370a37063705370b760b560b16031609730923085ba73a895b753b792b732b7b8a5a7857385a6758275a765a265975490b3b093b1a2b0a2b87263b1b261a6b073b0b370a37053703270b760b560b16031609730923085ba73a895b7a785a6758275975490b3b093b1a2b0a2b87263b1b26173b0a670b370a370b760b560b1603160973085ba73a895b790b7b8a5a785b47582759754b093b1a2b0a263b1b861b26173b0b370a370b760b560b1603160973085ba82ba73a895b790b781a781a5a7859754b093b1a2b0a263b1b861b261b370a3703170b760b560b16085ba73a895b790b781a781a5a7858175b093b861b370a3706370b760b560b16085ba73a890b781a5b093b861b761b370a370b560b160816073a890b780a7a78595749764b093b370a37085ba73a896b790b7))).map Grid.toRows)
private def box30597_9_gram54_run32 : Option (Grid 12) := box30597_9_gram54_run32Rows.map Grid.ofRows
private theorem box30597_9_gram54_run32_eq : (box30597_9_gram54_run0.bind (run row30597Orientation.signs 32 0x85ba43b973a895b7a3b753b7b8a7b5a6a386b8a5a78597857385a6758475a765a265958495749754b07398538453b4a2a6b073b0b370a3705370b760b560973085ba43b973a895b753b7b5a6a386b8a5a7857385a6758675a4758475a765a2659574975490b3b093b0a2b492b87263b1b261a6b073b0b370a37063705370b760b560b16031609730923085ba73a895b753b792b732b7b8a5a7857385a6758275a765a265975490b3b093b1a2b0a2b87263b1b261a6b073b0b370a37053703270b760b560b16031609730923085ba73a895b7a785a6758275975490b3b093b1a2b0a2b87263b1b26173b0a670b370a370b760b560b1603160973085ba73a895b790b7b8a5a785b47582759754b093b1a2b0a263b1b861b26173b0b370a370b760b560b1603160973085ba82ba73a895b790b781a781a5a7859754b093b1a2b0a263b1b861b261b370a3703170b760b560b16085ba73a895b790b781a781a5a7858175b093b861b370a3706370b760b560b16085ba73a890b781a5b093b861b761b370a370b560b160816073a890b780a7a78595749764b093b370a37085ba73a896b790b7)) = box30597_9_gram54_run32 := by decide +kernel

private def box30597_9_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram54_run32.bind (run row30597Orientation.signs 32 0x85ba43b973a895b7a3b753b7b8a7b5a6a386b8a5a78597857385a6758475a765a265958495749754b07398538453b4a2a6b073b0b370a3705370b760b560973085ba43b973a895b753b7b5a6a386b8a5a7857385a6758675a4758475a765a2659574975490b3b093b0a2b492b87263b1b261a6b073b0b370a37063705370b760b560b16031609730923085ba73a895b753b792b732b7b8a5a7857385a6758275a765a265975490b3b093b1a2b0a2b87263b1b261a6b073b0b370a37053703270b760b560b16031609730923085ba73a895b7a785a6758275975490b3b093b1a2b0a2b87263b1b26173b0a670b370a370b760b560b1603160973085ba73a895b790b7b8a5a785b47582759754b093b1a2b0a263b1b861b26173b0b370a370b760b560b1603160973085ba82ba73a895b790b781a781a5a7859754b093b1a2b0a263b1b861b261b370a3703170b760b560b16085ba73a895b790b781a781a5a7858175b093))).map Grid.toRows)
private def box30597_9_gram54_run64 : Option (Grid 12) := box30597_9_gram54_run64Rows.map Grid.ofRows
private theorem box30597_9_gram54_run64_eq : (box30597_9_gram54_run32.bind (run row30597Orientation.signs 32 0x85ba43b973a895b7a3b753b7b8a7b5a6a386b8a5a78597857385a6758475a765a265958495749754b07398538453b4a2a6b073b0b370a3705370b760b560973085ba43b973a895b753b7b5a6a386b8a5a7857385a6758675a4758475a765a2659574975490b3b093b0a2b492b87263b1b261a6b073b0b370a37063705370b760b560b16031609730923085ba73a895b753b792b732b7b8a5a7857385a6758275a765a265975490b3b093b1a2b0a2b87263b1b261a6b073b0b370a37053703270b760b560b16031609730923085ba73a895b7a785a6758275975490b3b093b1a2b0a2b87263b1b26173b0a670b370a370b760b560b1603160973085ba73a895b790b7b8a5a785b47582759754b093b1a2b0a263b1b861b26173b0b370a370b760b560b1603160973085ba82ba73a895b790b781a781a5a7859754b093b1a2b0a263b1b861b261b370a3703170b760b560b16085ba73a895b790b781a781a5a7858175b093)) = box30597_9_gram54_run64 := by decide +kernel

private def box30597_9_gram54_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram54_run64.bind (run row30597Orientation.signs 32 0x85ba43b973a895b7a3b753b7b8a7b5a6a386b8a5a78597857385a6758475a765a265958495749754b07398538453b4a2a6b073b0b370a3705370b760b560973085ba43b973a895b753b7b5a6a386b8a5a7857385a6758675a4758475a765a2659574975490b3b093b0a2b492b87263b1b261a6b073b0b370a37063705370b760b560b16031609730923085ba73a895b753b792b732b7b8a5a7857385a6758275a765a265975490b3b093b1a2b0a2b87263b1b261a6b073b0b370a37053703270b760b560b16031609730923085ba73a895b7a785a6758275975490b3b093b1a2b0a2b87263b1b26173b0a670b370a370b760b560b1603160973085ba73a895b790b7b8a5a785b47582759754b093b1a2b0a263b1b861b26173b0b370a370b760b560b160))).map Grid.toRows)
private def box30597_9_gram54_run96 : Option (Grid 12) := box30597_9_gram54_run96Rows.map Grid.ofRows
private theorem box30597_9_gram54_run96_eq : (box30597_9_gram54_run64.bind (run row30597Orientation.signs 32 0x85ba43b973a895b7a3b753b7b8a7b5a6a386b8a5a78597857385a6758475a765a265958495749754b07398538453b4a2a6b073b0b370a3705370b760b560973085ba43b973a895b753b7b5a6a386b8a5a7857385a6758675a4758475a765a2659574975490b3b093b0a2b492b87263b1b261a6b073b0b370a37063705370b760b560b16031609730923085ba73a895b753b792b732b7b8a5a7857385a6758275a765a265975490b3b093b1a2b0a2b87263b1b261a6b073b0b370a37053703270b760b560b16031609730923085ba73a895b7a785a6758275975490b3b093b1a2b0a2b87263b1b26173b0a670b370a370b760b560b1603160973085ba73a895b790b7b8a5a785b47582759754b093b1a2b0a263b1b861b26173b0b370a370b760b560b160)) = box30597_9_gram54_run96 := by decide +kernel

private def box30597_9_gram54_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram54_run96.bind (run row30597Orientation.signs 32 0x85ba43b973a895b7a3b753b7b8a7b5a6a386b8a5a78597857385a6758475a765a265958495749754b07398538453b4a2a6b073b0b370a3705370b760b560973085ba43b973a895b753b7b5a6a386b8a5a7857385a6758675a4758475a765a2659574975490b3b093b0a2b492b87263b1b261a6b073b0b370a37063705370b760b560b16031609730923085ba73a895b753b792b732b7b8a5a7857385a6758275a765a265975490b3b093b1a2b0a2b87263b1b261a6b073b0b370a37053703270b760b560b16031609730923085ba73a895b7a785a6758275975490b3b093b1a2b0a2b872))).map Grid.toRows)
private def box30597_9_gram54_run128 : Option (Grid 12) := box30597_9_gram54_run128Rows.map Grid.ofRows
private theorem box30597_9_gram54_run128_eq : (box30597_9_gram54_run96.bind (run row30597Orientation.signs 32 0x85ba43b973a895b7a3b753b7b8a7b5a6a386b8a5a78597857385a6758475a765a265958495749754b07398538453b4a2a6b073b0b370a3705370b760b560973085ba43b973a895b753b7b5a6a386b8a5a7857385a6758675a4758475a765a2659574975490b3b093b0a2b492b87263b1b261a6b073b0b370a37063705370b760b560b16031609730923085ba73a895b753b792b732b7b8a5a7857385a6758275a765a265975490b3b093b1a2b0a2b87263b1b261a6b073b0b370a37053703270b760b560b16031609730923085ba73a895b7a785a6758275975490b3b093b1a2b0a2b872)) = box30597_9_gram54_run128 := by decide +kernel

private def box30597_9_gram54_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram54_run128.bind (run row30597Orientation.signs 32 0x85ba43b973a895b7a3b753b7b8a7b5a6a386b8a5a78597857385a6758475a765a265958495749754b07398538453b4a2a6b073b0b370a3705370b760b560973085ba43b973a895b753b7b5a6a386b8a5a7857385a6758675a4758475a765a2659574975490b3b093b0a2b492b87263b1b261a6b073b0b370a37063705370b760b560b16031609730923085ba73a895b753b792b732b7b8a5a7857385a6758275a765a265))).map Grid.toRows)
private def box30597_9_gram54_run160 : Option (Grid 12) := box30597_9_gram54_run160Rows.map Grid.ofRows
private theorem box30597_9_gram54_run160_eq : (box30597_9_gram54_run128.bind (run row30597Orientation.signs 32 0x85ba43b973a895b7a3b753b7b8a7b5a6a386b8a5a78597857385a6758475a765a265958495749754b07398538453b4a2a6b073b0b370a3705370b760b560973085ba43b973a895b753b7b5a6a386b8a5a7857385a6758675a4758475a765a2659574975490b3b093b0a2b492b87263b1b261a6b073b0b370a37063705370b760b560b16031609730923085ba73a895b753b792b732b7b8a5a7857385a6758275a765a265)) = box30597_9_gram54_run160 := by decide +kernel

private def box30597_9_gram54_run192Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram54_run160.bind (run row30597Orientation.signs 32 0x85ba43b973a895b7a3b753b7b8a7b5a6a386b8a5a78597857385a6758475a765a265958495749754b07398538453b4a2a6b073b0b370a3705370b760b560973085ba43b973a895b753b7b5a6a386b8a5a7857385a6758675a4758475a765a26595749754))).map Grid.toRows)
private def box30597_9_gram54_run192 : Option (Grid 12) := box30597_9_gram54_run192Rows.map Grid.ofRows
private theorem box30597_9_gram54_run192_eq : (box30597_9_gram54_run160.bind (run row30597Orientation.signs 32 0x85ba43b973a895b7a3b753b7b8a7b5a6a386b8a5a78597857385a6758475a765a265958495749754b07398538453b4a2a6b073b0b370a3705370b760b560973085ba43b973a895b753b7b5a6a386b8a5a7857385a6758675a4758475a765a26595749754)) = box30597_9_gram54_run192 := by decide +kernel

private def box30597_9_gram54_run224Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram54_run192.bind (run row30597Orientation.signs 18 0x85ba43b973a895b7a3b753b7b8a7b5a6a386b8a5a78597857385a6758475a765a2659584))).map Grid.toRows)
private def box30597_9_gram54_run224 : Option (Grid 12) := box30597_9_gram54_run224Rows.map Grid.ofRows
private theorem box30597_9_gram54_run224_eq : (box30597_9_gram54_run192.bind (run row30597Orientation.signs 18 0x85ba43b973a895b7a3b753b7b8a7b5a6a386b8a5a78597857385a6758475a765a2659584)) = box30597_9_gram54_run224 := by decide +kernel

private theorem box30597_9_gram54_run : box30597_9_gram53_left.bind (run row30597Orientation.signs 242 0x85ba43b973a895b7a3b753b7b8a7b5a6a386b8a5a78597857385a6758475a765a265958495749754b07398538453b4a2a6b073b0b370a3705370b760b560973085ba43b973a895b753b7b5a6a386b8a5a7857385a6758675a4758475a765a2659574975490b3b093b0a2b492b87263b1b261a6b073b0b370a37063705370b760b560b16031609730923085ba73a895b753b792b732b7b8a5a7857385a6758275a765a265975490b3b093b1a2b0a2b87263b1b261a6b073b0b370a37053703270b760b560b16031609730923085ba73a895b7a785a6758275975490b3b093b1a2b0a2b87263b1b26173b0a670b370a370b760b560b1603160973085ba73a895b790b7b8a5a785b47582759754b093b1a2b0a263b1b861b26173b0b370a370b760b560b1603160973085ba82ba73a895b790b781a781a5a7859754b093b1a2b0a263b1b861b261b370a3703170b760b560b16085ba73a895b790b781a781a5a7858175b093b861b370a3706370b760b560b16085ba73a890b781a5b093b861b761b370a370b560b160816073a890b780a7a78595749764b093b370a37085ba73a896b790b7a7859764b8618160a320312085ba96b780a7b57664754275976464715471b861b761b061a7513270816064104075b1a2b0a27152615270526052a251a0515021) = box30597_9_gram54_run224 :=
  run_from_eq row30597Orientation.signs 32 210 0x85ba43b973a895b7a3b753b7b8a7b5a6a386b8a5a78597857385a6758475a765a265958495749754b07398538453b4a2a6b073b0b370a3705370b760b560973085ba43b973a895b753b7b5a6a386b8a5a7857385a6758675a4758475a765a2659574975490b3b093b0a2b492b87263b1b261a6b073b0b370a37063705370b760b560b16031609730923085ba73a895b753b792b732b7b8a5a7857385a6758275a765a265975490b3b093b1a2b0a2b87263b1b261a6b073b0b370a37053703270b760b560b16031609730923085ba73a895b7a785a6758275975490b3b093b1a2b0a2b87263b1b26173b0a670b370a370b760b560b1603160973085ba73a895b790b7b8a5a785b47582759754b093b1a2b0a263b1b861b26173b0b370a370b760b560b1603160973085ba82ba73a895b790b781a781a5a7859754b093b1a2b0a263b1b861b261b370a3703170b760b560b16085ba73a895b790b781a781a5a7858175b093b861b370a3706370b760b560b16085ba73a890b781a5b093b861b761b370a370b560b160816073a890b780a7a78595749764b093b370a37085ba73a896b790b7a7859764b8618160a320312085ba96b780a7b57664754275976464715471b861b761b061a7513270816064104075b1a2b0a27152615270526052a251a0515021 box30597_9_gram54_run0_eq (run_from_eq row30597Orientation.signs 32 178 0x85ba43b973a895b7a3b753b7b8a7b5a6a386b8a5a78597857385a6758475a765a265958495749754b07398538453b4a2a6b073b0b370a3705370b760b560973085ba43b973a895b753b7b5a6a386b8a5a7857385a6758675a4758475a765a2659574975490b3b093b0a2b492b87263b1b261a6b073b0b370a37063705370b760b560b16031609730923085ba73a895b753b792b732b7b8a5a7857385a6758275a765a265975490b3b093b1a2b0a2b87263b1b261a6b073b0b370a37053703270b760b560b16031609730923085ba73a895b7a785a6758275975490b3b093b1a2b0a2b87263b1b26173b0a670b370a370b760b560b1603160973085ba73a895b790b7b8a5a785b47582759754b093b1a2b0a263b1b861b26173b0b370a370b760b560b1603160973085ba82ba73a895b790b781a781a5a7859754b093b1a2b0a263b1b861b261b370a3703170b760b560b16085ba73a895b790b781a781a5a7858175b093b861b370a3706370b760b560b16085ba73a890b781a5b093b861b761b370a370b560b160816073a890b780a7a78595749764b093b370a37085ba73a896b790b7 box30597_9_gram54_run32_eq (run_from_eq row30597Orientation.signs 32 146 0x85ba43b973a895b7a3b753b7b8a7b5a6a386b8a5a78597857385a6758475a765a265958495749754b07398538453b4a2a6b073b0b370a3705370b760b560973085ba43b973a895b753b7b5a6a386b8a5a7857385a6758675a4758475a765a2659574975490b3b093b0a2b492b87263b1b261a6b073b0b370a37063705370b760b560b16031609730923085ba73a895b753b792b732b7b8a5a7857385a6758275a765a265975490b3b093b1a2b0a2b87263b1b261a6b073b0b370a37053703270b760b560b16031609730923085ba73a895b7a785a6758275975490b3b093b1a2b0a2b87263b1b26173b0a670b370a370b760b560b1603160973085ba73a895b790b7b8a5a785b47582759754b093b1a2b0a263b1b861b26173b0b370a370b760b560b1603160973085ba82ba73a895b790b781a781a5a7859754b093b1a2b0a263b1b861b261b370a3703170b760b560b16085ba73a895b790b781a781a5a7858175b093 box30597_9_gram54_run64_eq (run_from_eq row30597Orientation.signs 32 114 0x85ba43b973a895b7a3b753b7b8a7b5a6a386b8a5a78597857385a6758475a765a265958495749754b07398538453b4a2a6b073b0b370a3705370b760b560973085ba43b973a895b753b7b5a6a386b8a5a7857385a6758675a4758475a765a2659574975490b3b093b0a2b492b87263b1b261a6b073b0b370a37063705370b760b560b16031609730923085ba73a895b753b792b732b7b8a5a7857385a6758275a765a265975490b3b093b1a2b0a2b87263b1b261a6b073b0b370a37053703270b760b560b16031609730923085ba73a895b7a785a6758275975490b3b093b1a2b0a2b87263b1b26173b0a670b370a370b760b560b1603160973085ba73a895b790b7b8a5a785b47582759754b093b1a2b0a263b1b861b26173b0b370a370b760b560b160 box30597_9_gram54_run96_eq (run_from_eq row30597Orientation.signs 32 82 0x85ba43b973a895b7a3b753b7b8a7b5a6a386b8a5a78597857385a6758475a765a265958495749754b07398538453b4a2a6b073b0b370a3705370b760b560973085ba43b973a895b753b7b5a6a386b8a5a7857385a6758675a4758475a765a2659574975490b3b093b0a2b492b87263b1b261a6b073b0b370a37063705370b760b560b16031609730923085ba73a895b753b792b732b7b8a5a7857385a6758275a765a265975490b3b093b1a2b0a2b87263b1b261a6b073b0b370a37053703270b760b560b16031609730923085ba73a895b7a785a6758275975490b3b093b1a2b0a2b872 box30597_9_gram54_run128_eq (run_from_eq row30597Orientation.signs 32 50 0x85ba43b973a895b7a3b753b7b8a7b5a6a386b8a5a78597857385a6758475a765a265958495749754b07398538453b4a2a6b073b0b370a3705370b760b560973085ba43b973a895b753b7b5a6a386b8a5a7857385a6758675a4758475a765a2659574975490b3b093b0a2b492b87263b1b261a6b073b0b370a37063705370b760b560b16031609730923085ba73a895b753b792b732b7b8a5a7857385a6758275a765a265 box30597_9_gram54_run160_eq (run_from_eq row30597Orientation.signs 32 18 0x85ba43b973a895b7a3b753b7b8a7b5a6a386b8a5a78597857385a6758475a765a265958495749754b07398538453b4a2a6b073b0b370a3705370b760b560973085ba43b973a895b753b7b5a6a386b8a5a7857385a6758675a4758475a765a26595749754 box30597_9_gram54_run192_eq (box30597_9_gram54_run224_eq)))))))

private def box30597_9_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram54_run224 0 0 1 10 (198595263353731) false).map Grid.toRows)
private def box30597_9_gram54_left : Option (Grid 12) := box30597_9_gram54_leftRows.map Grid.ofRows
private theorem box30597_9_gram54_left_eq : splitChild? row30597Orientation.signs box30597_9_gram54_run224 0 0 1 10 (198595263353731) false = box30597_9_gram54_left := by decide +kernel

private def box30597_9_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram54_run224 0 0 1 10 (198595263353731) true).map Grid.toRows)
private def box30597_9_gram54_right : Option (Grid 12) := box30597_9_gram54_rightRows.map Grid.ofRows
private theorem box30597_9_gram54_right_eq : splitChild? row30597Orientation.signs box30597_9_gram54_run224 0 0 1 10 (198595263353731) true = box30597_9_gram54_right := by decide +kernel

private def box30597_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram54_left.bind (run row30597Orientation.signs 10 0xb7949784985397538453b4a2a471b2a05370b760))).map Grid.toRows)
private def box30597_9_gram55_run0 : Option (Grid 12) := box30597_9_gram55_run0Rows.map Grid.ofRows
private theorem box30597_9_gram55_run0_eq : (box30597_9_gram54_left.bind (run row30597Orientation.signs 10 0xb7949784985397538453b4a2a471b2a05370b760)) = box30597_9_gram55_run0 := by decide +kernel

private theorem box30597_9_gram55_run : box30597_9_gram54_left.bind (run row30597Orientation.signs 10 0xb7949784985397538453b4a2a471b2a05370b760) = box30597_9_gram55_run0 :=
  box30597_9_gram55_run0_eq

def box30597_9_gram55 : Tree 12 := .close 10 0xb7949784985397538453b4a2a471b2a05370b760
private theorem box30597_9_gram55_checked : box30597_9_gram55.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram54_left = true :=
  Tree.checkToFrom_close_eq box30597_9_gram55_run (by decide +kernel)

private def box30597_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram54_right.bind (run row30597Orientation.signs 8 0x43954385847585949584985384535370))).map Grid.toRows)
private def box30597_9_gram56_run0 : Option (Grid 12) := box30597_9_gram56_run0Rows.map Grid.ofRows
private theorem box30597_9_gram56_run0_eq : (box30597_9_gram54_right.bind (run row30597Orientation.signs 8 0x43954385847585949584985384535370)) = box30597_9_gram56_run0 := by decide +kernel

private theorem box30597_9_gram56_run : box30597_9_gram54_right.bind (run row30597Orientation.signs 8 0x43954385847585949584985384535370) = box30597_9_gram56_run0 :=
  box30597_9_gram56_run0_eq

def box30597_9_gram56 : Tree 12 := .close 8 0x43954385847585949584985384535370
private theorem box30597_9_gram56_checked : box30597_9_gram56.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram54_right = true :=
  Tree.checkToFrom_close_eq box30597_9_gram56_run (by decide +kernel)

def box30597_9_gram54 : Tree 12 := .split 242 0x85ba43b973a895b7a3b753b7b8a7b5a6a386b8a5a78597857385a6758475a765a265958495749754b07398538453b4a2a6b073b0b370a3705370b760b560973085ba43b973a895b753b7b5a6a386b8a5a7857385a6758675a4758475a765a2659574975490b3b093b0a2b492b87263b1b261a6b073b0b370a37063705370b760b560b16031609730923085ba73a895b753b792b732b7b8a5a7857385a6758275a765a265975490b3b093b1a2b0a2b87263b1b261a6b073b0b370a37053703270b760b560b16031609730923085ba73a895b7a785a6758275975490b3b093b1a2b0a2b87263b1b26173b0a670b370a370b760b560b1603160973085ba73a895b790b7b8a5a785b47582759754b093b1a2b0a263b1b861b26173b0b370a370b760b560b1603160973085ba82ba73a895b790b781a781a5a7859754b093b1a2b0a263b1b861b261b370a3703170b760b560b16085ba73a895b790b781a781a5a7858175b093b861b370a3706370b760b560b16085ba73a890b781a5b093b861b761b370a370b560b160816073a890b780a7a78595749764b093b370a37085ba73a896b790b7a7859764b8618160a320312085ba96b780a7b57664754275976464715471b861b761b061a7513270816064104075b1a2b0a27152615270526052a251a0515021 1 10 (198595263353731) box30597_9_gram55 box30597_9_gram56
private theorem box30597_9_gram54_checked : box30597_9_gram54.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram53_left = true :=
  Tree.checkToFrom_split_eq box30597_9_gram54_run box30597_9_gram54_left_eq box30597_9_gram54_right_eq box30597_9_gram55_checked box30597_9_gram56_checked

private def box30597_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram53_right.bind (run row30597Orientation.signs 22 0x71a881a5857181a781a5a78585bab861816080a7b175b571b761a751b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_9_gram57_run0 : Option (Grid 12) := box30597_9_gram57_run0Rows.map Grid.ofRows
private theorem box30597_9_gram57_run0_eq : (box30597_9_gram53_right.bind (run row30597Orientation.signs 22 0x71a881a5857181a781a5a78585bab861816080a7b175b571b761a751b1a27152615270526052a251a0515021)) = box30597_9_gram57_run0 := by decide +kernel

private theorem box30597_9_gram57_run : box30597_9_gram53_right.bind (run row30597Orientation.signs 22 0x71a881a5857181a781a5a78585bab861816080a7b175b571b761a751b1a27152615270526052a251a0515021) = box30597_9_gram57_run0 :=
  box30597_9_gram57_run0_eq

def box30597_9_gram57 : Tree 12 := .close 22 0x71a881a5857181a781a5a78585bab861816080a7b175b571b761a751b1a27152615270526052a251a0515021
private theorem box30597_9_gram57_checked : box30597_9_gram57.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram53_right = true :=
  Tree.checkToFrom_close_eq box30597_9_gram57_run (by decide +kernel)

def box30597_9_gram53 : Tree 12 := .split 0 0x0 1 2 (128069674173527) box30597_9_gram54 box30597_9_gram57
private theorem box30597_9_gram53_checked : box30597_9_gram53.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram49_right = true :=
  Tree.checkToFrom_split_eq box30597_9_gram53_run box30597_9_gram53_left_eq box30597_9_gram53_right_eq box30597_9_gram54_checked box30597_9_gram57_checked

def box30597_9_gram49 : Tree 12 := .split 4 0x64755471b0627152 1 10 (189708284499622) box30597_9_gram50 box30597_9_gram53
private theorem box30597_9_gram49_checked : box30597_9_gram49.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram48_left = true :=
  Tree.checkToFrom_split_eq box30597_9_gram49_run box30597_9_gram49_left_eq box30597_9_gram49_right_eq box30597_9_gram50_checked box30597_9_gram53_checked

private def box30597_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram48_right.bind (run row30597Orientation.signs 1 0x7152))).map Grid.toRows)
private def box30597_9_gram58_run0 : Option (Grid 12) := box30597_9_gram58_run0Rows.map Grid.ofRows
private theorem box30597_9_gram58_run0_eq : (box30597_9_gram48_right.bind (run row30597Orientation.signs 1 0x7152)) = box30597_9_gram58_run0 := by decide +kernel

private theorem box30597_9_gram58_run : box30597_9_gram48_right.bind (run row30597Orientation.signs 1 0x7152) = box30597_9_gram58_run0 :=
  box30597_9_gram58_run0_eq

private def box30597_9_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram58_run0 0 0 1 10 (189708284499622) false).map Grid.toRows)
private def box30597_9_gram58_left : Option (Grid 12) := box30597_9_gram58_leftRows.map Grid.ofRows
private theorem box30597_9_gram58_left_eq : splitChild? row30597Orientation.signs box30597_9_gram58_run0 0 0 1 10 (189708284499622) false = box30597_9_gram58_left := by decide +kernel

private def box30597_9_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram58_run0 0 0 1 10 (189708284499622) true).map Grid.toRows)
private def box30597_9_gram58_right : Option (Grid 12) := box30597_9_gram58_rightRows.map Grid.ofRows
private theorem box30597_9_gram58_right_eq : splitChild? row30597Orientation.signs box30597_9_gram58_run0 0 0 1 10 (189708284499622) true = box30597_9_gram58_right := by decide +kernel

private def box30597_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram58_left.bind (run row30597Orientation.signs 3 0x81a585a7a751))).map Grid.toRows)
private def box30597_9_gram59_run0 : Option (Grid 12) := box30597_9_gram59_run0Rows.map Grid.ofRows
private theorem box30597_9_gram59_run0_eq : (box30597_9_gram58_left.bind (run row30597Orientation.signs 3 0x81a585a7a751)) = box30597_9_gram59_run0 := by decide +kernel

private theorem box30597_9_gram59_run : box30597_9_gram58_left.bind (run row30597Orientation.signs 3 0x81a585a7a751) = box30597_9_gram59_run0 :=
  box30597_9_gram59_run0_eq

private def box30597_9_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram59_run0 0 0 1 2 (158287876100427) false).map Grid.toRows)
private def box30597_9_gram59_left : Option (Grid 12) := box30597_9_gram59_leftRows.map Grid.ofRows
private theorem box30597_9_gram59_left_eq : splitChild? row30597Orientation.signs box30597_9_gram59_run0 0 0 1 2 (158287876100427) false = box30597_9_gram59_left := by decide +kernel

private def box30597_9_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_9_gram59_run0 0 0 1 2 (158287876100427) true).map Grid.toRows)
private def box30597_9_gram59_right : Option (Grid 12) := box30597_9_gram59_rightRows.map Grid.ofRows
private theorem box30597_9_gram59_right_eq : splitChild? row30597Orientation.signs box30597_9_gram59_run0 0 0 1 2 (158287876100427) true = box30597_9_gram59_right := by decide +kernel

private def box30597_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram59_left.bind (run row30597Orientation.signs 12 0xa18781a5857181a7a751816080a7715270526052a0515021))).map Grid.toRows)
private def box30597_9_gram60_run0 : Option (Grid 12) := box30597_9_gram60_run0Rows.map Grid.ofRows
private theorem box30597_9_gram60_run0_eq : (box30597_9_gram59_left.bind (run row30597Orientation.signs 12 0xa18781a5857181a7a751816080a7715270526052a0515021)) = box30597_9_gram60_run0 := by decide +kernel

private theorem box30597_9_gram60_run : box30597_9_gram59_left.bind (run row30597Orientation.signs 12 0xa18781a5857181a7a751816080a7715270526052a0515021) = box30597_9_gram60_run0 :=
  box30597_9_gram60_run0_eq

def box30597_9_gram60 : Tree 12 := .close 12 0xa18781a5857181a7a751816080a7715270526052a0515021
private theorem box30597_9_gram60_checked : box30597_9_gram60.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram59_left = true :=
  Tree.checkToFrom_close_eq box30597_9_gram60_run (by decide +kernel)

private def box30597_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram59_right.bind (run row30597Orientation.signs 9 0x81a681a5a67586718571a751817571526152))).map Grid.toRows)
private def box30597_9_gram61_run0 : Option (Grid 12) := box30597_9_gram61_run0Rows.map Grid.ofRows
private theorem box30597_9_gram61_run0_eq : (box30597_9_gram59_right.bind (run row30597Orientation.signs 9 0x81a681a5a67586718571a751817571526152)) = box30597_9_gram61_run0 := by decide +kernel

private theorem box30597_9_gram61_run : box30597_9_gram59_right.bind (run row30597Orientation.signs 9 0x81a681a5a67586718571a751817571526152) = box30597_9_gram61_run0 :=
  box30597_9_gram61_run0_eq

def box30597_9_gram61 : Tree 12 := .close 9 0x81a681a5a67586718571a751817571526152
private theorem box30597_9_gram61_checked : box30597_9_gram61.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram59_right = true :=
  Tree.checkToFrom_close_eq box30597_9_gram61_run (by decide +kernel)

def box30597_9_gram59 : Tree 12 := .split 3 0x81a585a7a751 1 2 (158287876100427) box30597_9_gram60 box30597_9_gram61
private theorem box30597_9_gram59_checked : box30597_9_gram59.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram58_left = true :=
  Tree.checkToFrom_split_eq box30597_9_gram59_run box30597_9_gram59_left_eq box30597_9_gram59_right_eq box30597_9_gram60_checked box30597_9_gram61_checked

private def box30597_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_9_gram58_right.bind (run row30597Orientation.signs 6 0x75a8857181a5817585a7a751))).map Grid.toRows)
private def box30597_9_gram62_run0 : Option (Grid 12) := box30597_9_gram62_run0Rows.map Grid.ofRows
private theorem box30597_9_gram62_run0_eq : (box30597_9_gram58_right.bind (run row30597Orientation.signs 6 0x75a8857181a5817585a7a751)) = box30597_9_gram62_run0 := by decide +kernel

private theorem box30597_9_gram62_run : box30597_9_gram58_right.bind (run row30597Orientation.signs 6 0x75a8857181a5817585a7a751) = box30597_9_gram62_run0 :=
  box30597_9_gram62_run0_eq

def box30597_9_gram62 : Tree 12 := .close 6 0x75a8857181a5817585a7a751
private theorem box30597_9_gram62_checked : box30597_9_gram62.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram58_right = true :=
  Tree.checkToFrom_close_eq box30597_9_gram62_run (by decide +kernel)

def box30597_9_gram58 : Tree 12 := .split 1 0x7152 1 10 (189708284499622) box30597_9_gram59 box30597_9_gram62
private theorem box30597_9_gram58_checked : box30597_9_gram58.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram48_right = true :=
  Tree.checkToFrom_split_eq box30597_9_gram58_run box30597_9_gram58_left_eq box30597_9_gram58_right_eq box30597_9_gram59_checked box30597_9_gram62_checked

def box30597_9_gram48 : Tree 12 := .split 0 0x0 1 2 (143178775136977) box30597_9_gram49 box30597_9_gram58
private theorem box30597_9_gram48_checked : box30597_9_gram48.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram32_right = true :=
  Tree.checkToFrom_split_eq box30597_9_gram48_run box30597_9_gram48_left_eq box30597_9_gram48_right_eq box30597_9_gram49_checked box30597_9_gram58_checked

def box30597_9_gram32 : Tree 12 := .split 1 0x3210 1 10 (171934326791403) box30597_9_gram33 box30597_9_gram48
theorem box30597_9_gram32_checked : box30597_9_gram32.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram28_right = true :=
  Tree.checkToFrom_split_eq box30597_9_gram32_run box30597_9_gram32_left_eq box30597_9_gram32_right_eq box30597_9_gram33_checked box30597_9_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
