module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box10.Bounds

/-! # Gram checks for row 30597 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30597_10_gram35_run : box30597_10_gram34_left.bind (run row30597Orientation.signs 0 0x0) = box30597_10_gram34_left :=
  run_from_zero row30597Orientation.signs 0 box30597_10_gram34_left

private def box30597_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram34_left 0 0 1 2 (142519353524949) false).map Grid.toRows)
private def box30597_10_gram35_left : Option (Grid 12) := box30597_10_gram35_leftRows.map Grid.ofRows
private theorem box30597_10_gram35_left_eq : splitChild? row30597Orientation.signs box30597_10_gram34_left 0 0 1 2 (142519353524949) false = box30597_10_gram35_left := by decide +kernel

private def box30597_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram34_left 0 0 1 2 (142519353524949) true).map Grid.toRows)
private def box30597_10_gram35_right : Option (Grid 12) := box30597_10_gram35_rightRows.map Grid.ofRows
private theorem box30597_10_gram35_right_eq : splitChild? row30597Orientation.signs box30597_10_gram34_left 0 0 1 2 (142519353524949) true = box30597_10_gram35_right := by decide +kernel

private def box30597_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram35_left.bind (run row30597Orientation.signs 5 0x647564525471b0627152))).map Grid.toRows)
private def box30597_10_gram36_run0 : Option (Grid 12) := box30597_10_gram36_run0Rows.map Grid.ofRows
private theorem box30597_10_gram36_run0_eq : (box30597_10_gram35_left.bind (run row30597Orientation.signs 5 0x647564525471b0627152)) = box30597_10_gram36_run0 := by decide +kernel

private theorem box30597_10_gram36_run : box30597_10_gram35_left.bind (run row30597Orientation.signs 5 0x647564525471b0627152) = box30597_10_gram36_run0 :=
  box30597_10_gram36_run0_eq

private def box30597_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram36_run0 0 0 1 10 (155649841414119) false).map Grid.toRows)
private def box30597_10_gram36_left : Option (Grid 12) := box30597_10_gram36_leftRows.map Grid.ofRows
private theorem box30597_10_gram36_left_eq : splitChild? row30597Orientation.signs box30597_10_gram36_run0 0 0 1 10 (155649841414119) false = box30597_10_gram36_left := by decide +kernel

private def box30597_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram36_run0 0 0 1 10 (155649841414119) true).map Grid.toRows)
private def box30597_10_gram36_right : Option (Grid 12) := box30597_10_gram36_rightRows.map Grid.ofRows
private theorem box30597_10_gram36_right_eq : splitChild? row30597Orientation.signs box30597_10_gram36_run0 0 0 1 10 (155649841414119) true = box30597_10_gram36_right := by decide +kernel

private theorem box30597_10_gram37_run : box30597_10_gram36_left.bind (run row30597Orientation.signs 0 0x0) = box30597_10_gram36_left :=
  run_from_zero row30597Orientation.signs 0 box30597_10_gram36_left

private def box30597_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram36_left 0 0 1 2 (127671263990189) false).map Grid.toRows)
private def box30597_10_gram37_left : Option (Grid 12) := box30597_10_gram37_leftRows.map Grid.ofRows
private theorem box30597_10_gram37_left_eq : splitChild? row30597Orientation.signs box30597_10_gram36_left 0 0 1 2 (127671263990189) false = box30597_10_gram37_left := by decide +kernel

private def box30597_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram36_left 0 0 1 2 (127671263990189) true).map Grid.toRows)
private def box30597_10_gram37_right : Option (Grid 12) := box30597_10_gram37_rightRows.map Grid.ofRows
private theorem box30597_10_gram37_right_eq : splitChild? row30597Orientation.signs box30597_10_gram36_left 0 0 1 2 (127671263990189) true = box30597_10_gram37_right := by decide +kernel

private def box30597_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram37_left.bind (run row30597Orientation.signs 18 0x9764312040766475a4715471b7613270a475a765b1a27152615270526052a251a6215021))).map Grid.toRows)
private def box30597_10_gram38_run0 : Option (Grid 12) := box30597_10_gram38_run0Rows.map Grid.ofRows
private theorem box30597_10_gram38_run0_eq : (box30597_10_gram37_left.bind (run row30597Orientation.signs 18 0x9764312040766475a4715471b7613270a475a765b1a27152615270526052a251a6215021)) = box30597_10_gram38_run0 := by decide +kernel

private theorem box30597_10_gram38_run : box30597_10_gram37_left.bind (run row30597Orientation.signs 18 0x9764312040766475a4715471b7613270a475a765b1a27152615270526052a251a6215021) = box30597_10_gram38_run0 :=
  box30597_10_gram38_run0_eq

private def box30597_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram38_run0 0 0 1 10 (146949535297343) false).map Grid.toRows)
private def box30597_10_gram38_left : Option (Grid 12) := box30597_10_gram38_leftRows.map Grid.ofRows
private theorem box30597_10_gram38_left_eq : splitChild? row30597Orientation.signs box30597_10_gram38_run0 0 0 1 10 (146949535297343) false = box30597_10_gram38_left := by decide +kernel

private def box30597_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram38_run0 0 0 1 10 (146949535297343) true).map Grid.toRows)
private def box30597_10_gram38_right : Option (Grid 12) := box30597_10_gram38_rightRows.map Grid.ofRows
private theorem box30597_10_gram38_right_eq : splitChild? row30597Orientation.signs box30597_10_gram38_run0 0 0 1 10 (146949535297343) true = box30597_10_gram38_right := by decide +kernel

private def box30597_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram38_left.bind (run row30597Orientation.signs 16 0x40b9b061904140b991b7b093b4a2b1a2b761b261b0619041b32191b7b1a2a251))).map Grid.toRows)
private def box30597_10_gram39_run0 : Option (Grid 12) := box30597_10_gram39_run0Rows.map Grid.ofRows
private theorem box30597_10_gram39_run0_eq : (box30597_10_gram38_left.bind (run row30597Orientation.signs 16 0x40b9b061904140b991b7b093b4a2b1a2b761b261b0619041b32191b7b1a2a251)) = box30597_10_gram39_run0 := by decide +kernel

private theorem box30597_10_gram39_run : box30597_10_gram38_left.bind (run row30597Orientation.signs 16 0x40b9b061904140b991b7b093b4a2b1a2b761b261b0619041b32191b7b1a2a251) = box30597_10_gram39_run0 :=
  box30597_10_gram39_run0_eq

def box30597_10_gram39 : Tree 12 := .close 16 0x40b9b061904140b991b7b093b4a2b1a2b761b261b0619041b32191b7b1a2a251
private theorem box30597_10_gram39_checked : box30597_10_gram39.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram38_left = true :=
  Tree.checkToFrom_close_eq box30597_10_gram39_run (by decide +kernel)

private def box30597_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram38_right.bind (run row30597Orientation.signs 19 0x40b9b061904140b991b790b7b093b4a2b1a2b761b261b0619041b32191b761a5b1a2a451a251))).map Grid.toRows)
private def box30597_10_gram40_run0 : Option (Grid 12) := box30597_10_gram40_run0Rows.map Grid.ofRows
private theorem box30597_10_gram40_run0_eq : (box30597_10_gram38_right.bind (run row30597Orientation.signs 19 0x40b9b061904140b991b790b7b093b4a2b1a2b761b261b0619041b32191b761a5b1a2a451a251)) = box30597_10_gram40_run0 := by decide +kernel

private theorem box30597_10_gram40_run : box30597_10_gram38_right.bind (run row30597Orientation.signs 19 0x40b9b061904140b991b790b7b093b4a2b1a2b761b261b0619041b32191b761a5b1a2a451a251) = box30597_10_gram40_run0 :=
  box30597_10_gram40_run0_eq

def box30597_10_gram40 : Tree 12 := .close 19 0x40b9b061904140b991b790b7b093b4a2b1a2b761b261b0619041b32191b761a5b1a2a451a251
private theorem box30597_10_gram40_checked : box30597_10_gram40.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram38_right = true :=
  Tree.checkToFrom_close_eq box30597_10_gram40_run (by decide +kernel)

def box30597_10_gram38 : Tree 12 := .split 18 0x9764312040766475a4715471b7613270a475a765b1a27152615270526052a251a6215021 1 10 (146949535297343) box30597_10_gram39 box30597_10_gram40
private theorem box30597_10_gram38_checked : box30597_10_gram38.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram37_left = true :=
  Tree.checkToFrom_split_eq box30597_10_gram38_run box30597_10_gram38_left_eq box30597_10_gram38_right_eq box30597_10_gram39_checked box30597_10_gram40_checked

private def box30597_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram37_right.bind (run row30597Orientation.signs 32 0xb093b361b0619031b160316091b7b093904363b1b761b37063703170b16043b973a8b093b361a370637073a8637163519041a370537073a891b79764b4a2a471a451b321a370312064754275735454714071b761b061a75153703270732053104076b1a27152615270526052a251a051502131203210))).map Grid.toRows)
private def box30597_10_gram41_run0 : Option (Grid 12) := box30597_10_gram41_run0Rows.map Grid.ofRows
private theorem box30597_10_gram41_run0_eq : (box30597_10_gram37_right.bind (run row30597Orientation.signs 32 0xb093b361b0619031b160316091b7b093904363b1b761b37063703170b16043b973a8b093b361a370637073a8637163519041a370537073a891b79764b4a2a471a451b321a370312064754275735454714071b761b061a75153703270732053104076b1a27152615270526052a251a051502131203210)) = box30597_10_gram41_run0 := by decide +kernel

private def box30597_10_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram41_run0.bind (run row30597Orientation.signs 27 0xb093b361b0619031b160316091b7b093904363b1b761b37063703170b16043b973a8b093b361a370637073a8637163519041a3705370))).map Grid.toRows)
private def box30597_10_gram41_run32 : Option (Grid 12) := box30597_10_gram41_run32Rows.map Grid.ofRows
private theorem box30597_10_gram41_run32_eq : (box30597_10_gram41_run0.bind (run row30597Orientation.signs 27 0xb093b361b0619031b160316091b7b093904363b1b761b37063703170b16043b973a8b093b361a370637073a8637163519041a3705370)) = box30597_10_gram41_run32 := by decide +kernel

private theorem box30597_10_gram41_run : box30597_10_gram37_right.bind (run row30597Orientation.signs 59 0xb093b361b0619031b160316091b7b093904363b1b761b37063703170b16043b973a8b093b361a370637073a8637163519041a370537073a891b79764b4a2a471a451b321a370312064754275735454714071b761b061a75153703270732053104076b1a27152615270526052a251a051502131203210) = box30597_10_gram41_run32 :=
  run_from_eq row30597Orientation.signs 32 27 0xb093b361b0619031b160316091b7b093904363b1b761b37063703170b16043b973a8b093b361a370637073a8637163519041a370537073a891b79764b4a2a471a451b321a370312064754275735454714071b761b061a75153703270732053104076b1a27152615270526052a251a051502131203210 box30597_10_gram41_run0_eq (box30597_10_gram41_run32_eq)

def box30597_10_gram41 : Tree 12 := .close 59 0xb093b361b0619031b160316091b7b093904363b1b761b37063703170b16043b973a8b093b361a370637073a8637163519041a370537073a891b79764b4a2a471a451b321a370312064754275735454714071b761b061a75153703270732053104076b1a27152615270526052a251a051502131203210
private theorem box30597_10_gram41_checked : box30597_10_gram41.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram37_right = true :=
  Tree.checkToFrom_close_eq box30597_10_gram41_run (by decide +kernel)

def box30597_10_gram37 : Tree 12 := .split 0 0x0 1 2 (127671263990189) box30597_10_gram38 box30597_10_gram41
private theorem box30597_10_gram37_checked : box30597_10_gram37.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram36_left = true :=
  Tree.checkToFrom_split_eq box30597_10_gram37_run box30597_10_gram37_left_eq box30597_10_gram37_right_eq box30597_10_gram38_checked box30597_10_gram41_checked

private theorem box30597_10_gram42_run : box30597_10_gram36_right.bind (run row30597Orientation.signs 0 0x0) = box30597_10_gram36_right :=
  run_from_zero row30597Orientation.signs 0 box30597_10_gram36_right

private def box30597_10_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram36_right 0 0 1 2 (127671263990189) false).map Grid.toRows)
private def box30597_10_gram42_left : Option (Grid 12) := box30597_10_gram42_leftRows.map Grid.ofRows
private theorem box30597_10_gram42_left_eq : splitChild? row30597Orientation.signs box30597_10_gram36_right 0 0 1 2 (127671263990189) false = box30597_10_gram42_left := by decide +kernel

private def box30597_10_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram36_right 0 0 1 2 (127671263990189) true).map Grid.toRows)
private def box30597_10_gram42_right : Option (Grid 12) := box30597_10_gram42_rightRows.map Grid.ofRows
private theorem box30597_10_gram42_right_eq : splitChild? row30597Orientation.signs box30597_10_gram36_right 0 0 1 2 (127671263990189) true = box30597_10_gram42_right := by decide +kernel

private def box30597_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram42_left.bind (run row30597Orientation.signs 32 0xa086806363b1a061a6b08670b1603160b0938063b1a263b1b261b3706370b760b16073a890b7b0936321b370a370635073a890b7b093b370a370537073a8b0939041a37073a891b79764b321a32053203120407664755471b761b061a7513270b1a27152615270526052a251a051a6215021))).map Grid.toRows)
private def box30597_10_gram43_run0 : Option (Grid 12) := box30597_10_gram43_run0Rows.map Grid.ofRows
private theorem box30597_10_gram43_run0_eq : (box30597_10_gram42_left.bind (run row30597Orientation.signs 32 0xa086806363b1a061a6b08670b1603160b0938063b1a263b1b261b3706370b760b16073a890b7b0936321b370a370635073a890b7b093b370a370537073a8b0939041a37073a891b79764b321a32053203120407664755471b761b061a7513270b1a27152615270526052a251a051a6215021)) = box30597_10_gram43_run0 := by decide +kernel

private def box30597_10_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram43_run0.bind (run row30597Orientation.signs 25 0xa086806363b1a061a6b08670b1603160b0938063b1a263b1b261b3706370b760b16073a890b7b0936321b370a370635073a8))).map Grid.toRows)
private def box30597_10_gram43_run32 : Option (Grid 12) := box30597_10_gram43_run32Rows.map Grid.ofRows
private theorem box30597_10_gram43_run32_eq : (box30597_10_gram43_run0.bind (run row30597Orientation.signs 25 0xa086806363b1a061a6b08670b1603160b0938063b1a263b1b261b3706370b760b16073a890b7b0936321b370a370635073a8)) = box30597_10_gram43_run32 := by decide +kernel

private theorem box30597_10_gram43_run : box30597_10_gram42_left.bind (run row30597Orientation.signs 57 0xa086806363b1a061a6b08670b1603160b0938063b1a263b1b261b3706370b760b16073a890b7b0936321b370a370635073a890b7b093b370a370537073a8b0939041a37073a891b79764b321a32053203120407664755471b761b061a7513270b1a27152615270526052a251a051a6215021) = box30597_10_gram43_run32 :=
  run_from_eq row30597Orientation.signs 32 25 0xa086806363b1a061a6b08670b1603160b0938063b1a263b1b261b3706370b760b16073a890b7b0936321b370a370635073a890b7b093b370a370537073a8b0939041a37073a891b79764b321a32053203120407664755471b761b061a7513270b1a27152615270526052a251a051a6215021 box30597_10_gram43_run0_eq (box30597_10_gram43_run32_eq)

def box30597_10_gram43 : Tree 12 := .close 57 0xa086806363b1a061a6b08670b1603160b0938063b1a263b1b261b3706370b760b16073a890b7b0936321b370a370635073a890b7b093b370a370537073a8b0939041a37073a891b79764b321a32053203120407664755471b761b061a7513270b1a27152615270526052a251a051a6215021
private theorem box30597_10_gram43_checked : box30597_10_gram43.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram42_left = true :=
  Tree.checkToFrom_close_eq box30597_10_gram43_run (by decide +kernel)

private def box30597_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram42_right.bind (run row30597Orientation.signs 30 0x70a8806363b1316063b1b361637073a8a370317073a863716351a370537073a8a32053203120a7513270b1a27152615270526052a251a05150213210))).map Grid.toRows)
private def box30597_10_gram44_run0 : Option (Grid 12) := box30597_10_gram44_run0Rows.map Grid.ofRows
private theorem box30597_10_gram44_run0_eq : (box30597_10_gram42_right.bind (run row30597Orientation.signs 30 0x70a8806363b1316063b1b361637073a8a370317073a863716351a370537073a8a32053203120a7513270b1a27152615270526052a251a05150213210)) = box30597_10_gram44_run0 := by decide +kernel

private theorem box30597_10_gram44_run : box30597_10_gram42_right.bind (run row30597Orientation.signs 30 0x70a8806363b1316063b1b361637073a8a370317073a863716351a370537073a8a32053203120a7513270b1a27152615270526052a251a05150213210) = box30597_10_gram44_run0 :=
  box30597_10_gram44_run0_eq

def box30597_10_gram44 : Tree 12 := .close 30 0x70a8806363b1316063b1b361637073a8a370317073a863716351a370537073a8a32053203120a7513270b1a27152615270526052a251a05150213210
private theorem box30597_10_gram44_checked : box30597_10_gram44.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram42_right = true :=
  Tree.checkToFrom_close_eq box30597_10_gram44_run (by decide +kernel)

def box30597_10_gram42 : Tree 12 := .split 0 0x0 1 2 (127671263990189) box30597_10_gram43 box30597_10_gram44
private theorem box30597_10_gram42_checked : box30597_10_gram42.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram36_right = true :=
  Tree.checkToFrom_split_eq box30597_10_gram42_run box30597_10_gram42_left_eq box30597_10_gram42_right_eq box30597_10_gram43_checked box30597_10_gram44_checked

def box30597_10_gram36 : Tree 12 := .split 5 0x647564525471b0627152 1 10 (155649841414119) box30597_10_gram37 box30597_10_gram42
private theorem box30597_10_gram36_checked : box30597_10_gram36.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram35_left = true :=
  Tree.checkToFrom_split_eq box30597_10_gram36_run box30597_10_gram36_left_eq box30597_10_gram36_right_eq box30597_10_gram37_checked box30597_10_gram42_checked

private def box30597_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram35_right.bind (run row30597Orientation.signs 2 0xb0623120))).map Grid.toRows)
private def box30597_10_gram45_run0 : Option (Grid 12) := box30597_10_gram45_run0Rows.map Grid.ofRows
private theorem box30597_10_gram45_run0_eq : (box30597_10_gram35_right.bind (run row30597Orientation.signs 2 0xb0623120)) = box30597_10_gram45_run0 := by decide +kernel

private theorem box30597_10_gram45_run : box30597_10_gram35_right.bind (run row30597Orientation.signs 2 0xb0623120) = box30597_10_gram45_run0 :=
  box30597_10_gram45_run0_eq

private def box30597_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram45_run0 0 0 1 10 (155649841414119) false).map Grid.toRows)
private def box30597_10_gram45_left : Option (Grid 12) := box30597_10_gram45_leftRows.map Grid.ofRows
private theorem box30597_10_gram45_left_eq : splitChild? row30597Orientation.signs box30597_10_gram45_run0 0 0 1 10 (155649841414119) false = box30597_10_gram45_left := by decide +kernel

private def box30597_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram45_run0 0 0 1 10 (155649841414119) true).map Grid.toRows)
private def box30597_10_gram45_right : Option (Grid 12) := box30597_10_gram45_rightRows.map Grid.ofRows
private theorem box30597_10_gram45_right_eq : splitChild? row30597Orientation.signs box30597_10_gram45_run0 0 0 1 10 (155649841414119) true = box30597_10_gram45_right := by decide +kernel

private theorem box30597_10_gram46_run : box30597_10_gram45_left.bind (run row30597Orientation.signs 0 0x0) = box30597_10_gram45_left :=
  run_from_zero row30597Orientation.signs 0 box30597_10_gram45_left

private def box30597_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram45_left 0 0 1 2 (157367443059709) false).map Grid.toRows)
private def box30597_10_gram46_left : Option (Grid 12) := box30597_10_gram46_leftRows.map Grid.ofRows
private theorem box30597_10_gram46_left_eq : splitChild? row30597Orientation.signs box30597_10_gram45_left 0 0 1 2 (157367443059709) false = box30597_10_gram46_left := by decide +kernel

private def box30597_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram45_left 0 0 1 2 (157367443059709) true).map Grid.toRows)
private def box30597_10_gram46_right : Option (Grid 12) := box30597_10_gram46_rightRows.map Grid.ofRows
private theorem box30597_10_gram46_right_eq : splitChild? row30597Orientation.signs box30597_10_gram45_left 0 0 1 2 (157367443059709) true = box30597_10_gram46_right := by decide +kernel

private def box30597_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram46_left.bind (run row30597Orientation.signs 31 0xb16363b1b3716371316073a863b1b371a3706370317073a8a37073a8a37073545471b761a061a75153705310b1a27152615270526052a251a051a6215021))).map Grid.toRows)
private def box30597_10_gram47_run0 : Option (Grid 12) := box30597_10_gram47_run0Rows.map Grid.ofRows
private theorem box30597_10_gram47_run0_eq : (box30597_10_gram46_left.bind (run row30597Orientation.signs 31 0xb16363b1b3716371316073a863b1b371a3706370317073a8a37073a8a37073545471b761a061a75153705310b1a27152615270526052a251a051a6215021)) = box30597_10_gram47_run0 := by decide +kernel

private theorem box30597_10_gram47_run : box30597_10_gram46_left.bind (run row30597Orientation.signs 31 0xb16363b1b3716371316073a863b1b371a3706370317073a8a37073a8a37073545471b761a061a75153705310b1a27152615270526052a251a051a6215021) = box30597_10_gram47_run0 :=
  box30597_10_gram47_run0_eq

def box30597_10_gram47 : Tree 12 := .close 31 0xb16363b1b3716371316073a863b1b371a3706370317073a8a37073a8a37073545471b761a061a75153705310b1a27152615270526052a251a051a6215021
private theorem box30597_10_gram47_checked : box30597_10_gram47.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram46_left = true :=
  Tree.checkToFrom_close_eq box30597_10_gram47_run (by decide +kernel)

private def box30597_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram46_right.bind (run row30597Orientation.signs 32 0xa0b6a675b083a781b371b8618061317073a8a6818671a37081a7a78581757354a061537085a7a67573545471b761a75153705320b1a27152615270526052a25150213210))).map Grid.toRows)
private def box30597_10_gram48_run0 : Option (Grid 12) := box30597_10_gram48_run0Rows.map Grid.ofRows
private theorem box30597_10_gram48_run0_eq : (box30597_10_gram46_right.bind (run row30597Orientation.signs 32 0xa0b6a675b083a781b371b8618061317073a8a6818671a37081a7a78581757354a061537085a7a67573545471b761a75153705320b1a27152615270526052a25150213210)) = box30597_10_gram48_run0 := by decide +kernel

private def box30597_10_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram48_run0.bind (run row30597Orientation.signs 2 0xa0b6a675))).map Grid.toRows)
private def box30597_10_gram48_run32 : Option (Grid 12) := box30597_10_gram48_run32Rows.map Grid.ofRows
private theorem box30597_10_gram48_run32_eq : (box30597_10_gram48_run0.bind (run row30597Orientation.signs 2 0xa0b6a675)) = box30597_10_gram48_run32 := by decide +kernel

private theorem box30597_10_gram48_run : box30597_10_gram46_right.bind (run row30597Orientation.signs 34 0xa0b6a675b083a781b371b8618061317073a8a6818671a37081a7a78581757354a061537085a7a67573545471b761a75153705320b1a27152615270526052a25150213210) = box30597_10_gram48_run32 :=
  run_from_eq row30597Orientation.signs 32 2 0xa0b6a675b083a781b371b8618061317073a8a6818671a37081a7a78581757354a061537085a7a67573545471b761a75153705320b1a27152615270526052a25150213210 box30597_10_gram48_run0_eq (box30597_10_gram48_run32_eq)

def box30597_10_gram48 : Tree 12 := .close 34 0xa0b6a675b083a781b371b8618061317073a8a6818671a37081a7a78581757354a061537085a7a67573545471b761a75153705320b1a27152615270526052a25150213210
private theorem box30597_10_gram48_checked : box30597_10_gram48.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram46_right = true :=
  Tree.checkToFrom_close_eq box30597_10_gram48_run (by decide +kernel)

def box30597_10_gram46 : Tree 12 := .split 0 0x0 1 2 (157367443059709) box30597_10_gram47 box30597_10_gram48
private theorem box30597_10_gram46_checked : box30597_10_gram46.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram45_left = true :=
  Tree.checkToFrom_split_eq box30597_10_gram46_run box30597_10_gram46_left_eq box30597_10_gram46_right_eq box30597_10_gram47_checked box30597_10_gram48_checked

private def box30597_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram45_right.bind (run row30597Orientation.signs 1 0x81a5))).map Grid.toRows)
private def box30597_10_gram49_run0 : Option (Grid 12) := box30597_10_gram49_run0Rows.map Grid.ofRows
private theorem box30597_10_gram49_run0_eq : (box30597_10_gram45_right.bind (run row30597Orientation.signs 1 0x81a5)) = box30597_10_gram49_run0 := by decide +kernel

private theorem box30597_10_gram49_run : box30597_10_gram45_right.bind (run row30597Orientation.signs 1 0x81a5) = box30597_10_gram49_run0 :=
  box30597_10_gram49_run0_eq

private def box30597_10_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram49_run0 0 0 1 2 (157367443059709) false).map Grid.toRows)
private def box30597_10_gram49_left : Option (Grid 12) := box30597_10_gram49_leftRows.map Grid.ofRows
private theorem box30597_10_gram49_left_eq : splitChild? row30597Orientation.signs box30597_10_gram49_run0 0 0 1 2 (157367443059709) false = box30597_10_gram49_left := by decide +kernel

private def box30597_10_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram49_run0 0 0 1 2 (157367443059709) true).map Grid.toRows)
private def box30597_10_gram49_right : Option (Grid 12) := box30597_10_gram49_rightRows.map Grid.ofRows
private theorem box30597_10_gram49_right_eq : splitChild? row30597Orientation.signs box30597_10_gram49_run0 0 0 1 2 (157367443059709) true = box30597_10_gram49_right := by decide +kernel

private def box30597_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram49_left.bind (run row30597Orientation.signs 32 0x63b13160631031b6b17363b1b3716370312073a832b732b1a370317073a86351a370537073a8a37073545471b761a75153705310b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_10_gram50_run0 : Option (Grid 12) := box30597_10_gram50_run0Rows.map Grid.ofRows
private theorem box30597_10_gram50_run0_eq : (box30597_10_gram49_left.bind (run row30597Orientation.signs 32 0x63b13160631031b6b17363b1b3716370312073a832b732b1a370317073a86351a370537073a8a37073545471b761a75153705310b1a27152615270526052a251a0515021)) = box30597_10_gram50_run0 := by decide +kernel

private def box30597_10_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram50_run0.bind (run row30597Orientation.signs 2 0x63b13160))).map Grid.toRows)
private def box30597_10_gram50_run32 : Option (Grid 12) := box30597_10_gram50_run32Rows.map Grid.ofRows
private theorem box30597_10_gram50_run32_eq : (box30597_10_gram50_run0.bind (run row30597Orientation.signs 2 0x63b13160)) = box30597_10_gram50_run32 := by decide +kernel

private theorem box30597_10_gram50_run : box30597_10_gram49_left.bind (run row30597Orientation.signs 34 0x63b13160631031b6b17363b1b3716370312073a832b732b1a370317073a86351a370537073a8a37073545471b761a75153705310b1a27152615270526052a251a0515021) = box30597_10_gram50_run32 :=
  run_from_eq row30597Orientation.signs 32 2 0x63b13160631031b6b17363b1b3716370312073a832b732b1a370317073a86351a370537073a8a37073545471b761a75153705310b1a27152615270526052a251a0515021 box30597_10_gram50_run0_eq (box30597_10_gram50_run32_eq)

def box30597_10_gram50 : Tree 12 := .close 34 0x63b13160631031b6b17363b1b3716370312073a832b732b1a370317073a86351a370537073a8a37073545471b761a75153705310b1a27152615270526052a251a0515021
private theorem box30597_10_gram50_checked : box30597_10_gram50.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram49_left = true :=
  Tree.checkToFrom_close_eq box30597_10_gram50_run (by decide +kernel)

private def box30597_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram49_right.bind (run row30597Orientation.signs 15 0xa18781a681a58571816071a880a780a6a67570526052a7517152a0515021))).map Grid.toRows)
private def box30597_10_gram51_run0 : Option (Grid 12) := box30597_10_gram51_run0Rows.map Grid.ofRows
private theorem box30597_10_gram51_run0_eq : (box30597_10_gram49_right.bind (run row30597Orientation.signs 15 0xa18781a681a58571816071a880a780a6a67570526052a7517152a0515021)) = box30597_10_gram51_run0 := by decide +kernel

private theorem box30597_10_gram51_run : box30597_10_gram49_right.bind (run row30597Orientation.signs 15 0xa18781a681a58571816071a880a780a6a67570526052a7517152a0515021) = box30597_10_gram51_run0 :=
  box30597_10_gram51_run0_eq

def box30597_10_gram51 : Tree 12 := .close 15 0xa18781a681a58571816071a880a780a6a67570526052a7517152a0515021
private theorem box30597_10_gram51_checked : box30597_10_gram51.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram49_right = true :=
  Tree.checkToFrom_close_eq box30597_10_gram51_run (by decide +kernel)

def box30597_10_gram49 : Tree 12 := .split 1 0x81a5 1 2 (157367443059709) box30597_10_gram50 box30597_10_gram51
private theorem box30597_10_gram49_checked : box30597_10_gram49.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram45_right = true :=
  Tree.checkToFrom_split_eq box30597_10_gram49_run box30597_10_gram49_left_eq box30597_10_gram49_right_eq box30597_10_gram50_checked box30597_10_gram51_checked

def box30597_10_gram45 : Tree 12 := .split 2 0xb0623120 1 10 (155649841414119) box30597_10_gram46 box30597_10_gram49
private theorem box30597_10_gram45_checked : box30597_10_gram45.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram35_right = true :=
  Tree.checkToFrom_split_eq box30597_10_gram45_run box30597_10_gram45_left_eq box30597_10_gram45_right_eq box30597_10_gram46_checked box30597_10_gram49_checked

def box30597_10_gram35 : Tree 12 := .split 0 0x0 1 2 (142519353524949) box30597_10_gram36 box30597_10_gram45
theorem box30597_10_gram35_checked : box30597_10_gram35.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram34_left = true :=
  Tree.checkToFrom_split_eq box30597_10_gram35_run box30597_10_gram35_left_eq box30597_10_gram35_right_eq box30597_10_gram36_checked box30597_10_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
