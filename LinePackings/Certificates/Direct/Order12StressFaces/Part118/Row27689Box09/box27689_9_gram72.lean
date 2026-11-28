module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box09.Bounds

/-! # Gram checks for row 27689 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27689_9_gram72_run : box27689_9_gram4_right.bind (run row27689Orientation.signs 0 0x0) = box27689_9_gram4_right :=
  run_from_zero row27689Orientation.signs 0 box27689_9_gram4_right

private def box27689_9_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram4_right 0 0 1 7 (-69094882116934) false).map Grid.toRows)
private def box27689_9_gram72_left : Option (Grid 12) := box27689_9_gram72_leftRows.map Grid.ofRows
private theorem box27689_9_gram72_left_eq : splitChild? row27689Orientation.signs box27689_9_gram4_right 0 0 1 7 (-69094882116934) false = box27689_9_gram72_left := by decide +kernel

private def box27689_9_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram4_right 0 0 1 7 (-69094882116934) true).map Grid.toRows)
private def box27689_9_gram72_right : Option (Grid 12) := box27689_9_gram72_rightRows.map Grid.ofRows
private theorem box27689_9_gram72_right_eq : splitChild? row27689Orientation.signs box27689_9_gram4_right 0 0 1 7 (-69094882116934) true = box27689_9_gram72_right := by decide +kernel

private def box27689_9_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram72_left.bind (run row27689Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27689_9_gram73_run0 : Option (Grid 12) := box27689_9_gram73_run0Rows.map Grid.ofRows
private theorem box27689_9_gram73_run0_eq : (box27689_9_gram72_left.bind (run row27689Orientation.signs 2 0x31203271)) = box27689_9_gram73_run0 := by decide +kernel

private theorem box27689_9_gram73_run : box27689_9_gram72_left.bind (run row27689Orientation.signs 2 0x31203271) = box27689_9_gram73_run0 :=
  box27689_9_gram73_run0_eq

def box27689_9_gram73 : Tree 12 := .close 2 0x31203271
private theorem box27689_9_gram73_checked : box27689_9_gram73.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram72_left = true :=
  Tree.checkToFrom_close_eq box27689_9_gram73_run (by decide +kernel)

private theorem box27689_9_gram74_run : box27689_9_gram72_right.bind (run row27689Orientation.signs 0 0x0) = box27689_9_gram72_right :=
  run_from_zero row27689Orientation.signs 0 box27689_9_gram72_right

private def box27689_9_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram72_right 0 0 3 7 (162505405643904) false).map Grid.toRows)
private def box27689_9_gram74_left : Option (Grid 12) := box27689_9_gram74_leftRows.map Grid.ofRows
private theorem box27689_9_gram74_left_eq : splitChild? row27689Orientation.signs box27689_9_gram72_right 0 0 3 7 (162505405643904) false = box27689_9_gram74_left := by decide +kernel

private def box27689_9_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram72_right 0 0 3 7 (162505405643904) true).map Grid.toRows)
private def box27689_9_gram74_right : Option (Grid 12) := box27689_9_gram74_rightRows.map Grid.ofRows
private theorem box27689_9_gram74_right_eq : splitChild? row27689Orientation.signs box27689_9_gram72_right 0 0 3 7 (162505405643904) true = box27689_9_gram74_right := by decide +kernel

private def box27689_9_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram74_left.bind (run row27689Orientation.signs 1 0xa387))).map Grid.toRows)
private def box27689_9_gram75_run0 : Option (Grid 12) := box27689_9_gram75_run0Rows.map Grid.ofRows
private theorem box27689_9_gram75_run0_eq : (box27689_9_gram74_left.bind (run row27689Orientation.signs 1 0xa387)) = box27689_9_gram75_run0 := by decide +kernel

private theorem box27689_9_gram75_run : box27689_9_gram74_left.bind (run row27689Orientation.signs 1 0xa387) = box27689_9_gram75_run0 :=
  box27689_9_gram75_run0_eq

private def box27689_9_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram75_run0 0 0 1 7 (-46206144489424) false).map Grid.toRows)
private def box27689_9_gram75_left : Option (Grid 12) := box27689_9_gram75_leftRows.map Grid.ofRows
private theorem box27689_9_gram75_left_eq : splitChild? row27689Orientation.signs box27689_9_gram75_run0 0 0 1 7 (-46206144489424) false = box27689_9_gram75_left := by decide +kernel

private def box27689_9_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram75_run0 0 0 1 7 (-46206144489424) true).map Grid.toRows)
private def box27689_9_gram75_right : Option (Grid 12) := box27689_9_gram75_rightRows.map Grid.ofRows
private theorem box27689_9_gram75_right_eq : splitChild? row27689Orientation.signs box27689_9_gram75_run0 0 0 1 7 (-46206144489424) true = box27689_9_gram75_right := by decide +kernel

private def box27689_9_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram75_left.bind (run row27689Orientation.signs 12 0x758385a775a375212130321052a321303210213032717531))).map Grid.toRows)
private def box27689_9_gram76_run0 : Option (Grid 12) := box27689_9_gram76_run0Rows.map Grid.ofRows
private theorem box27689_9_gram76_run0_eq : (box27689_9_gram75_left.bind (run row27689Orientation.signs 12 0x758385a775a375212130321052a321303210213032717531)) = box27689_9_gram76_run0 := by decide +kernel

private theorem box27689_9_gram76_run : box27689_9_gram75_left.bind (run row27689Orientation.signs 12 0x758385a775a375212130321052a321303210213032717531) = box27689_9_gram76_run0 :=
  box27689_9_gram76_run0_eq

def box27689_9_gram76 : Tree 12 := .close 12 0x758385a775a375212130321052a321303210213032717531
private theorem box27689_9_gram76_checked : box27689_9_gram76.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram75_left = true :=
  Tree.checkToFrom_close_eq box27689_9_gram76_run (by decide +kernel)

private def box27689_9_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram75_right.bind (run row27689Orientation.signs 7 0x75a375a19541a187a17491434371))).map Grid.toRows)
private def box27689_9_gram77_run0 : Option (Grid 12) := box27689_9_gram77_run0Rows.map Grid.ofRows
private theorem box27689_9_gram77_run0_eq : (box27689_9_gram75_right.bind (run row27689Orientation.signs 7 0x75a375a19541a187a17491434371)) = box27689_9_gram77_run0 := by decide +kernel

private theorem box27689_9_gram77_run : box27689_9_gram75_right.bind (run row27689Orientation.signs 7 0x75a375a19541a187a17491434371) = box27689_9_gram77_run0 :=
  box27689_9_gram77_run0_eq

private def box27689_9_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram77_run0 0 0 3 7 (140016987361936) false).map Grid.toRows)
private def box27689_9_gram77_left : Option (Grid 12) := box27689_9_gram77_leftRows.map Grid.ofRows
private theorem box27689_9_gram77_left_eq : splitChild? row27689Orientation.signs box27689_9_gram77_run0 0 0 3 7 (140016987361936) false = box27689_9_gram77_left := by decide +kernel

private def box27689_9_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram77_run0 0 0 3 7 (140016987361936) true).map Grid.toRows)
private def box27689_9_gram77_right : Option (Grid 12) := box27689_9_gram77_rightRows.map Grid.ofRows
private theorem box27689_9_gram77_right_eq : splitChild? row27689Orientation.signs box27689_9_gram77_run0 0 0 3 7 (140016987361936) true = box27689_9_gram77_right := by decide +kernel

private def box27689_9_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram77_left.bind (run row27689Orientation.signs 28 0x95a332a0a940a9539571a0515031403175a39753a0434351534154a3a47153715487a17575a3a9738573a387a187a0878173807350737031))).map Grid.toRows)
private def box27689_9_gram78_run0 : Option (Grid 12) := box27689_9_gram78_run0Rows.map Grid.ofRows
private theorem box27689_9_gram78_run0_eq : (box27689_9_gram77_left.bind (run row27689Orientation.signs 28 0x95a332a0a940a9539571a0515031403175a39753a0434351534154a3a47153715487a17575a3a9738573a387a187a0878173807350737031)) = box27689_9_gram78_run0 := by decide +kernel

private theorem box27689_9_gram78_run : box27689_9_gram77_left.bind (run row27689Orientation.signs 28 0x95a332a0a940a9539571a0515031403175a39753a0434351534154a3a47153715487a17575a3a9738573a387a187a0878173807350737031) = box27689_9_gram78_run0 :=
  box27689_9_gram78_run0_eq

private def box27689_9_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram78_run0 0 0 1 7 (-34761775675669) false).map Grid.toRows)
private def box27689_9_gram78_left : Option (Grid 12) := box27689_9_gram78_leftRows.map Grid.ofRows
private theorem box27689_9_gram78_left_eq : splitChild? row27689Orientation.signs box27689_9_gram78_run0 0 0 1 7 (-34761775675669) false = box27689_9_gram78_left := by decide +kernel

private def box27689_9_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram78_run0 0 0 1 7 (-34761775675669) true).map Grid.toRows)
private def box27689_9_gram78_right : Option (Grid 12) := box27689_9_gram78_rightRows.map Grid.ofRows
private theorem box27689_9_gram78_right_eq : splitChild? row27689Orientation.signs box27689_9_gram78_run0 0 0 1 7 (-34761775675669) true = box27689_9_gram78_right := by decide +kernel

private def box27689_9_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram78_left.bind (run row27689Orientation.signs 32 0x71a57152527175212180a18752b6807481939843b28182717051218084a7b597b197b175807495a375a381939753a4539843804395718271435170515341543140312180a940984084a7b597b19775a354a38273817380739753a4539143a04390438043547153714371827132717051))).map Grid.toRows)
private def box27689_9_gram79_run0 : Option (Grid 12) := box27689_9_gram79_run0Rows.map Grid.ofRows
private theorem box27689_9_gram79_run0_eq : (box27689_9_gram78_left.bind (run row27689Orientation.signs 32 0x71a57152527175212180a18752b6807481939843b28182717051218084a7b597b197b175807495a375a381939753a4539843804395718271435170515341543140312180a940984084a7b597b19775a354a38273817380739753a4539143a04390438043547153714371827132717051)) = box27689_9_gram79_run0 := by decide +kernel

private def box27689_9_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram79_run0.bind (run row27689Orientation.signs 24 0x71a57152527175212180a18752b6807481939843b28182717051218084a7b597b197b175807495a375a381939753a453))).map Grid.toRows)
private def box27689_9_gram79_run32 : Option (Grid 12) := box27689_9_gram79_run32Rows.map Grid.ofRows
private theorem box27689_9_gram79_run32_eq : (box27689_9_gram79_run0.bind (run row27689Orientation.signs 24 0x71a57152527175212180a18752b6807481939843b28182717051218084a7b597b197b175807495a375a381939753a453)) = box27689_9_gram79_run32 := by decide +kernel

private theorem box27689_9_gram79_run : box27689_9_gram78_left.bind (run row27689Orientation.signs 56 0x71a57152527175212180a18752b6807481939843b28182717051218084a7b597b197b175807495a375a381939753a4539843804395718271435170515341543140312180a940984084a7b597b19775a354a38273817380739753a4539143a04390438043547153714371827132717051) = box27689_9_gram79_run32 :=
  run_from_eq row27689Orientation.signs 32 24 0x71a57152527175212180a18752b6807481939843b28182717051218084a7b597b197b175807495a375a381939753a4539843804395718271435170515341543140312180a940984084a7b597b19775a354a38273817380739753a4539143a04390438043547153714371827132717051 box27689_9_gram79_run0_eq (box27689_9_gram79_run32_eq)

def box27689_9_gram79 : Tree 12 := .close 56 0x71a57152527175212180a18752b6807481939843b28182717051218084a7b597b197b175807495a375a381939753a4539843804395718271435170515341543140312180a940984084a7b597b19775a354a38273817380739753a4539143a04390438043547153714371827132717051
private theorem box27689_9_gram79_checked : box27689_9_gram79.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram78_left = true :=
  Tree.checkToFrom_close_eq box27689_9_gram79_run (by decide +kernel)

private def box27689_9_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram78_right.bind (run row27689Orientation.signs 5 0x80318174807481737051))).map Grid.toRows)
private def box27689_9_gram80_run0 : Option (Grid 12) := box27689_9_gram80_run0Rows.map Grid.ofRows
private theorem box27689_9_gram80_run0_eq : (box27689_9_gram78_right.bind (run row27689Orientation.signs 5 0x80318174807481737051)) = box27689_9_gram80_run0 := by decide +kernel

private theorem box27689_9_gram80_run : box27689_9_gram78_right.bind (run row27689Orientation.signs 5 0x80318174807481737051) = box27689_9_gram80_run0 :=
  box27689_9_gram80_run0_eq

def box27689_9_gram80 : Tree 12 := .close 5 0x80318174807481737051
private theorem box27689_9_gram80_checked : box27689_9_gram80.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram78_right = true :=
  Tree.checkToFrom_close_eq box27689_9_gram80_run (by decide +kernel)

def box27689_9_gram78 : Tree 12 := .split 28 0x95a332a0a940a9539571a0515031403175a39753a0434351534154a3a47153715487a17575a3a9738573a387a187a0878173807350737031 1 7 (-34761775675669) box27689_9_gram79 box27689_9_gram80
private theorem box27689_9_gram78_checked : box27689_9_gram78.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram77_left = true :=
  Tree.checkToFrom_split_eq box27689_9_gram78_run box27689_9_gram78_left_eq box27689_9_gram78_right_eq box27689_9_gram79_checked box27689_9_gram80_checked

private def box27689_9_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram77_right.bind (run row27689Orientation.signs 11 0x54838573845354815471537175a885a7857343717531))).map Grid.toRows)
private def box27689_9_gram81_run0 : Option (Grid 12) := box27689_9_gram81_run0Rows.map Grid.ofRows
private theorem box27689_9_gram81_run0_eq : (box27689_9_gram77_right.bind (run row27689Orientation.signs 11 0x54838573845354815471537175a885a7857343717531)) = box27689_9_gram81_run0 := by decide +kernel

private theorem box27689_9_gram81_run : box27689_9_gram77_right.bind (run row27689Orientation.signs 11 0x54838573845354815471537175a885a7857343717531) = box27689_9_gram81_run0 :=
  box27689_9_gram81_run0_eq

def box27689_9_gram81 : Tree 12 := .close 11 0x54838573845354815471537175a885a7857343717531
private theorem box27689_9_gram81_checked : box27689_9_gram81.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram77_right = true :=
  Tree.checkToFrom_close_eq box27689_9_gram81_run (by decide +kernel)

def box27689_9_gram77 : Tree 12 := .split 7 0x75a375a19541a187a17491434371 3 7 (140016987361936) box27689_9_gram78 box27689_9_gram81
private theorem box27689_9_gram77_checked : box27689_9_gram77.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram75_right = true :=
  Tree.checkToFrom_split_eq box27689_9_gram77_run box27689_9_gram77_left_eq box27689_9_gram77_right_eq box27689_9_gram78_checked box27689_9_gram81_checked

def box27689_9_gram75 : Tree 12 := .split 1 0xa387 1 7 (-46206144489424) box27689_9_gram76 box27689_9_gram77
private theorem box27689_9_gram75_checked : box27689_9_gram75.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram74_left = true :=
  Tree.checkToFrom_split_eq box27689_9_gram75_run box27689_9_gram75_left_eq box27689_9_gram75_right_eq box27689_9_gram76_checked box27689_9_gram77_checked

private def box27689_9_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram74_right.bind (run row27689Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27689_9_gram82_run0 : Option (Grid 12) := box27689_9_gram82_run0Rows.map Grid.ofRows
private theorem box27689_9_gram82_run0_eq : (box27689_9_gram74_right.bind (run row27689Orientation.signs 1 0x7043)) = box27689_9_gram82_run0 := by decide +kernel

private theorem box27689_9_gram82_run : box27689_9_gram74_right.bind (run row27689Orientation.signs 1 0x7043) = box27689_9_gram82_run0 :=
  box27689_9_gram82_run0_eq

def box27689_9_gram82 : Tree 12 := .close 1 0x7043
private theorem box27689_9_gram82_checked : box27689_9_gram82.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram74_right = true :=
  Tree.checkToFrom_close_eq box27689_9_gram82_run (by decide +kernel)

def box27689_9_gram74 : Tree 12 := .split 0 0x0 3 7 (162505405643904) box27689_9_gram75 box27689_9_gram82
private theorem box27689_9_gram74_checked : box27689_9_gram74.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram72_right = true :=
  Tree.checkToFrom_split_eq box27689_9_gram74_run box27689_9_gram74_left_eq box27689_9_gram74_right_eq box27689_9_gram75_checked box27689_9_gram82_checked

def box27689_9_gram72 : Tree 12 := .split 0 0x0 1 7 (-69094882116934) box27689_9_gram73 box27689_9_gram74
theorem box27689_9_gram72_checked : box27689_9_gram72.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box27689_9_gram72_run box27689_9_gram72_left_eq box27689_9_gram72_right_eq box27689_9_gram73_checked box27689_9_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
