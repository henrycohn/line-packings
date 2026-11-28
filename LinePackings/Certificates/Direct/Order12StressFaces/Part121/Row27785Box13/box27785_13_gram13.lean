module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box13.Bounds

/-! # Gram checks for row 27785 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram12_left.bind (run row27785Orientation.signs 15 0xa04340514390a09590435043954153414031439054a39143904354314031))).map Grid.toRows)
private def box27785_13_gram13_run0 : Option (Grid 12) := box27785_13_gram13_run0Rows.map Grid.ofRows
private theorem box27785_13_gram13_run0_eq : (box27785_13_gram12_left.bind (run row27785Orientation.signs 15 0xa04340514390a09590435043954153414031439054a39143904354314031)) = box27785_13_gram13_run0 := by decide +kernel

private theorem box27785_13_gram13_run : box27785_13_gram12_left.bind (run row27785Orientation.signs 15 0xa04340514390a09590435043954153414031439054a39143904354314031) = box27785_13_gram13_run0 :=
  box27785_13_gram13_run0_eq

private def box27785_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram13_run0 0 0 4 8 (-88796814450698) false).map Grid.toRows)
private def box27785_13_gram13_left : Option (Grid 12) := box27785_13_gram13_leftRows.map Grid.ofRows
private theorem box27785_13_gram13_left_eq : splitChild? row27785Orientation.signs box27785_13_gram13_run0 0 0 4 8 (-88796814450698) false = box27785_13_gram13_left := by decide +kernel

private def box27785_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram13_run0 0 0 4 8 (-88796814450698) true).map Grid.toRows)
private def box27785_13_gram13_right : Option (Grid 12) := box27785_13_gram13_rightRows.map Grid.ofRows
private theorem box27785_13_gram13_right_eq : splitChild? row27785Orientation.signs box27785_13_gram13_run0 0 0 4 8 (-88796814450698) true = box27785_13_gram13_right := by decide +kernel

private theorem box27785_13_gram14_run : box27785_13_gram13_left.bind (run row27785Orientation.signs 0 0x0) = box27785_13_gram13_left :=
  run_from_zero row27785Orientation.signs 0 box27785_13_gram13_left

private def box27785_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram13_left 0 0 3 4 (72045513951442) false).map Grid.toRows)
private def box27785_13_gram14_left : Option (Grid 12) := box27785_13_gram14_leftRows.map Grid.ofRows
private theorem box27785_13_gram14_left_eq : splitChild? row27785Orientation.signs box27785_13_gram13_left 0 0 3 4 (72045513951442) false = box27785_13_gram14_left := by decide +kernel

private def box27785_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram13_left 0 0 3 4 (72045513951442) true).map Grid.toRows)
private def box27785_13_gram14_right : Option (Grid 12) := box27785_13_gram14_rightRows.map Grid.ofRows
private theorem box27785_13_gram14_right_eq : splitChild? row27785Orientation.signs box27785_13_gram13_left 0 0 3 4 (72045513951442) true = box27785_13_gram14_right := by decide +kernel

private def box27785_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram14_left.bind (run row27785Orientation.signs 2 0x43104093))).map Grid.toRows)
private def box27785_13_gram15_run0 : Option (Grid 12) := box27785_13_gram15_run0Rows.map Grid.ofRows
private theorem box27785_13_gram15_run0_eq : (box27785_13_gram14_left.bind (run row27785Orientation.signs 2 0x43104093)) = box27785_13_gram15_run0 := by decide +kernel

private theorem box27785_13_gram15_run : box27785_13_gram14_left.bind (run row27785Orientation.signs 2 0x43104093) = box27785_13_gram15_run0 :=
  box27785_13_gram15_run0_eq

def box27785_13_gram15 : Tree 12 := .close 2 0x43104093
private theorem box27785_13_gram15_checked : box27785_13_gram15.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box27785_13_gram15_run (by decide +kernel)

private def box27785_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram14_right.bind (run row27785Orientation.signs 5 0xb193a193b38491434031))).map Grid.toRows)
private def box27785_13_gram16_run0 : Option (Grid 12) := box27785_13_gram16_run0Rows.map Grid.ofRows
private theorem box27785_13_gram16_run0_eq : (box27785_13_gram14_right.bind (run row27785Orientation.signs 5 0xb193a193b38491434031)) = box27785_13_gram16_run0 := by decide +kernel

private theorem box27785_13_gram16_run : box27785_13_gram14_right.bind (run row27785Orientation.signs 5 0xb193a193b38491434031) = box27785_13_gram16_run0 :=
  box27785_13_gram16_run0_eq

private def box27785_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram16_run0 0 0 4 8 (-98982568175426) false).map Grid.toRows)
private def box27785_13_gram16_left : Option (Grid 12) := box27785_13_gram16_leftRows.map Grid.ofRows
private theorem box27785_13_gram16_left_eq : splitChild? row27785Orientation.signs box27785_13_gram16_run0 0 0 4 8 (-98982568175426) false = box27785_13_gram16_left := by decide +kernel

private def box27785_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram16_run0 0 0 4 8 (-98982568175426) true).map Grid.toRows)
private def box27785_13_gram16_right : Option (Grid 12) := box27785_13_gram16_rightRows.map Grid.ofRows
private theorem box27785_13_gram16_right_eq : splitChild? row27785Orientation.signs box27785_13_gram16_run0 0 0 4 8 (-98982568175426) true = box27785_13_gram16_right := by decide +kernel

private def box27785_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram16_left.bind (run row27785Orientation.signs 7 0x80b4b04361b7a784b384b184b481))).map Grid.toRows)
private def box27785_13_gram17_run0 : Option (Grid 12) := box27785_13_gram17_run0Rows.map Grid.ofRows
private theorem box27785_13_gram17_run0_eq : (box27785_13_gram16_left.bind (run row27785Orientation.signs 7 0x80b4b04361b7a784b384b184b481)) = box27785_13_gram17_run0 := by decide +kernel

private theorem box27785_13_gram17_run : box27785_13_gram16_left.bind (run row27785Orientation.signs 7 0x80b4b04361b7a784b384b184b481) = box27785_13_gram17_run0 :=
  box27785_13_gram17_run0_eq

private def box27785_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram17_run0 0 0 3 4 (79995365902280) false).map Grid.toRows)
private def box27785_13_gram17_left : Option (Grid 12) := box27785_13_gram17_leftRows.map Grid.ofRows
private theorem box27785_13_gram17_left_eq : splitChild? row27785Orientation.signs box27785_13_gram17_run0 0 0 3 4 (79995365902280) false = box27785_13_gram17_left := by decide +kernel

private def box27785_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram17_run0 0 0 3 4 (79995365902280) true).map Grid.toRows)
private def box27785_13_gram17_right : Option (Grid 12) := box27785_13_gram17_rightRows.map Grid.ofRows
private theorem box27785_13_gram17_right_eq : splitChild? row27785Orientation.signs box27785_13_gram17_run0 0 0 3 4 (79995365902280) true = box27785_13_gram17_right := by decide +kernel

private def box27785_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram17_left.bind (run row27785Orientation.signs 22 0xb76575a454a3b593b7819531762121808270617575a453a471a470a4a384a184a08491438143804354314031))).map Grid.toRows)
private def box27785_13_gram18_run0 : Option (Grid 12) := box27785_13_gram18_run0Rows.map Grid.ofRows
private theorem box27785_13_gram18_run0_eq : (box27785_13_gram17_left.bind (run row27785Orientation.signs 22 0xb76575a454a3b593b7819531762121808270617575a453a471a470a4a384a184a08491438143804354314031)) = box27785_13_gram18_run0 := by decide +kernel

private theorem box27785_13_gram18_run : box27785_13_gram17_left.bind (run row27785Orientation.signs 22 0xb76575a454a3b593b7819531762121808270617575a453a471a470a4a384a184a08491438143804354314031) = box27785_13_gram18_run0 :=
  box27785_13_gram18_run0_eq

def box27785_13_gram18 : Tree 12 := .close 22 0xb76575a454a3b593b7819531762121808270617575a453a471a470a4a384a184a08491438143804354314031
private theorem box27785_13_gram18_checked : box27785_13_gram18.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box27785_13_gram18_run (by decide +kernel)

private def box27785_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram17_right.bind (run row27785Orientation.signs 31 0x706276b1b7a8617560b470a4648186716451a0517621ba40617575a471a4a18454a3b1938143b49021808270813070a4b384a384b084a043904380434031))).map Grid.toRows)
private def box27785_13_gram19_run0 : Option (Grid 12) := box27785_13_gram19_run0Rows.map Grid.ofRows
private theorem box27785_13_gram19_run0_eq : (box27785_13_gram17_right.bind (run row27785Orientation.signs 31 0x706276b1b7a8617560b470a4648186716451a0517621ba40617575a471a4a18454a3b1938143b49021808270813070a4b384a384b084a043904380434031)) = box27785_13_gram19_run0 := by decide +kernel

private theorem box27785_13_gram19_run : box27785_13_gram17_right.bind (run row27785Orientation.signs 31 0x706276b1b7a8617560b470a4648186716451a0517621ba40617575a471a4a18454a3b1938143b49021808270813070a4b384a384b084a043904380434031) = box27785_13_gram19_run0 :=
  box27785_13_gram19_run0_eq

def box27785_13_gram19 : Tree 12 := .close 31 0x706276b1b7a8617560b470a4648186716451a0517621ba40617575a471a4a18454a3b1938143b49021808270813070a4b384a384b084a043904380434031
private theorem box27785_13_gram19_checked : box27785_13_gram19.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box27785_13_gram19_run (by decide +kernel)

def box27785_13_gram17 : Tree 12 := .split 7 0x80b4b04361b7a784b384b184b481 3 4 (79995365902280) box27785_13_gram18 box27785_13_gram19
private theorem box27785_13_gram17_checked : box27785_13_gram17.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box27785_13_gram17_run box27785_13_gram17_left_eq box27785_13_gram17_right_eq box27785_13_gram18_checked box27785_13_gram19_checked

private def box27785_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram16_right.bind (run row27785Orientation.signs 32 0xb187b1766175b765b78176217521218052b6b576b1766175b593b281827152719541534176212180827061a5a68585a475a480a470a4a08454a38043b781a051803171a4a784a384b184a18485438143))).map Grid.toRows)
private def box27785_13_gram20_run0 : Option (Grid 12) := box27785_13_gram20_run0Rows.map Grid.ofRows
private theorem box27785_13_gram20_run0_eq : (box27785_13_gram16_right.bind (run row27785Orientation.signs 32 0xb187b1766175b765b78176217521218052b6b576b1766175b593b281827152719541534176212180827061a5a68585a475a480a470a4a08454a38043b781a051803171a4a784a384b184a18485438143)) = box27785_13_gram20_run0 := by decide +kernel

private def box27785_13_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram20_run0.bind (run row27785Orientation.signs 8 0xb187b1766175b765b781762175212180))).map Grid.toRows)
private def box27785_13_gram20_run32 : Option (Grid 12) := box27785_13_gram20_run32Rows.map Grid.ofRows
private theorem box27785_13_gram20_run32_eq : (box27785_13_gram20_run0.bind (run row27785Orientation.signs 8 0xb187b1766175b765b781762175212180)) = box27785_13_gram20_run32 := by decide +kernel

private theorem box27785_13_gram20_run : box27785_13_gram16_right.bind (run row27785Orientation.signs 40 0xb187b1766175b765b78176217521218052b6b576b1766175b593b281827152719541534176212180827061a5a68585a475a480a470a4a08454a38043b781a051803171a4a784a384b184a18485438143) = box27785_13_gram20_run32 :=
  run_from_eq row27785Orientation.signs 32 8 0xb187b1766175b765b78176217521218052b6b576b1766175b593b281827152719541534176212180827061a5a68585a475a480a470a4a08454a38043b781a051803171a4a784a384b184a18485438143 box27785_13_gram20_run0_eq (box27785_13_gram20_run32_eq)

def box27785_13_gram20 : Tree 12 := .close 40 0xb187b1766175b765b78176217521218052b6b576b1766175b593b281827152719541534176212180827061a5a68585a475a480a470a4a08454a38043b781a051803171a4a784a384b184a18485438143
private theorem box27785_13_gram20_checked : box27785_13_gram20.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box27785_13_gram20_run (by decide +kernel)

def box27785_13_gram16 : Tree 12 := .split 5 0xb193a193b38491434031 4 8 (-98982568175426) box27785_13_gram17 box27785_13_gram20
private theorem box27785_13_gram16_checked : box27785_13_gram16.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box27785_13_gram16_run box27785_13_gram16_left_eq box27785_13_gram16_right_eq box27785_13_gram17_checked box27785_13_gram20_checked

def box27785_13_gram14 : Tree 12 := .split 0 0x0 3 4 (72045513951442) box27785_13_gram15 box27785_13_gram16
private theorem box27785_13_gram14_checked : box27785_13_gram14.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box27785_13_gram14_run box27785_13_gram14_left_eq box27785_13_gram14_right_eq box27785_13_gram15_checked box27785_13_gram16_checked

private def box27785_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram13_right.bind (run row27785Orientation.signs 3 0xa940a095a784))).map Grid.toRows)
private def box27785_13_gram21_run0 : Option (Grid 12) := box27785_13_gram21_run0Rows.map Grid.ofRows
private theorem box27785_13_gram21_run0_eq : (box27785_13_gram13_right.bind (run row27785Orientation.signs 3 0xa940a095a784)) = box27785_13_gram21_run0 := by decide +kernel

private theorem box27785_13_gram21_run : box27785_13_gram13_right.bind (run row27785Orientation.signs 3 0xa940a095a784) = box27785_13_gram21_run0 :=
  box27785_13_gram21_run0_eq

private def box27785_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram21_run0 0 0 3 4 (72045513951442) false).map Grid.toRows)
private def box27785_13_gram21_left : Option (Grid 12) := box27785_13_gram21_leftRows.map Grid.ofRows
private theorem box27785_13_gram21_left_eq : splitChild? row27785Orientation.signs box27785_13_gram21_run0 0 0 3 4 (72045513951442) false = box27785_13_gram21_left := by decide +kernel

private def box27785_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram21_run0 0 0 3 4 (72045513951442) true).map Grid.toRows)
private def box27785_13_gram21_right : Option (Grid 12) := box27785_13_gram21_rightRows.map Grid.ofRows
private theorem box27785_13_gram21_right_eq : splitChild? row27785Orientation.signs box27785_13_gram21_run0 0 0 3 4 (72045513951442) true = box27785_13_gram21_right := by decide +kernel

private def box27785_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram21_left.bind (run row27785Orientation.signs 8 0x40a550a4a084a05454a3409380435431))).map Grid.toRows)
private def box27785_13_gram22_run0 : Option (Grid 12) := box27785_13_gram22_run0Rows.map Grid.ofRows
private theorem box27785_13_gram22_run0_eq : (box27785_13_gram21_left.bind (run row27785Orientation.signs 8 0x40a550a4a084a05454a3409380435431)) = box27785_13_gram22_run0 := by decide +kernel

private theorem box27785_13_gram22_run : box27785_13_gram21_left.bind (run row27785Orientation.signs 8 0x40a550a4a084a05454a3409380435431) = box27785_13_gram22_run0 :=
  box27785_13_gram22_run0_eq

def box27785_13_gram22 : Tree 12 := .close 8 0x40a550a4a084a05454a3409380435431
private theorem box27785_13_gram22_checked : box27785_13_gram22.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box27785_13_gram22_run (by decide +kernel)

private def box27785_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram21_right.bind (run row27785Orientation.signs 17 0x71a4a18481939843827121808270984070a4b3847184a084a1939143814380434031))).map Grid.toRows)
private def box27785_13_gram23_run0 : Option (Grid 12) := box27785_13_gram23_run0Rows.map Grid.ofRows
private theorem box27785_13_gram23_run0_eq : (box27785_13_gram21_right.bind (run row27785Orientation.signs 17 0x71a4a18481939843827121808270984070a4b3847184a084a1939143814380434031)) = box27785_13_gram23_run0 := by decide +kernel

private theorem box27785_13_gram23_run : box27785_13_gram21_right.bind (run row27785Orientation.signs 17 0x71a4a18481939843827121808270984070a4b3847184a084a1939143814380434031) = box27785_13_gram23_run0 :=
  box27785_13_gram23_run0_eq

private def box27785_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram23_run0 0 0 4 8 (-78611060725970) false).map Grid.toRows)
private def box27785_13_gram23_left : Option (Grid 12) := box27785_13_gram23_leftRows.map Grid.ofRows
private theorem box27785_13_gram23_left_eq : splitChild? row27785Orientation.signs box27785_13_gram23_run0 0 0 4 8 (-78611060725970) false = box27785_13_gram23_left := by decide +kernel

private def box27785_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram23_run0 0 0 4 8 (-78611060725970) true).map Grid.toRows)
private def box27785_13_gram23_right : Option (Grid 12) := box27785_13_gram23_rightRows.map Grid.ofRows
private theorem box27785_13_gram23_right_eq : splitChild? row27785Orientation.signs box27785_13_gram23_run0 0 0 4 8 (-78611060725970) true = box27785_13_gram23_right := by decide +kernel

private def box27785_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram23_left.bind (run row27785Orientation.signs 32 0x85b995b8b576b59398538543b7819541534176212180617585a475a471a480a4a15454a3b1938271a0517621218061a571a4a784b384a384b184a184a0848143804382712180))).map Grid.toRows)
private def box27785_13_gram24_run0 : Option (Grid 12) := box27785_13_gram24_run0Rows.map Grid.ofRows
private theorem box27785_13_gram24_run0_eq : (box27785_13_gram23_left.bind (run row27785Orientation.signs 32 0x85b995b8b576b59398538543b7819541534176212180617585a475a471a480a4a15454a3b1938271a0517621218061a571a4a784b384a384b184a184a0848143804382712180)) = box27785_13_gram24_run0 := by decide +kernel

private def box27785_13_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram24_run0.bind (run row27785Orientation.signs 3 0x85b995b8b576))).map Grid.toRows)
private def box27785_13_gram24_run32 : Option (Grid 12) := box27785_13_gram24_run32Rows.map Grid.ofRows
private theorem box27785_13_gram24_run32_eq : (box27785_13_gram24_run0.bind (run row27785Orientation.signs 3 0x85b995b8b576)) = box27785_13_gram24_run32 := by decide +kernel

private theorem box27785_13_gram24_run : box27785_13_gram23_left.bind (run row27785Orientation.signs 35 0x85b995b8b576b59398538543b7819541534176212180617585a475a471a480a4a15454a3b1938271a0517621218061a571a4a784b384a384b184a184a0848143804382712180) = box27785_13_gram24_run32 :=
  run_from_eq row27785Orientation.signs 32 3 0x85b995b8b576b59398538543b7819541534176212180617585a475a471a480a4a15454a3b1938271a0517621218061a571a4a784b384a384b184a184a0848143804382712180 box27785_13_gram24_run0_eq (box27785_13_gram24_run32_eq)

def box27785_13_gram24 : Tree 12 := .close 35 0x85b995b8b576b59398538543b7819541534176212180617585a475a471a480a4a15454a3b1938271a0517621218061a571a4a784b384a384b184a184a0848143804382712180
private theorem box27785_13_gram24_checked : box27785_13_gram24.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box27785_13_gram24_run (by decide +kernel)

private def box27785_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram23_right.bind (run row27785Orientation.signs 32 0xb187b176b1756175b765b5939541534176212180617575a471a480a47584a15454a38271a05176212180b398b19861a571a4a384a184819398438543804382712180))).map Grid.toRows)
private def box27785_13_gram25_run0 : Option (Grid 12) := box27785_13_gram25_run0Rows.map Grid.ofRows
private theorem box27785_13_gram25_run0_eq : (box27785_13_gram23_right.bind (run row27785Orientation.signs 32 0xb187b176b1756175b765b5939541534176212180617575a471a480a47584a15454a38271a05176212180b398b19861a571a4a384a184819398438543804382712180)) = box27785_13_gram25_run0 := by decide +kernel

private def box27785_13_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram25_run0.bind (run row27785Orientation.signs 1 0xb187))).map Grid.toRows)
private def box27785_13_gram25_run32 : Option (Grid 12) := box27785_13_gram25_run32Rows.map Grid.ofRows
private theorem box27785_13_gram25_run32_eq : (box27785_13_gram25_run0.bind (run row27785Orientation.signs 1 0xb187)) = box27785_13_gram25_run32 := by decide +kernel

private theorem box27785_13_gram25_run : box27785_13_gram23_right.bind (run row27785Orientation.signs 33 0xb187b176b1756175b765b5939541534176212180617575a471a480a47584a15454a38271a05176212180b398b19861a571a4a384a184819398438543804382712180) = box27785_13_gram25_run32 :=
  run_from_eq row27785Orientation.signs 32 1 0xb187b176b1756175b765b5939541534176212180617575a471a480a47584a15454a38271a05176212180b398b19861a571a4a384a184819398438543804382712180 box27785_13_gram25_run0_eq (box27785_13_gram25_run32_eq)

def box27785_13_gram25 : Tree 12 := .close 33 0xb187b176b1756175b765b5939541534176212180617575a471a480a47584a15454a38271a05176212180b398b19861a571a4a384a184819398438543804382712180
private theorem box27785_13_gram25_checked : box27785_13_gram25.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box27785_13_gram25_run (by decide +kernel)

def box27785_13_gram23 : Tree 12 := .split 17 0x71a4a18481939843827121808270984070a4b3847184a084a1939143814380434031 4 8 (-78611060725970) box27785_13_gram24 box27785_13_gram25
private theorem box27785_13_gram23_checked : box27785_13_gram23.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram21_right = true :=
  Tree.checkToFrom_split_eq box27785_13_gram23_run box27785_13_gram23_left_eq box27785_13_gram23_right_eq box27785_13_gram24_checked box27785_13_gram25_checked

def box27785_13_gram21 : Tree 12 := .split 3 0xa940a095a784 3 4 (72045513951442) box27785_13_gram22 box27785_13_gram23
private theorem box27785_13_gram21_checked : box27785_13_gram21.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box27785_13_gram21_run box27785_13_gram21_left_eq box27785_13_gram21_right_eq box27785_13_gram22_checked box27785_13_gram23_checked

def box27785_13_gram13 : Tree 12 := .split 15 0xa04340514390a09590435043954153414031439054a39143904354314031 4 8 (-88796814450698) box27785_13_gram14 box27785_13_gram21
theorem box27785_13_gram13_checked : box27785_13_gram13.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram12_left = true :=
  Tree.checkToFrom_split_eq box27785_13_gram13_run box27785_13_gram13_left_eq box27785_13_gram13_right_eq box27785_13_gram14_checked box27785_13_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
