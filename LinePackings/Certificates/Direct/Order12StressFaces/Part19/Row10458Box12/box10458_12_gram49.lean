module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box12.Bounds

/-! # Gram checks for row 10458 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10458_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram11_right.bind (run row10458Orientation.signs 32 0x219370939273937292319031213032102193927393729231213032102193927393729231213032102193927393729231213032102193927393729231213032102193927321303210219392733210219392739372213032102193927370437032823021303297))).map Grid.toRows)
private def box10458_12_gram49_run0 : Option (Grid 12) := box10458_12_gram49_run0Rows.map Grid.ofRows
private theorem box10458_12_gram49_run0_eq : (box10458_12_gram11_right.bind (run row10458Orientation.signs 32 0x219370939273937292319031213032102193927393729231213032102193927393729231213032102193927393729231213032102193927393729231213032102193927321303210219392733210219392739372213032102193927370437032823021303297)) = box10458_12_gram49_run0 := by decide +kernel

private def box10458_12_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram49_run0.bind (run row10458Orientation.signs 19 0x2193709392739372923190312130321021939273937292312130321021939273937292312130))).map Grid.toRows)
private def box10458_12_gram49_run32 : Option (Grid 12) := box10458_12_gram49_run32Rows.map Grid.ofRows
private theorem box10458_12_gram49_run32_eq : (box10458_12_gram49_run0.bind (run row10458Orientation.signs 19 0x2193709392739372923190312130321021939273937292312130321021939273937292312130)) = box10458_12_gram49_run32 := by decide +kernel

private theorem box10458_12_gram49_run : box10458_12_gram11_right.bind (run row10458Orientation.signs 51 0x219370939273937292319031213032102193927393729231213032102193927393729231213032102193927393729231213032102193927393729231213032102193927321303210219392733210219392739372213032102193927370437032823021303297) = box10458_12_gram49_run32 :=
  run_from_eq row10458Orientation.signs 32 19 0x219370939273937292319031213032102193927393729231213032102193927393729231213032102193927393729231213032102193927393729231213032102193927321303210219392733210219392739372213032102193927370437032823021303297 box10458_12_gram49_run0_eq (box10458_12_gram49_run32_eq)

private def box10458_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram49_run32 0 0 3 4 (76313238617805) false).map Grid.toRows)
private def box10458_12_gram49_left : Option (Grid 12) := box10458_12_gram49_leftRows.map Grid.ofRows
private theorem box10458_12_gram49_left_eq : splitChild? row10458Orientation.signs box10458_12_gram49_run32 0 0 3 4 (76313238617805) false = box10458_12_gram49_left := by decide +kernel

private def box10458_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram49_run32 0 0 3 4 (76313238617805) true).map Grid.toRows)
private def box10458_12_gram49_right : Option (Grid 12) := box10458_12_gram49_rightRows.map Grid.ofRows
private theorem box10458_12_gram49_right_eq : splitChild? row10458Orientation.signs box10458_12_gram49_run32 0 0 3 4 (76313238617805) true = box10458_12_gram49_right := by decide +kernel

private def box10458_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram49_left.bind (run row10458Orientation.signs 3 0x907390437043))).map Grid.toRows)
private def box10458_12_gram50_run0 : Option (Grid 12) := box10458_12_gram50_run0Rows.map Grid.ofRows
private theorem box10458_12_gram50_run0_eq : (box10458_12_gram49_left.bind (run row10458Orientation.signs 3 0x907390437043)) = box10458_12_gram50_run0 := by decide +kernel

private theorem box10458_12_gram50_run : box10458_12_gram49_left.bind (run row10458Orientation.signs 3 0x907390437043) = box10458_12_gram50_run0 :=
  box10458_12_gram50_run0_eq

def box10458_12_gram50 : Tree 12 := .close 3 0x907390437043
private theorem box10458_12_gram50_checked : box10458_12_gram50.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram49_left = true :=
  Tree.checkToFrom_close_eq box10458_12_gram50_run (by decide +kernel)

private def box10458_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram49_right.bind (run row10458Orientation.signs 32 0x4280824082964293924342313290984093409230213042969273904364324231639032909340923021304210321063a860a8a397a097a09498742193709392739073904380437043a792937292314031874021303210))).map Grid.toRows)
private def box10458_12_gram51_run0 : Option (Grid 12) := box10458_12_gram51_run0Rows.map Grid.ofRows
private theorem box10458_12_gram51_run0_eq : (box10458_12_gram49_right.bind (run row10458Orientation.signs 32 0x4280824082964293924342313290984093409230213042969273904364324231639032909340923021304210321063a860a8a397a097a09498742193709392739073904380437043a792937292314031874021303210)) = box10458_12_gram51_run0 := by decide +kernel

private def box10458_12_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram51_run0.bind (run row10458Orientation.signs 11 0x42808240829642939243423132909840934092302130))).map Grid.toRows)
private def box10458_12_gram51_run32 : Option (Grid 12) := box10458_12_gram51_run32Rows.map Grid.ofRows
private theorem box10458_12_gram51_run32_eq : (box10458_12_gram51_run0.bind (run row10458Orientation.signs 11 0x42808240829642939243423132909840934092302130)) = box10458_12_gram51_run32 := by decide +kernel

private theorem box10458_12_gram51_run : box10458_12_gram49_right.bind (run row10458Orientation.signs 43 0x4280824082964293924342313290984093409230213042969273904364324231639032909340923021304210321063a860a8a397a097a09498742193709392739073904380437043a792937292314031874021303210) = box10458_12_gram51_run32 :=
  run_from_eq row10458Orientation.signs 32 11 0x4280824082964293924342313290984093409230213042969273904364324231639032909340923021304210321063a860a8a397a097a09498742193709392739073904380437043a792937292314031874021303210 box10458_12_gram51_run0_eq (box10458_12_gram51_run32_eq)

def box10458_12_gram51 : Tree 12 := .close 43 0x4280824082964293924342313290984093409230213042969273904364324231639032909340923021304210321063a860a8a397a097a09498742193709392739073904380437043a792937292314031874021303210
private theorem box10458_12_gram51_checked : box10458_12_gram51.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram49_right = true :=
  Tree.checkToFrom_close_eq box10458_12_gram51_run (by decide +kernel)

def box10458_12_gram49 : Tree 12 := .split 51 0x219370939273937292319031213032102193927393729231213032102193927393729231213032102193927393729231213032102193927393729231213032102193927321303210219392733210219392739372213032102193927370437032823021303297 3 4 (76313238617805) box10458_12_gram50 box10458_12_gram51
theorem box10458_12_gram49_checked : box10458_12_gram49.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box10458_12_gram49_run box10458_12_gram49_left_eq box10458_12_gram49_right_eq box10458_12_gram50_checked box10458_12_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
