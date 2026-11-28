module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box14.Bounds

/-! # Gram checks for row 11156 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11156_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram0_right.bind (run row11156Orientation.signs 3 0x436565434365))).map Grid.toRows)
private def box11156_14_gram76_run0 : Option (Grid 12) := box11156_14_gram76_run0Rows.map Grid.ofRows
private theorem box11156_14_gram76_run0_eq : (box11156_14_gram0_right.bind (run row11156Orientation.signs 3 0x436565434365)) = box11156_14_gram76_run0 := by decide +kernel

private theorem box11156_14_gram76_run : box11156_14_gram0_right.bind (run row11156Orientation.signs 3 0x436565434365) = box11156_14_gram76_run0 :=
  box11156_14_gram76_run0_eq

private def box11156_14_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram76_run0 0 0 3 4 (57054913694751) false).map Grid.toRows)
private def box11156_14_gram76_left : Option (Grid 12) := box11156_14_gram76_leftRows.map Grid.ofRows
private theorem box11156_14_gram76_left_eq : splitChild? row11156Orientation.signs box11156_14_gram76_run0 0 0 3 4 (57054913694751) false = box11156_14_gram76_left := by decide +kernel

private def box11156_14_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram76_run0 0 0 3 4 (57054913694751) true).map Grid.toRows)
private def box11156_14_gram76_right : Option (Grid 12) := box11156_14_gram76_rightRows.map Grid.ofRows
private theorem box11156_14_gram76_right_eq : splitChild? row11156Orientation.signs box11156_14_gram76_run0 0 0 3 4 (57054913694751) true = box11156_14_gram76_right := by decide +kernel

private def box11156_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram76_left.bind (run row11156Orientation.signs 6 0x321021303210213063943264))).map Grid.toRows)
private def box11156_14_gram77_run0 : Option (Grid 12) := box11156_14_gram77_run0Rows.map Grid.ofRows
private theorem box11156_14_gram77_run0_eq : (box11156_14_gram76_left.bind (run row11156Orientation.signs 6 0x321021303210213063943264)) = box11156_14_gram77_run0 := by decide +kernel

private theorem box11156_14_gram77_run : box11156_14_gram76_left.bind (run row11156Orientation.signs 6 0x321021303210213063943264) = box11156_14_gram77_run0 :=
  box11156_14_gram77_run0_eq

private def box11156_14_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram77_run0 0 0 3 6 (133750678125854) false).map Grid.toRows)
private def box11156_14_gram77_left : Option (Grid 12) := box11156_14_gram77_leftRows.map Grid.ofRows
private theorem box11156_14_gram77_left_eq : splitChild? row11156Orientation.signs box11156_14_gram77_run0 0 0 3 6 (133750678125854) false = box11156_14_gram77_left := by decide +kernel

private def box11156_14_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram77_run0 0 0 3 6 (133750678125854) true).map Grid.toRows)
private def box11156_14_gram77_right : Option (Grid 12) := box11156_14_gram77_rightRows.map Grid.ofRows
private theorem box11156_14_gram77_right_eq : splitChild? row11156Orientation.signs box11156_14_gram77_run0 0 0 3 6 (133750678125854) true = box11156_14_gram77_right := by decide +kernel

private theorem box11156_14_gram78_run : box11156_14_gram77_left.bind (run row11156Orientation.signs 0 0x0) = box11156_14_gram77_left :=
  run_from_zero row11156Orientation.signs 0 box11156_14_gram77_left

private def box11156_14_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram77_left 0 0 3 4 (42916637976730) false).map Grid.toRows)
private def box11156_14_gram78_left : Option (Grid 12) := box11156_14_gram78_leftRows.map Grid.ofRows
private theorem box11156_14_gram78_left_eq : splitChild? row11156Orientation.signs box11156_14_gram77_left 0 0 3 4 (42916637976730) false = box11156_14_gram78_left := by decide +kernel

private def box11156_14_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram77_left 0 0 3 4 (42916637976730) true).map Grid.toRows)
private def box11156_14_gram78_right : Option (Grid 12) := box11156_14_gram78_rightRows.map Grid.ofRows
private theorem box11156_14_gram78_right_eq : splitChild? row11156Orientation.signs box11156_14_gram77_left 0 0 3 4 (42916637976730) true = box11156_14_gram78_right := by decide +kernel

private def box11156_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram78_left.bind (run row11156Orientation.signs 5 0x32107493213093643264))).map Grid.toRows)
private def box11156_14_gram79_run0 : Option (Grid 12) := box11156_14_gram79_run0Rows.map Grid.ofRows
private theorem box11156_14_gram79_run0_eq : (box11156_14_gram78_left.bind (run row11156Orientation.signs 5 0x32107493213093643264)) = box11156_14_gram79_run0 := by decide +kernel

private theorem box11156_14_gram79_run : box11156_14_gram78_left.bind (run row11156Orientation.signs 5 0x32107493213093643264) = box11156_14_gram79_run0 :=
  box11156_14_gram79_run0_eq

private def box11156_14_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram79_run0 0 0 3 6 (122947087540648) false).map Grid.toRows)
private def box11156_14_gram79_left : Option (Grid 12) := box11156_14_gram79_leftRows.map Grid.ofRows
private theorem box11156_14_gram79_left_eq : splitChild? row11156Orientation.signs box11156_14_gram79_run0 0 0 3 6 (122947087540648) false = box11156_14_gram79_left := by decide +kernel

private def box11156_14_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram79_run0 0 0 3 6 (122947087540648) true).map Grid.toRows)
private def box11156_14_gram79_right : Option (Grid 12) := box11156_14_gram79_rightRows.map Grid.ofRows
private theorem box11156_14_gram79_right_eq : splitChild? row11156Orientation.signs box11156_14_gram79_run0 0 0 3 6 (122947087540648) true = box11156_14_gram79_right := by decide +kernel

private def box11156_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram79_left.bind (run row11156Orientation.signs 1 0x8493))).map Grid.toRows)
private def box11156_14_gram80_run0 : Option (Grid 12) := box11156_14_gram80_run0Rows.map Grid.ofRows
private theorem box11156_14_gram80_run0_eq : (box11156_14_gram79_left.bind (run row11156Orientation.signs 1 0x8493)) = box11156_14_gram80_run0 := by decide +kernel

private theorem box11156_14_gram80_run : box11156_14_gram79_left.bind (run row11156Orientation.signs 1 0x8493) = box11156_14_gram80_run0 :=
  box11156_14_gram80_run0_eq

private def box11156_14_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram80_run0 0 0 3 4 (35847500117720) false).map Grid.toRows)
private def box11156_14_gram80_left : Option (Grid 12) := box11156_14_gram80_leftRows.map Grid.ofRows
private theorem box11156_14_gram80_left_eq : splitChild? row11156Orientation.signs box11156_14_gram80_run0 0 0 3 4 (35847500117720) false = box11156_14_gram80_left := by decide +kernel

private def box11156_14_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram80_run0 0 0 3 4 (35847500117720) true).map Grid.toRows)
private def box11156_14_gram80_right : Option (Grid 12) := box11156_14_gram80_rightRows.map Grid.ofRows
private theorem box11156_14_gram80_right_eq : splitChild? row11156Orientation.signs box11156_14_gram80_run0 0 0 3 4 (35847500117720) true = box11156_14_gram80_right := by decide +kernel

private def box11156_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram80_left.bind (run row11156Orientation.signs 21 0x217072633210726121706194849372639143714390439062936432647463706365439243804360434031))).map Grid.toRows)
private def box11156_14_gram81_run0 : Option (Grid 12) := box11156_14_gram81_run0Rows.map Grid.ofRows
private theorem box11156_14_gram81_run0_eq : (box11156_14_gram80_left.bind (run row11156Orientation.signs 21 0x217072633210726121706194849372639143714390439062936432647463706365439243804360434031)) = box11156_14_gram81_run0 := by decide +kernel

private theorem box11156_14_gram81_run : box11156_14_gram80_left.bind (run row11156Orientation.signs 21 0x217072633210726121706194849372639143714390439062936432647463706365439243804360434031) = box11156_14_gram81_run0 :=
  box11156_14_gram81_run0_eq

private def box11156_14_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram81_run0 0 0 3 6 (117545292248045) false).map Grid.toRows)
private def box11156_14_gram81_left : Option (Grid 12) := box11156_14_gram81_leftRows.map Grid.ofRows
private theorem box11156_14_gram81_left_eq : splitChild? row11156Orientation.signs box11156_14_gram81_run0 0 0 3 6 (117545292248045) false = box11156_14_gram81_left := by decide +kernel

private def box11156_14_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram81_run0 0 0 3 6 (117545292248045) true).map Grid.toRows)
private def box11156_14_gram81_right : Option (Grid 12) := box11156_14_gram81_rightRows.map Grid.ofRows
private theorem box11156_14_gram81_right_eq : splitChild? row11156Orientation.signs box11156_14_gram81_run0 0 0 3 6 (117545292248045) true = box11156_14_gram81_right := by decide +kernel

private def box11156_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram81_left.bind (run row11156Orientation.signs 26 0x704374b2b47242b7b476b685b87372638643b3427261321061948793914387902170b4a597649364746354637263706360433210))).map Grid.toRows)
private def box11156_14_gram82_run0 : Option (Grid 12) := box11156_14_gram82_run0Rows.map Grid.ofRows
private theorem box11156_14_gram82_run0_eq : (box11156_14_gram81_left.bind (run row11156Orientation.signs 26 0x704374b2b47242b7b476b685b87372638643b3427261321061948793914387902170b4a597649364746354637263706360433210)) = box11156_14_gram82_run0 := by decide +kernel

private theorem box11156_14_gram82_run : box11156_14_gram81_left.bind (run row11156Orientation.signs 26 0x704374b2b47242b7b476b685b87372638643b3427261321061948793914387902170b4a597649364746354637263706360433210) = box11156_14_gram82_run0 :=
  box11156_14_gram82_run0_eq

def box11156_14_gram82 : Tree 12 := .close 26 0x704374b2b47242b7b476b685b87372638643b3427261321061948793914387902170b4a597649364746354637263706360433210
private theorem box11156_14_gram82_checked : box11156_14_gram82.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram81_left = true :=
  Tree.checkToFrom_close_eq box11156_14_gram82_run (by decide +kernel)

private def box11156_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram81_right.bind (run row11156Orientation.signs 32 0xb376b685b354b873b67387638643654254ba42b7b476b376b685b3548493b673726386436543b842b342823121708730b4a553849364536432648254846374635463726342638163706360433210))).map Grid.toRows)
private def box11156_14_gram83_run0 : Option (Grid 12) := box11156_14_gram83_run0Rows.map Grid.ofRows
private theorem box11156_14_gram83_run0_eq : (box11156_14_gram81_right.bind (run row11156Orientation.signs 32 0xb376b685b354b873b67387638643654254ba42b7b476b376b685b3548493b673726386436543b842b342823121708730b4a553849364536432648254846374635463726342638163706360433210)) = box11156_14_gram83_run0 := by decide +kernel

private def box11156_14_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram83_run0.bind (run row11156Orientation.signs 7 0xb376b685b354b873b67387638643))).map Grid.toRows)
private def box11156_14_gram83_run32 : Option (Grid 12) := box11156_14_gram83_run32Rows.map Grid.ofRows
private theorem box11156_14_gram83_run32_eq : (box11156_14_gram83_run0.bind (run row11156Orientation.signs 7 0xb376b685b354b873b67387638643)) = box11156_14_gram83_run32 := by decide +kernel

private theorem box11156_14_gram83_run : box11156_14_gram81_right.bind (run row11156Orientation.signs 39 0xb376b685b354b873b67387638643654254ba42b7b476b376b685b3548493b673726386436543b842b342823121708730b4a553849364536432648254846374635463726342638163706360433210) = box11156_14_gram83_run32 :=
  run_from_eq row11156Orientation.signs 32 7 0xb376b685b354b873b67387638643654254ba42b7b476b376b685b3548493b673726386436543b842b342823121708730b4a553849364536432648254846374635463726342638163706360433210 box11156_14_gram83_run0_eq (box11156_14_gram83_run32_eq)

def box11156_14_gram83 : Tree 12 := .close 39 0xb376b685b354b873b67387638643654254ba42b7b476b376b685b3548493b673726386436543b842b342823121708730b4a553849364536432648254846374635463726342638163706360433210
private theorem box11156_14_gram83_checked : box11156_14_gram83.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram81_right = true :=
  Tree.checkToFrom_close_eq box11156_14_gram83_run (by decide +kernel)

def box11156_14_gram81 : Tree 12 := .split 21 0x217072633210726121706194849372639143714390439062936432647463706365439243804360434031 3 6 (117545292248045) box11156_14_gram82 box11156_14_gram83
private theorem box11156_14_gram81_checked : box11156_14_gram81.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram80_left = true :=
  Tree.checkToFrom_split_eq box11156_14_gram81_run box11156_14_gram81_left_eq box11156_14_gram81_right_eq box11156_14_gram82_checked box11156_14_gram83_checked

private def box11156_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram80_right.bind (run row11156Orientation.signs 8 0x32b77263b3423240b4a5326454634031))).map Grid.toRows)
private def box11156_14_gram84_run0 : Option (Grid 12) := box11156_14_gram84_run0Rows.map Grid.ofRows
private theorem box11156_14_gram84_run0_eq : (box11156_14_gram80_right.bind (run row11156Orientation.signs 8 0x32b77263b3423240b4a5326454634031)) = box11156_14_gram84_run0 := by decide +kernel

private theorem box11156_14_gram84_run : box11156_14_gram80_right.bind (run row11156Orientation.signs 8 0x32b77263b3423240b4a5326454634031) = box11156_14_gram84_run0 :=
  box11156_14_gram84_run0_eq

def box11156_14_gram84 : Tree 12 := .close 8 0x32b77263b3423240b4a5326454634031
private theorem box11156_14_gram84_checked : box11156_14_gram84.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram80_right = true :=
  Tree.checkToFrom_close_eq box11156_14_gram84_run (by decide +kernel)

def box11156_14_gram80 : Tree 12 := .split 1 0x8493 3 4 (35847500117720) box11156_14_gram81 box11156_14_gram84
private theorem box11156_14_gram80_checked : box11156_14_gram80.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram79_left = true :=
  Tree.checkToFrom_split_eq box11156_14_gram80_run box11156_14_gram80_left_eq box11156_14_gram80_right_eq box11156_14_gram81_checked box11156_14_gram84_checked

private def box11156_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram79_right.bind (run row11156Orientation.signs 32 0x42b7b4a7a7b5b2a575a4a254a79372634263a943a243752121303210a397a3865186a376a7b575a4869472635142713275212130321084965186a7b575a486946194a67472634263213032108496a7b586947563914351427521213084965186b4a5976493645364326484637463546372634263816365438631))).map Grid.toRows)
private def box11156_14_gram85_run0 : Option (Grid 12) := box11156_14_gram85_run0Rows.map Grid.ofRows
private theorem box11156_14_gram85_run0_eq : (box11156_14_gram79_right.bind (run row11156Orientation.signs 32 0x42b7b4a7a7b5b2a575a4a254a79372634263a943a243752121303210a397a3865186a376a7b575a4869472635142713275212130321084965186a7b575a486946194a67472634263213032108496a7b586947563914351427521213084965186b4a5976493645364326484637463546372634263816365438631)) = box11156_14_gram85_run0 := by decide +kernel

private def box11156_14_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram85_run0.bind (run row11156Orientation.signs 29 0x42b7b4a7a7b5b2a575a4a254a79372634263a943a243752121303210a397a3865186a376a7b575a4869472635142713275212130321084965186))).map Grid.toRows)
private def box11156_14_gram85_run32 : Option (Grid 12) := box11156_14_gram85_run32Rows.map Grid.ofRows
private theorem box11156_14_gram85_run32_eq : (box11156_14_gram85_run0.bind (run row11156Orientation.signs 29 0x42b7b4a7a7b5b2a575a4a254a79372634263a943a243752121303210a397a3865186a376a7b575a4869472635142713275212130321084965186)) = box11156_14_gram85_run32 := by decide +kernel

private theorem box11156_14_gram85_run : box11156_14_gram79_right.bind (run row11156Orientation.signs 61 0x42b7b4a7a7b5b2a575a4a254a79372634263a943a243752121303210a397a3865186a376a7b575a4869472635142713275212130321084965186a7b575a486946194a67472634263213032108496a7b586947563914351427521213084965186b4a5976493645364326484637463546372634263816365438631) = box11156_14_gram85_run32 :=
  run_from_eq row11156Orientation.signs 32 29 0x42b7b4a7a7b5b2a575a4a254a79372634263a943a243752121303210a397a3865186a376a7b575a4869472635142713275212130321084965186a7b575a486946194a67472634263213032108496a7b586947563914351427521213084965186b4a5976493645364326484637463546372634263816365438631 box11156_14_gram85_run0_eq (box11156_14_gram85_run32_eq)

def box11156_14_gram85 : Tree 12 := .close 61 0x42b7b4a7a7b5b2a575a4a254a79372634263a943a243752121303210a397a3865186a376a7b575a4869472635142713275212130321084965186a7b575a486946194a67472634263213032108496a7b586947563914351427521213084965186b4a5976493645364326484637463546372634263816365438631
private theorem box11156_14_gram85_checked : box11156_14_gram85.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram79_right = true :=
  Tree.checkToFrom_close_eq box11156_14_gram85_run (by decide +kernel)

def box11156_14_gram79 : Tree 12 := .split 5 0x32107493213093643264 3 6 (122947087540648) box11156_14_gram80 box11156_14_gram85
private theorem box11156_14_gram79_checked : box11156_14_gram79.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram78_left = true :=
  Tree.checkToFrom_split_eq box11156_14_gram79_run box11156_14_gram79_left_eq box11156_14_gram79_right_eq box11156_14_gram80_checked box11156_14_gram85_checked

private def box11156_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram78_right.bind (run row11156Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11156_14_gram86_run0 : Option (Grid 12) := box11156_14_gram86_run0Rows.map Grid.ofRows
private theorem box11156_14_gram86_run0_eq : (box11156_14_gram78_right.bind (run row11156Orientation.signs 3 0x432032644031)) = box11156_14_gram86_run0 := by decide +kernel

private theorem box11156_14_gram86_run : box11156_14_gram78_right.bind (run row11156Orientation.signs 3 0x432032644031) = box11156_14_gram86_run0 :=
  box11156_14_gram86_run0_eq

def box11156_14_gram86 : Tree 12 := .close 3 0x432032644031
private theorem box11156_14_gram86_checked : box11156_14_gram86.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram78_right = true :=
  Tree.checkToFrom_close_eq box11156_14_gram86_run (by decide +kernel)

def box11156_14_gram78 : Tree 12 := .split 0 0x0 3 4 (42916637976730) box11156_14_gram79 box11156_14_gram86
private theorem box11156_14_gram78_checked : box11156_14_gram78.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram77_left = true :=
  Tree.checkToFrom_split_eq box11156_14_gram78_run box11156_14_gram78_left_eq box11156_14_gram78_right_eq box11156_14_gram79_checked box11156_14_gram86_checked

private def box11156_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram77_right.bind (run row11156Orientation.signs 25 0xb376b6858694b3545483b67384536543b8a2b342823121305386b4a54365869453643264a254825484635463426381636543))).map Grid.toRows)
private def box11156_14_gram87_run0 : Option (Grid 12) := box11156_14_gram87_run0Rows.map Grid.ofRows
private theorem box11156_14_gram87_run0_eq : (box11156_14_gram77_right.bind (run row11156Orientation.signs 25 0xb376b6858694b3545483b67384536543b8a2b342823121305386b4a54365869453643264a254825484635463426381636543)) = box11156_14_gram87_run0 := by decide +kernel

private theorem box11156_14_gram87_run : box11156_14_gram77_right.bind (run row11156Orientation.signs 25 0xb376b6858694b3545483b67384536543b8a2b342823121305386b4a54365869453643264a254825484635463426381636543) = box11156_14_gram87_run0 :=
  box11156_14_gram87_run0_eq

def box11156_14_gram87 : Tree 12 := .close 25 0xb376b6858694b3545483b67384536543b8a2b342823121305386b4a54365869453643264a254825484635463426381636543
private theorem box11156_14_gram87_checked : box11156_14_gram87.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram77_right = true :=
  Tree.checkToFrom_close_eq box11156_14_gram87_run (by decide +kernel)

def box11156_14_gram77 : Tree 12 := .split 6 0x321021303210213063943264 3 6 (133750678125854) box11156_14_gram78 box11156_14_gram87
private theorem box11156_14_gram77_checked : box11156_14_gram77.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram76_left = true :=
  Tree.checkToFrom_split_eq box11156_14_gram77_run box11156_14_gram77_left_eq box11156_14_gram77_right_eq box11156_14_gram78_checked box11156_14_gram87_checked

private def box11156_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram76_right.bind (run row11156Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11156_14_gram88_run0 : Option (Grid 12) := box11156_14_gram88_run0Rows.map Grid.ofRows
private theorem box11156_14_gram88_run0_eq : (box11156_14_gram76_right.bind (run row11156Orientation.signs 3 0x432032644031)) = box11156_14_gram88_run0 := by decide +kernel

private theorem box11156_14_gram88_run : box11156_14_gram76_right.bind (run row11156Orientation.signs 3 0x432032644031) = box11156_14_gram88_run0 :=
  box11156_14_gram88_run0_eq

def box11156_14_gram88 : Tree 12 := .close 3 0x432032644031
private theorem box11156_14_gram88_checked : box11156_14_gram88.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram76_right = true :=
  Tree.checkToFrom_close_eq box11156_14_gram88_run (by decide +kernel)

def box11156_14_gram76 : Tree 12 := .split 3 0x436565434365 3 4 (57054913694751) box11156_14_gram77 box11156_14_gram88
theorem box11156_14_gram76_checked : box11156_14_gram76.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box11156_14_gram76_run box11156_14_gram76_left_eq box11156_14_gram76_right_eq box11156_14_gram77_checked box11156_14_gram88_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
