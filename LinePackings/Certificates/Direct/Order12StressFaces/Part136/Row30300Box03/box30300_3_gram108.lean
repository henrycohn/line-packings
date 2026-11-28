module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box03.Bounds

/-! # Gram checks for row 30300 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_3_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram78_right.bind (run row30300Orientation.signs 2 0xb465a654))).map Grid.toRows)
private def box30300_3_gram108_run0 : Option (Grid 12) := box30300_3_gram108_run0Rows.map Grid.ofRows
private theorem box30300_3_gram108_run0_eq : (box30300_3_gram78_right.bind (run row30300Orientation.signs 2 0xb465a654)) = box30300_3_gram108_run0 := by decide +kernel

private theorem box30300_3_gram108_run : box30300_3_gram78_right.bind (run row30300Orientation.signs 2 0xb465a654) = box30300_3_gram108_run0 :=
  box30300_3_gram108_run0_eq

private def box30300_3_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram108_run0 0 0 5 6 (108316685038459) false).map Grid.toRows)
private def box30300_3_gram108_left : Option (Grid 12) := box30300_3_gram108_leftRows.map Grid.ofRows
private theorem box30300_3_gram108_left_eq : splitChild? row30300Orientation.signs box30300_3_gram108_run0 0 0 5 6 (108316685038459) false = box30300_3_gram108_left := by decide +kernel

private def box30300_3_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram108_run0 0 0 5 6 (108316685038459) true).map Grid.toRows)
private def box30300_3_gram108_right : Option (Grid 12) := box30300_3_gram108_rightRows.map Grid.ofRows
private theorem box30300_3_gram108_right_eq : splitChild? row30300Orientation.signs box30300_3_gram108_run0 0 0 5 6 (108316685038459) true = box30300_3_gram108_right := by decide +kernel

private def box30300_3_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram108_left.bind (run row30300Orientation.signs 7 0xa6b1b2988265b194856491545486))).map Grid.toRows)
private def box30300_3_gram109_run0 : Option (Grid 12) := box30300_3_gram109_run0Rows.map Grid.ofRows
private theorem box30300_3_gram109_run0_eq : (box30300_3_gram108_left.bind (run row30300Orientation.signs 7 0xa6b1b2988265b194856491545486)) = box30300_3_gram109_run0 := by decide +kernel

private theorem box30300_3_gram109_run : box30300_3_gram108_left.bind (run row30300Orientation.signs 7 0xa6b1b2988265b194856491545486) = box30300_3_gram109_run0 :=
  box30300_3_gram109_run0_eq

private def box30300_3_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram109_run0 0 0 5 6 (93068615058156) false).map Grid.toRows)
private def box30300_3_gram109_left : Option (Grid 12) := box30300_3_gram109_leftRows.map Grid.ofRows
private theorem box30300_3_gram109_left_eq : splitChild? row30300Orientation.signs box30300_3_gram109_run0 0 0 5 6 (93068615058156) false = box30300_3_gram109_left := by decide +kernel

private def box30300_3_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram109_run0 0 0 5 6 (93068615058156) true).map Grid.toRows)
private def box30300_3_gram109_right : Option (Grid 12) := box30300_3_gram109_rightRows.map Grid.ofRows
private theorem box30300_3_gram109_right_eq : splitChild? row30300Orientation.signs box30300_3_gram109_run0 0 0 5 6 (93068615058156) true = box30300_3_gram109_right := by decide +kernel

private def box30300_3_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram109_left.bind (run row30300Orientation.signs 1 0x93b8))).map Grid.toRows)
private def box30300_3_gram110_run0 : Option (Grid 12) := box30300_3_gram110_run0Rows.map Grid.ofRows
private theorem box30300_3_gram110_run0_eq : (box30300_3_gram109_left.bind (run row30300Orientation.signs 1 0x93b8)) = box30300_3_gram110_run0 := by decide +kernel

private theorem box30300_3_gram110_run : box30300_3_gram109_left.bind (run row30300Orientation.signs 1 0x93b8) = box30300_3_gram110_run0 :=
  box30300_3_gram110_run0_eq

private def box30300_3_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram110_run0 0 0 4 5 (122688487045390) false).map Grid.toRows)
private def box30300_3_gram110_left : Option (Grid 12) := box30300_3_gram110_leftRows.map Grid.ofRows
private theorem box30300_3_gram110_left_eq : splitChild? row30300Orientation.signs box30300_3_gram110_run0 0 0 4 5 (122688487045390) false = box30300_3_gram110_left := by decide +kernel

private def box30300_3_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram110_run0 0 0 4 5 (122688487045390) true).map Grid.toRows)
private def box30300_3_gram110_right : Option (Grid 12) := box30300_3_gram110_rightRows.map Grid.ofRows
private theorem box30300_3_gram110_right_eq : splitChild? row30300Orientation.signs box30300_3_gram110_run0 0 0 4 5 (122688487045390) true = box30300_3_gram110_right := by decide +kernel

private def box30300_3_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram110_left.bind (run row30300Orientation.signs 22 0xa6b1ba6175baa195746575a4a9427465a26575a461848154a6b1ba6181957465b594b1942194856496549154))).map Grid.toRows)
private def box30300_3_gram111_run0 : Option (Grid 12) := box30300_3_gram111_run0Rows.map Grid.ofRows
private theorem box30300_3_gram111_run0_eq : (box30300_3_gram110_left.bind (run row30300Orientation.signs 22 0xa6b1ba6175baa195746575a4a9427465a26575a461848154a6b1ba6181957465b594b1942194856496549154)) = box30300_3_gram111_run0 := by decide +kernel

private theorem box30300_3_gram111_run : box30300_3_gram110_left.bind (run row30300Orientation.signs 22 0xa6b1ba6175baa195746575a4a9427465a26575a461848154a6b1ba6181957465b594b1942194856496549154) = box30300_3_gram111_run0 :=
  box30300_3_gram111_run0_eq

private def box30300_3_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram111_run0 0 0 5 6 (85444580068004) false).map Grid.toRows)
private def box30300_3_gram111_left : Option (Grid 12) := box30300_3_gram111_leftRows.map Grid.ofRows
private theorem box30300_3_gram111_left_eq : splitChild? row30300Orientation.signs box30300_3_gram111_run0 0 0 5 6 (85444580068004) false = box30300_3_gram111_left := by decide +kernel

private def box30300_3_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram111_run0 0 0 5 6 (85444580068004) true).map Grid.toRows)
private def box30300_3_gram111_right : Option (Grid 12) := box30300_3_gram111_rightRows.map Grid.ofRows
private theorem box30300_3_gram111_right_eq : splitChild? row30300Orientation.signs box30300_3_gram111_run0 0 0 5 6 (85444580068004) true = box30300_3_gram111_right := by decide +kernel

private def box30300_3_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram111_left.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b3a78195b365216561849864536297329761a36193619251713031203210b59893b7b3a772b6319697b581959685216575a472a421946184986470636052b361a361925142515021312075ba74b963a8b59893b7b3a797b5819596857465216575a4219461849864a6b176a1ba61b361a3619251312075ba63a8b598a1958195719596857465216575a461849864a9548154a942a6b1a361312053a842b6819596857465b265a2658265b165216575a48564))).map Grid.toRows)
private def box30300_3_gram112_run0 : Option (Grid 12) := box30300_3_gram112_run0Rows.map Grid.ofRows
private theorem box30300_3_gram112_run0_eq : (box30300_3_gram111_left.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b3a78195b365216561849864536297329761a36193619251713031203210b59893b7b3a772b6319697b581959685216575a472a421946184986470636052b361a361925142515021312075ba74b963a8b59893b7b3a797b5819596857465216575a4219461849864a6b176a1ba61b361a3619251312075ba63a8b598a1958195719596857465216575a461849864a9548154a942a6b1a361312053a842b6819596857465b265a2658265b165216575a48564)) = box30300_3_gram112_run0 := by decide +kernel

private def box30300_3_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram112_run0.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b3a78195b365216561849864536297329761a36193619251713031203210b59893b7b3a772b6319697b581959685216575a472a421946184986470636052b361a361925142515021312075ba74b963a8b59893b7b3a797b5819596857465216575a4219461849864a6b176a1ba61b361a361))).map Grid.toRows)
private def box30300_3_gram112_run32 : Option (Grid 12) := box30300_3_gram112_run32Rows.map Grid.ofRows
private theorem box30300_3_gram112_run32_eq : (box30300_3_gram112_run0.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b3a78195b365216561849864536297329761a36193619251713031203210b59893b7b3a772b6319697b581959685216575a472a421946184986470636052b361a361925142515021312075ba74b963a8b59893b7b3a797b5819596857465216575a4219461849864a6b176a1ba61b361a361)) = box30300_3_gram112_run32 := by decide +kernel

private def box30300_3_gram112_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram112_run32.bind (run row30300Orientation.signs 31 0x9321213031203298319893b7b3a78195b365216561849864536297329761a36193619251713031203210b59893b7b3a772b6319697b581959685216575a4))).map Grid.toRows)
private def box30300_3_gram112_run64 : Option (Grid 12) := box30300_3_gram112_run64Rows.map Grid.ofRows
private theorem box30300_3_gram112_run64_eq : (box30300_3_gram112_run32.bind (run row30300Orientation.signs 31 0x9321213031203298319893b7b3a78195b365216561849864536297329761a36193619251713031203210b59893b7b3a772b6319697b581959685216575a4)) = box30300_3_gram112_run64 := by decide +kernel

private theorem box30300_3_gram112_run : box30300_3_gram111_left.bind (run row30300Orientation.signs 95 0x9321213031203298319893b7b3a78195b365216561849864536297329761a36193619251713031203210b59893b7b3a772b6319697b581959685216575a472a421946184986470636052b361a361925142515021312075ba74b963a8b59893b7b3a797b5819596857465216575a4219461849864a6b176a1ba61b361a3619251312075ba63a8b598a1958195719596857465216575a461849864a9548154a942a6b1a361312053a842b6819596857465b265a2658265b165216575a48564) = box30300_3_gram112_run64 :=
  run_from_eq row30300Orientation.signs 32 63 0x9321213031203298319893b7b3a78195b365216561849864536297329761a36193619251713031203210b59893b7b3a772b6319697b581959685216575a472a421946184986470636052b361a361925142515021312075ba74b963a8b59893b7b3a797b5819596857465216575a4219461849864a6b176a1ba61b361a3619251312075ba63a8b598a1958195719596857465216575a461849864a9548154a942a6b1a361312053a842b6819596857465b265a2658265b165216575a48564 box30300_3_gram112_run0_eq (run_from_eq row30300Orientation.signs 32 31 0x9321213031203298319893b7b3a78195b365216561849864536297329761a36193619251713031203210b59893b7b3a772b6319697b581959685216575a472a421946184986470636052b361a361925142515021312075ba74b963a8b59893b7b3a797b5819596857465216575a4219461849864a6b176a1ba61b361a361 box30300_3_gram112_run32_eq (box30300_3_gram112_run64_eq))

def box30300_3_gram112 : Tree 12 := .close 95 0x9321213031203298319893b7b3a78195b365216561849864536297329761a36193619251713031203210b59893b7b3a772b6319697b581959685216575a472a421946184986470636052b361a361925142515021312075ba74b963a8b59893b7b3a797b5819596857465216575a4219461849864a6b176a1ba61b361a3619251312075ba63a8b598a1958195719596857465216575a461849864a9548154a942a6b1a361312053a842b6819596857465b265a2658265b165216575a48564
private theorem box30300_3_gram112_checked : box30300_3_gram112.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram111_left = true :=
  Tree.checkToFrom_close_eq box30300_3_gram112_run (by decide +kernel)

private def box30300_3_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram111_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a731969842b361a36142519760312063a893b7709697b5a19596859285216575a46184a954985481547063605290425042a9b1a6b176a1b361a361936142519051405150213120b5988195719574658265b1652165619498648564a6549654))).map Grid.toRows)
private def box30300_3_gram113_run0 : Option (Grid 12) := box30300_3_gram113_run0Rows.map Grid.ofRows
private theorem box30300_3_gram113_run0_eq : (box30300_3_gram111_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a731969842b361a36142519760312063a893b7709697b5a19596859285216575a46184a954985481547063605290425042a9b1a6b176a1b361a361936142519051405150213120b5988195719574658265b1652165619498648564a6549654)) = box30300_3_gram113_run0 := by decide +kernel

private def box30300_3_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram113_run0.bind (run row30300Orientation.signs 20 0x32103298319893b7b3a731969842b361a36142519760312063a893b7709697b5a195968592852165))).map Grid.toRows)
private def box30300_3_gram113_run32 : Option (Grid 12) := box30300_3_gram113_run32Rows.map Grid.ofRows
private theorem box30300_3_gram113_run32_eq : (box30300_3_gram113_run0.bind (run row30300Orientation.signs 20 0x32103298319893b7b3a731969842b361a36142519760312063a893b7709697b5a195968592852165)) = box30300_3_gram113_run32 := by decide +kernel

private theorem box30300_3_gram113_run : box30300_3_gram111_right.bind (run row30300Orientation.signs 52 0x32103298319893b7b3a731969842b361a36142519760312063a893b7709697b5a19596859285216575a46184a954985481547063605290425042a9b1a6b176a1b361a361936142519051405150213120b5988195719574658265b1652165619498648564a6549654) = box30300_3_gram113_run32 :=
  run_from_eq row30300Orientation.signs 32 20 0x32103298319893b7b3a731969842b361a36142519760312063a893b7709697b5a19596859285216575a46184a954985481547063605290425042a9b1a6b176a1b361a361936142519051405150213120b5988195719574658265b1652165619498648564a6549654 box30300_3_gram113_run0_eq (box30300_3_gram113_run32_eq)

def box30300_3_gram113 : Tree 12 := .close 52 0x32103298319893b7b3a731969842b361a36142519760312063a893b7709697b5a19596859285216575a46184a954985481547063605290425042a9b1a6b176a1b361a361936142519051405150213120b5988195719574658265b1652165619498648564a6549654
private theorem box30300_3_gram113_checked : box30300_3_gram113.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram111_right = true :=
  Tree.checkToFrom_close_eq box30300_3_gram113_run (by decide +kernel)

def box30300_3_gram111 : Tree 12 := .split 22 0xa6b1ba6175baa195746575a4a9427465a26575a461848154a6b1ba6181957465b594b1942194856496549154 5 6 (85444580068004) box30300_3_gram112 box30300_3_gram113
private theorem box30300_3_gram111_checked : box30300_3_gram111.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram110_left = true :=
  Tree.checkToFrom_split_eq box30300_3_gram111_run box30300_3_gram111_left_eq box30300_3_gram111_right_eq box30300_3_gram112_checked box30300_3_gram113_checked

private def box30300_3_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram110_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b37697b576b576a575a49842b36193613140312075ba93b8b598b19881959285428574658265b165216561942194ba6498648564a654965491544051))).map Grid.toRows)
private def box30300_3_gram114_run0 : Option (Grid 12) := box30300_3_gram114_run0Rows.map Grid.ofRows
private theorem box30300_3_gram114_run0_eq : (box30300_3_gram110_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b37697b576b576a575a49842b36193613140312075ba93b8b598b19881959285428574658265b165216561942194ba6498648564a654965491544051)) = box30300_3_gram114_run0 := by decide +kernel

private def box30300_3_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram114_run0.bind (run row30300Orientation.signs 2 0x32103298))).map Grid.toRows)
private def box30300_3_gram114_run32 : Option (Grid 12) := box30300_3_gram114_run32Rows.map Grid.ofRows
private theorem box30300_3_gram114_run32_eq : (box30300_3_gram114_run0.bind (run row30300Orientation.signs 2 0x32103298)) = box30300_3_gram114_run32 := by decide +kernel

private theorem box30300_3_gram114_run : box30300_3_gram110_right.bind (run row30300Orientation.signs 34 0x32103298319893b7b37697b576b576a575a49842b36193613140312075ba93b8b598b19881959285428574658265b165216561942194ba6498648564a654965491544051) = box30300_3_gram114_run32 :=
  run_from_eq row30300Orientation.signs 32 2 0x32103298319893b7b37697b576b576a575a49842b36193613140312075ba93b8b598b19881959285428574658265b165216561942194ba6498648564a654965491544051 box30300_3_gram114_run0_eq (box30300_3_gram114_run32_eq)

def box30300_3_gram114 : Tree 12 := .close 34 0x32103298319893b7b37697b576b576a575a49842b36193613140312075ba93b8b598b19881959285428574658265b165216561942194ba6498648564a654965491544051
private theorem box30300_3_gram114_checked : box30300_3_gram114.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram110_right = true :=
  Tree.checkToFrom_close_eq box30300_3_gram114_run (by decide +kernel)

def box30300_3_gram110 : Tree 12 := .split 1 0x93b8 4 5 (122688487045390) box30300_3_gram111 box30300_3_gram114
private theorem box30300_3_gram110_checked : box30300_3_gram110.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram109_left = true :=
  Tree.checkToFrom_split_eq box30300_3_gram110_run box30300_3_gram110_left_eq box30300_3_gram110_right_eq box30300_3_gram111_checked box30300_3_gram114_checked

private def box30300_3_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram109_right.bind (run row30300Orientation.signs 32 0x3210329893b731a771963196b37697b576b5a1b576a57195ba859685b385928582657165216575a4b594b194619421946584b864856498549654915453629342326075ba54b993b863a8b598a376ba65b865b46574659864b5648564a65496546052))).map Grid.toRows)
private def box30300_3_gram115_run0 : Option (Grid 12) := box30300_3_gram115_run0Rows.map Grid.ofRows
private theorem box30300_3_gram115_run0_eq : (box30300_3_gram109_right.bind (run row30300Orientation.signs 32 0x3210329893b731a771963196b37697b576b5a1b576a57195ba859685b385928582657165216575a4b594b194619421946584b864856498549654915453629342326075ba54b993b863a8b598a376ba65b865b46574659864b5648564a65496546052)) = box30300_3_gram115_run0 := by decide +kernel

private def box30300_3_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram115_run0.bind (run row30300Orientation.signs 17 0x3210329893b731a771963196b37697b576b5a1b576a57195ba859685b38592858265))).map Grid.toRows)
private def box30300_3_gram115_run32 : Option (Grid 12) := box30300_3_gram115_run32Rows.map Grid.ofRows
private theorem box30300_3_gram115_run32_eq : (box30300_3_gram115_run0.bind (run row30300Orientation.signs 17 0x3210329893b731a771963196b37697b576b5a1b576a57195ba859685b38592858265)) = box30300_3_gram115_run32 := by decide +kernel

private theorem box30300_3_gram115_run : box30300_3_gram109_right.bind (run row30300Orientation.signs 49 0x3210329893b731a771963196b37697b576b5a1b576a57195ba859685b385928582657165216575a4b594b194619421946584b864856498549654915453629342326075ba54b993b863a8b598a376ba65b865b46574659864b5648564a65496546052) = box30300_3_gram115_run32 :=
  run_from_eq row30300Orientation.signs 32 17 0x3210329893b731a771963196b37697b576b5a1b576a57195ba859685b385928582657165216575a4b594b194619421946584b864856498549654915453629342326075ba54b993b863a8b598a376ba65b865b46574659864b5648564a65496546052 box30300_3_gram115_run0_eq (box30300_3_gram115_run32_eq)

def box30300_3_gram115 : Tree 12 := .close 49 0x3210329893b731a771963196b37697b576b5a1b576a57195ba859685b385928582657165216575a4b594b194619421946584b864856498549654915453629342326075ba54b993b863a8b598a376ba65b865b46574659864b5648564a65496546052
private theorem box30300_3_gram115_checked : box30300_3_gram115.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram109_right = true :=
  Tree.checkToFrom_close_eq box30300_3_gram115_run (by decide +kernel)

def box30300_3_gram109 : Tree 12 := .split 7 0xa6b1b2988265b194856491545486 5 6 (93068615058156) box30300_3_gram110 box30300_3_gram115
private theorem box30300_3_gram109_checked : box30300_3_gram109.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram108_left = true :=
  Tree.checkToFrom_split_eq box30300_3_gram109_run box30300_3_gram109_left_eq box30300_3_gram109_right_eq box30300_3_gram110_checked box30300_3_gram115_checked

private def box30300_3_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram108_right.bind (run row30300Orientation.signs 1 0x6054))).map Grid.toRows)
private def box30300_3_gram116_run0 : Option (Grid 12) := box30300_3_gram116_run0Rows.map Grid.ofRows
private theorem box30300_3_gram116_run0_eq : (box30300_3_gram108_right.bind (run row30300Orientation.signs 1 0x6054)) = box30300_3_gram116_run0 := by decide +kernel

private theorem box30300_3_gram116_run : box30300_3_gram108_right.bind (run row30300Orientation.signs 1 0x6054) = box30300_3_gram116_run0 :=
  box30300_3_gram116_run0_eq

def box30300_3_gram116 : Tree 12 := .close 1 0x6054
private theorem box30300_3_gram116_checked : box30300_3_gram116.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram108_right = true :=
  Tree.checkToFrom_close_eq box30300_3_gram116_run (by decide +kernel)

def box30300_3_gram108 : Tree 12 := .split 2 0xb465a654 5 6 (108316685038459) box30300_3_gram109 box30300_3_gram116
theorem box30300_3_gram108_checked : box30300_3_gram108.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram78_right = true :=
  Tree.checkToFrom_split_eq box30300_3_gram108_run box30300_3_gram108_left_eq box30300_3_gram108_right_eq box30300_3_gram109_checked box30300_3_gram116_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
