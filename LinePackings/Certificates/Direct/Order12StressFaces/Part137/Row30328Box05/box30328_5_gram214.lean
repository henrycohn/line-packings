module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.Bounds

/-! # Gram checks for row 30328 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_5_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram213_left.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_5_gram214_run0 : Option (Grid 12) := box30328_5_gram214_run0Rows.map Grid.ofRows
private theorem box30328_5_gram214_run0_eq : (box30328_5_gram213_left.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_5_gram214_run0 := by decide +kernel

private theorem box30328_5_gram214_run : box30328_5_gram213_left.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_5_gram214_run0 :=
  box30328_5_gram214_run0_eq

private def box30328_5_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram214_run0 0 0 0 5 (134169114948800) false).map Grid.toRows)
private def box30328_5_gram214_left : Option (Grid 12) := box30328_5_gram214_leftRows.map Grid.ofRows
private theorem box30328_5_gram214_left_eq : splitChild? row30328Orientation.signs box30328_5_gram214_run0 0 0 0 5 (134169114948800) false = box30328_5_gram214_left := by decide +kernel

private def box30328_5_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram214_run0 0 0 0 5 (134169114948800) true).map Grid.toRows)
private def box30328_5_gram214_right : Option (Grid 12) := box30328_5_gram214_rightRows.map Grid.ofRows
private theorem box30328_5_gram214_right_eq : splitChild? row30328Orientation.signs box30328_5_gram214_run0 0 0 0 5 (134169114948800) true = box30328_5_gram214_right := by decide +kernel

private def box30328_5_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram214_left.bind (run row30328Orientation.signs 3 0x3120b0522150))).map Grid.toRows)
private def box30328_5_gram215_run0 : Option (Grid 12) := box30328_5_gram215_run0Rows.map Grid.ofRows
private theorem box30328_5_gram215_run0_eq : (box30328_5_gram214_left.bind (run row30328Orientation.signs 3 0x3120b0522150)) = box30328_5_gram215_run0 := by decide +kernel

private theorem box30328_5_gram215_run : box30328_5_gram214_left.bind (run row30328Orientation.signs 3 0x3120b0522150) = box30328_5_gram215_run0 :=
  box30328_5_gram215_run0_eq

private def box30328_5_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram215_run0 0 0 0 7 (134169114948800) false).map Grid.toRows)
private def box30328_5_gram215_left : Option (Grid 12) := box30328_5_gram215_leftRows.map Grid.ofRows
private theorem box30328_5_gram215_left_eq : splitChild? row30328Orientation.signs box30328_5_gram215_run0 0 0 0 7 (134169114948800) false = box30328_5_gram215_left := by decide +kernel

private def box30328_5_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram215_run0 0 0 0 7 (134169114948800) true).map Grid.toRows)
private def box30328_5_gram215_right : Option (Grid 12) := box30328_5_gram215_rightRows.map Grid.ofRows
private theorem box30328_5_gram215_right_eq : splitChild? row30328Orientation.signs box30328_5_gram215_run0 0 0 0 7 (134169114948800) true = box30328_5_gram215_right := by decide +kernel

private theorem box30328_5_gram216_run : box30328_5_gram215_left.bind (run row30328Orientation.signs 0 0x0) = box30328_5_gram215_left :=
  run_from_zero row30328Orientation.signs 0 box30328_5_gram215_left

private def box30328_5_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram215_left 0 0 5 7 (-182148929108199) false).map Grid.toRows)
private def box30328_5_gram216_left : Option (Grid 12) := box30328_5_gram216_leftRows.map Grid.ofRows
private theorem box30328_5_gram216_left_eq : splitChild? row30328Orientation.signs box30328_5_gram215_left 0 0 5 7 (-182148929108199) false = box30328_5_gram216_left := by decide +kernel

private def box30328_5_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram215_left 0 0 5 7 (-182148929108199) true).map Grid.toRows)
private def box30328_5_gram216_right : Option (Grid 12) := box30328_5_gram216_rightRows.map Grid.ofRows
private theorem box30328_5_gram216_right_eq : splitChild? row30328Orientation.signs box30328_5_gram215_left 0 0 5 7 (-182148929108199) true = box30328_5_gram216_right := by decide +kernel

private def box30328_5_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram216_left.bind (run row30328Orientation.signs 32 0x6073605263b865838653637265b032a063b853b772b565a2a372a072a6b032a0b3708650b25072b5b07365a2a372b0526052a051a6b0a1b0b3a032a0b210b073b3a26572a372b0526052a05132a072b5a1b5b2a5ba756572a372a07232707250))).map Grid.toRows)
private def box30328_5_gram217_run0 : Option (Grid 12) := box30328_5_gram217_run0Rows.map Grid.ofRows
private theorem box30328_5_gram217_run0_eq : (box30328_5_gram216_left.bind (run row30328Orientation.signs 32 0x6073605263b865838653637265b032a063b853b772b565a2a372a072a6b032a0b3708650b25072b5b07365a2a372b0526052a051a6b0a1b0b3a032a0b210b073b3a26572a372b0526052a05132a072b5a1b5b2a5ba756572a372a07232707250)) = box30328_5_gram217_run0 := by decide +kernel

private def box30328_5_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram217_run0.bind (run row30328Orientation.signs 16 0x6073605263b865838653637265b032a063b853b772b565a2a372a072a6b032a0))).map Grid.toRows)
private def box30328_5_gram217_run32 : Option (Grid 12) := box30328_5_gram217_run32Rows.map Grid.ofRows
private theorem box30328_5_gram217_run32_eq : (box30328_5_gram217_run0.bind (run row30328Orientation.signs 16 0x6073605263b865838653637265b032a063b853b772b565a2a372a072a6b032a0)) = box30328_5_gram217_run32 := by decide +kernel

private theorem box30328_5_gram217_run : box30328_5_gram216_left.bind (run row30328Orientation.signs 48 0x6073605263b865838653637265b032a063b853b772b565a2a372a072a6b032a0b3708650b25072b5b07365a2a372b0526052a051a6b0a1b0b3a032a0b210b073b3a26572a372b0526052a05132a072b5a1b5b2a5ba756572a372a07232707250) = box30328_5_gram217_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x6073605263b865838653637265b032a063b853b772b565a2a372a072a6b032a0b3708650b25072b5b07365a2a372b0526052a051a6b0a1b0b3a032a0b210b073b3a26572a372b0526052a05132a072b5a1b5b2a5ba756572a372a07232707250 box30328_5_gram217_run0_eq (box30328_5_gram217_run32_eq)

def box30328_5_gram217 : Tree 12 := .close 48 0x6073605263b865838653637265b032a063b853b772b565a2a372a072a6b032a0b3708650b25072b5b07365a2a372b0526052a051a6b0a1b0b3a032a0b210b073b3a26572a372b0526052a05132a072b5a1b5b2a5ba756572a372a07232707250
private theorem box30328_5_gram217_checked : box30328_5_gram217.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram216_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram217_run (by decide +kernel)

private def box30328_5_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram216_right.bind (run row30328Orientation.signs 32 0x31b780738753657260727130531053b731b772b571a5b073a1b071b0b3a0b250b073a372a072a051a1b0b3a0321031b772b571a5b073b052a051a1b071b0b3a0b21071a5b073a372a072b052a051a1b0b3a03270b21072b5b073a372a072b052a051a1b0b3a03270b21072b5a0b5b073b052b3a0b210b073a072b052b3a072a0b210b073a372a072b3a072a03270b073a372a072b3a072a0b073b3a2a372a072b052a051327072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_5_gram218_run0 : Option (Grid 12) := box30328_5_gram218_run0Rows.map Grid.ofRows
private theorem box30328_5_gram218_run0_eq : (box30328_5_gram216_right.bind (run row30328Orientation.signs 32 0x31b780738753657260727130531053b731b772b571a5b073a1b071b0b3a0b250b073a372a072a051a1b0b3a0321031b772b571a5b073b052a051a1b071b0b3a0b21071a5b073a372a072b052a051a1b0b3a03270b21072b5b073a372a072b052a051a1b0b3a03270b21072b5a0b5b073b052b3a0b210b073a072b052b3a072a0b210b073a372a072b3a072a03270b073a372a072b3a072a0b073b3a2a372a072b052a051327072b5a1b5b2a5ba75)) = box30328_5_gram218_run0 := by decide +kernel

private def box30328_5_gram218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram218_run0.bind (run row30328Orientation.signs 32 0x31b780738753657260727130531053b731b772b571a5b073a1b071b0b3a0b250b073a372a072a051a1b0b3a0321031b772b571a5b073b052a051a1b071b0b3a0b21071a5b073a372a072b052a051a1b0b3a03270b21072b5b073a372a072b052a051a1b0b3a03270b21072b5a0b5))).map Grid.toRows)
private def box30328_5_gram218_run32 : Option (Grid 12) := box30328_5_gram218_run32Rows.map Grid.ofRows
private theorem box30328_5_gram218_run32_eq : (box30328_5_gram218_run0.bind (run row30328Orientation.signs 32 0x31b780738753657260727130531053b731b772b571a5b073a1b071b0b3a0b250b073a372a072a051a1b0b3a0321031b772b571a5b073b052a051a1b071b0b3a0b21071a5b073a372a072b052a051a1b0b3a03270b21072b5b073a372a072b052a051a1b0b3a03270b21072b5a0b5)) = box30328_5_gram218_run32 := by decide +kernel

private def box30328_5_gram218_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram218_run32.bind (run row30328Orientation.signs 23 0x31b780738753657260727130531053b731b772b571a5b073a1b071b0b3a0b250b073a372a072a051a1b0b3a03210))).map Grid.toRows)
private def box30328_5_gram218_run64 : Option (Grid 12) := box30328_5_gram218_run64Rows.map Grid.ofRows
private theorem box30328_5_gram218_run64_eq : (box30328_5_gram218_run32.bind (run row30328Orientation.signs 23 0x31b780738753657260727130531053b731b772b571a5b073a1b071b0b3a0b250b073a372a072a051a1b0b3a03210)) = box30328_5_gram218_run64 := by decide +kernel

private theorem box30328_5_gram218_run : box30328_5_gram216_right.bind (run row30328Orientation.signs 87 0x31b780738753657260727130531053b731b772b571a5b073a1b071b0b3a0b250b073a372a072a051a1b0b3a0321031b772b571a5b073b052a051a1b071b0b3a0b21071a5b073a372a072b052a051a1b0b3a03270b21072b5b073a372a072b052a051a1b0b3a03270b21072b5a0b5b073b052b3a0b210b073a072b052b3a072a0b210b073a372a072b3a072a03270b073a372a072b3a072a0b073b3a2a372a072b052a051327072b5a1b5b2a5ba75) = box30328_5_gram218_run64 :=
  run_from_eq row30328Orientation.signs 32 55 0x31b780738753657260727130531053b731b772b571a5b073a1b071b0b3a0b250b073a372a072a051a1b0b3a0321031b772b571a5b073b052a051a1b071b0b3a0b21071a5b073a372a072b052a051a1b0b3a03270b21072b5b073a372a072b052a051a1b0b3a03270b21072b5a0b5b073b052b3a0b210b073a072b052b3a072a0b210b073a372a072b3a072a03270b073a372a072b3a072a0b073b3a2a372a072b052a051327072b5a1b5b2a5ba75 box30328_5_gram218_run0_eq (run_from_eq row30328Orientation.signs 32 23 0x31b780738753657260727130531053b731b772b571a5b073a1b071b0b3a0b250b073a372a072a051a1b0b3a0321031b772b571a5b073b052a051a1b071b0b3a0b21071a5b073a372a072b052a051a1b0b3a03270b21072b5b073a372a072b052a051a1b0b3a03270b21072b5a0b5 box30328_5_gram218_run32_eq (box30328_5_gram218_run64_eq))

private def box30328_5_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram218_run64 0 0 0 5 (122381268963715) false).map Grid.toRows)
private def box30328_5_gram218_left : Option (Grid 12) := box30328_5_gram218_leftRows.map Grid.ofRows
private theorem box30328_5_gram218_left_eq : splitChild? row30328Orientation.signs box30328_5_gram218_run64 0 0 0 5 (122381268963715) false = box30328_5_gram218_left := by decide +kernel

private def box30328_5_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram218_run64 0 0 0 5 (122381268963715) true).map Grid.toRows)
private def box30328_5_gram218_right : Option (Grid 12) := box30328_5_gram218_rightRows.map Grid.ofRows
private theorem box30328_5_gram218_right_eq : splitChild? row30328Orientation.signs box30328_5_gram218_run64 0 0 0 5 (122381268963715) true = box30328_5_gram218_right := by decide +kernel

private def box30328_5_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram218_left.bind (run row30328Orientation.signs 15 0x658385636372653286505320321063b872b5805365b08650b25031502150))).map Grid.toRows)
private def box30328_5_gram219_run0 : Option (Grid 12) := box30328_5_gram219_run0Rows.map Grid.ofRows
private theorem box30328_5_gram219_run0_eq : (box30328_5_gram218_left.bind (run row30328Orientation.signs 15 0x658385636372653286505320321063b872b5805365b08650b25031502150)) = box30328_5_gram219_run0 := by decide +kernel

private theorem box30328_5_gram219_run : box30328_5_gram218_left.bind (run row30328Orientation.signs 15 0x658385636372653286505320321063b872b5805365b08650b25031502150) = box30328_5_gram219_run0 :=
  box30328_5_gram219_run0_eq

def box30328_5_gram219 : Tree 12 := .close 15 0x658385636372653286505320321063b872b5805365b08650b25031502150
private theorem box30328_5_gram219_checked : box30328_5_gram219.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram218_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram219_run (by decide +kernel)

private def box30328_5_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram218_right.bind (run row30328Orientation.signs 25 0x7683867387628732865082b687a38673a853875382538053a37263725320321063b8a8b772b58650b2503150215082305310))).map Grid.toRows)
private def box30328_5_gram220_run0 : Option (Grid 12) := box30328_5_gram220_run0Rows.map Grid.ofRows
private theorem box30328_5_gram220_run0_eq : (box30328_5_gram218_right.bind (run row30328Orientation.signs 25 0x7683867387628732865082b687a38673a853875382538053a37263725320321063b8a8b772b58650b2503150215082305310)) = box30328_5_gram220_run0 := by decide +kernel

private theorem box30328_5_gram220_run : box30328_5_gram218_right.bind (run row30328Orientation.signs 25 0x7683867387628732865082b687a38673a853875382538053a37263725320321063b8a8b772b58650b2503150215082305310) = box30328_5_gram220_run0 :=
  box30328_5_gram220_run0_eq

def box30328_5_gram220 : Tree 12 := .close 25 0x7683867387628732865082b687a38673a853875382538053a37263725320321063b8a8b772b58650b2503150215082305310
private theorem box30328_5_gram220_checked : box30328_5_gram220.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram218_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram220_run (by decide +kernel)

def box30328_5_gram218 : Tree 12 := .split 87 0x31b780738753657260727130531053b731b772b571a5b073a1b071b0b3a0b250b073a372a072a051a1b0b3a0321031b772b571a5b073b052a051a1b071b0b3a0b21071a5b073a372a072b052a051a1b0b3a03270b21072b5b073a372a072b052a051a1b0b3a03270b21072b5a0b5b073b052b3a0b210b073a072b052b3a072a0b210b073a372a072b3a072a03270b073a372a072b3a072a0b073b3a2a372a072b052a051327072b5a1b5b2a5ba75 0 5 (122381268963715) box30328_5_gram219 box30328_5_gram220
private theorem box30328_5_gram218_checked : box30328_5_gram218.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram216_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram218_run box30328_5_gram218_left_eq box30328_5_gram218_right_eq box30328_5_gram219_checked box30328_5_gram220_checked

def box30328_5_gram216 : Tree 12 := .split 0 0x0 5 7 (-182148929108199) box30328_5_gram217 box30328_5_gram218
private theorem box30328_5_gram216_checked : box30328_5_gram216.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram215_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram216_run box30328_5_gram216_left_eq box30328_5_gram216_right_eq box30328_5_gram217_checked box30328_5_gram218_checked

private def box30328_5_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram215_right.bind (run row30328Orientation.signs 32 0x8520821080b6827672b58765b265b073807360737063756287b087307630652063b882b680b6b376b0736073b0526052b3a063708650b21063b8b0736572a372b0526052b3a072a08650b2a7b0a5a07380736572a3726372a0726072327072507230))).map Grid.toRows)
private def box30328_5_gram221_run0 : Option (Grid 12) := box30328_5_gram221_run0Rows.map Grid.ofRows
private theorem box30328_5_gram221_run0_eq : (box30328_5_gram215_right.bind (run row30328Orientation.signs 32 0x8520821080b6827672b58765b265b073807360737063756287b087307630652063b882b680b6b376b0736073b0526052b3a063708650b21063b8b0736572a372b0526052b3a072a08650b2a7b0a5a07380736572a3726372a0726072327072507230)) = box30328_5_gram221_run0 := by decide +kernel

private def box30328_5_gram221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram221_run0.bind (run row30328Orientation.signs 17 0x8520821080b6827672b58765b265b073807360737063756287b087307630652063b8))).map Grid.toRows)
private def box30328_5_gram221_run32 : Option (Grid 12) := box30328_5_gram221_run32Rows.map Grid.ofRows
private theorem box30328_5_gram221_run32_eq : (box30328_5_gram221_run0.bind (run row30328Orientation.signs 17 0x8520821080b6827672b58765b265b073807360737063756287b087307630652063b8)) = box30328_5_gram221_run32 := by decide +kernel

private theorem box30328_5_gram221_run : box30328_5_gram215_right.bind (run row30328Orientation.signs 49 0x8520821080b6827672b58765b265b073807360737063756287b087307630652063b882b680b6b376b0736073b0526052b3a063708650b21063b8b0736572a372b0526052b3a072a08650b2a7b0a5a07380736572a3726372a0726072327072507230) = box30328_5_gram221_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x8520821080b6827672b58765b265b073807360737063756287b087307630652063b882b680b6b376b0736073b0526052b3a063708650b21063b8b0736572a372b0526052b3a072a08650b2a7b0a5a07380736572a3726372a0726072327072507230 box30328_5_gram221_run0_eq (box30328_5_gram221_run32_eq)

def box30328_5_gram221 : Tree 12 := .close 49 0x8520821080b6827672b58765b265b073807360737063756287b087307630652063b882b680b6b376b0736073b0526052b3a063708650b21063b8b0736572a372b0526052b3a072a08650b2a7b0a5a07380736572a3726372a0726072327072507230
private theorem box30328_5_gram221_checked : box30328_5_gram221.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram215_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram221_run (by decide +kernel)

def box30328_5_gram215 : Tree 12 := .split 3 0x3120b0522150 0 7 (134169114948800) box30328_5_gram216 box30328_5_gram221
private theorem box30328_5_gram215_checked : box30328_5_gram215.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram214_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram215_run box30328_5_gram215_left_eq box30328_5_gram215_right_eq box30328_5_gram216_checked box30328_5_gram221_checked

private def box30328_5_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram214_right.bind (run row30328Orientation.signs 2 0x61206052))).map Grid.toRows)
private def box30328_5_gram222_run0 : Option (Grid 12) := box30328_5_gram222_run0Rows.map Grid.ofRows
private theorem box30328_5_gram222_run0_eq : (box30328_5_gram214_right.bind (run row30328Orientation.signs 2 0x61206052)) = box30328_5_gram222_run0 := by decide +kernel

private theorem box30328_5_gram222_run : box30328_5_gram214_right.bind (run row30328Orientation.signs 2 0x61206052) = box30328_5_gram222_run0 :=
  box30328_5_gram222_run0_eq

private def box30328_5_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram222_run0 0 0 0 7 (134169114948800) false).map Grid.toRows)
private def box30328_5_gram222_left : Option (Grid 12) := box30328_5_gram222_leftRows.map Grid.ofRows
private theorem box30328_5_gram222_left_eq : splitChild? row30328Orientation.signs box30328_5_gram222_run0 0 0 0 7 (134169114948800) false = box30328_5_gram222_left := by decide +kernel

private def box30328_5_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram222_run0 0 0 0 7 (134169114948800) true).map Grid.toRows)
private def box30328_5_gram222_right : Option (Grid 12) := box30328_5_gram222_rightRows.map Grid.ofRows
private theorem box30328_5_gram222_right_eq : splitChild? row30328Orientation.signs box30328_5_gram222_run0 0 0 0 7 (134169114948800) true = box30328_5_gram222_right := by decide +kernel

private def box30328_5_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram222_left.bind (run row30328Orientation.signs 3 0xb05232707250))).map Grid.toRows)
private def box30328_5_gram223_run0 : Option (Grid 12) := box30328_5_gram223_run0Rows.map Grid.ofRows
private theorem box30328_5_gram223_run0_eq : (box30328_5_gram222_left.bind (run row30328Orientation.signs 3 0xb05232707250)) = box30328_5_gram223_run0 := by decide +kernel

private theorem box30328_5_gram223_run : box30328_5_gram222_left.bind (run row30328Orientation.signs 3 0xb05232707250) = box30328_5_gram223_run0 :=
  box30328_5_gram223_run0_eq

private def box30328_5_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram223_run0 0 0 5 7 (-182148929108199) false).map Grid.toRows)
private def box30328_5_gram223_left : Option (Grid 12) := box30328_5_gram223_leftRows.map Grid.ofRows
private theorem box30328_5_gram223_left_eq : splitChild? row30328Orientation.signs box30328_5_gram223_run0 0 0 5 7 (-182148929108199) false = box30328_5_gram223_left := by decide +kernel

private def box30328_5_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram223_run0 0 0 5 7 (-182148929108199) true).map Grid.toRows)
private def box30328_5_gram223_right : Option (Grid 12) := box30328_5_gram223_rightRows.map Grid.ofRows
private theorem box30328_5_gram223_right_eq : splitChild? row30328Orientation.signs box30328_5_gram223_run0 0 0 5 7 (-182148929108199) true = box30328_5_gram223_right := by decide +kernel

private def box30328_5_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram223_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_5_gram224_run0 : Option (Grid 12) := box30328_5_gram224_run0Rows.map Grid.ofRows
private theorem box30328_5_gram224_run0_eq : (box30328_5_gram223_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_5_gram224_run0 := by decide +kernel

private theorem box30328_5_gram224_run : box30328_5_gram223_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_5_gram224_run0 :=
  box30328_5_gram224_run0_eq

def box30328_5_gram224 : Tree 12 := .close 1 0x7150
private theorem box30328_5_gram224_checked : box30328_5_gram224.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram223_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram224_run (by decide +kernel)

private def box30328_5_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram223_right.bind (run row30328Orientation.signs 32 0x6052a1b06572a372b2a032a053b772b5a0b571a5b073a372b052a051a1b0b3a0b2a032a0a0b5b073a372b052a051a1b0b3a0b2a032a072b5a0b5a372b052b2a072a032a0a0b5b0a5ba75a372))).map Grid.toRows)
private def box30328_5_gram225_run0 : Option (Grid 12) := box30328_5_gram225_run0Rows.map Grid.ofRows
private theorem box30328_5_gram225_run0_eq : (box30328_5_gram223_right.bind (run row30328Orientation.signs 32 0x6052a1b06572a372b2a032a053b772b5a0b571a5b073a372b052a051a1b0b3a0b2a032a0a0b5b073a372b052a051a1b0b3a0b2a032a072b5a0b5a372b052b2a072a032a0a0b5b0a5ba75a372)) = box30328_5_gram225_run0 := by decide +kernel

private def box30328_5_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram225_run0.bind (run row30328Orientation.signs 6 0x6052a1b06572a372b2a032a0))).map Grid.toRows)
private def box30328_5_gram225_run32 : Option (Grid 12) := box30328_5_gram225_run32Rows.map Grid.ofRows
private theorem box30328_5_gram225_run32_eq : (box30328_5_gram225_run0.bind (run row30328Orientation.signs 6 0x6052a1b06572a372b2a032a0)) = box30328_5_gram225_run32 := by decide +kernel

private theorem box30328_5_gram225_run : box30328_5_gram223_right.bind (run row30328Orientation.signs 38 0x6052a1b06572a372b2a032a053b772b5a0b571a5b073a372b052a051a1b0b3a0b2a032a0a0b5b073a372b052a051a1b0b3a0b2a032a072b5a0b5a372b052b2a072a032a0a0b5b0a5ba75a372) = box30328_5_gram225_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x6052a1b06572a372b2a032a053b772b5a0b571a5b073a372b052a051a1b0b3a0b2a032a0a0b5b073a372b052a051a1b0b3a0b2a032a072b5a0b5a372b052b2a072a032a0a0b5b0a5ba75a372 box30328_5_gram225_run0_eq (box30328_5_gram225_run32_eq)

private def box30328_5_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram225_run32 0 0 0 5 (145956960933885) false).map Grid.toRows)
private def box30328_5_gram225_left : Option (Grid 12) := box30328_5_gram225_leftRows.map Grid.ofRows
private theorem box30328_5_gram225_left_eq : splitChild? row30328Orientation.signs box30328_5_gram225_run32 0 0 0 5 (145956960933885) false = box30328_5_gram225_left := by decide +kernel

private def box30328_5_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram225_run32 0 0 0 5 (145956960933885) true).map Grid.toRows)
private def box30328_5_gram225_right : Option (Grid 12) := box30328_5_gram225_rightRows.map Grid.ofRows
private theorem box30328_5_gram225_right_eq : splitChild? row30328Orientation.signs box30328_5_gram225_run32 0 0 0 5 (145956960933885) true = box30328_5_gram225_right := by decide +kernel

private def box30328_5_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram225_left.bind (run row30328Orientation.signs 32 0x60b880b6867380736372876286a063b882b672b5a853a8b0b2a08650a8b780738753a2538253a672a372605265a032a053106572a372a6b072a032a03170823071303120a0b53172b052a05132a02150))).map Grid.toRows)
private def box30328_5_gram226_run0 : Option (Grid 12) := box30328_5_gram226_run0Rows.map Grid.ofRows
private theorem box30328_5_gram226_run0_eq : (box30328_5_gram225_left.bind (run row30328Orientation.signs 32 0x60b880b6867380736372876286a063b882b672b5a853a8b0b2a08650a8b780738753a2538253a672a372605265a032a053106572a372a6b072a032a03170823071303120a0b53172b052a05132a02150)) = box30328_5_gram226_run0 := by decide +kernel

private def box30328_5_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram226_run0.bind (run row30328Orientation.signs 8 0x60b880b6867380736372876286a063b8))).map Grid.toRows)
private def box30328_5_gram226_run32 : Option (Grid 12) := box30328_5_gram226_run32Rows.map Grid.ofRows
private theorem box30328_5_gram226_run32_eq : (box30328_5_gram226_run0.bind (run row30328Orientation.signs 8 0x60b880b6867380736372876286a063b8)) = box30328_5_gram226_run32 := by decide +kernel

private theorem box30328_5_gram226_run : box30328_5_gram225_left.bind (run row30328Orientation.signs 40 0x60b880b6867380736372876286a063b882b672b5a853a8b0b2a08650a8b780738753a2538253a672a372605265a032a053106572a372a6b072a032a03170823071303120a0b53172b052a05132a02150) = box30328_5_gram226_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x60b880b6867380736372876286a063b882b672b5a853a8b0b2a08650a8b780738753a2538253a672a372605265a032a053106572a372a6b072a032a03170823071303120a0b53172b052a05132a02150 box30328_5_gram226_run0_eq (box30328_5_gram226_run32_eq)

def box30328_5_gram226 : Tree 12 := .close 40 0x60b880b6867380736372876286a063b882b672b5a853a8b0b2a08650a8b780738753a2538253a672a372605265a032a053106572a372a6b072a032a03170823071303120a0b53172b052a05132a02150
private theorem box30328_5_gram226_checked : box30328_5_gram226.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram225_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram226_run (by decide +kernel)

private def box30328_5_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram225_right.bind (run row30328Orientation.signs 32 0x60b880b660856583867380738762653287b086a032a0a83063b882b672b5a0b5b0a586738073a8538753a2538253a672a3726372b05280526052a051a1b0b2a032a063b853b782b672b5a0b5b0a5a25382536572a372b05265a0b3a0b2a032a0865053b772b5a0b580738753a2536572a372b052605286b1a051a6b0a1b065a0b3a0b2a032a053b772b5a0b5b0a5a253a372b0526052a051a6b0a1b0b3a0b2a032a0823065205310a0b5b0a580738753a6726572a37261723172b0526052a05132a0725021506520))).map Grid.toRows)
private def box30328_5_gram227_run0 : Option (Grid 12) := box30328_5_gram227_run0Rows.map Grid.ofRows
private theorem box30328_5_gram227_run0_eq : (box30328_5_gram225_right.bind (run row30328Orientation.signs 32 0x60b880b660856583867380738762653287b086a032a0a83063b882b672b5a0b5b0a586738073a8538753a2538253a672a3726372b05280526052a051a1b0b2a032a063b853b782b672b5a0b5b0a5a25382536572a372b05265a0b3a0b2a032a0865053b772b5a0b580738753a2536572a372b052605286b1a051a6b0a1b065a0b3a0b2a032a053b772b5a0b5b0a5a253a372b0526052a051a6b0a1b0b3a0b2a032a0823065205310a0b5b0a580738753a6726572a37261723172b0526052a05132a0725021506520)) = box30328_5_gram227_run0 := by decide +kernel

private def box30328_5_gram227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram227_run0.bind (run row30328Orientation.signs 32 0x60b880b660856583867380738762653287b086a032a0a83063b882b672b5a0b5b0a586738073a8538753a2538253a672a3726372b05280526052a051a1b0b2a032a063b853b782b672b5a0b5b0a5a25382536572a372b05265a0b3a0b2a032a0865053b772b5a0b580738753a2536572a372b052605286b1a051a6b0a1b065a0b3a0b2a032a053b7))).map Grid.toRows)
private def box30328_5_gram227_run32 : Option (Grid 12) := box30328_5_gram227_run32Rows.map Grid.ofRows
private theorem box30328_5_gram227_run32_eq : (box30328_5_gram227_run0.bind (run row30328Orientation.signs 32 0x60b880b660856583867380738762653287b086a032a0a83063b882b672b5a0b5b0a586738073a8538753a2538253a672a3726372b05280526052a051a1b0b2a032a063b853b782b672b5a0b5b0a5a25382536572a372b05265a0b3a0b2a032a0865053b772b5a0b580738753a2536572a372b052605286b1a051a6b0a1b065a0b3a0b2a032a053b7)) = box30328_5_gram227_run32 := by decide +kernel

private def box30328_5_gram227_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram227_run32.bind (run row30328Orientation.signs 32 0x60b880b660856583867380738762653287b086a032a0a83063b882b672b5a0b5b0a586738073a8538753a2538253a672a3726372b05280526052a051a1b0b2a032a063b853b782b6))).map Grid.toRows)
private def box30328_5_gram227_run64 : Option (Grid 12) := box30328_5_gram227_run64Rows.map Grid.ofRows
private theorem box30328_5_gram227_run64_eq : (box30328_5_gram227_run32.bind (run row30328Orientation.signs 32 0x60b880b660856583867380738762653287b086a032a0a83063b882b672b5a0b5b0a586738073a8538753a2538253a672a3726372b05280526052a051a1b0b2a032a063b853b782b6)) = box30328_5_gram227_run64 := by decide +kernel

private def box30328_5_gram227_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram227_run64.bind (run row30328Orientation.signs 4 0x60b880b660856583))).map Grid.toRows)
private def box30328_5_gram227_run96 : Option (Grid 12) := box30328_5_gram227_run96Rows.map Grid.ofRows
private theorem box30328_5_gram227_run96_eq : (box30328_5_gram227_run64.bind (run row30328Orientation.signs 4 0x60b880b660856583)) = box30328_5_gram227_run96 := by decide +kernel

private theorem box30328_5_gram227_run : box30328_5_gram225_right.bind (run row30328Orientation.signs 100 0x60b880b660856583867380738762653287b086a032a0a83063b882b672b5a0b5b0a586738073a8538753a2538253a672a3726372b05280526052a051a1b0b2a032a063b853b782b672b5a0b5b0a5a25382536572a372b05265a0b3a0b2a032a0865053b772b5a0b580738753a2536572a372b052605286b1a051a6b0a1b065a0b3a0b2a032a053b772b5a0b5b0a5a253a372b0526052a051a6b0a1b0b3a0b2a032a0823065205310a0b5b0a580738753a6726572a37261723172b0526052a05132a0725021506520) = box30328_5_gram227_run96 :=
  run_from_eq row30328Orientation.signs 32 68 0x60b880b660856583867380738762653287b086a032a0a83063b882b672b5a0b5b0a586738073a8538753a2538253a672a3726372b05280526052a051a1b0b2a032a063b853b782b672b5a0b5b0a5a25382536572a372b05265a0b3a0b2a032a0865053b772b5a0b580738753a2536572a372b052605286b1a051a6b0a1b065a0b3a0b2a032a053b772b5a0b5b0a5a253a372b0526052a051a6b0a1b0b3a0b2a032a0823065205310a0b5b0a580738753a6726572a37261723172b0526052a05132a0725021506520 box30328_5_gram227_run0_eq (run_from_eq row30328Orientation.signs 32 36 0x60b880b660856583867380738762653287b086a032a0a83063b882b672b5a0b5b0a586738073a8538753a2538253a672a3726372b05280526052a051a1b0b2a032a063b853b782b672b5a0b5b0a5a25382536572a372b05265a0b3a0b2a032a0865053b772b5a0b580738753a2536572a372b052605286b1a051a6b0a1b065a0b3a0b2a032a053b7 box30328_5_gram227_run32_eq (run_from_eq row30328Orientation.signs 32 4 0x60b880b660856583867380738762653287b086a032a0a83063b882b672b5a0b5b0a586738073a8538753a2538253a672a3726372b05280526052a051a1b0b2a032a063b853b782b6 box30328_5_gram227_run64_eq (box30328_5_gram227_run96_eq)))

def box30328_5_gram227 : Tree 12 := .close 100 0x60b880b660856583867380738762653287b086a032a0a83063b882b672b5a0b5b0a586738073a8538753a2538253a672a3726372b05280526052a051a1b0b2a032a063b853b782b672b5a0b5b0a5a25382536572a372b05265a0b3a0b2a032a0865053b772b5a0b580738753a2536572a372b052605286b1a051a6b0a1b065a0b3a0b2a032a053b772b5a0b5b0a5a253a372b0526052a051a6b0a1b0b3a0b2a032a0823065205310a0b5b0a580738753a6726572a37261723172b0526052a05132a0725021506520
private theorem box30328_5_gram227_checked : box30328_5_gram227.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram225_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram227_run (by decide +kernel)

def box30328_5_gram225 : Tree 12 := .split 38 0x6052a1b06572a372b2a032a053b772b5a0b571a5b073a372b052a051a1b0b3a0b2a032a0a0b5b073a372b052a051a1b0b3a0b2a032a072b5a0b5a372b052b2a072a032a0a0b5b0a5ba75a372 0 5 (145956960933885) box30328_5_gram226 box30328_5_gram227
private theorem box30328_5_gram225_checked : box30328_5_gram225.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram223_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram225_run box30328_5_gram225_left_eq box30328_5_gram225_right_eq box30328_5_gram226_checked box30328_5_gram227_checked

def box30328_5_gram223 : Tree 12 := .split 3 0xb05232707250 5 7 (-182148929108199) box30328_5_gram224 box30328_5_gram225
private theorem box30328_5_gram223_checked : box30328_5_gram223.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram222_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram223_run box30328_5_gram223_left_eq box30328_5_gram223_right_eq box30328_5_gram224_checked box30328_5_gram225_checked

private def box30328_5_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram222_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_5_gram228_run0 : Option (Grid 12) := box30328_5_gram228_run0Rows.map Grid.ofRows
private theorem box30328_5_gram228_run0_eq : (box30328_5_gram222_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_5_gram228_run0 := by decide +kernel

private theorem box30328_5_gram228_run : box30328_5_gram222_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_5_gram228_run0 :=
  box30328_5_gram228_run0_eq

def box30328_5_gram228 : Tree 12 := .close 1 0x7150
private theorem box30328_5_gram228_checked : box30328_5_gram228.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram222_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram228_run (by decide +kernel)

def box30328_5_gram222 : Tree 12 := .split 2 0x61206052 0 7 (134169114948800) box30328_5_gram223 box30328_5_gram228
private theorem box30328_5_gram222_checked : box30328_5_gram222.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram214_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram222_run box30328_5_gram222_left_eq box30328_5_gram222_right_eq box30328_5_gram223_checked box30328_5_gram228_checked

def box30328_5_gram214 : Tree 12 := .split 2 0xb2a5ba75 0 5 (134169114948800) box30328_5_gram215 box30328_5_gram222
theorem box30328_5_gram214_checked : box30328_5_gram214.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram213_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram214_run box30328_5_gram214_left_eq box30328_5_gram214_right_eq box30328_5_gram215_checked box30328_5_gram222_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
