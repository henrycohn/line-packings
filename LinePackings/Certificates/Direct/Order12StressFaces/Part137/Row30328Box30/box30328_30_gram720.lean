module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

/-! # Gram checks for row 30328 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_30_gram720_run : box30328_30_gram719_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram719_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram719_left

private def box30328_30_gram720_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram719_left 0 0 5 7 (-93275503996543) false).map Grid.toRows)
private def box30328_30_gram720_left : Option (Grid 12) := box30328_30_gram720_leftRows.map Grid.ofRows
private theorem box30328_30_gram720_left_eq : splitChild? row30328Orientation.signs box30328_30_gram719_left 0 0 5 7 (-93275503996543) false = box30328_30_gram720_left := by decide +kernel

private def box30328_30_gram720_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram719_left 0 0 5 7 (-93275503996543) true).map Grid.toRows)
private def box30328_30_gram720_right : Option (Grid 12) := box30328_30_gram720_rightRows.map Grid.ofRows
private theorem box30328_30_gram720_right_eq : splitChild? row30328Orientation.signs box30328_30_gram719_left 0 0 5 7 (-93275503996543) true = box30328_30_gram720_right := by decide +kernel

private def box30328_30_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram720_left.bind (run row30328Orientation.signs 5 0xb2a66052a6b765b7ba75))).map Grid.toRows)
private def box30328_30_gram721_run0 : Option (Grid 12) := box30328_30_gram721_run0Rows.map Grid.ofRows
private theorem box30328_30_gram721_run0_eq : (box30328_30_gram720_left.bind (run row30328Orientation.signs 5 0xb2a66052a6b765b7ba75)) = box30328_30_gram721_run0 := by decide +kernel

private theorem box30328_30_gram721_run : box30328_30_gram720_left.bind (run row30328Orientation.signs 5 0xb2a66052a6b765b7ba75) = box30328_30_gram721_run0 :=
  box30328_30_gram721_run0_eq

private def box30328_30_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram721_run0 0 0 0 5 (187059418728175) false).map Grid.toRows)
private def box30328_30_gram721_left : Option (Grid 12) := box30328_30_gram721_leftRows.map Grid.ofRows
private theorem box30328_30_gram721_left_eq : splitChild? row30328Orientation.signs box30328_30_gram721_run0 0 0 0 5 (187059418728175) false = box30328_30_gram721_left := by decide +kernel

private def box30328_30_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram721_run0 0 0 0 5 (187059418728175) true).map Grid.toRows)
private def box30328_30_gram721_right : Option (Grid 12) := box30328_30_gram721_rightRows.map Grid.ofRows
private theorem box30328_30_gram721_right_eq : splitChild? row30328Orientation.signs box30328_30_gram721_run0 0 0 0 5 (187059418728175) true = box30328_30_gram721_right := by decide +kernel

private def box30328_30_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram721_left.bind (run row30328Orientation.signs 27 0x51707150712070a6a6b572b571a5ba75b2656052a05165707560a160765061506520a1206120a076a6b56052a0516570a15260522150))).map Grid.toRows)
private def box30328_30_gram722_run0 : Option (Grid 12) := box30328_30_gram722_run0Rows.map Grid.ofRows
private theorem box30328_30_gram722_run0_eq : (box30328_30_gram721_left.bind (run row30328Orientation.signs 27 0x51707150712070a6a6b572b571a5ba75b2656052a05165707560a160765061506520a1206120a076a6b56052a0516570a15260522150)) = box30328_30_gram722_run0 := by decide +kernel

private theorem box30328_30_gram722_run : box30328_30_gram721_left.bind (run row30328Orientation.signs 27 0x51707150712070a6a6b572b571a5ba75b2656052a05165707560a160765061506520a1206120a076a6b56052a0516570a15260522150) = box30328_30_gram722_run0 :=
  box30328_30_gram722_run0_eq

def box30328_30_gram722 : Tree 12 := .close 27 0x51707150712070a6a6b572b571a5ba75b2656052a05165707560a160765061506520a1206120a076a6b56052a0516570a15260522150
private theorem box30328_30_gram722_checked : box30328_30_gram722.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram721_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram722_run (by decide +kernel)

private def box30328_30_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram721_right.bind (run row30328Orientation.signs 2 0x61202150))).map Grid.toRows)
private def box30328_30_gram723_run0 : Option (Grid 12) := box30328_30_gram723_run0Rows.map Grid.ofRows
private theorem box30328_30_gram723_run0_eq : (box30328_30_gram721_right.bind (run row30328Orientation.signs 2 0x61202150)) = box30328_30_gram723_run0 := by decide +kernel

private theorem box30328_30_gram723_run : box30328_30_gram721_right.bind (run row30328Orientation.signs 2 0x61202150) = box30328_30_gram723_run0 :=
  box30328_30_gram723_run0_eq

private def box30328_30_gram723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram723_run0 0 0 0 7 (52331092921398) false).map Grid.toRows)
private def box30328_30_gram723_left : Option (Grid 12) := box30328_30_gram723_leftRows.map Grid.ofRows
private theorem box30328_30_gram723_left_eq : splitChild? row30328Orientation.signs box30328_30_gram723_run0 0 0 0 7 (52331092921398) false = box30328_30_gram723_left := by decide +kernel

private def box30328_30_gram723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram723_run0 0 0 0 7 (52331092921398) true).map Grid.toRows)
private def box30328_30_gram723_right : Option (Grid 12) := box30328_30_gram723_rightRows.map Grid.ofRows
private theorem box30328_30_gram723_right_eq : splitChild? row30328Orientation.signs box30328_30_gram723_run0 0 0 0 7 (52331092921398) true = box30328_30_gram723_right := by decide +kernel

private theorem box30328_30_gram724_run : box30328_30_gram723_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram723_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram723_left

private def box30328_30_gram724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram723_left 0 0 5 7 (-111731435710591) false).map Grid.toRows)
private def box30328_30_gram724_left : Option (Grid 12) := box30328_30_gram724_leftRows.map Grid.ofRows
private theorem box30328_30_gram724_left_eq : splitChild? row30328Orientation.signs box30328_30_gram723_left 0 0 5 7 (-111731435710591) false = box30328_30_gram724_left := by decide +kernel

private def box30328_30_gram724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram723_left 0 0 5 7 (-111731435710591) true).map Grid.toRows)
private def box30328_30_gram724_right : Option (Grid 12) := box30328_30_gram724_rightRows.map Grid.ofRows
private theorem box30328_30_gram724_right_eq : splitChild? row30328Orientation.signs box30328_30_gram723_left 0 0 5 7 (-111731435710591) true = box30328_30_gram724_right := by decide +kernel

private def box30328_30_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram724_left.bind (run row30328Orientation.signs 12 0xb1707150712071a5b0a5a072a152725072a6a2b572b5ba75))).map Grid.toRows)
private def box30328_30_gram725_run0 : Option (Grid 12) := box30328_30_gram725_run0Rows.map Grid.ofRows
private theorem box30328_30_gram725_run0_eq : (box30328_30_gram724_left.bind (run row30328Orientation.signs 12 0xb1707150712071a5b0a5a072a152725072a6a2b572b5ba75)) = box30328_30_gram725_run0 := by decide +kernel

private theorem box30328_30_gram725_run : box30328_30_gram724_left.bind (run row30328Orientation.signs 12 0xb1707150712071a5b0a5a072a152725072a6a2b572b5ba75) = box30328_30_gram725_run0 :=
  box30328_30_gram725_run0_eq

def box30328_30_gram725 : Tree 12 := .close 12 0xb1707150712071a5b0a5a072a152725072a6a2b572b5ba75
private theorem box30328_30_gram725_checked : box30328_30_gram725.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram724_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram725_run (by decide +kernel)

private def box30328_30_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram724_right.bind (run row30328Orientation.signs 2 0x50626570))).map Grid.toRows)
private def box30328_30_gram726_run0 : Option (Grid 12) := box30328_30_gram726_run0Rows.map Grid.ofRows
private theorem box30328_30_gram726_run0_eq : (box30328_30_gram724_right.bind (run row30328Orientation.signs 2 0x50626570)) = box30328_30_gram726_run0 := by decide +kernel

private theorem box30328_30_gram726_run : box30328_30_gram724_right.bind (run row30328Orientation.signs 2 0x50626570) = box30328_30_gram726_run0 :=
  box30328_30_gram726_run0_eq

def box30328_30_gram726 : Tree 12 := .close 2 0x50626570
private theorem box30328_30_gram726_checked : box30328_30_gram726.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram724_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram726_run (by decide +kernel)

def box30328_30_gram724 : Tree 12 := .split 0 0x0 5 7 (-111731435710591) box30328_30_gram725 box30328_30_gram726
private theorem box30328_30_gram724_checked : box30328_30_gram724.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram723_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram724_run box30328_30_gram724_left_eq box30328_30_gram724_right_eq box30328_30_gram725_checked box30328_30_gram726_checked

private theorem box30328_30_gram727_run : box30328_30_gram723_right.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram723_right :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram723_right

private def box30328_30_gram727_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram723_right 0 0 5 7 (-111731435710591) false).map Grid.toRows)
private def box30328_30_gram727_left : Option (Grid 12) := box30328_30_gram727_leftRows.map Grid.ofRows
private theorem box30328_30_gram727_left_eq : splitChild? row30328Orientation.signs box30328_30_gram723_right 0 0 5 7 (-111731435710591) false = box30328_30_gram727_left := by decide +kernel

private def box30328_30_gram727_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram723_right 0 0 5 7 (-111731435710591) true).map Grid.toRows)
private def box30328_30_gram727_right : Option (Grid 12) := box30328_30_gram727_rightRows.map Grid.ofRows
private theorem box30328_30_gram727_right_eq : splitChild? row30328Orientation.signs box30328_30_gram723_right 0 0 5 7 (-111731435710591) true = box30328_30_gram727_right := by decide +kernel

private def box30328_30_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram727_left.bind (run row30328Orientation.signs 11 0xb1a571a5a152217071a5a15265b7b3a7a2b572b5ba75))).map Grid.toRows)
private def box30328_30_gram728_run0 : Option (Grid 12) := box30328_30_gram728_run0Rows.map Grid.ofRows
private theorem box30328_30_gram728_run0_eq : (box30328_30_gram727_left.bind (run row30328Orientation.signs 11 0xb1a571a5a152217071a5a15265b7b3a7a2b572b5ba75)) = box30328_30_gram728_run0 := by decide +kernel

private theorem box30328_30_gram728_run : box30328_30_gram727_left.bind (run row30328Orientation.signs 11 0xb1a571a5a152217071a5a15265b7b3a7a2b572b5ba75) = box30328_30_gram728_run0 :=
  box30328_30_gram728_run0_eq

private def box30328_30_gram728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram728_run0 0 0 0 5 (198286779212073) false).map Grid.toRows)
private def box30328_30_gram728_left : Option (Grid 12) := box30328_30_gram728_leftRows.map Grid.ofRows
private theorem box30328_30_gram728_left_eq : splitChild? row30328Orientation.signs box30328_30_gram728_run0 0 0 0 5 (198286779212073) false = box30328_30_gram728_left := by decide +kernel

private def box30328_30_gram728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram728_run0 0 0 0 5 (198286779212073) true).map Grid.toRows)
private def box30328_30_gram728_right : Option (Grid 12) := box30328_30_gram728_rightRows.map Grid.ofRows
private theorem box30328_30_gram728_right_eq : splitChild? row30328Orientation.signs box30328_30_gram728_run0 0 0 0 5 (198286779212073) true = box30328_30_gram728_right := by decide +kernel

private def box30328_30_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram728_left.bind (run row30328Orientation.signs 4 0x2170725071502150))).map Grid.toRows)
private def box30328_30_gram729_run0 : Option (Grid 12) := box30328_30_gram729_run0Rows.map Grid.ofRows
private theorem box30328_30_gram729_run0_eq : (box30328_30_gram728_left.bind (run row30328Orientation.signs 4 0x2170725071502150)) = box30328_30_gram729_run0 := by decide +kernel

private theorem box30328_30_gram729_run : box30328_30_gram728_left.bind (run row30328Orientation.signs 4 0x2170725071502150) = box30328_30_gram729_run0 :=
  box30328_30_gram729_run0_eq

def box30328_30_gram729 : Tree 12 := .close 4 0x2170725071502150
private theorem box30328_30_gram729_checked : box30328_30_gram729.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram728_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram729_run (by decide +kernel)

private def box30328_30_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram728_right.bind (run row30328Orientation.signs 9 0x8765b052a0516520a1756072712072102150))).map Grid.toRows)
private def box30328_30_gram730_run0 : Option (Grid 12) := box30328_30_gram730_run0Rows.map Grid.ofRows
private theorem box30328_30_gram730_run0_eq : (box30328_30_gram728_right.bind (run row30328Orientation.signs 9 0x8765b052a0516520a1756072712072102150)) = box30328_30_gram730_run0 := by decide +kernel

private theorem box30328_30_gram730_run : box30328_30_gram728_right.bind (run row30328Orientation.signs 9 0x8765b052a0516520a1756072712072102150) = box30328_30_gram730_run0 :=
  box30328_30_gram730_run0_eq

private def box30328_30_gram730_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram730_run0 0 0 0 7 (63558453405296) false).map Grid.toRows)
private def box30328_30_gram730_left : Option (Grid 12) := box30328_30_gram730_leftRows.map Grid.ofRows
private theorem box30328_30_gram730_left_eq : splitChild? row30328Orientation.signs box30328_30_gram730_run0 0 0 0 7 (63558453405296) false = box30328_30_gram730_left := by decide +kernel

private def box30328_30_gram730_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram730_run0 0 0 0 7 (63558453405296) true).map Grid.toRows)
private def box30328_30_gram730_right : Option (Grid 12) := box30328_30_gram730_rightRows.map Grid.ofRows
private theorem box30328_30_gram730_right_eq : splitChild? row30328Orientation.signs box30328_30_gram730_run0 0 0 0 7 (63558453405296) true = box30328_30_gram730_right := by decide +kernel

private def box30328_30_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram730_left.bind (run row30328Orientation.signs 32 0x762172a07680217072508730871061a9a1b7728581949184807380a2a87291728172a07260728752a6b071b082a0873098b682b68673807397a280a2a87272a0873063b8a8b782b692a6b3768673807380a2a07260728752b052a05182a072a06370b31063b8a8b7a1b7b2a782b6b3768765867380736572a07260728752b071a05171b082a072a0317063b882b6b376a17586738073b052b071a05171b0b37063703120a8b7b275a175876565726372a0726072b052b271b0713270217071207210))).map Grid.toRows)
private def box30328_30_gram731_run0 : Option (Grid 12) := box30328_30_gram731_run0Rows.map Grid.ofRows
private theorem box30328_30_gram731_run0_eq : (box30328_30_gram730_left.bind (run row30328Orientation.signs 32 0x762172a07680217072508730871061a9a1b7728581949184807380a2a87291728172a07260728752a6b071b082a0873098b682b68673807397a280a2a87272a0873063b8a8b782b692a6b3768673807380a2a07260728752b052a05182a072a06370b31063b8a8b7a1b7b2a782b6b3768765867380736572a07260728752b071a05171b082a072a0317063b882b6b376a17586738073b052b071a05171b0b37063703120a8b7b275a175876565726372a0726072b052b271b0713270217071207210)) = box30328_30_gram731_run0 := by decide +kernel

private def box30328_30_gram731_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram731_run0.bind (run row30328Orientation.signs 32 0x762172a07680217072508730871061a9a1b7728581949184807380a2a87291728172a07260728752a6b071b082a0873098b682b68673807397a280a2a87272a0873063b8a8b782b692a6b3768673807380a2a07260728752b052a05182a072a06370b31063b8a8b7a1b7b2a782b6b3768765867380736572a07260728752b071a051))).map Grid.toRows)
private def box30328_30_gram731_run32 : Option (Grid 12) := box30328_30_gram731_run32Rows.map Grid.ofRows
private theorem box30328_30_gram731_run32_eq : (box30328_30_gram731_run0.bind (run row30328Orientation.signs 32 0x762172a07680217072508730871061a9a1b7728581949184807380a2a87291728172a07260728752a6b071b082a0873098b682b68673807397a280a2a87272a0873063b8a8b782b692a6b3768673807380a2a07260728752b052a05182a072a06370b31063b8a8b7a1b7b2a782b6b3768765867380736572a07260728752b071a051)) = box30328_30_gram731_run32 := by decide +kernel

private def box30328_30_gram731_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram731_run32.bind (run row30328Orientation.signs 32 0x762172a07680217072508730871061a9a1b7728581949184807380a2a87291728172a07260728752a6b071b082a0873098b682b68673807397a280a2a87272a08730))).map Grid.toRows)
private def box30328_30_gram731_run64 : Option (Grid 12) := box30328_30_gram731_run64Rows.map Grid.ofRows
private theorem box30328_30_gram731_run64_eq : (box30328_30_gram731_run32.bind (run row30328Orientation.signs 32 0x762172a07680217072508730871061a9a1b7728581949184807380a2a87291728172a07260728752a6b071b082a0873098b682b68673807397a280a2a87272a08730)) = box30328_30_gram731_run64 := by decide +kernel

private def box30328_30_gram731_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram731_run64.bind (run row30328Orientation.signs 1 0x7621))).map Grid.toRows)
private def box30328_30_gram731_run96 : Option (Grid 12) := box30328_30_gram731_run96Rows.map Grid.ofRows
private theorem box30328_30_gram731_run96_eq : (box30328_30_gram731_run64.bind (run row30328Orientation.signs 1 0x7621)) = box30328_30_gram731_run96 := by decide +kernel

private theorem box30328_30_gram731_run : box30328_30_gram730_left.bind (run row30328Orientation.signs 97 0x762172a07680217072508730871061a9a1b7728581949184807380a2a87291728172a07260728752a6b071b082a0873098b682b68673807397a280a2a87272a0873063b8a8b782b692a6b3768673807380a2a07260728752b052a05182a072a06370b31063b8a8b7a1b7b2a782b6b3768765867380736572a07260728752b071a05171b082a072a0317063b882b6b376a17586738073b052b071a05171b0b37063703120a8b7b275a175876565726372a0726072b052b271b0713270217071207210) = box30328_30_gram731_run96 :=
  run_from_eq row30328Orientation.signs 32 65 0x762172a07680217072508730871061a9a1b7728581949184807380a2a87291728172a07260728752a6b071b082a0873098b682b68673807397a280a2a87272a0873063b8a8b782b692a6b3768673807380a2a07260728752b052a05182a072a06370b31063b8a8b7a1b7b2a782b6b3768765867380736572a07260728752b071a05171b082a072a0317063b882b6b376a17586738073b052b071a05171b0b37063703120a8b7b275a175876565726372a0726072b052b271b0713270217071207210 box30328_30_gram731_run0_eq (run_from_eq row30328Orientation.signs 32 33 0x762172a07680217072508730871061a9a1b7728581949184807380a2a87291728172a07260728752a6b071b082a0873098b682b68673807397a280a2a87272a0873063b8a8b782b692a6b3768673807380a2a07260728752b052a05182a072a06370b31063b8a8b7a1b7b2a782b6b3768765867380736572a07260728752b071a051 box30328_30_gram731_run32_eq (run_from_eq row30328Orientation.signs 32 1 0x762172a07680217072508730871061a9a1b7728581949184807380a2a87291728172a07260728752a6b071b082a0873098b682b68673807397a280a2a87272a08730 box30328_30_gram731_run64_eq (box30328_30_gram731_run96_eq)))

def box30328_30_gram731 : Tree 12 := .close 97 0x762172a07680217072508730871061a9a1b7728581949184807380a2a87291728172a07260728752a6b071b082a0873098b682b68673807397a280a2a87272a0873063b8a8b782b692a6b3768673807380a2a07260728752b052a05182a072a06370b31063b8a8b7a1b7b2a782b6b3768765867380736572a07260728752b071a05171b082a072a0317063b882b6b376a17586738073b052b071a05171b0b37063703120a8b7b275a175876565726372a0726072b052b271b0713270217071207210
private theorem box30328_30_gram731_checked : box30328_30_gram731.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram730_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram731_run (by decide +kernel)

private def box30328_30_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram730_right.bind (run row30328Orientation.signs 16 0x63b8b376867363b8b376867363b8b376867363b8b37686736370807363723270))).map Grid.toRows)
private def box30328_30_gram732_run0 : Option (Grid 12) := box30328_30_gram732_run0Rows.map Grid.ofRows
private theorem box30328_30_gram732_run0_eq : (box30328_30_gram730_right.bind (run row30328Orientation.signs 16 0x63b8b376867363b8b376867363b8b376867363b8b37686736370807363723270)) = box30328_30_gram732_run0 := by decide +kernel

private theorem box30328_30_gram732_run : box30328_30_gram730_right.bind (run row30328Orientation.signs 16 0x63b8b376867363b8b376867363b8b376867363b8b37686736370807363723270) = box30328_30_gram732_run0 :=
  box30328_30_gram732_run0_eq

private def box30328_30_gram732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram732_run0 0 0 5 7 (-120959401567615) false).map Grid.toRows)
private def box30328_30_gram732_left : Option (Grid 12) := box30328_30_gram732_leftRows.map Grid.ofRows
private theorem box30328_30_gram732_left_eq : splitChild? row30328Orientation.signs box30328_30_gram732_run0 0 0 5 7 (-120959401567615) false = box30328_30_gram732_left := by decide +kernel

private def box30328_30_gram732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram732_run0 0 0 5 7 (-120959401567615) true).map Grid.toRows)
private def box30328_30_gram732_right : Option (Grid 12) := box30328_30_gram732_rightRows.map Grid.ofRows
private theorem box30328_30_gram732_right_eq : splitChild? row30328Orientation.signs box30328_30_gram732_run0 0 0 5 7 (-120959401567615) true = box30328_30_gram732_right := by decide +kernel

private def box30328_30_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram732_left.bind (run row30328Orientation.signs 32 0xb19292b1b961b261b2516170217092a6728561949184917281726072a6b0647021708730712098baa8b781b782b6b1a57285a17574838673807380a2a072607287b082a08730712063b8a8b782b6b3767285867397a280a282a0873063b8a8b782b6b9a692a6b3768673807380a24051a6b082a0873063b8a8b782b6b376438587658673807380a2a072b05274b154b1b071a05182a0637087306520531063b8a8b782b6b376a2b5b1a5b275a17587658673807380a23172a0726072a05182a07120721063b8a8b765b7b3a782b6b376a2b572b571a5ba75b275a17587658673))).map Grid.toRows)
private def box30328_30_gram733_run0 : Option (Grid 12) := box30328_30_gram733_run0Rows.map Grid.ofRows
private theorem box30328_30_gram733_run0_eq : (box30328_30_gram732_left.bind (run row30328Orientation.signs 32 0xb19292b1b961b261b2516170217092a6728561949184917281726072a6b0647021708730712098baa8b781b782b6b1a57285a17574838673807380a2a072607287b082a08730712063b8a8b782b6b3767285867397a280a282a0873063b8a8b782b6b9a692a6b3768673807380a24051a6b082a0873063b8a8b782b6b376438587658673807380a2a072b05274b154b1b071a05182a0637087306520531063b8a8b782b6b376a2b5b1a5b275a17587658673807380a23172a0726072a05182a07120721063b8a8b765b7b3a782b6b376a2b572b571a5ba75b275a17587658673)) = box30328_30_gram733_run0 := by decide +kernel

private def box30328_30_gram733_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram733_run0.bind (run row30328Orientation.signs 32 0xb19292b1b961b261b2516170217092a6728561949184917281726072a6b0647021708730712098baa8b781b782b6b1a57285a17574838673807380a2a072607287b082a08730712063b8a8b782b6b3767285867397a280a282a0873063b8a8b782b6b9a692a6b3768673807380a24051a6b082a0873063b8a8b782b6b376438587658673807380a2a072b05274b154b1b071a05182a0637087306520531063b8))).map Grid.toRows)
private def box30328_30_gram733_run32 : Option (Grid 12) := box30328_30_gram733_run32Rows.map Grid.ofRows
private theorem box30328_30_gram733_run32_eq : (box30328_30_gram733_run0.bind (run row30328Orientation.signs 32 0xb19292b1b961b261b2516170217092a6728561949184917281726072a6b0647021708730712098baa8b781b782b6b1a57285a17574838673807380a2a072607287b082a08730712063b8a8b782b6b3767285867397a280a282a0873063b8a8b782b6b9a692a6b3768673807380a24051a6b082a0873063b8a8b782b6b376438587658673807380a2a072b05274b154b1b071a05182a0637087306520531063b8)) = box30328_30_gram733_run32 := by decide +kernel

private def box30328_30_gram733_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram733_run32.bind (run row30328Orientation.signs 32 0xb19292b1b961b261b2516170217092a6728561949184917281726072a6b0647021708730712098baa8b781b782b6b1a57285a17574838673807380a2a072607287b082a08730712063b8a8b782b6b3767285867397a280a282a0873063b8a8b7))).map Grid.toRows)
private def box30328_30_gram733_run64 : Option (Grid 12) := box30328_30_gram733_run64Rows.map Grid.ofRows
private theorem box30328_30_gram733_run64_eq : (box30328_30_gram733_run32.bind (run row30328Orientation.signs 32 0xb19292b1b961b261b2516170217092a6728561949184917281726072a6b0647021708730712098baa8b781b782b6b1a57285a17574838673807380a2a072607287b082a08730712063b8a8b782b6b3767285867397a280a282a0873063b8a8b7)) = box30328_30_gram733_run64 := by decide +kernel

private def box30328_30_gram733_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram733_run64.bind (run row30328Orientation.signs 16 0xb19292b1b961b261b2516170217092a6728561949184917281726072a6b06470))).map Grid.toRows)
private def box30328_30_gram733_run96 : Option (Grid 12) := box30328_30_gram733_run96Rows.map Grid.ofRows
private theorem box30328_30_gram733_run96_eq : (box30328_30_gram733_run64.bind (run row30328Orientation.signs 16 0xb19292b1b961b261b2516170217092a6728561949184917281726072a6b06470)) = box30328_30_gram733_run96 := by decide +kernel

private theorem box30328_30_gram733_run : box30328_30_gram732_left.bind (run row30328Orientation.signs 112 0xb19292b1b961b261b2516170217092a6728561949184917281726072a6b0647021708730712098baa8b781b782b6b1a57285a17574838673807380a2a072607287b082a08730712063b8a8b782b6b3767285867397a280a282a0873063b8a8b782b6b9a692a6b3768673807380a24051a6b082a0873063b8a8b782b6b376438587658673807380a2a072b05274b154b1b071a05182a0637087306520531063b8a8b782b6b376a2b5b1a5b275a17587658673807380a23172a0726072a05182a07120721063b8a8b765b7b3a782b6b376a2b572b571a5ba75b275a17587658673) = box30328_30_gram733_run96 :=
  run_from_eq row30328Orientation.signs 32 80 0xb19292b1b961b261b2516170217092a6728561949184917281726072a6b0647021708730712098baa8b781b782b6b1a57285a17574838673807380a2a072607287b082a08730712063b8a8b782b6b3767285867397a280a282a0873063b8a8b782b6b9a692a6b3768673807380a24051a6b082a0873063b8a8b782b6b376438587658673807380a2a072b05274b154b1b071a05182a0637087306520531063b8a8b782b6b376a2b5b1a5b275a17587658673807380a23172a0726072a05182a07120721063b8a8b765b7b3a782b6b376a2b572b571a5ba75b275a17587658673 box30328_30_gram733_run0_eq (run_from_eq row30328Orientation.signs 32 48 0xb19292b1b961b261b2516170217092a6728561949184917281726072a6b0647021708730712098baa8b781b782b6b1a57285a17574838673807380a2a072607287b082a08730712063b8a8b782b6b3767285867397a280a282a0873063b8a8b782b6b9a692a6b3768673807380a24051a6b082a0873063b8a8b782b6b376438587658673807380a2a072b05274b154b1b071a05182a0637087306520531063b8 box30328_30_gram733_run32_eq (run_from_eq row30328Orientation.signs 32 16 0xb19292b1b961b261b2516170217092a6728561949184917281726072a6b0647021708730712098baa8b781b782b6b1a57285a17574838673807380a2a072607287b082a08730712063b8a8b782b6b3767285867397a280a282a0873063b8a8b7 box30328_30_gram733_run64_eq (box30328_30_gram733_run96_eq)))

def box30328_30_gram733 : Tree 12 := .close 112 0xb19292b1b961b261b2516170217092a6728561949184917281726072a6b0647021708730712098baa8b781b782b6b1a57285a17574838673807380a2a072607287b082a08730712063b8a8b782b6b3767285867397a280a282a0873063b8a8b782b6b9a692a6b3768673807380a24051a6b082a0873063b8a8b782b6b376438587658673807380a2a072b05274b154b1b071a05182a0637087306520531063b8a8b782b6b376a2b5b1a5b275a17587658673807380a23172a0726072a05182a07120721063b8a8b765b7b3a782b6b376a2b572b571a5ba75b275a17587658673
private theorem box30328_30_gram733_checked : box30328_30_gram733.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram732_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram733_run (by decide +kernel)

private def box30328_30_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram732_right.bind (run row30328Orientation.signs 32 0x61a9a1b77186819461949184867398a2a87291728172875271b082a072a0873064b863b8a8b782b6b3768673807397a280a2b052a05182a063706170873063b8a8b782b692a6b376b275a17587658673807380a26572a07260728752b07182a021707120721063b8a8b7a6b765b7b3a782b6b376a2b572b5b1a571a5ba75))).map Grid.toRows)
private def box30328_30_gram734_run0 : Option (Grid 12) := box30328_30_gram734_run0Rows.map Grid.ofRows
private theorem box30328_30_gram734_run0_eq : (box30328_30_gram732_right.bind (run row30328Orientation.signs 32 0x61a9a1b77186819461949184867398a2a87291728172875271b082a072a0873064b863b8a8b782b6b3768673807397a280a2b052a05182a063706170873063b8a8b782b692a6b376b275a17587658673807380a26572a07260728752b07182a021707120721063b8a8b7a6b765b7b3a782b6b376a2b572b5b1a571a5ba75)) = box30328_30_gram734_run0 := by decide +kernel

private def box30328_30_gram734_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram734_run0.bind (run row30328Orientation.signs 31 0x61a9a1b77186819461949184867398a2a87291728172875271b082a072a0873064b863b8a8b782b6b3768673807397a280a2b052a05182a0637061708730))).map Grid.toRows)
private def box30328_30_gram734_run32 : Option (Grid 12) := box30328_30_gram734_run32Rows.map Grid.ofRows
private theorem box30328_30_gram734_run32_eq : (box30328_30_gram734_run0.bind (run row30328Orientation.signs 31 0x61a9a1b77186819461949184867398a2a87291728172875271b082a072a0873064b863b8a8b782b6b3768673807397a280a2b052a05182a0637061708730)) = box30328_30_gram734_run32 := by decide +kernel

private theorem box30328_30_gram734_run : box30328_30_gram732_right.bind (run row30328Orientation.signs 63 0x61a9a1b77186819461949184867398a2a87291728172875271b082a072a0873064b863b8a8b782b6b3768673807397a280a2b052a05182a063706170873063b8a8b782b692a6b376b275a17587658673807380a26572a07260728752b07182a021707120721063b8a8b7a6b765b7b3a782b6b376a2b572b5b1a571a5ba75) = box30328_30_gram734_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x61a9a1b77186819461949184867398a2a87291728172875271b082a072a0873064b863b8a8b782b6b3768673807397a280a2b052a05182a063706170873063b8a8b782b692a6b376b275a17587658673807380a26572a07260728752b07182a021707120721063b8a8b7a6b765b7b3a782b6b376a2b572b5b1a571a5ba75 box30328_30_gram734_run0_eq (box30328_30_gram734_run32_eq)

def box30328_30_gram734 : Tree 12 := .close 63 0x61a9a1b77186819461949184867398a2a87291728172875271b082a072a0873064b863b8a8b782b6b3768673807397a280a2b052a05182a063706170873063b8a8b782b692a6b376b275a17587658673807380a26572a07260728752b07182a021707120721063b8a8b7a6b765b7b3a782b6b376a2b572b5b1a571a5ba75
private theorem box30328_30_gram734_checked : box30328_30_gram734.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram732_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram734_run (by decide +kernel)

def box30328_30_gram732 : Tree 12 := .split 16 0x63b8b376867363b8b376867363b8b376867363b8b37686736370807363723270 5 7 (-120959401567615) box30328_30_gram733 box30328_30_gram734
private theorem box30328_30_gram732_checked : box30328_30_gram732.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram730_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram732_run box30328_30_gram732_left_eq box30328_30_gram732_right_eq box30328_30_gram733_checked box30328_30_gram734_checked

def box30328_30_gram730 : Tree 12 := .split 9 0x8765b052a0516520a1756072712072102150 0 7 (63558453405296) box30328_30_gram731 box30328_30_gram732
private theorem box30328_30_gram730_checked : box30328_30_gram730.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram728_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram730_run box30328_30_gram730_left_eq box30328_30_gram730_right_eq box30328_30_gram731_checked box30328_30_gram732_checked

def box30328_30_gram728 : Tree 12 := .split 11 0xb1a571a5a152217071a5a15265b7b3a7a2b572b5ba75 0 5 (198286779212073) box30328_30_gram729 box30328_30_gram730
private theorem box30328_30_gram728_checked : box30328_30_gram728.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram727_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram728_run box30328_30_gram728_left_eq box30328_30_gram728_right_eq box30328_30_gram729_checked box30328_30_gram730_checked

private def box30328_30_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram727_right.bind (run row30328Orientation.signs 22 0x71507120502121707250215050212170725071a57265a1656570617072b571a56075a152605265b765a772a6))).map Grid.toRows)
private def box30328_30_gram735_run0 : Option (Grid 12) := box30328_30_gram735_run0Rows.map Grid.ofRows
private theorem box30328_30_gram735_run0_eq : (box30328_30_gram727_right.bind (run row30328Orientation.signs 22 0x71507120502121707250215050212170725071a57265a1656570617072b571a56075a152605265b765a772a6)) = box30328_30_gram735_run0 := by decide +kernel

private theorem box30328_30_gram735_run : box30328_30_gram727_right.bind (run row30328Orientation.signs 22 0x71507120502121707250215050212170725071a57265a1656570617072b571a56075a152605265b765a772a6) = box30328_30_gram735_run0 :=
  box30328_30_gram735_run0_eq

def box30328_30_gram735 : Tree 12 := .close 22 0x71507120502121707250215050212170725071a57265a1656570617072b571a56075a152605265b765a772a6
private theorem box30328_30_gram735_checked : box30328_30_gram735.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram727_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram735_run (by decide +kernel)

def box30328_30_gram727 : Tree 12 := .split 0 0x0 5 7 (-111731435710591) box30328_30_gram728 box30328_30_gram735
private theorem box30328_30_gram727_checked : box30328_30_gram727.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram723_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram727_run box30328_30_gram727_left_eq box30328_30_gram727_right_eq box30328_30_gram728_checked box30328_30_gram735_checked

def box30328_30_gram723 : Tree 12 := .split 2 0x61202150 0 7 (52331092921398) box30328_30_gram724 box30328_30_gram727
private theorem box30328_30_gram723_checked : box30328_30_gram723.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram721_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram723_run box30328_30_gram723_left_eq box30328_30_gram723_right_eq box30328_30_gram724_checked box30328_30_gram727_checked

def box30328_30_gram721 : Tree 12 := .split 5 0xb2a66052a6b765b7ba75 0 5 (187059418728175) box30328_30_gram722 box30328_30_gram723
private theorem box30328_30_gram721_checked : box30328_30_gram721.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram720_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram721_run box30328_30_gram721_left_eq box30328_30_gram721_right_eq box30328_30_gram722_checked box30328_30_gram723_checked

private def box30328_30_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram720_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_30_gram736_run0 : Option (Grid 12) := box30328_30_gram736_run0Rows.map Grid.ofRows
private theorem box30328_30_gram736_run0_eq : (box30328_30_gram720_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_30_gram736_run0 := by decide +kernel

private theorem box30328_30_gram736_run : box30328_30_gram720_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_30_gram736_run0 :=
  box30328_30_gram736_run0_eq

def box30328_30_gram736 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_30_gram736_checked : box30328_30_gram736.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram720_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram736_run (by decide +kernel)

def box30328_30_gram720 : Tree 12 := .split 0 0x0 5 7 (-93275503996543) box30328_30_gram721 box30328_30_gram736
theorem box30328_30_gram720_checked : box30328_30_gram720.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram719_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram720_run box30328_30_gram720_left_eq box30328_30_gram720_right_eq box30328_30_gram721_checked box30328_30_gram736_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
