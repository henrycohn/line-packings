module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_17_gram533_run : box27686_17_gram532_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram532_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram532_left

private def box27686_17_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram532_left 0 0 3 7 (64034474783213) false).map Grid.toRows)
private def box27686_17_gram533_left : Option (Grid 12) := box27686_17_gram533_leftRows.map Grid.ofRows
private theorem box27686_17_gram533_left_eq : splitChild? row27686Orientation.signs box27686_17_gram532_left 0 0 3 7 (64034474783213) false = box27686_17_gram533_left := by decide +kernel

private def box27686_17_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram532_left 0 0 3 7 (64034474783213) true).map Grid.toRows)
private def box27686_17_gram533_right : Option (Grid 12) := box27686_17_gram533_rightRows.map Grid.ofRows
private theorem box27686_17_gram533_right_eq : splitChild? row27686Orientation.signs box27686_17_gram532_left 0 0 3 7 (64034474783213) true = box27686_17_gram533_right := by decide +kernel

private def box27686_17_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram533_left.bind (run row27686Orientation.signs 3 0x321091732173))).map Grid.toRows)
private def box27686_17_gram534_run0 : Option (Grid 12) := box27686_17_gram534_run0Rows.map Grid.ofRows
private theorem box27686_17_gram534_run0_eq : (box27686_17_gram533_left.bind (run row27686Orientation.signs 3 0x321091732173)) = box27686_17_gram534_run0 := by decide +kernel

private theorem box27686_17_gram534_run : box27686_17_gram533_left.bind (run row27686Orientation.signs 3 0x321091732173) = box27686_17_gram534_run0 :=
  box27686_17_gram534_run0_eq

private def box27686_17_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram534_run0 0 0 1 10 (68858685215994) false).map Grid.toRows)
private def box27686_17_gram534_left : Option (Grid 12) := box27686_17_gram534_leftRows.map Grid.ofRows
private theorem box27686_17_gram534_left_eq : splitChild? row27686Orientation.signs box27686_17_gram534_run0 0 0 1 10 (68858685215994) false = box27686_17_gram534_left := by decide +kernel

private def box27686_17_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram534_run0 0 0 1 10 (68858685215994) true).map Grid.toRows)
private def box27686_17_gram534_right : Option (Grid 12) := box27686_17_gram534_rightRows.map Grid.ofRows
private theorem box27686_17_gram534_right_eq : splitChild? row27686Orientation.signs box27686_17_gram534_run0 0 0 1 10 (68858685215994) true = box27686_17_gram534_right := by decide +kernel

private theorem box27686_17_gram535_run : box27686_17_gram534_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram534_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram534_left

private def box27686_17_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram534_left 0 0 1 7 (-152638577646603) false).map Grid.toRows)
private def box27686_17_gram535_left : Option (Grid 12) := box27686_17_gram535_leftRows.map Grid.ofRows
private theorem box27686_17_gram535_left_eq : splitChild? row27686Orientation.signs box27686_17_gram534_left 0 0 1 7 (-152638577646603) false = box27686_17_gram535_left := by decide +kernel

private def box27686_17_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram534_left 0 0 1 7 (-152638577646603) true).map Grid.toRows)
private def box27686_17_gram535_right : Option (Grid 12) := box27686_17_gram535_rightRows.map Grid.ofRows
private theorem box27686_17_gram535_right_eq : splitChild? row27686Orientation.signs box27686_17_gram534_left 0 0 1 7 (-152638577646603) true = box27686_17_gram535_right := by decide +kernel

private def box27686_17_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram535_left.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_17_gram536_run0 : Option (Grid 12) := box27686_17_gram536_run0Rows.map Grid.ofRows
private theorem box27686_17_gram536_run0_eq : (box27686_17_gram535_left.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_17_gram536_run0 := by decide +kernel

private theorem box27686_17_gram536_run : box27686_17_gram535_left.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_17_gram536_run0 :=
  box27686_17_gram536_run0_eq

def box27686_17_gram536 : Tree 12 := .close 3 0x321021733271
private theorem box27686_17_gram536_checked : box27686_17_gram536.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram535_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram536_run (by decide +kernel)

private def box27686_17_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram535_right.bind (run row27686Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27686_17_gram537_run0 : Option (Grid 12) := box27686_17_gram537_run0Rows.map Grid.ofRows
private theorem box27686_17_gram537_run0_eq : (box27686_17_gram535_right.bind (run row27686Orientation.signs 1 0x9741)) = box27686_17_gram537_run0 := by decide +kernel

private theorem box27686_17_gram537_run : box27686_17_gram535_right.bind (run row27686Orientation.signs 1 0x9741) = box27686_17_gram537_run0 :=
  box27686_17_gram537_run0_eq

private def box27686_17_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram537_run0 0 0 3 7 (40188086196931) false).map Grid.toRows)
private def box27686_17_gram537_left : Option (Grid 12) := box27686_17_gram537_leftRows.map Grid.ofRows
private theorem box27686_17_gram537_left_eq : splitChild? row27686Orientation.signs box27686_17_gram537_run0 0 0 3 7 (40188086196931) false = box27686_17_gram537_left := by decide +kernel

private def box27686_17_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram537_run0 0 0 3 7 (40188086196931) true).map Grid.toRows)
private def box27686_17_gram537_right : Option (Grid 12) := box27686_17_gram537_rightRows.map Grid.ofRows
private theorem box27686_17_gram537_right_eq : splitChild? row27686Orientation.signs box27686_17_gram537_run0 0 0 3 7 (40188086196931) true = box27686_17_gram537_right := by decide +kernel

private theorem box27686_17_gram538_run : box27686_17_gram537_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram537_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram537_left

private def box27686_17_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram537_left 0 0 1 10 (45816331701842) false).map Grid.toRows)
private def box27686_17_gram538_left : Option (Grid 12) := box27686_17_gram538_leftRows.map Grid.ofRows
private theorem box27686_17_gram538_left_eq : splitChild? row27686Orientation.signs box27686_17_gram537_left 0 0 1 10 (45816331701842) false = box27686_17_gram538_left := by decide +kernel

private def box27686_17_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram537_left 0 0 1 10 (45816331701842) true).map Grid.toRows)
private def box27686_17_gram538_right : Option (Grid 12) := box27686_17_gram538_rightRows.map Grid.ofRows
private theorem box27686_17_gram538_right_eq : splitChild? row27686Orientation.signs box27686_17_gram537_left 0 0 1 10 (45816331701842) true = box27686_17_gram538_right := by decide +kernel

private def box27686_17_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram538_left.bind (run row27686Orientation.signs 7 0x217332102173765385a175a154a1))).map Grid.toRows)
private def box27686_17_gram539_run0 : Option (Grid 12) := box27686_17_gram539_run0Rows.map Grid.ofRows
private theorem box27686_17_gram539_run0_eq : (box27686_17_gram538_left.bind (run row27686Orientation.signs 7 0x217332102173765385a175a154a1)) = box27686_17_gram539_run0 := by decide +kernel

private theorem box27686_17_gram539_run : box27686_17_gram538_left.bind (run row27686Orientation.signs 7 0x217332102173765385a175a154a1) = box27686_17_gram539_run0 :=
  box27686_17_gram539_run0_eq

private def box27686_17_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram539_run0 0 0 1 7 (-133790984945451) false).map Grid.toRows)
private def box27686_17_gram539_left : Option (Grid 12) := box27686_17_gram539_leftRows.map Grid.ofRows
private theorem box27686_17_gram539_left_eq : splitChild? row27686Orientation.signs box27686_17_gram539_run0 0 0 1 7 (-133790984945451) false = box27686_17_gram539_left := by decide +kernel

private def box27686_17_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram539_run0 0 0 1 7 (-133790984945451) true).map Grid.toRows)
private def box27686_17_gram539_right : Option (Grid 12) := box27686_17_gram539_rightRows.map Grid.ofRows
private theorem box27686_17_gram539_right_eq : splitChild? row27686Orientation.signs box27686_17_gram539_run0 0 0 1 7 (-133790984945451) true = box27686_17_gram539_right := by decide +kernel

private def box27686_17_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram539_left.bind (run row27686Orientation.signs 32 0x91848493986386a184a1a47163714371a65184a571a561a5a675967361737563852163704370974082302130321052a763759174917321737653607275a1a4715471a271327170316320))).map Grid.toRows)
private def box27686_17_gram540_run0 : Option (Grid 12) := box27686_17_gram540_run0Rows.map Grid.ofRows
private theorem box27686_17_gram540_run0_eq : (box27686_17_gram539_left.bind (run row27686Orientation.signs 32 0x91848493986386a184a1a47163714371a65184a571a561a5a675967361737563852163704370974082302130321052a763759174917321737653607275a1a4715471a271327170316320)) = box27686_17_gram540_run0 := by decide +kernel

private def box27686_17_gram540_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram540_run0.bind (run row27686Orientation.signs 5 0x91848493986386a184a1))).map Grid.toRows)
private def box27686_17_gram540_run32 : Option (Grid 12) := box27686_17_gram540_run32Rows.map Grid.ofRows
private theorem box27686_17_gram540_run32_eq : (box27686_17_gram540_run0.bind (run row27686Orientation.signs 5 0x91848493986386a184a1)) = box27686_17_gram540_run32 := by decide +kernel

private theorem box27686_17_gram540_run : box27686_17_gram539_left.bind (run row27686Orientation.signs 37 0x91848493986386a184a1a47163714371a65184a571a561a5a675967361737563852163704370974082302130321052a763759174917321737653607275a1a4715471a271327170316320) = box27686_17_gram540_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x91848493986386a184a1a47163714371a65184a571a561a5a675967361737563852163704370974082302130321052a763759174917321737653607275a1a4715471a271327170316320 box27686_17_gram540_run0_eq (box27686_17_gram540_run32_eq)

def box27686_17_gram540 : Tree 12 := .close 37 0x91848493986386a184a1a47163714371a65184a571a561a5a675967361737563852163704370974082302130321052a763759174917321737653607275a1a4715471a271327170316320
private theorem box27686_17_gram540_checked : box27686_17_gram540.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram539_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram540_run (by decide +kernel)

private def box27686_17_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram539_right.bind (run row27686Orientation.signs 11 0x987387a19871974087a3a341403143714370a4717031))).map Grid.toRows)
private def box27686_17_gram541_run0 : Option (Grid 12) := box27686_17_gram541_run0Rows.map Grid.ofRows
private theorem box27686_17_gram541_run0_eq : (box27686_17_gram539_right.bind (run row27686Orientation.signs 11 0x987387a19871974087a3a341403143714370a4717031)) = box27686_17_gram541_run0 := by decide +kernel

private theorem box27686_17_gram541_run : box27686_17_gram539_right.bind (run row27686Orientation.signs 11 0x987387a19871974087a3a341403143714370a4717031) = box27686_17_gram541_run0 :=
  box27686_17_gram541_run0_eq

def box27686_17_gram541 : Tree 12 := .close 11 0x987387a19871974087a3a341403143714370a4717031
private theorem box27686_17_gram541_checked : box27686_17_gram541.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram539_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram541_run (by decide +kernel)

def box27686_17_gram539 : Tree 12 := .split 7 0x217332102173765385a175a154a1 1 7 (-133790984945451) box27686_17_gram540 box27686_17_gram541
private theorem box27686_17_gram539_checked : box27686_17_gram539.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram538_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram539_run box27686_17_gram539_left_eq box27686_17_gram539_right_eq box27686_17_gram540_checked box27686_17_gram541_checked

private theorem box27686_17_gram542_run : box27686_17_gram538_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram538_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram538_right

private def box27686_17_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram538_right 0 0 1 7 (-133790984945451) false).map Grid.toRows)
private def box27686_17_gram542_left : Option (Grid 12) := box27686_17_gram542_leftRows.map Grid.ofRows
private theorem box27686_17_gram542_left_eq : splitChild? row27686Orientation.signs box27686_17_gram538_right 0 0 1 7 (-133790984945451) false = box27686_17_gram542_left := by decide +kernel

private def box27686_17_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram538_right 0 0 1 7 (-133790984945451) true).map Grid.toRows)
private def box27686_17_gram542_right : Option (Grid 12) := box27686_17_gram542_rightRows.map Grid.ofRows
private theorem box27686_17_gram542_right_eq : splitChild? row27686Orientation.signs box27686_17_gram538_right 0 0 1 7 (-133790984945451) true = box27686_17_gram542_right := by decide +kernel

private def box27686_17_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram542_left.bind (run row27686Orientation.signs 21 0x91a791a4a194a9839871a3419870974087a380a3a07390734371a941a3414370974091749173a4717031))).map Grid.toRows)
private def box27686_17_gram543_run0 : Option (Grid 12) := box27686_17_gram543_run0Rows.map Grid.ofRows
private theorem box27686_17_gram543_run0_eq : (box27686_17_gram542_left.bind (run row27686Orientation.signs 21 0x91a791a4a194a9839871a3419870974087a380a3a07390734371a941a3414370974091749173a4717031)) = box27686_17_gram543_run0 := by decide +kernel

private theorem box27686_17_gram543_run : box27686_17_gram542_left.bind (run row27686Orientation.signs 21 0x91a791a4a194a9839871a3419870974087a380a3a07390734371a941a3414370974091749173a4717031) = box27686_17_gram543_run0 :=
  box27686_17_gram543_run0_eq

def box27686_17_gram543 : Tree 12 := .close 21 0x91a791a4a194a9839871a3419870974087a380a3a07390734371a941a3414370974091749173a4717031
private theorem box27686_17_gram543_checked : box27686_17_gram543.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram542_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram543_run (by decide +kernel)

private def box27686_17_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram542_right.bind (run row27686Orientation.signs 12 0x987387a19870974087a3a34140314371435154a1a4717031))).map Grid.toRows)
private def box27686_17_gram544_run0 : Option (Grid 12) := box27686_17_gram544_run0Rows.map Grid.ofRows
private theorem box27686_17_gram544_run0_eq : (box27686_17_gram542_right.bind (run row27686Orientation.signs 12 0x987387a19870974087a3a34140314371435154a1a4717031)) = box27686_17_gram544_run0 := by decide +kernel

private theorem box27686_17_gram544_run : box27686_17_gram542_right.bind (run row27686Orientation.signs 12 0x987387a19870974087a3a34140314371435154a1a4717031) = box27686_17_gram544_run0 :=
  box27686_17_gram544_run0_eq

def box27686_17_gram544 : Tree 12 := .close 12 0x987387a19870974087a3a34140314371435154a1a4717031
private theorem box27686_17_gram544_checked : box27686_17_gram544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram542_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram544_run (by decide +kernel)

def box27686_17_gram542 : Tree 12 := .split 0 0x0 1 7 (-133790984945451) box27686_17_gram543 box27686_17_gram544
private theorem box27686_17_gram542_checked : box27686_17_gram542.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram538_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram542_run box27686_17_gram542_left_eq box27686_17_gram542_right_eq box27686_17_gram543_checked box27686_17_gram544_checked

def box27686_17_gram538 : Tree 12 := .split 0 0x0 1 10 (45816331701842) box27686_17_gram539 box27686_17_gram542
private theorem box27686_17_gram538_checked : box27686_17_gram538.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram537_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram538_run box27686_17_gram538_left_eq box27686_17_gram538_right_eq box27686_17_gram539_checked box27686_17_gram542_checked

private def box27686_17_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram537_right.bind (run row27686Orientation.signs 14 0x82733210213032102130321021303210213032109740213032717031))).map Grid.toRows)
private def box27686_17_gram545_run0 : Option (Grid 12) := box27686_17_gram545_run0Rows.map Grid.ofRows
private theorem box27686_17_gram545_run0_eq : (box27686_17_gram537_right.bind (run row27686Orientation.signs 14 0x82733210213032102130321021303210213032109740213032717031)) = box27686_17_gram545_run0 := by decide +kernel

private theorem box27686_17_gram545_run : box27686_17_gram537_right.bind (run row27686Orientation.signs 14 0x82733210213032102130321021303210213032109740213032717031) = box27686_17_gram545_run0 :=
  box27686_17_gram545_run0_eq

private def box27686_17_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram545_run0 0 0 1 10 (45816331701842) false).map Grid.toRows)
private def box27686_17_gram545_left : Option (Grid 12) := box27686_17_gram545_leftRows.map Grid.ofRows
private theorem box27686_17_gram545_left_eq : splitChild? row27686Orientation.signs box27686_17_gram545_run0 0 0 1 10 (45816331701842) false = box27686_17_gram545_left := by decide +kernel

private def box27686_17_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram545_run0 0 0 1 10 (45816331701842) true).map Grid.toRows)
private def box27686_17_gram545_right : Option (Grid 12) := box27686_17_gram545_rightRows.map Grid.ofRows
private theorem box27686_17_gram545_right_eq : splitChild? row27686Orientation.signs box27686_17_gram545_run0 0 0 1 10 (45816331701842) true = box27686_17_gram545_right := by decide +kernel

private def box27686_17_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram545_left.bind (run row27686Orientation.signs 9 0x9174978387a198708073873282a1a271a251))).map Grid.toRows)
private def box27686_17_gram546_run0 : Option (Grid 12) := box27686_17_gram546_run0Rows.map Grid.ofRows
private theorem box27686_17_gram546_run0_eq : (box27686_17_gram545_left.bind (run row27686Orientation.signs 9 0x9174978387a198708073873282a1a271a251)) = box27686_17_gram546_run0 := by decide +kernel

private theorem box27686_17_gram546_run : box27686_17_gram545_left.bind (run row27686Orientation.signs 9 0x9174978387a198708073873282a1a271a251) = box27686_17_gram546_run0 :=
  box27686_17_gram546_run0_eq

def box27686_17_gram546 : Tree 12 := .close 9 0x9174978387a198708073873282a1a271a251
private theorem box27686_17_gram546_checked : box27686_17_gram546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram545_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram546_run (by decide +kernel)

private def box27686_17_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram545_right.bind (run row27686Orientation.signs 1 0xa251))).map Grid.toRows)
private def box27686_17_gram547_run0 : Option (Grid 12) := box27686_17_gram547_run0Rows.map Grid.ofRows
private theorem box27686_17_gram547_run0_eq : (box27686_17_gram545_right.bind (run row27686Orientation.signs 1 0xa251)) = box27686_17_gram547_run0 := by decide +kernel

private theorem box27686_17_gram547_run : box27686_17_gram545_right.bind (run row27686Orientation.signs 1 0xa251) = box27686_17_gram547_run0 :=
  box27686_17_gram547_run0_eq

private def box27686_17_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram547_run0 0 0 1 7 (-133790984945451) false).map Grid.toRows)
private def box27686_17_gram547_left : Option (Grid 12) := box27686_17_gram547_leftRows.map Grid.ofRows
private theorem box27686_17_gram547_left_eq : splitChild? row27686Orientation.signs box27686_17_gram547_run0 0 0 1 7 (-133790984945451) false = box27686_17_gram547_left := by decide +kernel

private def box27686_17_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram547_run0 0 0 1 7 (-133790984945451) true).map Grid.toRows)
private def box27686_17_gram547_right : Option (Grid 12) := box27686_17_gram547_rightRows.map Grid.ofRows
private theorem box27686_17_gram547_right_eq : splitChild? row27686Orientation.signs box27686_17_gram547_run0 0 0 1 7 (-133790984945451) true = box27686_17_gram547_right := by decide +kernel

private def box27686_17_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram547_left.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_17_gram548_run0 : Option (Grid 12) := box27686_17_gram548_run0Rows.map Grid.ofRows
private theorem box27686_17_gram548_run0_eq : (box27686_17_gram547_left.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_17_gram548_run0 := by decide +kernel

private theorem box27686_17_gram548_run : box27686_17_gram547_left.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_17_gram548_run0 :=
  box27686_17_gram548_run0_eq

def box27686_17_gram548 : Tree 12 := .close 3 0x321021733271
private theorem box27686_17_gram548_checked : box27686_17_gram548.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram547_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram548_run (by decide +kernel)

private def box27686_17_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram547_right.bind (run row27686Orientation.signs 7 0xa3414271435154a142a1a471a271))).map Grid.toRows)
private def box27686_17_gram549_run0 : Option (Grid 12) := box27686_17_gram549_run0Rows.map Grid.ofRows
private theorem box27686_17_gram549_run0_eq : (box27686_17_gram547_right.bind (run row27686Orientation.signs 7 0xa3414271435154a142a1a471a271)) = box27686_17_gram549_run0 := by decide +kernel

private theorem box27686_17_gram549_run : box27686_17_gram547_right.bind (run row27686Orientation.signs 7 0xa3414271435154a142a1a471a271) = box27686_17_gram549_run0 :=
  box27686_17_gram549_run0_eq

private def box27686_17_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram549_run0 0 0 3 7 (52111280490072) false).map Grid.toRows)
private def box27686_17_gram549_left : Option (Grid 12) := box27686_17_gram549_leftRows.map Grid.ofRows
private theorem box27686_17_gram549_left_eq : splitChild? row27686Orientation.signs box27686_17_gram549_run0 0 0 3 7 (52111280490072) false = box27686_17_gram549_left := by decide +kernel

private def box27686_17_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram549_run0 0 0 3 7 (52111280490072) true).map Grid.toRows)
private def box27686_17_gram549_right : Option (Grid 12) := box27686_17_gram549_rightRows.map Grid.ofRows
private theorem box27686_17_gram549_right_eq : splitChild? row27686Orientation.signs box27686_17_gram549_run0 0 0 3 7 (52111280490072) true = box27686_17_gram549_right := by decide +kernel

private def box27686_17_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram549_left.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a371))).map Grid.toRows)
private def box27686_17_gram550_run0 : Option (Grid 12) := box27686_17_gram550_run0Rows.map Grid.ofRows
private theorem box27686_17_gram550_run0_eq : (box27686_17_gram549_left.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a371)) = box27686_17_gram550_run0 := by decide +kernel

private theorem box27686_17_gram550_run : box27686_17_gram549_left.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a371) = box27686_17_gram550_run0 :=
  box27686_17_gram550_run0_eq

def box27686_17_gram550 : Tree 12 := .close 6 0x90839873807387a187a3a371
private theorem box27686_17_gram550_checked : box27686_17_gram550.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram549_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram550_run (by decide +kernel)

private def box27686_17_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram549_right.bind (run row27686Orientation.signs 26 0xa0848493a083a073807398328732843282a14371a271427192314031a32121303210a27392738273917321734372437132717031))).map Grid.toRows)
private def box27686_17_gram551_run0 : Option (Grid 12) := box27686_17_gram551_run0Rows.map Grid.ofRows
private theorem box27686_17_gram551_run0_eq : (box27686_17_gram549_right.bind (run row27686Orientation.signs 26 0xa0848493a083a073807398328732843282a14371a271427192314031a32121303210a27392738273917321734372437132717031)) = box27686_17_gram551_run0 := by decide +kernel

private theorem box27686_17_gram551_run : box27686_17_gram549_right.bind (run row27686Orientation.signs 26 0xa0848493a083a073807398328732843282a14371a271427192314031a32121303210a27392738273917321734372437132717031) = box27686_17_gram551_run0 :=
  box27686_17_gram551_run0_eq

def box27686_17_gram551 : Tree 12 := .close 26 0xa0848493a083a073807398328732843282a14371a271427192314031a32121303210a27392738273917321734372437132717031
private theorem box27686_17_gram551_checked : box27686_17_gram551.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram549_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram551_run (by decide +kernel)

def box27686_17_gram549 : Tree 12 := .split 7 0xa3414271435154a142a1a471a271 3 7 (52111280490072) box27686_17_gram550 box27686_17_gram551
private theorem box27686_17_gram549_checked : box27686_17_gram549.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram547_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram549_run box27686_17_gram549_left_eq box27686_17_gram549_right_eq box27686_17_gram550_checked box27686_17_gram551_checked

def box27686_17_gram547 : Tree 12 := .split 1 0xa251 1 7 (-133790984945451) box27686_17_gram548 box27686_17_gram549
private theorem box27686_17_gram547_checked : box27686_17_gram547.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram545_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram547_run box27686_17_gram547_left_eq box27686_17_gram547_right_eq box27686_17_gram548_checked box27686_17_gram549_checked

def box27686_17_gram545 : Tree 12 := .split 14 0x82733210213032102130321021303210213032109740213032717031 1 10 (45816331701842) box27686_17_gram546 box27686_17_gram547
private theorem box27686_17_gram545_checked : box27686_17_gram545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram537_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram545_run box27686_17_gram545_left_eq box27686_17_gram545_right_eq box27686_17_gram546_checked box27686_17_gram547_checked

def box27686_17_gram537 : Tree 12 := .split 1 0x9741 3 7 (40188086196931) box27686_17_gram538 box27686_17_gram545
private theorem box27686_17_gram537_checked : box27686_17_gram537.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram535_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram537_run box27686_17_gram537_left_eq box27686_17_gram537_right_eq box27686_17_gram538_checked box27686_17_gram545_checked

def box27686_17_gram535 : Tree 12 := .split 0 0x0 1 7 (-152638577646603) box27686_17_gram536 box27686_17_gram537
private theorem box27686_17_gram535_checked : box27686_17_gram535.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram534_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram535_run box27686_17_gram535_left_eq box27686_17_gram535_right_eq box27686_17_gram536_checked box27686_17_gram537_checked

private theorem box27686_17_gram552_run : box27686_17_gram534_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram534_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram534_right

private def box27686_17_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram534_right 0 0 1 7 (-152638577646603) false).map Grid.toRows)
private def box27686_17_gram552_left : Option (Grid 12) := box27686_17_gram552_leftRows.map Grid.ofRows
private theorem box27686_17_gram552_left_eq : splitChild? row27686Orientation.signs box27686_17_gram534_right 0 0 1 7 (-152638577646603) false = box27686_17_gram552_left := by decide +kernel

private def box27686_17_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram534_right 0 0 1 7 (-152638577646603) true).map Grid.toRows)
private def box27686_17_gram552_right : Option (Grid 12) := box27686_17_gram552_rightRows.map Grid.ofRows
private theorem box27686_17_gram552_right_eq : splitChild? row27686Orientation.signs box27686_17_gram534_right 0 0 1 7 (-152638577646603) true = box27686_17_gram552_right := by decide +kernel

private def box27686_17_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram552_left.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_17_gram553_run0 : Option (Grid 12) := box27686_17_gram553_run0Rows.map Grid.ofRows
private theorem box27686_17_gram553_run0_eq : (box27686_17_gram552_left.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_17_gram553_run0 := by decide +kernel

private theorem box27686_17_gram553_run : box27686_17_gram552_left.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_17_gram553_run0 :=
  box27686_17_gram553_run0_eq

def box27686_17_gram553 : Tree 12 := .close 3 0x321021733271
private theorem box27686_17_gram553_checked : box27686_17_gram553.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram552_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram553_run (by decide +kernel)

private def box27686_17_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram552_right.bind (run row27686Orientation.signs 2 0xa4719741))).map Grid.toRows)
private def box27686_17_gram554_run0 : Option (Grid 12) := box27686_17_gram554_run0Rows.map Grid.ofRows
private theorem box27686_17_gram554_run0_eq : (box27686_17_gram552_right.bind (run row27686Orientation.signs 2 0xa4719741)) = box27686_17_gram554_run0 := by decide +kernel

private theorem box27686_17_gram554_run : box27686_17_gram552_right.bind (run row27686Orientation.signs 2 0xa4719741) = box27686_17_gram554_run0 :=
  box27686_17_gram554_run0_eq

private def box27686_17_gram554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram554_run0 0 0 3 7 (40188086196931) false).map Grid.toRows)
private def box27686_17_gram554_left : Option (Grid 12) := box27686_17_gram554_leftRows.map Grid.ofRows
private theorem box27686_17_gram554_left_eq : splitChild? row27686Orientation.signs box27686_17_gram554_run0 0 0 3 7 (40188086196931) false = box27686_17_gram554_left := by decide +kernel

private def box27686_17_gram554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram554_run0 0 0 3 7 (40188086196931) true).map Grid.toRows)
private def box27686_17_gram554_right : Option (Grid 12) := box27686_17_gram554_rightRows.map Grid.ofRows
private theorem box27686_17_gram554_right_eq : splitChild? row27686Orientation.signs box27686_17_gram554_run0 0 0 3 7 (40188086196931) true = box27686_17_gram554_right := by decide +kernel

private theorem box27686_17_gram555_run : box27686_17_gram554_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram554_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram554_left

private def box27686_17_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram554_left 0 0 1 10 (91901038730146) false).map Grid.toRows)
private def box27686_17_gram555_left : Option (Grid 12) := box27686_17_gram555_leftRows.map Grid.ofRows
private theorem box27686_17_gram555_left_eq : splitChild? row27686Orientation.signs box27686_17_gram554_left 0 0 1 10 (91901038730146) false = box27686_17_gram555_left := by decide +kernel

private def box27686_17_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram554_left 0 0 1 10 (91901038730146) true).map Grid.toRows)
private def box27686_17_gram555_right : Option (Grid 12) := box27686_17_gram555_rightRows.map Grid.ofRows
private theorem box27686_17_gram555_right_eq : splitChild? row27686Orientation.signs box27686_17_gram554_left 0 0 1 10 (91901038730146) true = box27686_17_gram555_right := by decide +kernel

private def box27686_17_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram555_left.bind (run row27686Orientation.signs 2 0x435154a1))).map Grid.toRows)
private def box27686_17_gram556_run0 : Option (Grid 12) := box27686_17_gram556_run0Rows.map Grid.ofRows
private theorem box27686_17_gram556_run0_eq : (box27686_17_gram555_left.bind (run row27686Orientation.signs 2 0x435154a1)) = box27686_17_gram556_run0 := by decide +kernel

private theorem box27686_17_gram556_run : box27686_17_gram555_left.bind (run row27686Orientation.signs 2 0x435154a1) = box27686_17_gram556_run0 :=
  box27686_17_gram556_run0_eq

private def box27686_17_gram556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram556_run0 0 0 1 7 (-133790984945451) false).map Grid.toRows)
private def box27686_17_gram556_left : Option (Grid 12) := box27686_17_gram556_leftRows.map Grid.ofRows
private theorem box27686_17_gram556_left_eq : splitChild? row27686Orientation.signs box27686_17_gram556_run0 0 0 1 7 (-133790984945451) false = box27686_17_gram556_left := by decide +kernel

private def box27686_17_gram556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram556_run0 0 0 1 7 (-133790984945451) true).map Grid.toRows)
private def box27686_17_gram556_right : Option (Grid 12) := box27686_17_gram556_rightRows.map Grid.ofRows
private theorem box27686_17_gram556_right_eq : splitChild? row27686Orientation.signs box27686_17_gram556_run0 0 0 1 7 (-133790984945451) true = box27686_17_gram556_right := by decide +kernel

private def box27686_17_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram556_left.bind (run row27686Orientation.signs 13 0x987387a19870974087a380a3a073a3414371435154a1a4717031))).map Grid.toRows)
private def box27686_17_gram557_run0 : Option (Grid 12) := box27686_17_gram557_run0Rows.map Grid.ofRows
private theorem box27686_17_gram557_run0_eq : (box27686_17_gram556_left.bind (run row27686Orientation.signs 13 0x987387a19870974087a380a3a073a3414371435154a1a4717031)) = box27686_17_gram557_run0 := by decide +kernel

private theorem box27686_17_gram557_run : box27686_17_gram556_left.bind (run row27686Orientation.signs 13 0x987387a19870974087a380a3a073a3414371435154a1a4717031) = box27686_17_gram557_run0 :=
  box27686_17_gram557_run0_eq

def box27686_17_gram557 : Tree 12 := .close 13 0x987387a19870974087a380a3a073a3414371435154a1a4717031
private theorem box27686_17_gram557_checked : box27686_17_gram557.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram556_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram557_run (by decide +kernel)

private def box27686_17_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram556_right.bind (run row27686Orientation.signs 12 0x987387a19870974087a380a3a341a0414031a47143717031))).map Grid.toRows)
private def box27686_17_gram558_run0 : Option (Grid 12) := box27686_17_gram558_run0Rows.map Grid.ofRows
private theorem box27686_17_gram558_run0_eq : (box27686_17_gram556_right.bind (run row27686Orientation.signs 12 0x987387a19870974087a380a3a341a0414031a47143717031)) = box27686_17_gram558_run0 := by decide +kernel

private theorem box27686_17_gram558_run : box27686_17_gram556_right.bind (run row27686Orientation.signs 12 0x987387a19870974087a380a3a341a0414031a47143717031) = box27686_17_gram558_run0 :=
  box27686_17_gram558_run0_eq

def box27686_17_gram558 : Tree 12 := .close 12 0x987387a19870974087a380a3a341a0414031a47143717031
private theorem box27686_17_gram558_checked : box27686_17_gram558.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram556_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram558_run (by decide +kernel)

def box27686_17_gram556 : Tree 12 := .split 2 0x435154a1 1 7 (-133790984945451) box27686_17_gram557 box27686_17_gram558
private theorem box27686_17_gram556_checked : box27686_17_gram556.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram555_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram556_run box27686_17_gram556_left_eq box27686_17_gram556_right_eq box27686_17_gram557_checked box27686_17_gram558_checked

private def box27686_17_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram555_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941))).map Grid.toRows)
private def box27686_17_gram559_run0 : Option (Grid 12) := box27686_17_gram559_run0Rows.map Grid.ofRows
private theorem box27686_17_gram559_run0_eq : (box27686_17_gram555_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941)) = box27686_17_gram559_run0 := by decide +kernel

private theorem box27686_17_gram559_run : box27686_17_gram555_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941) = box27686_17_gram559_run0 :=
  box27686_17_gram559_run0_eq

private def box27686_17_gram559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram559_run0 0 0 1 7 (-133790984945451) false).map Grid.toRows)
private def box27686_17_gram559_left : Option (Grid 12) := box27686_17_gram559_leftRows.map Grid.ofRows
private theorem box27686_17_gram559_left_eq : splitChild? row27686Orientation.signs box27686_17_gram559_run0 0 0 1 7 (-133790984945451) false = box27686_17_gram559_left := by decide +kernel

private def box27686_17_gram559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram559_run0 0 0 1 7 (-133790984945451) true).map Grid.toRows)
private def box27686_17_gram559_right : Option (Grid 12) := box27686_17_gram559_rightRows.map Grid.ofRows
private theorem box27686_17_gram559_right_eq : splitChild? row27686Orientation.signs box27686_17_gram559_run0 0 0 1 7 (-133790984945451) true = box27686_17_gram559_right := by decide +kernel

private def box27686_17_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram559_left.bind (run row27686Orientation.signs 32 0xa094a983a0739073a341a4909870974080a987a3a983907380734031a3219870a94097402130321087a380a3a273a0739073a2714351a341403197402130321054714351a051213032102173507375a154a1a471437132717031))).map Grid.toRows)
private def box27686_17_gram560_run0 : Option (Grid 12) := box27686_17_gram560_run0Rows.map Grid.ofRows
private theorem box27686_17_gram560_run0_eq : (box27686_17_gram559_left.bind (run row27686Orientation.signs 32 0xa094a983a0739073a341a4909870974080a987a3a983907380734031a3219870a94097402130321087a380a3a273a0739073a2714351a341403197402130321054714351a051213032102173507375a154a1a471437132717031)) = box27686_17_gram560_run0 := by decide +kernel

private def box27686_17_gram560_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram560_run0.bind (run row27686Orientation.signs 13 0xa094a983a0739073a341a4909870974080a987a3a98390738073))).map Grid.toRows)
private def box27686_17_gram560_run32 : Option (Grid 12) := box27686_17_gram560_run32Rows.map Grid.ofRows
private theorem box27686_17_gram560_run32_eq : (box27686_17_gram560_run0.bind (run row27686Orientation.signs 13 0xa094a983a0739073a341a4909870974080a987a3a98390738073)) = box27686_17_gram560_run32 := by decide +kernel

private theorem box27686_17_gram560_run : box27686_17_gram559_left.bind (run row27686Orientation.signs 45 0xa094a983a0739073a341a4909870974080a987a3a983907380734031a3219870a94097402130321087a380a3a273a0739073a2714351a341403197402130321054714351a051213032102173507375a154a1a471437132717031) = box27686_17_gram560_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0xa094a983a0739073a341a4909870974080a987a3a983907380734031a3219870a94097402130321087a380a3a273a0739073a2714351a341403197402130321054714351a051213032102173507375a154a1a471437132717031 box27686_17_gram560_run0_eq (box27686_17_gram560_run32_eq)

def box27686_17_gram560 : Tree 12 := .close 45 0xa094a983a0739073a341a4909870974080a987a3a983907380734031a3219870a94097402130321087a380a3a273a0739073a2714351a341403197402130321054714351a051213032102173507375a154a1a471437132717031
private theorem box27686_17_gram560_checked : box27686_17_gram560.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram559_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram560_run (by decide +kernel)

private def box27686_17_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram559_right.bind (run row27686Orientation.signs 17 0x917497839873917387a19870974087a380a3a073a051a34150414031a47143717031))).map Grid.toRows)
private def box27686_17_gram561_run0 : Option (Grid 12) := box27686_17_gram561_run0Rows.map Grid.ofRows
private theorem box27686_17_gram561_run0_eq : (box27686_17_gram559_right.bind (run row27686Orientation.signs 17 0x917497839873917387a19870974087a380a3a073a051a34150414031a47143717031)) = box27686_17_gram561_run0 := by decide +kernel

private theorem box27686_17_gram561_run : box27686_17_gram559_right.bind (run row27686Orientation.signs 17 0x917497839873917387a19870974087a380a3a073a051a34150414031a47143717031) = box27686_17_gram561_run0 :=
  box27686_17_gram561_run0_eq

def box27686_17_gram561 : Tree 12 := .close 17 0x917497839873917387a19870974087a380a3a073a051a34150414031a47143717031
private theorem box27686_17_gram561_checked : box27686_17_gram561.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram559_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram561_run (by decide +kernel)

def box27686_17_gram559 : Tree 12 := .split 4 0x437575a154a1a941 1 7 (-133790984945451) box27686_17_gram560 box27686_17_gram561
private theorem box27686_17_gram559_checked : box27686_17_gram559.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram555_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram559_run box27686_17_gram559_left_eq box27686_17_gram559_right_eq box27686_17_gram560_checked box27686_17_gram561_checked

def box27686_17_gram555 : Tree 12 := .split 0 0x0 1 10 (91901038730146) box27686_17_gram556 box27686_17_gram559
private theorem box27686_17_gram555_checked : box27686_17_gram555.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram554_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram555_run box27686_17_gram555_left_eq box27686_17_gram555_right_eq box27686_17_gram556_checked box27686_17_gram559_checked

private def box27686_17_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram554_right.bind (run row27686Orientation.signs 10 0x3210213032102130321021303210213032717031))).map Grid.toRows)
private def box27686_17_gram562_run0 : Option (Grid 12) := box27686_17_gram562_run0Rows.map Grid.ofRows
private theorem box27686_17_gram562_run0_eq : (box27686_17_gram554_right.bind (run row27686Orientation.signs 10 0x3210213032102130321021303210213032717031)) = box27686_17_gram562_run0 := by decide +kernel

private theorem box27686_17_gram562_run : box27686_17_gram554_right.bind (run row27686Orientation.signs 10 0x3210213032102130321021303210213032717031) = box27686_17_gram562_run0 :=
  box27686_17_gram562_run0_eq

private def box27686_17_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram562_run0 0 0 1 10 (91901038730146) false).map Grid.toRows)
private def box27686_17_gram562_left : Option (Grid 12) := box27686_17_gram562_leftRows.map Grid.ofRows
private theorem box27686_17_gram562_left_eq : splitChild? row27686Orientation.signs box27686_17_gram562_run0 0 0 1 10 (91901038730146) false = box27686_17_gram562_left := by decide +kernel

private def box27686_17_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram562_run0 0 0 1 10 (91901038730146) true).map Grid.toRows)
private def box27686_17_gram562_right : Option (Grid 12) := box27686_17_gram562_rightRows.map Grid.ofRows
private theorem box27686_17_gram562_right_eq : splitChild? row27686Orientation.signs box27686_17_gram562_run0 0 0 1 10 (91901038730146) true = box27686_17_gram562_right := by decide +kernel

private theorem box27686_17_gram563_run : box27686_17_gram562_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram562_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram562_left

private def box27686_17_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram562_left 0 0 1 7 (-133790984945451) false).map Grid.toRows)
private def box27686_17_gram563_left : Option (Grid 12) := box27686_17_gram563_leftRows.map Grid.ofRows
private theorem box27686_17_gram563_left_eq : splitChild? row27686Orientation.signs box27686_17_gram562_left 0 0 1 7 (-133790984945451) false = box27686_17_gram563_left := by decide +kernel

private def box27686_17_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram562_left 0 0 1 7 (-133790984945451) true).map Grid.toRows)
private def box27686_17_gram563_right : Option (Grid 12) := box27686_17_gram563_rightRows.map Grid.ofRows
private theorem box27686_17_gram563_right_eq : splitChild? row27686Orientation.signs box27686_17_gram562_left 0 0 1 7 (-133790984945451) true = box27686_17_gram563_right := by decide +kernel

private def box27686_17_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram563_left.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_17_gram564_run0 : Option (Grid 12) := box27686_17_gram564_run0Rows.map Grid.ofRows
private theorem box27686_17_gram564_run0_eq : (box27686_17_gram563_left.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_17_gram564_run0 := by decide +kernel

private theorem box27686_17_gram564_run : box27686_17_gram563_left.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_17_gram564_run0 :=
  box27686_17_gram564_run0_eq

def box27686_17_gram564 : Tree 12 := .close 3 0x321021733271
private theorem box27686_17_gram564_checked : box27686_17_gram564.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram563_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram564_run (by decide +kernel)

private def box27686_17_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram563_right.bind (run row27686Orientation.signs 13 0x87a3a321a273a34140314351a051507375a154a1a4714371a271))).map Grid.toRows)
private def box27686_17_gram565_run0 : Option (Grid 12) := box27686_17_gram565_run0Rows.map Grid.ofRows
private theorem box27686_17_gram565_run0_eq : (box27686_17_gram563_right.bind (run row27686Orientation.signs 13 0x87a3a321a273a34140314351a051507375a154a1a4714371a271)) = box27686_17_gram565_run0 := by decide +kernel

private theorem box27686_17_gram565_run : box27686_17_gram563_right.bind (run row27686Orientation.signs 13 0x87a3a321a273a34140314351a051507375a154a1a4714371a271) = box27686_17_gram565_run0 :=
  box27686_17_gram565_run0_eq

private def box27686_17_gram565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram565_run0 0 0 3 7 (52111280490072) false).map Grid.toRows)
private def box27686_17_gram565_left : Option (Grid 12) := box27686_17_gram565_leftRows.map Grid.ofRows
private theorem box27686_17_gram565_left_eq : splitChild? row27686Orientation.signs box27686_17_gram565_run0 0 0 3 7 (52111280490072) false = box27686_17_gram565_left := by decide +kernel

private def box27686_17_gram565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram565_run0 0 0 3 7 (52111280490072) true).map Grid.toRows)
private def box27686_17_gram565_right : Option (Grid 12) := box27686_17_gram565_rightRows.map Grid.ofRows
private theorem box27686_17_gram565_right_eq : splitChild? row27686Orientation.signs box27686_17_gram565_run0 0 0 3 7 (52111280490072) true = box27686_17_gram565_right := by decide +kernel

private def box27686_17_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram565_left.bind (run row27686Orientation.signs 8 0x987387a19870974087a38073a3717031))).map Grid.toRows)
private def box27686_17_gram566_run0 : Option (Grid 12) := box27686_17_gram566_run0Rows.map Grid.ofRows
private theorem box27686_17_gram566_run0_eq : (box27686_17_gram565_left.bind (run row27686Orientation.signs 8 0x987387a19870974087a38073a3717031)) = box27686_17_gram566_run0 := by decide +kernel

private theorem box27686_17_gram566_run : box27686_17_gram565_left.bind (run row27686Orientation.signs 8 0x987387a19870974087a38073a3717031) = box27686_17_gram566_run0 :=
  box27686_17_gram566_run0_eq

def box27686_17_gram566 : Tree 12 := .close 8 0x987387a19870974087a38073a3717031
private theorem box27686_17_gram566_checked : box27686_17_gram566.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram565_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram566_run (by decide +kernel)

private def box27686_17_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram565_right.bind (run row27686Orientation.signs 9 0x987387a187a0879098709740a07380737031))).map Grid.toRows)
private def box27686_17_gram567_run0 : Option (Grid 12) := box27686_17_gram567_run0Rows.map Grid.ofRows
private theorem box27686_17_gram567_run0_eq : (box27686_17_gram565_right.bind (run row27686Orientation.signs 9 0x987387a187a0879098709740a07380737031)) = box27686_17_gram567_run0 := by decide +kernel

private theorem box27686_17_gram567_run : box27686_17_gram565_right.bind (run row27686Orientation.signs 9 0x987387a187a0879098709740a07380737031) = box27686_17_gram567_run0 :=
  box27686_17_gram567_run0_eq

def box27686_17_gram567 : Tree 12 := .close 9 0x987387a187a0879098709740a07380737031
private theorem box27686_17_gram567_checked : box27686_17_gram567.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram565_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram567_run (by decide +kernel)

def box27686_17_gram565 : Tree 12 := .split 13 0x87a3a321a273a34140314351a051507375a154a1a4714371a271 3 7 (52111280490072) box27686_17_gram566 box27686_17_gram567
private theorem box27686_17_gram565_checked : box27686_17_gram565.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram563_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram565_run box27686_17_gram565_left_eq box27686_17_gram565_right_eq box27686_17_gram566_checked box27686_17_gram567_checked

def box27686_17_gram563 : Tree 12 := .split 0 0x0 1 7 (-133790984945451) box27686_17_gram564 box27686_17_gram565
private theorem box27686_17_gram563_checked : box27686_17_gram563.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram562_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram563_run box27686_17_gram563_left_eq box27686_17_gram563_right_eq box27686_17_gram564_checked box27686_17_gram565_checked

private def box27686_17_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram562_right.bind (run row27686Orientation.signs 6 0x4351a051507375a154a1a941))).map Grid.toRows)
private def box27686_17_gram568_run0 : Option (Grid 12) := box27686_17_gram568_run0Rows.map Grid.ofRows
private theorem box27686_17_gram568_run0_eq : (box27686_17_gram562_right.bind (run row27686Orientation.signs 6 0x4351a051507375a154a1a941)) = box27686_17_gram568_run0 := by decide +kernel

private theorem box27686_17_gram568_run : box27686_17_gram562_right.bind (run row27686Orientation.signs 6 0x4351a051507375a154a1a941) = box27686_17_gram568_run0 :=
  box27686_17_gram568_run0_eq

private def box27686_17_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram568_run0 0 0 1 7 (-133790984945451) false).map Grid.toRows)
private def box27686_17_gram568_left : Option (Grid 12) := box27686_17_gram568_leftRows.map Grid.ofRows
private theorem box27686_17_gram568_left_eq : splitChild? row27686Orientation.signs box27686_17_gram568_run0 0 0 1 7 (-133790984945451) false = box27686_17_gram568_left := by decide +kernel

private def box27686_17_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram568_run0 0 0 1 7 (-133790984945451) true).map Grid.toRows)
private def box27686_17_gram568_right : Option (Grid 12) := box27686_17_gram568_rightRows.map Grid.ofRows
private theorem box27686_17_gram568_right_eq : splitChild? row27686Orientation.signs box27686_17_gram568_run0 0 0 1 7 (-133790984945451) true = box27686_17_gram568_right := by decide +kernel

private def box27686_17_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram568_left.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_17_gram569_run0 : Option (Grid 12) := box27686_17_gram569_run0Rows.map Grid.ofRows
private theorem box27686_17_gram569_run0_eq : (box27686_17_gram568_left.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_17_gram569_run0 := by decide +kernel

private theorem box27686_17_gram569_run : box27686_17_gram568_left.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_17_gram569_run0 :=
  box27686_17_gram569_run0_eq

def box27686_17_gram569 : Tree 12 := .close 3 0x321021733271
private theorem box27686_17_gram569_checked : box27686_17_gram569.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram568_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram569_run (by decide +kernel)

private def box27686_17_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram568_right.bind (run row27686Orientation.signs 32 0xa094a983a34198a0a490a940984084a78493a983807387a09870807387a08790807387a0807387a0807387a08073974087a3a073a3414031a321a2734351a341a321a273547143517051a34175a154a1a47143717031))).map Grid.toRows)
private def box27686_17_gram570_run0 : Option (Grid 12) := box27686_17_gram570_run0Rows.map Grid.ofRows
private theorem box27686_17_gram570_run0_eq : (box27686_17_gram568_right.bind (run row27686Orientation.signs 32 0xa094a983a34198a0a490a940984084a78493a983807387a09870807387a08790807387a0807387a0807387a08073974087a3a073a3414031a321a2734351a341a321a273547143517051a34175a154a1a47143717031)) = box27686_17_gram570_run0 := by decide +kernel

private def box27686_17_gram570_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram570_run0.bind (run row27686Orientation.signs 11 0xa094a983a34198a0a490a940984084a78493a9838073))).map Grid.toRows)
private def box27686_17_gram570_run32 : Option (Grid 12) := box27686_17_gram570_run32Rows.map Grid.ofRows
private theorem box27686_17_gram570_run32_eq : (box27686_17_gram570_run0.bind (run row27686Orientation.signs 11 0xa094a983a34198a0a490a940984084a78493a9838073)) = box27686_17_gram570_run32 := by decide +kernel

private theorem box27686_17_gram570_run : box27686_17_gram568_right.bind (run row27686Orientation.signs 43 0xa094a983a34198a0a490a940984084a78493a983807387a09870807387a08790807387a0807387a0807387a08073974087a3a073a3414031a321a2734351a341a321a273547143517051a34175a154a1a47143717031) = box27686_17_gram570_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xa094a983a34198a0a490a940984084a78493a983807387a09870807387a08790807387a0807387a0807387a08073974087a3a073a3414031a321a2734351a341a321a273547143517051a34175a154a1a47143717031 box27686_17_gram570_run0_eq (box27686_17_gram570_run32_eq)

def box27686_17_gram570 : Tree 12 := .close 43 0xa094a983a34198a0a490a940984084a78493a983807387a09870807387a08790807387a0807387a0807387a08073974087a3a073a3414031a321a2734351a341a321a273547143517051a34175a154a1a47143717031
private theorem box27686_17_gram570_checked : box27686_17_gram570.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram568_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram570_run (by decide +kernel)

def box27686_17_gram568 : Tree 12 := .split 6 0x4351a051507375a154a1a941 1 7 (-133790984945451) box27686_17_gram569 box27686_17_gram570
private theorem box27686_17_gram568_checked : box27686_17_gram568.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram562_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram568_run box27686_17_gram568_left_eq box27686_17_gram568_right_eq box27686_17_gram569_checked box27686_17_gram570_checked

def box27686_17_gram562 : Tree 12 := .split 10 0x3210213032102130321021303210213032717031 1 10 (91901038730146) box27686_17_gram563 box27686_17_gram568
private theorem box27686_17_gram562_checked : box27686_17_gram562.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram554_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram562_run box27686_17_gram562_left_eq box27686_17_gram562_right_eq box27686_17_gram563_checked box27686_17_gram568_checked

def box27686_17_gram554 : Tree 12 := .split 2 0xa4719741 3 7 (40188086196931) box27686_17_gram555 box27686_17_gram562
private theorem box27686_17_gram554_checked : box27686_17_gram554.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram552_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram554_run box27686_17_gram554_left_eq box27686_17_gram554_right_eq box27686_17_gram555_checked box27686_17_gram562_checked

def box27686_17_gram552 : Tree 12 := .split 0 0x0 1 7 (-152638577646603) box27686_17_gram553 box27686_17_gram554
private theorem box27686_17_gram552_checked : box27686_17_gram552.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram534_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram552_run box27686_17_gram552_left_eq box27686_17_gram552_right_eq box27686_17_gram553_checked box27686_17_gram554_checked

def box27686_17_gram534 : Tree 12 := .split 3 0x321091732173 1 10 (68858685215994) box27686_17_gram535 box27686_17_gram552
private theorem box27686_17_gram534_checked : box27686_17_gram534.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram533_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram534_run box27686_17_gram534_left_eq box27686_17_gram534_right_eq box27686_17_gram535_checked box27686_17_gram552_checked

private def box27686_17_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram533_right.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_17_gram571_run0 : Option (Grid 12) := box27686_17_gram571_run0Rows.map Grid.ofRows
private theorem box27686_17_gram571_run0_eq : (box27686_17_gram533_right.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_17_gram571_run0 := by decide +kernel

private theorem box27686_17_gram571_run : box27686_17_gram533_right.bind (run row27686Orientation.signs 2 0x31203271) = box27686_17_gram571_run0 :=
  box27686_17_gram571_run0_eq

def box27686_17_gram571 : Tree 12 := .close 2 0x31203271
private theorem box27686_17_gram571_checked : box27686_17_gram571.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram533_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram571_run (by decide +kernel)

def box27686_17_gram533 : Tree 12 := .split 0 0x0 3 7 (64034474783213) box27686_17_gram534 box27686_17_gram571
theorem box27686_17_gram533_checked : box27686_17_gram533.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram532_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram533_run box27686_17_gram533_left_eq box27686_17_gram533_right_eq box27686_17_gram534_checked box27686_17_gram571_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
