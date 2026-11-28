module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.Bounds

/-! # Gram checks for row 36653 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_12_gram405_run : box36653_12_gram339_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram339_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram339_right

private def box36653_12_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram339_right 0 0 0 8 (50680265935300) false).map Grid.toRows)
private def box36653_12_gram405_left : Option (Grid 11) := box36653_12_gram405_leftRows.map Grid.ofRows
private theorem box36653_12_gram405_left_eq : splitChild? row36653Orientation.signs box36653_12_gram339_right 0 0 0 8 (50680265935300) false = box36653_12_gram405_left := by decide +kernel

private def box36653_12_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram339_right 0 0 0 8 (50680265935300) true).map Grid.toRows)
private def box36653_12_gram405_right : Option (Grid 11) := box36653_12_gram405_rightRows.map Grid.ofRows
private theorem box36653_12_gram405_right_eq : splitChild? row36653Orientation.signs box36653_12_gram339_right 0 0 0 8 (50680265935300) true = box36653_12_gram405_right := by decide +kernel

private theorem box36653_12_gram406_run : box36653_12_gram405_left.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram405_left :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram405_left

private def box36653_12_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram405_left 0 0 0 5 (174951694146125) false).map Grid.toRows)
private def box36653_12_gram406_left : Option (Grid 11) := box36653_12_gram406_leftRows.map Grid.ofRows
private theorem box36653_12_gram406_left_eq : splitChild? row36653Orientation.signs box36653_12_gram405_left 0 0 0 5 (174951694146125) false = box36653_12_gram406_left := by decide +kernel

private def box36653_12_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram405_left 0 0 0 5 (174951694146125) true).map Grid.toRows)
private def box36653_12_gram406_right : Option (Grid 11) := box36653_12_gram406_rightRows.map Grid.ofRows
private theorem box36653_12_gram406_right_eq : splitChild? row36653Orientation.signs box36653_12_gram405_left 0 0 0 5 (174951694146125) true = box36653_12_gram406_right := by decide +kernel

private def box36653_12_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram406_left.bind (run row36653Orientation.signs 8 0x806460526480654064204210428660844051548064506520608565824051548082502150))).map Grid.toRows)
private def box36653_12_gram407_run0 : Option (Grid 11) := box36653_12_gram407_run0Rows.map Grid.ofRows
private theorem box36653_12_gram407_run0_eq : (box36653_12_gram406_left.bind (run row36653Orientation.signs 8 0x806460526480654064204210428660844051548064506520608565824051548082502150)) = box36653_12_gram407_run0 := by decide +kernel

private def box36653_12_gram407_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram407_run0.bind (run row36653Orientation.signs 8 0x8064605264806540642042104286608440515480))).map Grid.toRows)
private def box36653_12_gram407_run8 : Option (Grid 11) := box36653_12_gram407_run8Rows.map Grid.ofRows
private theorem box36653_12_gram407_run8_eq : (box36653_12_gram407_run0.bind (run row36653Orientation.signs 8 0x8064605264806540642042104286608440515480)) = box36653_12_gram407_run8 := by decide +kernel

private def box36653_12_gram407_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram407_run8.bind (run row36653Orientation.signs 2 0x80646052))).map Grid.toRows)
private def box36653_12_gram407_run16 : Option (Grid 11) := box36653_12_gram407_run16Rows.map Grid.ofRows
private theorem box36653_12_gram407_run16_eq : (box36653_12_gram407_run8.bind (run row36653Orientation.signs 2 0x80646052)) = box36653_12_gram407_run16 := by decide +kernel

private theorem box36653_12_gram407_run : box36653_12_gram406_left.bind (run row36653Orientation.signs 18 0x806460526480654064204210428660844051548064506520608565824051548082502150) = box36653_12_gram407_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x806460526480654064204210428660844051548064506520608565824051548082502150 box36653_12_gram407_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x8064605264806540642042104286608440515480 box36653_12_gram407_run8_eq (box36653_12_gram407_run16_eq))

def box36653_12_gram407 : Tree 11 := .close 18 0x806460526480654064204210428660844051548064506520608565824051548082502150
private theorem box36653_12_gram407_checked : box36653_12_gram407.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram406_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram407_run (by decide +kernel)

private def box36653_12_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram406_right.bind (run row36653Orientation.signs 8 0xa0525310a28540813180825081502150))).map Grid.toRows)
private def box36653_12_gram408_run0 : Option (Grid 11) := box36653_12_gram408_run0Rows.map Grid.ofRows
private theorem box36653_12_gram408_run0_eq : (box36653_12_gram406_right.bind (run row36653Orientation.signs 8 0xa0525310a28540813180825081502150)) = box36653_12_gram408_run0 := by decide +kernel

private theorem box36653_12_gram408_run : box36653_12_gram406_right.bind (run row36653Orientation.signs 8 0xa0525310a28540813180825081502150) = box36653_12_gram408_run0 :=
  box36653_12_gram408_run0_eq

private def box36653_12_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram408_run0 0 0 5 8 (-25825980293136) false).map Grid.toRows)
private def box36653_12_gram408_left : Option (Grid 11) := box36653_12_gram408_leftRows.map Grid.ofRows
private theorem box36653_12_gram408_left_eq : splitChild? row36653Orientation.signs box36653_12_gram408_run0 0 0 5 8 (-25825980293136) false = box36653_12_gram408_left := by decide +kernel

private def box36653_12_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram408_run0 0 0 5 8 (-25825980293136) true).map Grid.toRows)
private def box36653_12_gram408_right : Option (Grid 11) := box36653_12_gram408_rightRows.map Grid.ofRows
private theorem box36653_12_gram408_right_eq : splitChild? row36653Orientation.signs box36653_12_gram408_run0 0 0 5 8 (-25825980293136) true = box36653_12_gram408_right := by decide +kernel

private def box36653_12_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram408_left.bind (run row36653Orientation.signs 8 0x6084605240516480652064205420428660846052405164a0548065204210a685a08560856582405154808250))).map Grid.toRows)
private def box36653_12_gram409_run0 : Option (Grid 11) := box36653_12_gram409_run0Rows.map Grid.ofRows
private theorem box36653_12_gram409_run0_eq : (box36653_12_gram408_left.bind (run row36653Orientation.signs 8 0x6084605240516480652064205420428660846052405164a0548065204210a685a08560856582405154808250)) = box36653_12_gram409_run0 := by decide +kernel

private def box36653_12_gram409_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram409_run0.bind (run row36653Orientation.signs 8 0x6084605240516480652064205420428660846052405164a054806520))).map Grid.toRows)
private def box36653_12_gram409_run8 : Option (Grid 11) := box36653_12_gram409_run8Rows.map Grid.ofRows
private theorem box36653_12_gram409_run8_eq : (box36653_12_gram409_run0.bind (run row36653Orientation.signs 8 0x6084605240516480652064205420428660846052405164a054806520)) = box36653_12_gram409_run8 := by decide +kernel

private def box36653_12_gram409_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram409_run8.bind (run row36653Orientation.signs 6 0x608460524051648065206420))).map Grid.toRows)
private def box36653_12_gram409_run16 : Option (Grid 11) := box36653_12_gram409_run16Rows.map Grid.ofRows
private theorem box36653_12_gram409_run16_eq : (box36653_12_gram409_run8.bind (run row36653Orientation.signs 6 0x608460524051648065206420)) = box36653_12_gram409_run16 := by decide +kernel

private theorem box36653_12_gram409_run : box36653_12_gram408_left.bind (run row36653Orientation.signs 22 0x6084605240516480652064205420428660846052405164a0548065204210a685a08560856582405154808250) = box36653_12_gram409_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x6084605240516480652064205420428660846052405164a0548065204210a685a08560856582405154808250 box36653_12_gram409_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x6084605240516480652064205420428660846052405164a054806520 box36653_12_gram409_run8_eq (box36653_12_gram409_run16_eq))

def box36653_12_gram409 : Tree 11 := .close 22 0x6084605240516480652064205420428660846052405164a0548065204210a685a08560856582405154808250
private theorem box36653_12_gram409_checked : box36653_12_gram409.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram408_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram409_run (by decide +kernel)

private def box36653_12_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram408_right.bind (run row36653Orientation.signs 8 0x4210428640868265658460845463645360524051652054a84385608565825380))).map Grid.toRows)
private def box36653_12_gram410_run0 : Option (Grid 11) := box36653_12_gram410_run0Rows.map Grid.ofRows
private theorem box36653_12_gram410_run0_eq : (box36653_12_gram408_right.bind (run row36653Orientation.signs 8 0x4210428640868265658460845463645360524051652054a84385608565825380)) = box36653_12_gram410_run0 := by decide +kernel

private def box36653_12_gram410_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram410_run0.bind (run row36653Orientation.signs 8 0x42104286408682656584608454636453))).map Grid.toRows)
private def box36653_12_gram410_run8 : Option (Grid 11) := box36653_12_gram410_run8Rows.map Grid.ofRows
private theorem box36653_12_gram410_run8_eq : (box36653_12_gram410_run0.bind (run row36653Orientation.signs 8 0x42104286408682656584608454636453)) = box36653_12_gram410_run8 := by decide +kernel

private theorem box36653_12_gram410_run : box36653_12_gram408_right.bind (run row36653Orientation.signs 16 0x4210428640868265658460845463645360524051652054a84385608565825380) = box36653_12_gram410_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x4210428640868265658460845463645360524051652054a84385608565825380 box36653_12_gram410_run0_eq (box36653_12_gram410_run8_eq)

def box36653_12_gram410 : Tree 11 := .close 16 0x4210428640868265658460845463645360524051652054a84385608565825380
private theorem box36653_12_gram410_checked : box36653_12_gram410.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram408_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram410_run (by decide +kernel)

def box36653_12_gram408 : Tree 11 := .split 8 0xa0525310a28540813180825081502150 5 8 (-25825980293136) box36653_12_gram409 box36653_12_gram410
private theorem box36653_12_gram408_checked : box36653_12_gram408.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram406_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram408_run box36653_12_gram408_left_eq box36653_12_gram408_right_eq box36653_12_gram409_checked box36653_12_gram410_checked

def box36653_12_gram406 : Tree 11 := .split 0 0x0 0 5 (174951694146125) box36653_12_gram407 box36653_12_gram408
private theorem box36653_12_gram406_checked : box36653_12_gram406.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram405_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram406_run box36653_12_gram406_left_eq box36653_12_gram406_right_eq box36653_12_gram407_checked box36653_12_gram408_checked

private theorem box36653_12_gram411_run : box36653_12_gram405_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram405_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram405_right

private def box36653_12_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram405_right 0 0 0 5 (174951694146125) false).map Grid.toRows)
private def box36653_12_gram411_left : Option (Grid 11) := box36653_12_gram411_leftRows.map Grid.ofRows
private theorem box36653_12_gram411_left_eq : splitChild? row36653Orientation.signs box36653_12_gram405_right 0 0 0 5 (174951694146125) false = box36653_12_gram411_left := by decide +kernel

private def box36653_12_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram405_right 0 0 0 5 (174951694146125) true).map Grid.toRows)
private def box36653_12_gram411_right : Option (Grid 11) := box36653_12_gram411_rightRows.map Grid.ofRows
private theorem box36653_12_gram411_right_eq : splitChild? row36653Orientation.signs box36653_12_gram405_right 0 0 0 5 (174951694146125) true = box36653_12_gram411_right := by decide +kernel

private def box36653_12_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram411_left.bind (run row36653Orientation.signs 8 0x64a0a083a34053404210a052405154804380a28540515480825021505310))).map Grid.toRows)
private def box36653_12_gram412_run0 : Option (Grid 11) := box36653_12_gram412_run0Rows.map Grid.ofRows
private theorem box36653_12_gram412_run0_eq : (box36653_12_gram411_left.bind (run row36653Orientation.signs 8 0x64a0a083a34053404210a052405154804380a28540515480825021505310)) = box36653_12_gram412_run0 := by decide +kernel

private def box36653_12_gram412_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram412_run0.bind (run row36653Orientation.signs 7 0x64a0a083a34053404210a0524051))).map Grid.toRows)
private def box36653_12_gram412_run8 : Option (Grid 11) := box36653_12_gram412_run8Rows.map Grid.ofRows
private theorem box36653_12_gram412_run8_eq : (box36653_12_gram412_run0.bind (run row36653Orientation.signs 7 0x64a0a083a34053404210a0524051)) = box36653_12_gram412_run8 := by decide +kernel

private theorem box36653_12_gram412_run : box36653_12_gram411_left.bind (run row36653Orientation.signs 15 0x64a0a083a34053404210a052405154804380a28540515480825021505310) = box36653_12_gram412_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x64a0a083a34053404210a052405154804380a28540515480825021505310 box36653_12_gram412_run0_eq (box36653_12_gram412_run8_eq)

private def box36653_12_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram412_run8 0 0 5 8 (-25825980293136) false).map Grid.toRows)
private def box36653_12_gram412_left : Option (Grid 11) := box36653_12_gram412_leftRows.map Grid.ofRows
private theorem box36653_12_gram412_left_eq : splitChild? row36653Orientation.signs box36653_12_gram412_run8 0 0 5 8 (-25825980293136) false = box36653_12_gram412_left := by decide +kernel

private def box36653_12_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram412_run8 0 0 5 8 (-25825980293136) true).map Grid.toRows)
private def box36653_12_gram412_right : Option (Grid 11) := box36653_12_gram412_rightRows.map Grid.ofRows
private theorem box36653_12_gram412_right_eq : splitChild? row36653Orientation.signs box36653_12_gram412_run8 0 0 5 8 (-25825980293136) true = box36653_12_gram412_right := by decide +kernel

private def box36653_12_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram412_left.bind (run row36653Orientation.signs 2 0x53a8a340))).map Grid.toRows)
private def box36653_12_gram413_run0 : Option (Grid 11) := box36653_12_gram413_run0Rows.map Grid.ofRows
private theorem box36653_12_gram413_run0_eq : (box36653_12_gram412_left.bind (run row36653Orientation.signs 2 0x53a8a340)) = box36653_12_gram413_run0 := by decide +kernel

private theorem box36653_12_gram413_run : box36653_12_gram412_left.bind (run row36653Orientation.signs 2 0x53a8a340) = box36653_12_gram413_run0 :=
  box36653_12_gram413_run0_eq

private def box36653_12_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram413_run0 0 0 0 8 (75534551577465) false).map Grid.toRows)
private def box36653_12_gram413_left : Option (Grid 11) := box36653_12_gram413_leftRows.map Grid.ofRows
private theorem box36653_12_gram413_left_eq : splitChild? row36653Orientation.signs box36653_12_gram413_run0 0 0 0 8 (75534551577465) false = box36653_12_gram413_left := by decide +kernel

private def box36653_12_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram413_run0 0 0 0 8 (75534551577465) true).map Grid.toRows)
private def box36653_12_gram413_right : Option (Grid 11) := box36653_12_gram413_rightRows.map Grid.ofRows
private theorem box36653_12_gram413_right_eq : splitChild? row36653Orientation.signs box36653_12_gram413_run0 0 0 0 8 (75534551577465) true = box36653_12_gram413_right := by decide +kernel

private def box36653_12_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram413_left.bind (run row36653Orientation.signs 8 0x60846453605265324051438032405420428664536543658240515480538043808250))).map Grid.toRows)
private def box36653_12_gram414_run0 : Option (Grid 11) := box36653_12_gram414_run0Rows.map Grid.ofRows
private theorem box36653_12_gram414_run0_eq : (box36653_12_gram413_left.bind (run row36653Orientation.signs 8 0x60846453605265324051438032405420428664536543658240515480538043808250)) = box36653_12_gram414_run0 := by decide +kernel

private def box36653_12_gram414_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram414_run0.bind (run row36653Orientation.signs 8 0x608464536052653240514380324054204286))).map Grid.toRows)
private def box36653_12_gram414_run8 : Option (Grid 11) := box36653_12_gram414_run8Rows.map Grid.ofRows
private theorem box36653_12_gram414_run8_eq : (box36653_12_gram414_run0.bind (run row36653Orientation.signs 8 0x608464536052653240514380324054204286)) = box36653_12_gram414_run8 := by decide +kernel

private def box36653_12_gram414_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram414_run8.bind (run row36653Orientation.signs 1 0x6084))).map Grid.toRows)
private def box36653_12_gram414_run16 : Option (Grid 11) := box36653_12_gram414_run16Rows.map Grid.ofRows
private theorem box36653_12_gram414_run16_eq : (box36653_12_gram414_run8.bind (run row36653Orientation.signs 1 0x6084)) = box36653_12_gram414_run16 := by decide +kernel

private theorem box36653_12_gram414_run : box36653_12_gram413_left.bind (run row36653Orientation.signs 17 0x60846453605265324051438032405420428664536543658240515480538043808250) = box36653_12_gram414_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x60846453605265324051438032405420428664536543658240515480538043808250 box36653_12_gram414_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x608464536052653240514380324054204286 box36653_12_gram414_run8_eq (box36653_12_gram414_run16_eq))

def box36653_12_gram414 : Tree 11 := .close 17 0x60846453605265324051438032405420428664536543658240515480538043808250
private theorem box36653_12_gram414_checked : box36653_12_gram414.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram413_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram414_run (by decide +kernel)

private def box36653_12_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram413_right.bind (run row36653Orientation.signs 8 0x608440636453605265324051324054204286645382536543658240515480538043808250))).map Grid.toRows)
private def box36653_12_gram415_run0 : Option (Grid 11) := box36653_12_gram415_run0Rows.map Grid.ofRows
private theorem box36653_12_gram415_run0_eq : (box36653_12_gram413_right.bind (run row36653Orientation.signs 8 0x608440636453605265324051324054204286645382536543658240515480538043808250)) = box36653_12_gram415_run0 := by decide +kernel

private def box36653_12_gram415_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram415_run0.bind (run row36653Orientation.signs 8 0x6084406364536052653240513240542042866453))).map Grid.toRows)
private def box36653_12_gram415_run8 : Option (Grid 11) := box36653_12_gram415_run8Rows.map Grid.ofRows
private theorem box36653_12_gram415_run8_eq : (box36653_12_gram415_run0.bind (run row36653Orientation.signs 8 0x6084406364536052653240513240542042866453)) = box36653_12_gram415_run8 := by decide +kernel

private def box36653_12_gram415_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram415_run8.bind (run row36653Orientation.signs 2 0x60844063))).map Grid.toRows)
private def box36653_12_gram415_run16 : Option (Grid 11) := box36653_12_gram415_run16Rows.map Grid.ofRows
private theorem box36653_12_gram415_run16_eq : (box36653_12_gram415_run8.bind (run row36653Orientation.signs 2 0x60844063)) = box36653_12_gram415_run16 := by decide +kernel

private theorem box36653_12_gram415_run : box36653_12_gram413_right.bind (run row36653Orientation.signs 18 0x608440636453605265324051324054204286645382536543658240515480538043808250) = box36653_12_gram415_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x608440636453605265324051324054204286645382536543658240515480538043808250 box36653_12_gram415_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x6084406364536052653240513240542042866453 box36653_12_gram415_run8_eq (box36653_12_gram415_run16_eq))

def box36653_12_gram415 : Tree 11 := .close 18 0x608440636453605265324051324054204286645382536543658240515480538043808250
private theorem box36653_12_gram415_checked : box36653_12_gram415.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram413_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram415_run (by decide +kernel)

def box36653_12_gram413 : Tree 11 := .split 2 0x53a8a340 0 8 (75534551577465) box36653_12_gram414 box36653_12_gram415
private theorem box36653_12_gram413_checked : box36653_12_gram413.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram412_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram413_run box36653_12_gram413_left_eq box36653_12_gram413_right_eq box36653_12_gram414_checked box36653_12_gram415_checked

private def box36653_12_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram412_right.bind (run row36653Orientation.signs 8 0x5042405154204263643243803240428682a5405154808250))).map Grid.toRows)
private def box36653_12_gram416_run0 : Option (Grid 11) := box36653_12_gram416_run0Rows.map Grid.ofRows
private theorem box36653_12_gram416_run0_eq : (box36653_12_gram412_right.bind (run row36653Orientation.signs 8 0x5042405154204263643243803240428682a5405154808250)) = box36653_12_gram416_run0 := by decide +kernel

private def box36653_12_gram416_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram416_run0.bind (run row36653Orientation.signs 4 0x5042405154204263))).map Grid.toRows)
private def box36653_12_gram416_run8 : Option (Grid 11) := box36653_12_gram416_run8Rows.map Grid.ofRows
private theorem box36653_12_gram416_run8_eq : (box36653_12_gram416_run0.bind (run row36653Orientation.signs 4 0x5042405154204263)) = box36653_12_gram416_run8 := by decide +kernel

private theorem box36653_12_gram416_run : box36653_12_gram412_right.bind (run row36653Orientation.signs 12 0x5042405154204263643243803240428682a5405154808250) = box36653_12_gram416_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x5042405154204263643243803240428682a5405154808250 box36653_12_gram416_run0_eq (box36653_12_gram416_run8_eq)

def box36653_12_gram416 : Tree 11 := .close 12 0x5042405154204263643243803240428682a5405154808250
private theorem box36653_12_gram416_checked : box36653_12_gram416.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram412_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram416_run (by decide +kernel)

def box36653_12_gram412 : Tree 11 := .split 15 0x64a0a083a34053404210a052405154804380a28540515480825021505310 5 8 (-25825980293136) box36653_12_gram413 box36653_12_gram416
private theorem box36653_12_gram412_checked : box36653_12_gram412.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram411_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram412_run box36653_12_gram412_left_eq box36653_12_gram412_right_eq box36653_12_gram413_checked box36653_12_gram416_checked

private def box36653_12_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram411_right.bind (run row36653Orientation.signs 4 0x5310318081502150))).map Grid.toRows)
private def box36653_12_gram417_run0 : Option (Grid 11) := box36653_12_gram417_run0Rows.map Grid.ofRows
private theorem box36653_12_gram417_run0_eq : (box36653_12_gram411_right.bind (run row36653Orientation.signs 4 0x5310318081502150)) = box36653_12_gram417_run0 := by decide +kernel

private theorem box36653_12_gram417_run : box36653_12_gram411_right.bind (run row36653Orientation.signs 4 0x5310318081502150) = box36653_12_gram417_run0 :=
  box36653_12_gram417_run0_eq

private def box36653_12_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram417_run0 0 0 5 8 (-25825980293136) false).map Grid.toRows)
private def box36653_12_gram417_left : Option (Grid 11) := box36653_12_gram417_leftRows.map Grid.ofRows
private theorem box36653_12_gram417_left_eq : splitChild? row36653Orientation.signs box36653_12_gram417_run0 0 0 5 8 (-25825980293136) false = box36653_12_gram417_left := by decide +kernel

private def box36653_12_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram417_run0 0 0 5 8 (-25825980293136) true).map Grid.toRows)
private def box36653_12_gram417_right : Option (Grid 11) := box36653_12_gram417_rightRows.map Grid.ofRows
private theorem box36653_12_gram417_right_eq : splitChild? row36653Orientation.signs box36653_12_gram417_run0 0 0 5 8 (-25825980293136) true = box36653_12_gram417_right := by decide +kernel

private theorem box36653_12_gram418_run : box36653_12_gram417_left.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram417_left :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram417_left

private def box36653_12_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram417_left 0 0 0 8 (75534551577465) false).map Grid.toRows)
private def box36653_12_gram418_left : Option (Grid 11) := box36653_12_gram418_leftRows.map Grid.ofRows
private theorem box36653_12_gram418_left_eq : splitChild? row36653Orientation.signs box36653_12_gram417_left 0 0 0 8 (75534551577465) false = box36653_12_gram418_left := by decide +kernel

private def box36653_12_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram417_left 0 0 0 8 (75534551577465) true).map Grid.toRows)
private def box36653_12_gram418_right : Option (Grid 11) := box36653_12_gram418_rightRows.map Grid.ofRows
private theorem box36653_12_gram418_right_eq : splitChild? row36653Orientation.signs box36653_12_gram417_left 0 0 0 8 (75534551577465) true = box36653_12_gram418_right := by decide +kernel

private def box36653_12_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram418_left.bind (run row36653Orientation.signs 8 0x408664856084605265324051324054204263654364324380324042104286645340515480438065824051548053808250))).map Grid.toRows)
private def box36653_12_gram419_run0 : Option (Grid 11) := box36653_12_gram419_run0Rows.map Grid.ofRows
private theorem box36653_12_gram419_run0_eq : (box36653_12_gram418_left.bind (run row36653Orientation.signs 8 0x408664856084605265324051324054204263654364324380324042104286645340515480438065824051548053808250)) = box36653_12_gram419_run0 := by decide +kernel

private def box36653_12_gram419_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram419_run0.bind (run row36653Orientation.signs 8 0x4086648560846052653240513240542042636543643243803240421042866453))).map Grid.toRows)
private def box36653_12_gram419_run8 : Option (Grid 11) := box36653_12_gram419_run8Rows.map Grid.ofRows
private theorem box36653_12_gram419_run8_eq : (box36653_12_gram419_run0.bind (run row36653Orientation.signs 8 0x4086648560846052653240513240542042636543643243803240421042866453)) = box36653_12_gram419_run8 := by decide +kernel

private def box36653_12_gram419_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram419_run8.bind (run row36653Orientation.signs 8 0x40866485608460526532405132405420))).map Grid.toRows)
private def box36653_12_gram419_run16 : Option (Grid 11) := box36653_12_gram419_run16Rows.map Grid.ofRows
private theorem box36653_12_gram419_run16_eq : (box36653_12_gram419_run8.bind (run row36653Orientation.signs 8 0x40866485608460526532405132405420)) = box36653_12_gram419_run16 := by decide +kernel

private theorem box36653_12_gram419_run : box36653_12_gram418_left.bind (run row36653Orientation.signs 24 0x408664856084605265324051324054204263654364324380324042104286645340515480438065824051548053808250) = box36653_12_gram419_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x408664856084605265324051324054204263654364324380324042104286645340515480438065824051548053808250 box36653_12_gram419_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x4086648560846052653240513240542042636543643243803240421042866453 box36653_12_gram419_run8_eq (box36653_12_gram419_run16_eq))

def box36653_12_gram419 : Tree 11 := .close 24 0x408664856084605265324051324054204263654364324380324042104286645340515480438065824051548053808250
private theorem box36653_12_gram419_checked : box36653_12_gram419.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram418_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram419_run (by decide +kernel)

private def box36653_12_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram418_right.bind (run row36653Orientation.signs 2 0x40818150))).map Grid.toRows)
private def box36653_12_gram420_run0 : Option (Grid 11) := box36653_12_gram420_run0Rows.map Grid.ofRows
private theorem box36653_12_gram420_run0_eq : (box36653_12_gram418_right.bind (run row36653Orientation.signs 2 0x40818150)) = box36653_12_gram420_run0 := by decide +kernel

private theorem box36653_12_gram420_run : box36653_12_gram418_right.bind (run row36653Orientation.signs 2 0x40818150) = box36653_12_gram420_run0 :=
  box36653_12_gram420_run0_eq

private def box36653_12_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram420_run0 0 0 0 5 (187378836967208) false).map Grid.toRows)
private def box36653_12_gram420_left : Option (Grid 11) := box36653_12_gram420_leftRows.map Grid.ofRows
private theorem box36653_12_gram420_left_eq : splitChild? row36653Orientation.signs box36653_12_gram420_run0 0 0 0 5 (187378836967208) false = box36653_12_gram420_left := by decide +kernel

private def box36653_12_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram420_run0 0 0 0 5 (187378836967208) true).map Grid.toRows)
private def box36653_12_gram420_right : Option (Grid 11) := box36653_12_gram420_rightRows.map Grid.ofRows
private theorem box36653_12_gram420_right_eq : splitChild? row36653Orientation.signs box36653_12_gram420_run0 0 0 0 5 (187378836967208) true = box36653_12_gram420_right := by decide +kernel

private def box36653_12_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram420_left.bind (run row36653Orientation.signs 8 0x632132106184314264326132324042866453615254a140515480438053104210a18565824051548053803180825081502150))).map Grid.toRows)
private def box36653_12_gram421_run0 : Option (Grid 11) := box36653_12_gram421_run0Rows.map Grid.ofRows
private theorem box36653_12_gram421_run0_eq : (box36653_12_gram420_left.bind (run row36653Orientation.signs 8 0x632132106184314264326132324042866453615254a140515480438053104210a18565824051548053803180825081502150)) = box36653_12_gram421_run0 := by decide +kernel

private def box36653_12_gram421_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram421_run0.bind (run row36653Orientation.signs 8 0x632132106184314264326132324042866453615254a140515480438053104210a185))).map Grid.toRows)
private def box36653_12_gram421_run8 : Option (Grid 11) := box36653_12_gram421_run8Rows.map Grid.ofRows
private theorem box36653_12_gram421_run8_eq : (box36653_12_gram421_run0.bind (run row36653Orientation.signs 8 0x632132106184314264326132324042866453615254a140515480438053104210a185)) = box36653_12_gram421_run8 := by decide +kernel

private def box36653_12_gram421_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram421_run8.bind (run row36653Orientation.signs 8 0x632132106184314264326132324042866453))).map Grid.toRows)
private def box36653_12_gram421_run16 : Option (Grid 11) := box36653_12_gram421_run16Rows.map Grid.ofRows
private theorem box36653_12_gram421_run16_eq : (box36653_12_gram421_run8.bind (run row36653Orientation.signs 8 0x632132106184314264326132324042866453)) = box36653_12_gram421_run16 := by decide +kernel

private def box36653_12_gram421_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram421_run16.bind (run row36653Orientation.signs 1 0x6321))).map Grid.toRows)
private def box36653_12_gram421_run24 : Option (Grid 11) := box36653_12_gram421_run24Rows.map Grid.ofRows
private theorem box36653_12_gram421_run24_eq : (box36653_12_gram421_run16.bind (run row36653Orientation.signs 1 0x6321)) = box36653_12_gram421_run24 := by decide +kernel

private theorem box36653_12_gram421_run : box36653_12_gram420_left.bind (run row36653Orientation.signs 25 0x632132106184314264326132324042866453615254a140515480438053104210a18565824051548053803180825081502150) = box36653_12_gram421_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x632132106184314264326132324042866453615254a140515480438053104210a18565824051548053803180825081502150 box36653_12_gram421_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x632132106184314264326132324042866453615254a140515480438053104210a185 box36653_12_gram421_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x632132106184314264326132324042866453 box36653_12_gram421_run16_eq (box36653_12_gram421_run24_eq)))

def box36653_12_gram421 : Tree 11 := .close 25 0x632132106184314264326132324042866453615254a140515480438053104210a18565824051548053803180825081502150
private theorem box36653_12_gram421_checked : box36653_12_gram421.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram420_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram421_run (by decide +kernel)

private def box36653_12_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram420_right.bind (run row36653Orientation.signs 2 0x42512150))).map Grid.toRows)
private def box36653_12_gram422_run0 : Option (Grid 11) := box36653_12_gram422_run0Rows.map Grid.ofRows
private theorem box36653_12_gram422_run0_eq : (box36653_12_gram420_right.bind (run row36653Orientation.signs 2 0x42512150)) = box36653_12_gram422_run0 := by decide +kernel

private theorem box36653_12_gram422_run : box36653_12_gram420_right.bind (run row36653Orientation.signs 2 0x42512150) = box36653_12_gram422_run0 :=
  box36653_12_gram422_run0_eq

private def box36653_12_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram422_run0 0 0 0 8 (87961694398547) false).map Grid.toRows)
private def box36653_12_gram422_left : Option (Grid 11) := box36653_12_gram422_leftRows.map Grid.ofRows
private theorem box36653_12_gram422_left_eq : splitChild? row36653Orientation.signs box36653_12_gram422_run0 0 0 0 8 (87961694398547) false = box36653_12_gram422_left := by decide +kernel

private def box36653_12_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram422_run0 0 0 0 8 (87961694398547) true).map Grid.toRows)
private def box36653_12_gram422_right : Option (Grid 11) := box36653_12_gram422_rightRows.map Grid.ofRows
private theorem box36653_12_gram422_right_eq : splitChild? row36653Orientation.signs box36653_12_gram422_run0 0 0 0 8 (87961694398547) true = box36653_12_gram422_right := by decide +kernel

private def box36653_12_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram422_left.bind (run row36653Orientation.signs 8 0x326132414231432143806120321042866184645365824051548053804380318082508150))).map Grid.toRows)
private def box36653_12_gram423_run0 : Option (Grid 11) := box36653_12_gram423_run0Rows.map Grid.ofRows
private theorem box36653_12_gram423_run0_eq : (box36653_12_gram422_left.bind (run row36653Orientation.signs 8 0x326132414231432143806120321042866184645365824051548053804380318082508150)) = box36653_12_gram423_run0 := by decide +kernel

private def box36653_12_gram423_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram423_run0.bind (run row36653Orientation.signs 8 0x3261324142314321438061203210428661846453))).map Grid.toRows)
private def box36653_12_gram423_run8 : Option (Grid 11) := box36653_12_gram423_run8Rows.map Grid.ofRows
private theorem box36653_12_gram423_run8_eq : (box36653_12_gram423_run0.bind (run row36653Orientation.signs 8 0x3261324142314321438061203210428661846453)) = box36653_12_gram423_run8 := by decide +kernel

private def box36653_12_gram423_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram423_run8.bind (run row36653Orientation.signs 2 0x32613241))).map Grid.toRows)
private def box36653_12_gram423_run16 : Option (Grid 11) := box36653_12_gram423_run16Rows.map Grid.ofRows
private theorem box36653_12_gram423_run16_eq : (box36653_12_gram423_run8.bind (run row36653Orientation.signs 2 0x32613241)) = box36653_12_gram423_run16 := by decide +kernel

private theorem box36653_12_gram423_run : box36653_12_gram422_left.bind (run row36653Orientation.signs 18 0x326132414231432143806120321042866184645365824051548053804380318082508150) = box36653_12_gram423_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x326132414231432143806120321042866184645365824051548053804380318082508150 box36653_12_gram423_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x3261324142314321438061203210428661846453 box36653_12_gram423_run8_eq (box36653_12_gram423_run16_eq))

def box36653_12_gram423 : Tree 11 := .close 18 0x326132414231432143806120321042866184645365824051548053804380318082508150
private theorem box36653_12_gram423_checked : box36653_12_gram423.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram422_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram423_run (by decide +kernel)

private def box36653_12_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram422_right.bind (run row36653Orientation.signs 8 0x32414321438032403210428664536582408153804380318082508150))).map Grid.toRows)
private def box36653_12_gram424_run0 : Option (Grid 11) := box36653_12_gram424_run0Rows.map Grid.ofRows
private theorem box36653_12_gram424_run0_eq : (box36653_12_gram422_right.bind (run row36653Orientation.signs 8 0x32414321438032403210428664536582408153804380318082508150)) = box36653_12_gram424_run0 := by decide +kernel

private def box36653_12_gram424_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram424_run0.bind (run row36653Orientation.signs 6 0x324143214380324032104286))).map Grid.toRows)
private def box36653_12_gram424_run8 : Option (Grid 11) := box36653_12_gram424_run8Rows.map Grid.ofRows
private theorem box36653_12_gram424_run8_eq : (box36653_12_gram424_run0.bind (run row36653Orientation.signs 6 0x324143214380324032104286)) = box36653_12_gram424_run8 := by decide +kernel

private theorem box36653_12_gram424_run : box36653_12_gram422_right.bind (run row36653Orientation.signs 14 0x32414321438032403210428664536582408153804380318082508150) = box36653_12_gram424_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x32414321438032403210428664536582408153804380318082508150 box36653_12_gram424_run0_eq (box36653_12_gram424_run8_eq)

def box36653_12_gram424 : Tree 11 := .close 14 0x32414321438032403210428664536582408153804380318082508150
private theorem box36653_12_gram424_checked : box36653_12_gram424.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram422_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram424_run (by decide +kernel)

def box36653_12_gram422 : Tree 11 := .split 2 0x42512150 0 8 (87961694398547) box36653_12_gram423 box36653_12_gram424
private theorem box36653_12_gram422_checked : box36653_12_gram422.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram420_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram422_run box36653_12_gram422_left_eq box36653_12_gram422_right_eq box36653_12_gram423_checked box36653_12_gram424_checked

def box36653_12_gram420 : Tree 11 := .split 2 0x40818150 0 5 (187378836967208) box36653_12_gram421 box36653_12_gram422
private theorem box36653_12_gram420_checked : box36653_12_gram420.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram418_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram420_run box36653_12_gram420_left_eq box36653_12_gram420_right_eq box36653_12_gram421_checked box36653_12_gram422_checked

def box36653_12_gram418 : Tree 11 := .split 0 0x0 0 8 (75534551577465) box36653_12_gram419 box36653_12_gram420
private theorem box36653_12_gram418_checked : box36653_12_gram418.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram417_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram418_run box36653_12_gram418_left_eq box36653_12_gram418_right_eq box36653_12_gram419_checked box36653_12_gram420_checked

private def box36653_12_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram417_right.bind (run row36653Orientation.signs 8 0x406360526532405150415340324054206584426364324051324054204210428664a04380a052405154a882a5a685a285a0858250))).map Grid.toRows)
private def box36653_12_gram425_run0 : Option (Grid 11) := box36653_12_gram425_run0Rows.map Grid.ofRows
private theorem box36653_12_gram425_run0_eq : (box36653_12_gram417_right.bind (run row36653Orientation.signs 8 0x406360526532405150415340324054206584426364324051324054204210428664a04380a052405154a882a5a685a285a0858250)) = box36653_12_gram425_run0 := by decide +kernel

private def box36653_12_gram425_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram425_run0.bind (run row36653Orientation.signs 8 0x406360526532405150415340324054206584426364324051324054204210428664a04380))).map Grid.toRows)
private def box36653_12_gram425_run8 : Option (Grid 11) := box36653_12_gram425_run8Rows.map Grid.ofRows
private theorem box36653_12_gram425_run8_eq : (box36653_12_gram425_run0.bind (run row36653Orientation.signs 8 0x406360526532405150415340324054206584426364324051324054204210428664a04380)) = box36653_12_gram425_run8 := by decide +kernel

private def box36653_12_gram425_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram425_run8.bind (run row36653Orientation.signs 8 0x4063605265324051504153403240542065844263))).map Grid.toRows)
private def box36653_12_gram425_run16 : Option (Grid 11) := box36653_12_gram425_run16Rows.map Grid.ofRows
private theorem box36653_12_gram425_run16_eq : (box36653_12_gram425_run8.bind (run row36653Orientation.signs 8 0x4063605265324051504153403240542065844263)) = box36653_12_gram425_run16 := by decide +kernel

private def box36653_12_gram425_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram425_run16.bind (run row36653Orientation.signs 2 0x40636052))).map Grid.toRows)
private def box36653_12_gram425_run24 : Option (Grid 11) := box36653_12_gram425_run24Rows.map Grid.ofRows
private theorem box36653_12_gram425_run24_eq : (box36653_12_gram425_run16.bind (run row36653Orientation.signs 2 0x40636052)) = box36653_12_gram425_run24 := by decide +kernel

private theorem box36653_12_gram425_run : box36653_12_gram417_right.bind (run row36653Orientation.signs 26 0x406360526532405150415340324054206584426364324051324054204210428664a04380a052405154a882a5a685a285a0858250) = box36653_12_gram425_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x406360526532405150415340324054206584426364324051324054204210428664a04380a052405154a882a5a685a285a0858250 box36653_12_gram425_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x406360526532405150415340324054206584426364324051324054204210428664a04380 box36653_12_gram425_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x4063605265324051504153403240542065844263 box36653_12_gram425_run16_eq (box36653_12_gram425_run24_eq)))

def box36653_12_gram425 : Tree 11 := .close 26 0x406360526532405150415340324054206584426364324051324054204210428664a04380a052405154a882a5a685a285a0858250
private theorem box36653_12_gram425_checked : box36653_12_gram425.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram417_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram425_run (by decide +kernel)

def box36653_12_gram417 : Tree 11 := .split 4 0x5310318081502150 5 8 (-25825980293136) box36653_12_gram418 box36653_12_gram425
private theorem box36653_12_gram417_checked : box36653_12_gram417.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram411_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram417_run box36653_12_gram417_left_eq box36653_12_gram417_right_eq box36653_12_gram418_checked box36653_12_gram425_checked

def box36653_12_gram411 : Tree 11 := .split 0 0x0 0 5 (174951694146125) box36653_12_gram412 box36653_12_gram417
private theorem box36653_12_gram411_checked : box36653_12_gram411.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram405_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram411_run box36653_12_gram411_left_eq box36653_12_gram411_right_eq box36653_12_gram412_checked box36653_12_gram417_checked

def box36653_12_gram405 : Tree 11 := .split 0 0x0 0 8 (50680265935300) box36653_12_gram406 box36653_12_gram411
theorem box36653_12_gram405_checked : box36653_12_gram405.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram339_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram405_run box36653_12_gram405_left_eq box36653_12_gram405_right_eq box36653_12_gram406_checked box36653_12_gram411_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
