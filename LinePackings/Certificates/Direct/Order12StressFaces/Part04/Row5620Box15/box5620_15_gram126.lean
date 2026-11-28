module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.Bounds

/-! # Gram checks for row 5620 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_15_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram2_right.bind (run row5620Orientation.signs 8 0x21303210213032102130321021303296))).map Grid.toRows)
private def box5620_15_gram126_run0 : Option (Grid 12) := box5620_15_gram126_run0Rows.map Grid.ofRows
private theorem box5620_15_gram126_run0_eq : (box5620_15_gram2_right.bind (run row5620Orientation.signs 8 0x21303210213032102130321021303296)) = box5620_15_gram126_run0 := by decide +kernel

private theorem box5620_15_gram126_run : box5620_15_gram2_right.bind (run row5620Orientation.signs 8 0x21303210213032102130321021303296) = box5620_15_gram126_run0 :=
  box5620_15_gram126_run0_eq

private def box5620_15_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram126_run0 0 0 7 9 (-164743236225480) false).map Grid.toRows)
private def box5620_15_gram126_left : Option (Grid 12) := box5620_15_gram126_leftRows.map Grid.ofRows
private theorem box5620_15_gram126_left_eq : splitChild? row5620Orientation.signs box5620_15_gram126_run0 0 0 7 9 (-164743236225480) false = box5620_15_gram126_left := by decide +kernel

private def box5620_15_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram126_run0 0 0 7 9 (-164743236225480) true).map Grid.toRows)
private def box5620_15_gram126_right : Option (Grid 12) := box5620_15_gram126_rightRows.map Grid.ofRows
private theorem box5620_15_gram126_right_eq : splitChild? row5620Orientation.signs box5620_15_gram126_run0 0 0 7 9 (-164743236225480) true = box5620_15_gram126_right := by decide +kernel

private def box5620_15_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram126_left.bind (run row5620Orientation.signs 8 0x9184816282939321918481629832829398329321))).map Grid.toRows)
private def box5620_15_gram127_run0 : Option (Grid 12) := box5620_15_gram127_run0Rows.map Grid.ofRows
private theorem box5620_15_gram127_run0_eq : (box5620_15_gram126_left.bind (run row5620Orientation.signs 8 0x9184816282939321918481629832829398329321)) = box5620_15_gram127_run0 := by decide +kernel

private def box5620_15_gram127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram127_run0.bind (run row5620Orientation.signs 2 0x91848162))).map Grid.toRows)
private def box5620_15_gram127_run8 : Option (Grid 12) := box5620_15_gram127_run8Rows.map Grid.ofRows
private theorem box5620_15_gram127_run8_eq : (box5620_15_gram127_run0.bind (run row5620Orientation.signs 2 0x91848162)) = box5620_15_gram127_run8 := by decide +kernel

private theorem box5620_15_gram127_run : box5620_15_gram126_left.bind (run row5620Orientation.signs 10 0x9184816282939321918481629832829398329321) = box5620_15_gram127_run8 :=
  run_from_eq row5620Orientation.signs 8 2 0x9184816282939321918481629832829398329321 box5620_15_gram127_run0_eq (box5620_15_gram127_run8_eq)

private def box5620_15_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram127_run8 0 0 1 9 (63395990781410) false).map Grid.toRows)
private def box5620_15_gram127_left : Option (Grid 12) := box5620_15_gram127_leftRows.map Grid.ofRows
private theorem box5620_15_gram127_left_eq : splitChild? row5620Orientation.signs box5620_15_gram127_run8 0 0 1 9 (63395990781410) false = box5620_15_gram127_left := by decide +kernel

private def box5620_15_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram127_run8 0 0 1 9 (63395990781410) true).map Grid.toRows)
private def box5620_15_gram127_right : Option (Grid 12) := box5620_15_gram127_rightRows.map Grid.ofRows
private theorem box5620_15_gram127_right_eq : splitChild? row5620Orientation.signs box5620_15_gram127_run8 0 0 1 9 (63395990781410) true = box5620_15_gram127_right := by decide +kernel

private def box5620_15_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram127_left.bind (run row5620Orientation.signs 8 0x92a5a2939263952193212130512051a932965062a132913292313210a295a293a19395a22130a397329692319321))).map Grid.toRows)
private def box5620_15_gram128_run0 : Option (Grid 12) := box5620_15_gram128_run0Rows.map Grid.ofRows
private theorem box5620_15_gram128_run0_eq : (box5620_15_gram127_left.bind (run row5620Orientation.signs 8 0x92a5a2939263952193212130512051a932965062a132913292313210a295a293a19395a22130a397329692319321)) = box5620_15_gram128_run0 := by decide +kernel

private def box5620_15_gram128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram128_run0.bind (run row5620Orientation.signs 8 0x92a5a2939263952193212130512051a932965062a132913292313210a295))).map Grid.toRows)
private def box5620_15_gram128_run8 : Option (Grid 12) := box5620_15_gram128_run8Rows.map Grid.ofRows
private theorem box5620_15_gram128_run8_eq : (box5620_15_gram128_run0.bind (run row5620Orientation.signs 8 0x92a5a2939263952193212130512051a932965062a132913292313210a295)) = box5620_15_gram128_run8 := by decide +kernel

private def box5620_15_gram128_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram128_run8.bind (run row5620Orientation.signs 7 0x92a5a29392639521932121305120))).map Grid.toRows)
private def box5620_15_gram128_run16 : Option (Grid 12) := box5620_15_gram128_run16Rows.map Grid.ofRows
private theorem box5620_15_gram128_run16_eq : (box5620_15_gram128_run8.bind (run row5620Orientation.signs 7 0x92a5a29392639521932121305120)) = box5620_15_gram128_run16 := by decide +kernel

private theorem box5620_15_gram128_run : box5620_15_gram127_left.bind (run row5620Orientation.signs 23 0x92a5a2939263952193212130512051a932965062a132913292313210a295a293a19395a22130a397329692319321) = box5620_15_gram128_run16 :=
  run_from_eq row5620Orientation.signs 8 15 0x92a5a2939263952193212130512051a932965062a132913292313210a295a293a19395a22130a397329692319321 box5620_15_gram128_run0_eq (run_from_eq row5620Orientation.signs 8 7 0x92a5a2939263952193212130512051a932965062a132913292313210a295 box5620_15_gram128_run8_eq (box5620_15_gram128_run16_eq))

def box5620_15_gram128 : Tree 12 := .close 23 0x92a5a2939263952193212130512051a932965062a132913292313210a295a293a19395a22130a397329692319321
private theorem box5620_15_gram128_checked : box5620_15_gram128.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram127_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram128_run (by decide +kernel)

private def box5620_15_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram127_right.bind (run row5620Orientation.signs 8 0x218681949841982181949184829398329321))).map Grid.toRows)
private def box5620_15_gram129_run0 : Option (Grid 12) := box5620_15_gram129_run0Rows.map Grid.ofRows
private theorem box5620_15_gram129_run0_eq : (box5620_15_gram127_right.bind (run row5620Orientation.signs 8 0x218681949841982181949184829398329321)) = box5620_15_gram129_run0 := by decide +kernel

private def box5620_15_gram129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram129_run0.bind (run row5620Orientation.signs 1 0x2186))).map Grid.toRows)
private def box5620_15_gram129_run8 : Option (Grid 12) := box5620_15_gram129_run8Rows.map Grid.ofRows
private theorem box5620_15_gram129_run8_eq : (box5620_15_gram129_run0.bind (run row5620Orientation.signs 1 0x2186)) = box5620_15_gram129_run8 := by decide +kernel

private theorem box5620_15_gram129_run : box5620_15_gram127_right.bind (run row5620Orientation.signs 9 0x218681949841982181949184829398329321) = box5620_15_gram129_run8 :=
  run_from_eq row5620Orientation.signs 8 1 0x218681949841982181949184829398329321 box5620_15_gram129_run0_eq (box5620_15_gram129_run8_eq)

def box5620_15_gram129 : Tree 12 := .close 9 0x218681949841982181949184829398329321
private theorem box5620_15_gram129_checked : box5620_15_gram129.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram127_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram129_run (by decide +kernel)

def box5620_15_gram127 : Tree 12 := .split 10 0x9184816282939321918481629832829398329321 1 9 (63395990781410) box5620_15_gram128 box5620_15_gram129
private theorem box5620_15_gram127_checked : box5620_15_gram127.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram126_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram127_run box5620_15_gram127_left_eq box5620_15_gram127_right_eq box5620_15_gram128_checked box5620_15_gram129_checked

private def box5620_15_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram126_right.bind (run row5620Orientation.signs 8 0x9184816298328293932191848162983282939321))).map Grid.toRows)
private def box5620_15_gram130_run0 : Option (Grid 12) := box5620_15_gram130_run0Rows.map Grid.ofRows
private theorem box5620_15_gram130_run0_eq : (box5620_15_gram126_right.bind (run row5620Orientation.signs 8 0x9184816298328293932191848162983282939321)) = box5620_15_gram130_run0 := by decide +kernel

private def box5620_15_gram130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram130_run0.bind (run row5620Orientation.signs 2 0x91848162))).map Grid.toRows)
private def box5620_15_gram130_run8 : Option (Grid 12) := box5620_15_gram130_run8Rows.map Grid.ofRows
private theorem box5620_15_gram130_run8_eq : (box5620_15_gram130_run0.bind (run row5620Orientation.signs 2 0x91848162)) = box5620_15_gram130_run8 := by decide +kernel

private theorem box5620_15_gram130_run : box5620_15_gram126_right.bind (run row5620Orientation.signs 10 0x9184816298328293932191848162983282939321) = box5620_15_gram130_run8 :=
  run_from_eq row5620Orientation.signs 8 2 0x9184816298328293932191848162983282939321 box5620_15_gram130_run0_eq (box5620_15_gram130_run8_eq)

private def box5620_15_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram130_run8 0 0 1 9 (63395990781410) false).map Grid.toRows)
private def box5620_15_gram130_left : Option (Grid 12) := box5620_15_gram130_leftRows.map Grid.ofRows
private theorem box5620_15_gram130_left_eq : splitChild? row5620Orientation.signs box5620_15_gram130_run8 0 0 1 9 (63395990781410) false = box5620_15_gram130_left := by decide +kernel

private def box5620_15_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram130_run8 0 0 1 9 (63395990781410) true).map Grid.toRows)
private def box5620_15_gram130_right : Option (Grid 12) := box5620_15_gram130_rightRows.map Grid.ofRows
private theorem box5620_15_gram130_right_eq : splitChild? row5620Orientation.signs box5620_15_gram130_run8 0 0 1 9 (63395990781410) true = box5620_15_gram130_right := by decide +kernel

private def box5620_15_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram130_left.bind (run row5620Orientation.signs 8 0x218442838162429182614321423021303210839632968194619342839263983291328291429198419231403193214321423021303210839632968194926381629832913242914091923190314031932121303210829390639132439193212130329692319321))).map Grid.toRows)
private def box5620_15_gram131_run0 : Option (Grid 12) := box5620_15_gram131_run0Rows.map Grid.ofRows
private theorem box5620_15_gram131_run0_eq : (box5620_15_gram130_left.bind (run row5620Orientation.signs 8 0x218442838162429182614321423021303210839632968194619342839263983291328291429198419231403193214321423021303210839632968194926381629832913242914091923190314031932121303210829390639132439193212130329692319321)) = box5620_15_gram131_run0 := by decide +kernel

private def box5620_15_gram131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram131_run0.bind (run row5620Orientation.signs 8 0x2184428381624291826143214230213032108396329681946193428392639832913282914291984192314031932143214230213032108396329681949263816298329132429140919231903140319321213032108293))).map Grid.toRows)
private def box5620_15_gram131_run8 : Option (Grid 12) := box5620_15_gram131_run8Rows.map Grid.ofRows
private theorem box5620_15_gram131_run8_eq : (box5620_15_gram131_run0.bind (run row5620Orientation.signs 8 0x2184428381624291826143214230213032108396329681946193428392639832913282914291984192314031932143214230213032108396329681949263816298329132429140919231903140319321213032108293)) = box5620_15_gram131_run8 := by decide +kernel

private def box5620_15_gram131_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram131_run8.bind (run row5620Orientation.signs 8 0x21844283816242918261432142302130321083963296819461934283926398329132829142919841923140319321432142302130321083963296819492638162983291324291))).map Grid.toRows)
private def box5620_15_gram131_run16 : Option (Grid 12) := box5620_15_gram131_run16Rows.map Grid.ofRows
private theorem box5620_15_gram131_run16_eq : (box5620_15_gram131_run8.bind (run row5620Orientation.signs 8 0x21844283816242918261432142302130321083963296819461934283926398329132829142919841923140319321432142302130321083963296819492638162983291324291)) = box5620_15_gram131_run16 := by decide +kernel

private def box5620_15_gram131_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram131_run16.bind (run row5620Orientation.signs 8 0x218442838162429182614321423021303210839632968194619342839263983291328291429198419231403193214321423021303210))).map Grid.toRows)
private def box5620_15_gram131_run24 : Option (Grid 12) := box5620_15_gram131_run24Rows.map Grid.ofRows
private theorem box5620_15_gram131_run24_eq : (box5620_15_gram131_run16.bind (run row5620Orientation.signs 8 0x218442838162429182614321423021303210839632968194619342839263983291328291429198419231403193214321423021303210)) = box5620_15_gram131_run24 := by decide +kernel

private def box5620_15_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram131_run24.bind (run row5620Orientation.signs 8 0x2184428381624291826143214230213032108396329681946193428392639832913282914291))).map Grid.toRows)
private def box5620_15_gram131_run32 : Option (Grid 12) := box5620_15_gram131_run32Rows.map Grid.ofRows
private theorem box5620_15_gram131_run32_eq : (box5620_15_gram131_run24.bind (run row5620Orientation.signs 8 0x2184428381624291826143214230213032108396329681946193428392639832913282914291)) = box5620_15_gram131_run32 := by decide +kernel

private def box5620_15_gram131_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram131_run32.bind (run row5620Orientation.signs 8 0x21844283816242918261432142302130321083963296))).map Grid.toRows)
private def box5620_15_gram131_run40 : Option (Grid 12) := box5620_15_gram131_run40Rows.map Grid.ofRows
private theorem box5620_15_gram131_run40_eq : (box5620_15_gram131_run32.bind (run row5620Orientation.signs 8 0x21844283816242918261432142302130321083963296)) = box5620_15_gram131_run40 := by decide +kernel

private def box5620_15_gram131_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram131_run40.bind (run row5620Orientation.signs 3 0x218442838162))).map Grid.toRows)
private def box5620_15_gram131_run48 : Option (Grid 12) := box5620_15_gram131_run48Rows.map Grid.ofRows
private theorem box5620_15_gram131_run48_eq : (box5620_15_gram131_run40.bind (run row5620Orientation.signs 3 0x218442838162)) = box5620_15_gram131_run48 := by decide +kernel

private theorem box5620_15_gram131_run : box5620_15_gram130_left.bind (run row5620Orientation.signs 51 0x218442838162429182614321423021303210839632968194619342839263983291328291429198419231403193214321423021303210839632968194926381629832913242914091923190314031932121303210829390639132439193212130329692319321) = box5620_15_gram131_run48 :=
  run_from_eq row5620Orientation.signs 8 43 0x218442838162429182614321423021303210839632968194619342839263983291328291429198419231403193214321423021303210839632968194926381629832913242914091923190314031932121303210829390639132439193212130329692319321 box5620_15_gram131_run0_eq (run_from_eq row5620Orientation.signs 8 35 0x2184428381624291826143214230213032108396329681946193428392639832913282914291984192314031932143214230213032108396329681949263816298329132429140919231903140319321213032108293 box5620_15_gram131_run8_eq (run_from_eq row5620Orientation.signs 8 27 0x21844283816242918261432142302130321083963296819461934283926398329132829142919841923140319321432142302130321083963296819492638162983291324291 box5620_15_gram131_run16_eq (run_from_eq row5620Orientation.signs 8 19 0x218442838162429182614321423021303210839632968194619342839263983291328291429198419231403193214321423021303210 box5620_15_gram131_run24_eq (run_from_eq row5620Orientation.signs 8 11 0x2184428381624291826143214230213032108396329681946193428392639832913282914291 box5620_15_gram131_run32_eq (run_from_eq row5620Orientation.signs 8 3 0x21844283816242918261432142302130321083963296 box5620_15_gram131_run40_eq (box5620_15_gram131_run48_eq))))))

def box5620_15_gram131 : Tree 12 := .close 51 0x218442838162429182614321423021303210839632968194619342839263983291328291429198419231403193214321423021303210839632968194926381629832913242914091923190314031932121303210829390639132439193212130329692319321
private theorem box5620_15_gram131_checked : box5620_15_gram131.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram130_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram131_run (by decide +kernel)

private def box5620_15_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram130_right.bind (run row5620Orientation.signs 8 0x21868194984198218194829398329321))).map Grid.toRows)
private def box5620_15_gram132_run0 : Option (Grid 12) := box5620_15_gram132_run0Rows.map Grid.ofRows
private theorem box5620_15_gram132_run0_eq : (box5620_15_gram130_right.bind (run row5620Orientation.signs 8 0x21868194984198218194829398329321)) = box5620_15_gram132_run0 := by decide +kernel

private theorem box5620_15_gram132_run : box5620_15_gram130_right.bind (run row5620Orientation.signs 8 0x21868194984198218194829398329321) = box5620_15_gram132_run0 :=
  box5620_15_gram132_run0_eq

def box5620_15_gram132 : Tree 12 := .close 8 0x21868194984198218194829398329321
private theorem box5620_15_gram132_checked : box5620_15_gram132.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram130_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram132_run (by decide +kernel)

def box5620_15_gram130 : Tree 12 := .split 10 0x9184816298328293932191848162983282939321 1 9 (63395990781410) box5620_15_gram131 box5620_15_gram132
private theorem box5620_15_gram130_checked : box5620_15_gram130.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram126_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram130_run box5620_15_gram130_left_eq box5620_15_gram130_right_eq box5620_15_gram131_checked box5620_15_gram132_checked

def box5620_15_gram126 : Tree 12 := .split 8 0x21303210213032102130321021303296 7 9 (-164743236225480) box5620_15_gram127 box5620_15_gram130
theorem box5620_15_gram126_checked : box5620_15_gram126.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram126_run box5620_15_gram126_left_eq box5620_15_gram126_right_eq box5620_15_gram127_checked box5620_15_gram130_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
