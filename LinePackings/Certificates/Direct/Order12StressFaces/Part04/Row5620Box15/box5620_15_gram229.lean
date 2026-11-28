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
private def box5620_15_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram135_right.bind (run row5620Orientation.signs 8 0x21303210213032102130321021303296))).map Grid.toRows)
private def box5620_15_gram229_run0 : Option (Grid 12) := box5620_15_gram229_run0Rows.map Grid.ofRows
private theorem box5620_15_gram229_run0_eq : (box5620_15_gram135_right.bind (run row5620Orientation.signs 8 0x21303210213032102130321021303296)) = box5620_15_gram229_run0 := by decide +kernel

private theorem box5620_15_gram229_run : box5620_15_gram135_right.bind (run row5620Orientation.signs 8 0x21303210213032102130321021303296) = box5620_15_gram229_run0 :=
  box5620_15_gram229_run0_eq

private def box5620_15_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram229_run0 0 0 7 9 (-74831993377562) false).map Grid.toRows)
private def box5620_15_gram229_left : Option (Grid 12) := box5620_15_gram229_leftRows.map Grid.ofRows
private theorem box5620_15_gram229_left_eq : splitChild? row5620Orientation.signs box5620_15_gram229_run0 0 0 7 9 (-74831993377562) false = box5620_15_gram229_left := by decide +kernel

private def box5620_15_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram229_run0 0 0 7 9 (-74831993377562) true).map Grid.toRows)
private def box5620_15_gram229_right : Option (Grid 12) := box5620_15_gram229_rightRows.map Grid.ofRows
private theorem box5620_15_gram229_right_eq : splitChild? row5620Orientation.signs box5620_15_gram229_run0 0 0 7 9 (-74831993377562) true = box5620_15_gram229_right := by decide +kernel

private def box5620_15_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram229_left.bind (run row5620Orientation.signs 8 0x9184816298328293932191848162983282939321))).map Grid.toRows)
private def box5620_15_gram230_run0 : Option (Grid 12) := box5620_15_gram230_run0Rows.map Grid.ofRows
private theorem box5620_15_gram230_run0_eq : (box5620_15_gram229_left.bind (run row5620Orientation.signs 8 0x9184816298328293932191848162983282939321)) = box5620_15_gram230_run0 := by decide +kernel

private def box5620_15_gram230_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram230_run0.bind (run row5620Orientation.signs 2 0x91848162))).map Grid.toRows)
private def box5620_15_gram230_run8 : Option (Grid 12) := box5620_15_gram230_run8Rows.map Grid.ofRows
private theorem box5620_15_gram230_run8_eq : (box5620_15_gram230_run0.bind (run row5620Orientation.signs 2 0x91848162)) = box5620_15_gram230_run8 := by decide +kernel

private theorem box5620_15_gram230_run : box5620_15_gram229_left.bind (run row5620Orientation.signs 10 0x9184816298328293932191848162983282939321) = box5620_15_gram230_run8 :=
  run_from_eq row5620Orientation.signs 8 2 0x9184816298328293932191848162983282939321 box5620_15_gram230_run0_eq (box5620_15_gram230_run8_eq)

private def box5620_15_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram230_run8 0 0 1 9 (63395990781410) false).map Grid.toRows)
private def box5620_15_gram230_left : Option (Grid 12) := box5620_15_gram230_leftRows.map Grid.ofRows
private theorem box5620_15_gram230_left_eq : splitChild? row5620Orientation.signs box5620_15_gram230_run8 0 0 1 9 (63395990781410) false = box5620_15_gram230_left := by decide +kernel

private def box5620_15_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram230_run8 0 0 1 9 (63395990781410) true).map Grid.toRows)
private def box5620_15_gram230_right : Option (Grid 12) := box5620_15_gram230_rightRows.map Grid.ofRows
private theorem box5620_15_gram230_right_eq : splitChild? row5620Orientation.signs box5620_15_gram230_run8 0 0 1 9 (63395990781410) true = box5620_15_gram230_right := by decide +kernel

private def box5620_15_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram230_left.bind (run row5620Orientation.signs 8 0x218442838162429182614321423021303210839632968194619342839263983291328291429198419231403193214321423021303210839632968194926381629832913242914091923190314031932121303210829390639132439193212130329692319321))).map Grid.toRows)
private def box5620_15_gram231_run0 : Option (Grid 12) := box5620_15_gram231_run0Rows.map Grid.ofRows
private theorem box5620_15_gram231_run0_eq : (box5620_15_gram230_left.bind (run row5620Orientation.signs 8 0x218442838162429182614321423021303210839632968194619342839263983291328291429198419231403193214321423021303210839632968194926381629832913242914091923190314031932121303210829390639132439193212130329692319321)) = box5620_15_gram231_run0 := by decide +kernel

private def box5620_15_gram231_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram231_run0.bind (run row5620Orientation.signs 8 0x2184428381624291826143214230213032108396329681946193428392639832913282914291984192314031932143214230213032108396329681949263816298329132429140919231903140319321213032108293))).map Grid.toRows)
private def box5620_15_gram231_run8 : Option (Grid 12) := box5620_15_gram231_run8Rows.map Grid.ofRows
private theorem box5620_15_gram231_run8_eq : (box5620_15_gram231_run0.bind (run row5620Orientation.signs 8 0x2184428381624291826143214230213032108396329681946193428392639832913282914291984192314031932143214230213032108396329681949263816298329132429140919231903140319321213032108293)) = box5620_15_gram231_run8 := by decide +kernel

private def box5620_15_gram231_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram231_run8.bind (run row5620Orientation.signs 8 0x21844283816242918261432142302130321083963296819461934283926398329132829142919841923140319321432142302130321083963296819492638162983291324291))).map Grid.toRows)
private def box5620_15_gram231_run16 : Option (Grid 12) := box5620_15_gram231_run16Rows.map Grid.ofRows
private theorem box5620_15_gram231_run16_eq : (box5620_15_gram231_run8.bind (run row5620Orientation.signs 8 0x21844283816242918261432142302130321083963296819461934283926398329132829142919841923140319321432142302130321083963296819492638162983291324291)) = box5620_15_gram231_run16 := by decide +kernel

private def box5620_15_gram231_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram231_run16.bind (run row5620Orientation.signs 8 0x218442838162429182614321423021303210839632968194619342839263983291328291429198419231403193214321423021303210))).map Grid.toRows)
private def box5620_15_gram231_run24 : Option (Grid 12) := box5620_15_gram231_run24Rows.map Grid.ofRows
private theorem box5620_15_gram231_run24_eq : (box5620_15_gram231_run16.bind (run row5620Orientation.signs 8 0x218442838162429182614321423021303210839632968194619342839263983291328291429198419231403193214321423021303210)) = box5620_15_gram231_run24 := by decide +kernel

private def box5620_15_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram231_run24.bind (run row5620Orientation.signs 8 0x2184428381624291826143214230213032108396329681946193428392639832913282914291))).map Grid.toRows)
private def box5620_15_gram231_run32 : Option (Grid 12) := box5620_15_gram231_run32Rows.map Grid.ofRows
private theorem box5620_15_gram231_run32_eq : (box5620_15_gram231_run24.bind (run row5620Orientation.signs 8 0x2184428381624291826143214230213032108396329681946193428392639832913282914291)) = box5620_15_gram231_run32 := by decide +kernel

private def box5620_15_gram231_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram231_run32.bind (run row5620Orientation.signs 8 0x21844283816242918261432142302130321083963296))).map Grid.toRows)
private def box5620_15_gram231_run40 : Option (Grid 12) := box5620_15_gram231_run40Rows.map Grid.ofRows
private theorem box5620_15_gram231_run40_eq : (box5620_15_gram231_run32.bind (run row5620Orientation.signs 8 0x21844283816242918261432142302130321083963296)) = box5620_15_gram231_run40 := by decide +kernel

private def box5620_15_gram231_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram231_run40.bind (run row5620Orientation.signs 3 0x218442838162))).map Grid.toRows)
private def box5620_15_gram231_run48 : Option (Grid 12) := box5620_15_gram231_run48Rows.map Grid.ofRows
private theorem box5620_15_gram231_run48_eq : (box5620_15_gram231_run40.bind (run row5620Orientation.signs 3 0x218442838162)) = box5620_15_gram231_run48 := by decide +kernel

private theorem box5620_15_gram231_run : box5620_15_gram230_left.bind (run row5620Orientation.signs 51 0x218442838162429182614321423021303210839632968194619342839263983291328291429198419231403193214321423021303210839632968194926381629832913242914091923190314031932121303210829390639132439193212130329692319321) = box5620_15_gram231_run48 :=
  run_from_eq row5620Orientation.signs 8 43 0x218442838162429182614321423021303210839632968194619342839263983291328291429198419231403193214321423021303210839632968194926381629832913242914091923190314031932121303210829390639132439193212130329692319321 box5620_15_gram231_run0_eq (run_from_eq row5620Orientation.signs 8 35 0x2184428381624291826143214230213032108396329681946193428392639832913282914291984192314031932143214230213032108396329681949263816298329132429140919231903140319321213032108293 box5620_15_gram231_run8_eq (run_from_eq row5620Orientation.signs 8 27 0x21844283816242918261432142302130321083963296819461934283926398329132829142919841923140319321432142302130321083963296819492638162983291324291 box5620_15_gram231_run16_eq (run_from_eq row5620Orientation.signs 8 19 0x218442838162429182614321423021303210839632968194619342839263983291328291429198419231403193214321423021303210 box5620_15_gram231_run24_eq (run_from_eq row5620Orientation.signs 8 11 0x2184428381624291826143214230213032108396329681946193428392639832913282914291 box5620_15_gram231_run32_eq (run_from_eq row5620Orientation.signs 8 3 0x21844283816242918261432142302130321083963296 box5620_15_gram231_run40_eq (box5620_15_gram231_run48_eq))))))

def box5620_15_gram231 : Tree 12 := .close 51 0x218442838162429182614321423021303210839632968194619342839263983291328291429198419231403193214321423021303210839632968194926381629832913242914091923190314031932121303210829390639132439193212130329692319321
private theorem box5620_15_gram231_checked : box5620_15_gram231.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram230_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram231_run (by decide +kernel)

private def box5620_15_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram230_right.bind (run row5620Orientation.signs 8 0x21868194984198218194829398329321))).map Grid.toRows)
private def box5620_15_gram232_run0 : Option (Grid 12) := box5620_15_gram232_run0Rows.map Grid.ofRows
private theorem box5620_15_gram232_run0_eq : (box5620_15_gram230_right.bind (run row5620Orientation.signs 8 0x21868194984198218194829398329321)) = box5620_15_gram232_run0 := by decide +kernel

private theorem box5620_15_gram232_run : box5620_15_gram230_right.bind (run row5620Orientation.signs 8 0x21868194984198218194829398329321) = box5620_15_gram232_run0 :=
  box5620_15_gram232_run0_eq

def box5620_15_gram232 : Tree 12 := .close 8 0x21868194984198218194829398329321
private theorem box5620_15_gram232_checked : box5620_15_gram232.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram230_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram232_run (by decide +kernel)

def box5620_15_gram230 : Tree 12 := .split 10 0x9184816298328293932191848162983282939321 1 9 (63395990781410) box5620_15_gram231 box5620_15_gram232
private theorem box5620_15_gram230_checked : box5620_15_gram230.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram229_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram230_run box5620_15_gram230_left_eq box5620_15_gram230_right_eq box5620_15_gram231_checked box5620_15_gram232_checked

private def box5620_15_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram229_right.bind (run row5620Orientation.signs 8 0x9184816298328293932191848162983282939321))).map Grid.toRows)
private def box5620_15_gram233_run0 : Option (Grid 12) := box5620_15_gram233_run0Rows.map Grid.ofRows
private theorem box5620_15_gram233_run0_eq : (box5620_15_gram229_right.bind (run row5620Orientation.signs 8 0x9184816298328293932191848162983282939321)) = box5620_15_gram233_run0 := by decide +kernel

private def box5620_15_gram233_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram233_run0.bind (run row5620Orientation.signs 2 0x91848162))).map Grid.toRows)
private def box5620_15_gram233_run8 : Option (Grid 12) := box5620_15_gram233_run8Rows.map Grid.ofRows
private theorem box5620_15_gram233_run8_eq : (box5620_15_gram233_run0.bind (run row5620Orientation.signs 2 0x91848162)) = box5620_15_gram233_run8 := by decide +kernel

private theorem box5620_15_gram233_run : box5620_15_gram229_right.bind (run row5620Orientation.signs 10 0x9184816298328293932191848162983282939321) = box5620_15_gram233_run8 :=
  run_from_eq row5620Orientation.signs 8 2 0x9184816298328293932191848162983282939321 box5620_15_gram233_run0_eq (box5620_15_gram233_run8_eq)

private def box5620_15_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram233_run8 0 0 1 9 (63395990781410) false).map Grid.toRows)
private def box5620_15_gram233_left : Option (Grid 12) := box5620_15_gram233_leftRows.map Grid.ofRows
private theorem box5620_15_gram233_left_eq : splitChild? row5620Orientation.signs box5620_15_gram233_run8 0 0 1 9 (63395990781410) false = box5620_15_gram233_left := by decide +kernel

private def box5620_15_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram233_run8 0 0 1 9 (63395990781410) true).map Grid.toRows)
private def box5620_15_gram233_right : Option (Grid 12) := box5620_15_gram233_rightRows.map Grid.ofRows
private theorem box5620_15_gram233_right_eq : splitChild? row5620Orientation.signs box5620_15_gram233_run8 0 0 1 9 (63395990781410) true = box5620_15_gram233_right := by decide +kernel

private def box5620_15_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram233_left.bind (run row5620Orientation.signs 8 0x218442838162429182614321423021303210839632968194619342839263983291328291429198419231403193214321423021303210839632968194926381629832913242914091923190314031932121303210829390639132439193212130329692319321))).map Grid.toRows)
private def box5620_15_gram234_run0 : Option (Grid 12) := box5620_15_gram234_run0Rows.map Grid.ofRows
private theorem box5620_15_gram234_run0_eq : (box5620_15_gram233_left.bind (run row5620Orientation.signs 8 0x218442838162429182614321423021303210839632968194619342839263983291328291429198419231403193214321423021303210839632968194926381629832913242914091923190314031932121303210829390639132439193212130329692319321)) = box5620_15_gram234_run0 := by decide +kernel

private def box5620_15_gram234_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram234_run0.bind (run row5620Orientation.signs 8 0x2184428381624291826143214230213032108396329681946193428392639832913282914291984192314031932143214230213032108396329681949263816298329132429140919231903140319321213032108293))).map Grid.toRows)
private def box5620_15_gram234_run8 : Option (Grid 12) := box5620_15_gram234_run8Rows.map Grid.ofRows
private theorem box5620_15_gram234_run8_eq : (box5620_15_gram234_run0.bind (run row5620Orientation.signs 8 0x2184428381624291826143214230213032108396329681946193428392639832913282914291984192314031932143214230213032108396329681949263816298329132429140919231903140319321213032108293)) = box5620_15_gram234_run8 := by decide +kernel

private def box5620_15_gram234_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram234_run8.bind (run row5620Orientation.signs 8 0x21844283816242918261432142302130321083963296819461934283926398329132829142919841923140319321432142302130321083963296819492638162983291324291))).map Grid.toRows)
private def box5620_15_gram234_run16 : Option (Grid 12) := box5620_15_gram234_run16Rows.map Grid.ofRows
private theorem box5620_15_gram234_run16_eq : (box5620_15_gram234_run8.bind (run row5620Orientation.signs 8 0x21844283816242918261432142302130321083963296819461934283926398329132829142919841923140319321432142302130321083963296819492638162983291324291)) = box5620_15_gram234_run16 := by decide +kernel

private def box5620_15_gram234_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram234_run16.bind (run row5620Orientation.signs 8 0x218442838162429182614321423021303210839632968194619342839263983291328291429198419231403193214321423021303210))).map Grid.toRows)
private def box5620_15_gram234_run24 : Option (Grid 12) := box5620_15_gram234_run24Rows.map Grid.ofRows
private theorem box5620_15_gram234_run24_eq : (box5620_15_gram234_run16.bind (run row5620Orientation.signs 8 0x218442838162429182614321423021303210839632968194619342839263983291328291429198419231403193214321423021303210)) = box5620_15_gram234_run24 := by decide +kernel

private def box5620_15_gram234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram234_run24.bind (run row5620Orientation.signs 8 0x2184428381624291826143214230213032108396329681946193428392639832913282914291))).map Grid.toRows)
private def box5620_15_gram234_run32 : Option (Grid 12) := box5620_15_gram234_run32Rows.map Grid.ofRows
private theorem box5620_15_gram234_run32_eq : (box5620_15_gram234_run24.bind (run row5620Orientation.signs 8 0x2184428381624291826143214230213032108396329681946193428392639832913282914291)) = box5620_15_gram234_run32 := by decide +kernel

private def box5620_15_gram234_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram234_run32.bind (run row5620Orientation.signs 8 0x21844283816242918261432142302130321083963296))).map Grid.toRows)
private def box5620_15_gram234_run40 : Option (Grid 12) := box5620_15_gram234_run40Rows.map Grid.ofRows
private theorem box5620_15_gram234_run40_eq : (box5620_15_gram234_run32.bind (run row5620Orientation.signs 8 0x21844283816242918261432142302130321083963296)) = box5620_15_gram234_run40 := by decide +kernel

private def box5620_15_gram234_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram234_run40.bind (run row5620Orientation.signs 3 0x218442838162))).map Grid.toRows)
private def box5620_15_gram234_run48 : Option (Grid 12) := box5620_15_gram234_run48Rows.map Grid.ofRows
private theorem box5620_15_gram234_run48_eq : (box5620_15_gram234_run40.bind (run row5620Orientation.signs 3 0x218442838162)) = box5620_15_gram234_run48 := by decide +kernel

private theorem box5620_15_gram234_run : box5620_15_gram233_left.bind (run row5620Orientation.signs 51 0x218442838162429182614321423021303210839632968194619342839263983291328291429198419231403193214321423021303210839632968194926381629832913242914091923190314031932121303210829390639132439193212130329692319321) = box5620_15_gram234_run48 :=
  run_from_eq row5620Orientation.signs 8 43 0x218442838162429182614321423021303210839632968194619342839263983291328291429198419231403193214321423021303210839632968194926381629832913242914091923190314031932121303210829390639132439193212130329692319321 box5620_15_gram234_run0_eq (run_from_eq row5620Orientation.signs 8 35 0x2184428381624291826143214230213032108396329681946193428392639832913282914291984192314031932143214230213032108396329681949263816298329132429140919231903140319321213032108293 box5620_15_gram234_run8_eq (run_from_eq row5620Orientation.signs 8 27 0x21844283816242918261432142302130321083963296819461934283926398329132829142919841923140319321432142302130321083963296819492638162983291324291 box5620_15_gram234_run16_eq (run_from_eq row5620Orientation.signs 8 19 0x218442838162429182614321423021303210839632968194619342839263983291328291429198419231403193214321423021303210 box5620_15_gram234_run24_eq (run_from_eq row5620Orientation.signs 8 11 0x2184428381624291826143214230213032108396329681946193428392639832913282914291 box5620_15_gram234_run32_eq (run_from_eq row5620Orientation.signs 8 3 0x21844283816242918261432142302130321083963296 box5620_15_gram234_run40_eq (box5620_15_gram234_run48_eq))))))

def box5620_15_gram234 : Tree 12 := .close 51 0x218442838162429182614321423021303210839632968194619342839263983291328291429198419231403193214321423021303210839632968194926381629832913242914091923190314031932121303210829390639132439193212130329692319321
private theorem box5620_15_gram234_checked : box5620_15_gram234.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram233_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram234_run (by decide +kernel)

private def box5620_15_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram233_right.bind (run row5620Orientation.signs 8 0x21868194984198218194829398329321))).map Grid.toRows)
private def box5620_15_gram235_run0 : Option (Grid 12) := box5620_15_gram235_run0Rows.map Grid.ofRows
private theorem box5620_15_gram235_run0_eq : (box5620_15_gram233_right.bind (run row5620Orientation.signs 8 0x21868194984198218194829398329321)) = box5620_15_gram235_run0 := by decide +kernel

private theorem box5620_15_gram235_run : box5620_15_gram233_right.bind (run row5620Orientation.signs 8 0x21868194984198218194829398329321) = box5620_15_gram235_run0 :=
  box5620_15_gram235_run0_eq

def box5620_15_gram235 : Tree 12 := .close 8 0x21868194984198218194829398329321
private theorem box5620_15_gram235_checked : box5620_15_gram235.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram233_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram235_run (by decide +kernel)

def box5620_15_gram233 : Tree 12 := .split 10 0x9184816298328293932191848162983282939321 1 9 (63395990781410) box5620_15_gram234 box5620_15_gram235
private theorem box5620_15_gram233_checked : box5620_15_gram233.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram229_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram233_run box5620_15_gram233_left_eq box5620_15_gram233_right_eq box5620_15_gram234_checked box5620_15_gram235_checked

def box5620_15_gram229 : Tree 12 := .split 8 0x21303210213032102130321021303296 7 9 (-74831993377562) box5620_15_gram230 box5620_15_gram233
theorem box5620_15_gram229_checked : box5620_15_gram229.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram135_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram229_run box5620_15_gram229_left_eq box5620_15_gram229_right_eq box5620_15_gram230_checked box5620_15_gram233_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
