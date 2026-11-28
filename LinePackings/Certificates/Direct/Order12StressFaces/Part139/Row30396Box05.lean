module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30396 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30396_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30396Pattern row30396Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box30396_5_start : Option (Grid 12) := box30396_5_startRows.map Grid.ofRows
private theorem box30396_5_start_eq : (some (angleStart row30396Pattern row30396Cuts (206373934487043, 206743370393976))) = box30396_5_start := by decide +kernel

private def box30396_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_5_start.bind (run row30396Orientation.signs 9 0x6032326075b943a8a984a384a2637263a063))).map Grid.toRows)
private def box30396_5_gram0_run0 : Option (Grid 12) := box30396_5_gram0_run0Rows.map Grid.ofRows
private theorem box30396_5_gram0_run0_eq : (box30396_5_start.bind (run row30396Orientation.signs 9 0x6032326075b943a8a984a384a2637263a063)) = box30396_5_gram0_run0 := by decide +kernel

private theorem box30396_5_gram0_run : box30396_5_start.bind (run row30396Orientation.signs 9 0x6032326075b943a8a984a384a2637263a063) = box30396_5_gram0_run0 :=
  box30396_5_gram0_run0_eq

private def box30396_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_5_gram0_run0 0 0 0 6 (68456058562649) false).map Grid.toRows)
private def box30396_5_gram0_left : Option (Grid 12) := box30396_5_gram0_leftRows.map Grid.ofRows
private theorem box30396_5_gram0_left_eq : splitChild? row30396Orientation.signs box30396_5_gram0_run0 0 0 0 6 (68456058562649) false = box30396_5_gram0_left := by decide +kernel

private def box30396_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_5_gram0_run0 0 0 0 6 (68456058562649) true).map Grid.toRows)
private def box30396_5_gram0_right : Option (Grid 12) := box30396_5_gram0_rightRows.map Grid.ofRows
private theorem box30396_5_gram0_right_eq : splitChild? row30396Orientation.signs box30396_5_gram0_run0 0 0 0 6 (68456058562649) true = box30396_5_gram0_right := by decide +kernel

private def box30396_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_5_gram0_left.bind (run row30396Orientation.signs 5 0x40818093906390866120))).map Grid.toRows)
private def box30396_5_gram1_run0 : Option (Grid 12) := box30396_5_gram1_run0Rows.map Grid.ofRows
private theorem box30396_5_gram1_run0_eq : (box30396_5_gram0_left.bind (run row30396Orientation.signs 5 0x40818093906390866120)) = box30396_5_gram1_run0 := by decide +kernel

private theorem box30396_5_gram1_run : box30396_5_gram0_left.bind (run row30396Orientation.signs 5 0x40818093906390866120) = box30396_5_gram1_run0 :=
  box30396_5_gram1_run0_eq

private def box30396_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_5_gram1_run0 0 0 0 6 (44801330017714) false).map Grid.toRows)
private def box30396_5_gram1_left : Option (Grid 12) := box30396_5_gram1_leftRows.map Grid.ofRows
private theorem box30396_5_gram1_left_eq : splitChild? row30396Orientation.signs box30396_5_gram1_run0 0 0 0 6 (44801330017714) false = box30396_5_gram1_left := by decide +kernel

private def box30396_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_5_gram1_run0 0 0 0 6 (44801330017714) true).map Grid.toRows)
private def box30396_5_gram1_right : Option (Grid 12) := box30396_5_gram1_rightRows.map Grid.ofRows
private theorem box30396_5_gram1_right_eq : splitChild? row30396Orientation.signs box30396_5_gram1_run0 0 0 0 6 (44801330017714) true = box30396_5_gram1_right := by decide +kernel

private def box30396_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_5_gram1_left.bind (run row30396Orientation.signs 20 0xb041b163b3a7b6a4ba92a26042a6a084a9634063b092a36161803180316043968093906364806180))).map Grid.toRows)
private def box30396_5_gram2_run0 : Option (Grid 12) := box30396_5_gram2_run0Rows.map Grid.ofRows
private theorem box30396_5_gram2_run0_eq : (box30396_5_gram1_left.bind (run row30396Orientation.signs 20 0xb041b163b3a7b6a4ba92a26042a6a084a9634063b092a36161803180316043968093906364806180)) = box30396_5_gram2_run0 := by decide +kernel

private theorem box30396_5_gram2_run : box30396_5_gram1_left.bind (run row30396Orientation.signs 20 0xb041b163b3a7b6a4ba92a26042a6a084a9634063b092a36161803180316043968093906364806180) = box30396_5_gram2_run0 :=
  box30396_5_gram2_run0_eq

private def box30396_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_5_gram2_run0 0 0 0 6 (32973965745247) false).map Grid.toRows)
private def box30396_5_gram2_left : Option (Grid 12) := box30396_5_gram2_leftRows.map Grid.ofRows
private theorem box30396_5_gram2_left_eq : splitChild? row30396Orientation.signs box30396_5_gram2_run0 0 0 0 6 (32973965745247) false = box30396_5_gram2_left := by decide +kernel

private def box30396_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_5_gram2_run0 0 0 0 6 (32973965745247) true).map Grid.toRows)
private def box30396_5_gram2_right : Option (Grid 12) := box30396_5_gram2_rightRows.map Grid.ofRows
private theorem box30396_5_gram2_right_eq : splitChild? row30396Orientation.signs box30396_5_gram2_run0 0 0 0 6 (32973965745247) true = box30396_5_gram2_right := by decide +kernel

private def box30396_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_5_gram2_left.bind (run row30396Orientation.signs 32 0xb670b630763070b9b3a7b097b6a4ba73b0637063ba9276a1a361b041b360a260716031607130b3a7928671b5b6a476a370a3a9638263b163906370634063ba436143a062a3616180b3604360826032603160b6406430))).map Grid.toRows)
private def box30396_5_gram3_run0 : Option (Grid 12) := box30396_5_gram3_run0Rows.map Grid.ofRows
private theorem box30396_5_gram3_run0_eq : (box30396_5_gram2_left.bind (run row30396Orientation.signs 32 0xb670b630763070b9b3a7b097b6a4ba73b0637063ba9276a1a361b041b360a260716031607130b3a7928671b5b6a476a370a3a9638263b163906370634063ba436143a062a3616180b3604360826032603160b6406430)) = box30396_5_gram3_run0 := by decide +kernel

private def box30396_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_5_gram3_run0.bind (run row30396Orientation.signs 11 0xb670b630763070b9b3a7b097b6a4ba73b0637063ba92))).map Grid.toRows)
private def box30396_5_gram3_run32 : Option (Grid 12) := box30396_5_gram3_run32Rows.map Grid.ofRows
private theorem box30396_5_gram3_run32_eq : (box30396_5_gram3_run0.bind (run row30396Orientation.signs 11 0xb670b630763070b9b3a7b097b6a4ba73b0637063ba92)) = box30396_5_gram3_run32 := by decide +kernel

private theorem box30396_5_gram3_run : box30396_5_gram2_left.bind (run row30396Orientation.signs 43 0xb670b630763070b9b3a7b097b6a4ba73b0637063ba9276a1a361b041b360a260716031607130b3a7928671b5b6a476a370a3a9638263b163906370634063ba436143a062a3616180b3604360826032603160b6406430) = box30396_5_gram3_run32 :=
  run_from_eq row30396Orientation.signs 32 11 0xb670b630763070b9b3a7b097b6a4ba73b0637063ba9276a1a361b041b360a260716031607130b3a7928671b5b6a476a370a3a9638263b163906370634063ba436143a062a3616180b3604360826032603160b6406430 box30396_5_gram3_run0_eq (box30396_5_gram3_run32_eq)

def box30396_5_gram3 : Tree 12 := .close 43 0xb670b630763070b9b3a7b097b6a4ba73b0637063ba9276a1a361b041b360a260716031607130b3a7928671b5b6a476a370a3a9638263b163906370634063ba436143a062a3616180b3604360826032603160b6406430
private theorem box30396_5_gram3_checked : box30396_5_gram3.checkToFrom row30396Orientation.signs (fun _ => false) box30396_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box30396_5_gram3_run (by decide +kernel)

private def box30396_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_5_gram2_right.bind (run row30396Orientation.signs 32 0xb673b392b63276a17160b3a771b671b5b285b8a4b6a4ba737063ba43b392b632b13276a1a36161802180716031607130b3a7928671b576a38093826390637063ba438243b392a36161809260326031602160))).map Grid.toRows)
private def box30396_5_gram4_run0 : Option (Grid 12) := box30396_5_gram4_run0Rows.map Grid.ofRows
private theorem box30396_5_gram4_run0_eq : (box30396_5_gram2_right.bind (run row30396Orientation.signs 32 0xb673b392b63276a17160b3a771b671b5b285b8a4b6a4ba737063ba43b392b632b13276a1a36161802180716031607130b3a7928671b576a38093826390637063ba438243b392a36161809260326031602160)) = box30396_5_gram4_run0 := by decide +kernel

private def box30396_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_5_gram4_run0.bind (run row30396Orientation.signs 9 0xb673b392b63276a17160b3a771b671b5b285))).map Grid.toRows)
private def box30396_5_gram4_run32 : Option (Grid 12) := box30396_5_gram4_run32Rows.map Grid.ofRows
private theorem box30396_5_gram4_run32_eq : (box30396_5_gram4_run0.bind (run row30396Orientation.signs 9 0xb673b392b63276a17160b3a771b671b5b285)) = box30396_5_gram4_run32 := by decide +kernel

private theorem box30396_5_gram4_run : box30396_5_gram2_right.bind (run row30396Orientation.signs 41 0xb673b392b63276a17160b3a771b671b5b285b8a4b6a4ba737063ba43b392b632b13276a1a36161802180716031607130b3a7928671b576a38093826390637063ba438243b392a36161809260326031602160) = box30396_5_gram4_run32 :=
  run_from_eq row30396Orientation.signs 32 9 0xb673b392b63276a17160b3a771b671b5b285b8a4b6a4ba737063ba43b392b632b13276a1a36161802180716031607130b3a7928671b576a38093826390637063ba438243b392a36161809260326031602160 box30396_5_gram4_run0_eq (box30396_5_gram4_run32_eq)

def box30396_5_gram4 : Tree 12 := .close 41 0xb673b392b63276a17160b3a771b671b5b285b8a4b6a4ba737063ba43b392b632b13276a1a36161802180716031607130b3a7928671b576a38093826390637063ba438243b392a36161809260326031602160
private theorem box30396_5_gram4_checked : box30396_5_gram4.checkToFrom row30396Orientation.signs (fun _ => false) box30396_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box30396_5_gram4_run (by decide +kernel)

def box30396_5_gram2 : Tree 12 := .split 20 0xb041b163b3a7b6a4ba92a26042a6a084a9634063b092a36161803180316043968093906364806180 0 6 (32973965745247) box30396_5_gram3 box30396_5_gram4
private theorem box30396_5_gram2_checked : box30396_5_gram2.checkToFrom row30396Orientation.signs (fun _ => false) box30396_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box30396_5_gram2_run box30396_5_gram2_left_eq box30396_5_gram2_right_eq box30396_5_gram3_checked box30396_5_gram4_checked

private def box30396_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_5_gram1_right.bind (run row30396Orientation.signs 12 0x928671b5b195826391806180829380939063706332607630))).map Grid.toRows)
private def box30396_5_gram5_run0 : Option (Grid 12) := box30396_5_gram5_run0Rows.map Grid.ofRows
private theorem box30396_5_gram5_run0_eq : (box30396_5_gram1_right.bind (run row30396Orientation.signs 12 0x928671b5b195826391806180829380939063706332607630)) = box30396_5_gram5_run0 := by decide +kernel

private theorem box30396_5_gram5_run : box30396_5_gram1_right.bind (run row30396Orientation.signs 12 0x928671b5b195826391806180829380939063706332607630) = box30396_5_gram5_run0 :=
  box30396_5_gram5_run0_eq

private def box30396_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_5_gram5_run0 0 0 0 6 (56628694290181) false).map Grid.toRows)
private def box30396_5_gram5_left : Option (Grid 12) := box30396_5_gram5_leftRows.map Grid.ofRows
private theorem box30396_5_gram5_left_eq : splitChild? row30396Orientation.signs box30396_5_gram5_run0 0 0 0 6 (56628694290181) false = box30396_5_gram5_left := by decide +kernel

private def box30396_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_5_gram5_run0 0 0 0 6 (56628694290181) true).map Grid.toRows)
private def box30396_5_gram5_right : Option (Grid 12) := box30396_5_gram5_rightRows.map Grid.ofRows
private theorem box30396_5_gram5_right_eq : splitChild? row30396Orientation.signs box30396_5_gram5_run0 0 0 0 6 (56628694290181) true = box30396_5_gram5_right := by decide +kernel

private def box30396_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_5_gram5_left.bind (run row30396Orientation.signs 27 0xb285b8a4b2a3ba73a263b892b392ba32a36161803180a3b7b3a79286b285b8a48093ba7382639063ba43b892b392a361618032603160))).map Grid.toRows)
private def box30396_5_gram6_run0 : Option (Grid 12) := box30396_5_gram6_run0Rows.map Grid.ofRows
private theorem box30396_5_gram6_run0_eq : (box30396_5_gram5_left.bind (run row30396Orientation.signs 27 0xb285b8a4b2a3ba73a263b892b392ba32a36161803180a3b7b3a79286b285b8a48093ba7382639063ba43b892b392a361618032603160)) = box30396_5_gram6_run0 := by decide +kernel

private theorem box30396_5_gram6_run : box30396_5_gram5_left.bind (run row30396Orientation.signs 27 0xb285b8a4b2a3ba73a263b892b392ba32a36161803180a3b7b3a79286b285b8a48093ba7382639063ba43b892b392a361618032603160) = box30396_5_gram6_run0 :=
  box30396_5_gram6_run0_eq

def box30396_5_gram6 : Tree 12 := .close 27 0xb285b8a4b2a3ba73a263b892b392ba32a36161803180a3b7b3a79286b285b8a48093ba7382639063ba43b892b392a361618032603160
private theorem box30396_5_gram6_checked : box30396_5_gram6.checkToFrom row30396Orientation.signs (fun _ => false) box30396_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box30396_5_gram6_run (by decide +kernel)

private def box30396_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_5_gram5_right.bind (run row30396Orientation.signs 18 0x32a7a263726376a1a36161803160713072b9a3b780939063ba43b392a361618032603160))).map Grid.toRows)
private def box30396_5_gram7_run0 : Option (Grid 12) := box30396_5_gram7_run0Rows.map Grid.ofRows
private theorem box30396_5_gram7_run0_eq : (box30396_5_gram5_right.bind (run row30396Orientation.signs 18 0x32a7a263726376a1a36161803160713072b9a3b780939063ba43b392a361618032603160)) = box30396_5_gram7_run0 := by decide +kernel

private theorem box30396_5_gram7_run : box30396_5_gram5_right.bind (run row30396Orientation.signs 18 0x32a7a263726376a1a36161803160713072b9a3b780939063ba43b392a361618032603160) = box30396_5_gram7_run0 :=
  box30396_5_gram7_run0_eq

def box30396_5_gram7 : Tree 12 := .close 18 0x32a7a263726376a1a36161803160713072b9a3b780939063ba43b392a361618032603160
private theorem box30396_5_gram7_checked : box30396_5_gram7.checkToFrom row30396Orientation.signs (fun _ => false) box30396_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box30396_5_gram7_run (by decide +kernel)

def box30396_5_gram5 : Tree 12 := .split 12 0x928671b5b195826391806180829380939063706332607630 0 6 (56628694290181) box30396_5_gram6 box30396_5_gram7
private theorem box30396_5_gram5_checked : box30396_5_gram5.checkToFrom row30396Orientation.signs (fun _ => false) box30396_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box30396_5_gram5_run box30396_5_gram5_left_eq box30396_5_gram5_right_eq box30396_5_gram6_checked box30396_5_gram7_checked

def box30396_5_gram1 : Tree 12 := .split 5 0x40818093906390866120 0 6 (44801330017714) box30396_5_gram2 box30396_5_gram5
private theorem box30396_5_gram1_checked : box30396_5_gram1.checkToFrom row30396Orientation.signs (fun _ => false) box30396_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box30396_5_gram1_run box30396_5_gram1_left_eq box30396_5_gram1_right_eq box30396_5_gram2_checked box30396_5_gram5_checked

private def box30396_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_5_gram0_right.bind (run row30396Orientation.signs 27 0xa08480939063b39260324081618072b99286809382639063326060323260218682636032a08161803260908682938063603232606120))).map Grid.toRows)
private def box30396_5_gram8_run0 : Option (Grid 12) := box30396_5_gram8_run0Rows.map Grid.ofRows
private theorem box30396_5_gram8_run0_eq : (box30396_5_gram0_right.bind (run row30396Orientation.signs 27 0xa08480939063b39260324081618072b99286809382639063326060323260218682636032a08161803260908682938063603232606120)) = box30396_5_gram8_run0 := by decide +kernel

private theorem box30396_5_gram8_run : box30396_5_gram0_right.bind (run row30396Orientation.signs 27 0xa08480939063b39260324081618072b99286809382639063326060323260218682636032a08161803260908682938063603232606120) = box30396_5_gram8_run0 :=
  box30396_5_gram8_run0_eq

private def box30396_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_5_gram8_run0 0 0 0 6 (86197672158970) false).map Grid.toRows)
private def box30396_5_gram8_left : Option (Grid 12) := box30396_5_gram8_leftRows.map Grid.ofRows
private theorem box30396_5_gram8_left_eq : splitChild? row30396Orientation.signs box30396_5_gram8_run0 0 0 0 6 (86197672158970) false = box30396_5_gram8_left := by decide +kernel

private def box30396_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_5_gram8_run0 0 0 0 6 (86197672158970) true).map Grid.toRows)
private def box30396_5_gram8_right : Option (Grid 12) := box30396_5_gram8_rightRows.map Grid.ofRows
private theorem box30396_5_gram8_right_eq : splitChild? row30396Orientation.signs box30396_5_gram8_run0 0 0 0 6 (86197672158970) true = box30396_5_gram8_right := by decide +kernel

private def box30396_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_5_gram8_left.bind (run row30396Orientation.signs 32 0x763276a1712072b932b770a671b5b285b8a47263a06370637592b392a372ba329732763276a1713075b972b9a3b79586b295b1957095a084a273a26372637063b8926592b392509265825062713276a14081658091806180713072b9a3b79286826390638063ba43b39271327032a36132603160216076306120))).map Grid.toRows)
private def box30396_5_gram9_run0 : Option (Grid 12) := box30396_5_gram9_run0Rows.map Grid.ofRows
private theorem box30396_5_gram9_run0_eq : (box30396_5_gram8_left.bind (run row30396Orientation.signs 32 0x763276a1712072b932b770a671b5b285b8a47263a06370637592b392a372ba329732763276a1713075b972b9a3b79586b295b1957095a084a273a26372637063b8926592b392509265825062713276a14081658091806180713072b9a3b79286826390638063ba43b39271327032a36132603160216076306120)) = box30396_5_gram9_run0 := by decide +kernel

private def box30396_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_5_gram9_run0.bind (run row30396Orientation.signs 29 0x763276a1712072b932b770a671b5b285b8a47263a06370637592b392a372ba329732763276a1713075b972b9a3b79586b295b1957095a084a273))).map Grid.toRows)
private def box30396_5_gram9_run32 : Option (Grid 12) := box30396_5_gram9_run32Rows.map Grid.ofRows
private theorem box30396_5_gram9_run32_eq : (box30396_5_gram9_run0.bind (run row30396Orientation.signs 29 0x763276a1712072b932b770a671b5b285b8a47263a06370637592b392a372ba329732763276a1713075b972b9a3b79586b295b1957095a084a273)) = box30396_5_gram9_run32 := by decide +kernel

private theorem box30396_5_gram9_run : box30396_5_gram8_left.bind (run row30396Orientation.signs 61 0x763276a1712072b932b770a671b5b285b8a47263a06370637592b392a372ba329732763276a1713075b972b9a3b79586b295b1957095a084a273a26372637063b8926592b392509265825062713276a14081658091806180713072b9a3b79286826390638063ba43b39271327032a36132603160216076306120) = box30396_5_gram9_run32 :=
  run_from_eq row30396Orientation.signs 32 29 0x763276a1712072b932b770a671b5b285b8a47263a06370637592b392a372ba329732763276a1713075b972b9a3b79586b295b1957095a084a273a26372637063b8926592b392509265825062713276a14081658091806180713072b9a3b79286826390638063ba43b39271327032a36132603160216076306120 box30396_5_gram9_run0_eq (box30396_5_gram9_run32_eq)

def box30396_5_gram9 : Tree 12 := .close 61 0x763276a1712072b932b770a671b5b285b8a47263a06370637592b392a372ba329732763276a1713075b972b9a3b79586b295b1957095a084a273a26372637063b8926592b392509265825062713276a14081658091806180713072b9a3b79286826390638063ba43b39271327032a36132603160216076306120
private theorem box30396_5_gram9_checked : box30396_5_gram9.checkToFrom row30396Orientation.signs (fun _ => false) box30396_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box30396_5_gram9_run (by decide +kernel)

private def box30396_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_5_gram8_right.bind (run row30396Orientation.signs 31 0xb2737263b39276a16180326071306120312092862186b285b8a48093826390637063b892ba3271326032a861a3616180a260826032603160216076306120))).map Grid.toRows)
private def box30396_5_gram10_run0 : Option (Grid 12) := box30396_5_gram10_run0Rows.map Grid.ofRows
private theorem box30396_5_gram10_run0_eq : (box30396_5_gram8_right.bind (run row30396Orientation.signs 31 0xb2737263b39276a16180326071306120312092862186b285b8a48093826390637063b892ba3271326032a861a3616180a260826032603160216076306120)) = box30396_5_gram10_run0 := by decide +kernel

private theorem box30396_5_gram10_run : box30396_5_gram8_right.bind (run row30396Orientation.signs 31 0xb2737263b39276a16180326071306120312092862186b285b8a48093826390637063b892ba3271326032a861a3616180a260826032603160216076306120) = box30396_5_gram10_run0 :=
  box30396_5_gram10_run0_eq

def box30396_5_gram10 : Tree 12 := .close 31 0xb2737263b39276a16180326071306120312092862186b285b8a48093826390637063b892ba3271326032a861a3616180a260826032603160216076306120
private theorem box30396_5_gram10_checked : box30396_5_gram10.checkToFrom row30396Orientation.signs (fun _ => false) box30396_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box30396_5_gram10_run (by decide +kernel)

def box30396_5_gram8 : Tree 12 := .split 27 0xa08480939063b39260324081618072b99286809382639063326060323260218682636032a08161803260908682938063603232606120 0 6 (86197672158970) box30396_5_gram9 box30396_5_gram10
private theorem box30396_5_gram8_checked : box30396_5_gram8.checkToFrom row30396Orientation.signs (fun _ => false) box30396_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box30396_5_gram8_run box30396_5_gram8_left_eq box30396_5_gram8_right_eq box30396_5_gram9_checked box30396_5_gram10_checked

def box30396_5_gram0 : Tree 12 := .split 9 0x6032326075b943a8a984a384a2637263a063 0 6 (68456058562649) box30396_5_gram1 box30396_5_gram8
private theorem box30396_5_gram0_checked : box30396_5_gram0.checkToFrom row30396Orientation.signs (fun _ => false) box30396_5_start = true :=
  Tree.checkToFrom_split_eq box30396_5_gram0_run box30396_5_gram0_left_eq box30396_5_gram0_right_eq box30396_5_gram1_checked box30396_5_gram8_checked

def box30396_5 : CoherenceTree 12 := .box box30396_5_gram0

theorem box30396_5_checked : box30396_5.withAngles row30396Pattern row30396Orientation.signs row30396Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30396Pattern) (s := row30396Orientation.signs) (cuts := row30396Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box30396_5_gram0)
    box30396_5_start_eq box30396_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
