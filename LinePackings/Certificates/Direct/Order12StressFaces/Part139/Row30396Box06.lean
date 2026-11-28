module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30396 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30396_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30396Pattern row30396Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box30396_6_start : Option (Grid 12) := box30396_6_startRows.map Grid.ofRows
private theorem box30396_6_start_eq : (some (angleStart row30396Pattern row30396Cuts (206743370393976, 207112806300908))) = box30396_6_start := by decide +kernel

private def box30396_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_6_start.bind (run row30396Orientation.signs 8 0x6032326075b943a8a3847263a0637063))).map Grid.toRows)
private def box30396_6_gram0_run0 : Option (Grid 12) := box30396_6_gram0_run0Rows.map Grid.ofRows
private theorem box30396_6_gram0_run0_eq : (box30396_6_start.bind (run row30396Orientation.signs 8 0x6032326075b943a8a3847263a0637063)) = box30396_6_gram0_run0 := by decide +kernel

private theorem box30396_6_gram0_run : box30396_6_start.bind (run row30396Orientation.signs 8 0x6032326075b943a8a3847263a0637063) = box30396_6_gram0_run0 :=
  box30396_6_gram0_run0_eq

private def box30396_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_6_gram0_run0 0 0 0 6 (68785793450538) false).map Grid.toRows)
private def box30396_6_gram0_left : Option (Grid 12) := box30396_6_gram0_leftRows.map Grid.ofRows
private theorem box30396_6_gram0_left_eq : splitChild? row30396Orientation.signs box30396_6_gram0_run0 0 0 0 6 (68785793450538) false = box30396_6_gram0_left := by decide +kernel

private def box30396_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_6_gram0_run0 0 0 0 6 (68785793450538) true).map Grid.toRows)
private def box30396_6_gram0_right : Option (Grid 12) := box30396_6_gram0_rightRows.map Grid.ofRows
private theorem box30396_6_gram0_right_eq : splitChild? row30396Orientation.signs box30396_6_gram0_run0 0 0 0 6 (68785793450538) true = box30396_6_gram0_right := by decide +kernel

private def box30396_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_6_gram0_left.bind (run row30396Orientation.signs 8 0x40819140809390634081908680636120))).map Grid.toRows)
private def box30396_6_gram1_run0 : Option (Grid 12) := box30396_6_gram1_run0Rows.map Grid.ofRows
private theorem box30396_6_gram1_run0_eq : (box30396_6_gram0_left.bind (run row30396Orientation.signs 8 0x40819140809390634081908680636120)) = box30396_6_gram1_run0 := by decide +kernel

private theorem box30396_6_gram1_run : box30396_6_gram0_left.bind (run row30396Orientation.signs 8 0x40819140809390634081908680636120) = box30396_6_gram1_run0 :=
  box30396_6_gram1_run0_eq

private def box30396_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_6_gram1_run0 0 0 0 6 (45508413924315) false).map Grid.toRows)
private def box30396_6_gram1_left : Option (Grid 12) := box30396_6_gram1_leftRows.map Grid.ofRows
private theorem box30396_6_gram1_left_eq : splitChild? row30396Orientation.signs box30396_6_gram1_run0 0 0 0 6 (45508413924315) false = box30396_6_gram1_left := by decide +kernel

private def box30396_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_6_gram1_run0 0 0 0 6 (45508413924315) true).map Grid.toRows)
private def box30396_6_gram1_right : Option (Grid 12) := box30396_6_gram1_rightRows.map Grid.ofRows
private theorem box30396_6_gram1_right_eq : splitChild? row30396Orientation.signs box30396_6_gram1_run0 0 0 0 6 (45508413924315) true = box30396_6_gram1_right := by decide +kernel

private def box30396_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_6_gram1_left.bind (run row30396Orientation.signs 13 0xb04142a64063a260439671b5b195a08464809180618080939063))).map Grid.toRows)
private def box30396_6_gram2_run0 : Option (Grid 12) := box30396_6_gram2_run0Rows.map Grid.ofRows
private theorem box30396_6_gram2_run0_eq : (box30396_6_gram1_left.bind (run row30396Orientation.signs 13 0xb04142a64063a260439671b5b195a08464809180618080939063)) = box30396_6_gram2_run0 := by decide +kernel

private theorem box30396_6_gram2_run : box30396_6_gram1_left.bind (run row30396Orientation.signs 13 0xb04142a64063a260439671b5b195a08464809180618080939063) = box30396_6_gram2_run0 :=
  box30396_6_gram2_run0_eq

private def box30396_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_6_gram2_run0 0 0 0 6 (33869724161203) false).map Grid.toRows)
private def box30396_6_gram2_left : Option (Grid 12) := box30396_6_gram2_leftRows.map Grid.ofRows
private theorem box30396_6_gram2_left_eq : splitChild? row30396Orientation.signs box30396_6_gram2_run0 0 0 0 6 (33869724161203) false = box30396_6_gram2_left := by decide +kernel

private def box30396_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_6_gram2_run0 0 0 0 6 (33869724161203) true).map Grid.toRows)
private def box30396_6_gram2_right : Option (Grid 12) := box30396_6_gram2_rightRows.map Grid.ofRows
private theorem box30396_6_gram2_right_eq : splitChild? row30396Orientation.signs box30396_6_gram2_run0 0 0 0 6 (33869724161203) true = box30396_6_gram2_right := by decide +kernel

private def box30396_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_6_gram2_left.bind (run row30396Orientation.signs 30 0x63a7a3613160763070b9b09770636143b09276a1b041b1904380918061807160713076a370a3809390634063b092a062a36161804360926031606430))).map Grid.toRows)
private def box30396_6_gram3_run0 : Option (Grid 12) := box30396_6_gram3_run0Rows.map Grid.ofRows
private theorem box30396_6_gram3_run0_eq : (box30396_6_gram2_left.bind (run row30396Orientation.signs 30 0x63a7a3613160763070b9b09770636143b09276a1b041b1904380918061807160713076a370a3809390634063b092a062a36161804360926031606430)) = box30396_6_gram3_run0 := by decide +kernel

private theorem box30396_6_gram3_run : box30396_6_gram2_left.bind (run row30396Orientation.signs 30 0x63a7a3613160763070b9b09770636143b09276a1b041b1904380918061807160713076a370a3809390634063b092a062a36161804360926031606430) = box30396_6_gram3_run0 :=
  box30396_6_gram3_run0_eq

def box30396_6_gram3 : Tree 12 := .close 30 0x63a7a3613160763070b9b09770636143b09276a1b041b1904380918061807160713076a370a3809390634063b092a062a36161804360926031606430
private theorem box30396_6_gram3_checked : box30396_6_gram3.checkToFrom row30396Orientation.signs (fun _ => false) box30396_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box30396_6_gram3_run (by decide +kernel)

private def box30396_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_6_gram2_right.bind (run row30396Orientation.signs 32 0xa273a263726376a1a371a3617160613072b931a771b6b285a1b4b8a4b6a476a3ba73b16371637063b392ba32b63276a1a36171603160a3b7b3a771b5b285b8a4b6a4ba73a2737263b1637063ba43b39276a1a361618071603160713072b9b3a79286b6a476a38093826390637063ba438243b392a3616180926032603160))).map Grid.toRows)
private def box30396_6_gram4_run0 : Option (Grid 12) := box30396_6_gram4_run0Rows.map Grid.ofRows
private theorem box30396_6_gram4_run0_eq : (box30396_6_gram2_right.bind (run row30396Orientation.signs 32 0xa273a263726376a1a371a3617160613072b931a771b6b285a1b4b8a4b6a476a3ba73b16371637063b392ba32b63276a1a36171603160a3b7b3a771b5b285b8a4b6a4ba73a2737263b1637063ba43b39276a1a361618071603160713072b9b3a79286b6a476a38093826390637063ba438243b392a3616180926032603160)) = box30396_6_gram4_run0 := by decide +kernel

private def box30396_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_6_gram4_run0.bind (run row30396Orientation.signs 31 0xa273a263726376a1a371a3617160613072b931a771b6b285a1b4b8a4b6a476a3ba73b16371637063b392ba32b63276a1a36171603160a3b7b3a771b5b285))).map Grid.toRows)
private def box30396_6_gram4_run32 : Option (Grid 12) := box30396_6_gram4_run32Rows.map Grid.ofRows
private theorem box30396_6_gram4_run32_eq : (box30396_6_gram4_run0.bind (run row30396Orientation.signs 31 0xa273a263726376a1a371a3617160613072b931a771b6b285a1b4b8a4b6a476a3ba73b16371637063b392ba32b63276a1a36171603160a3b7b3a771b5b285)) = box30396_6_gram4_run32 := by decide +kernel

private theorem box30396_6_gram4_run : box30396_6_gram2_right.bind (run row30396Orientation.signs 63 0xa273a263726376a1a371a3617160613072b931a771b6b285a1b4b8a4b6a476a3ba73b16371637063b392ba32b63276a1a36171603160a3b7b3a771b5b285b8a4b6a4ba73a2737263b1637063ba43b39276a1a361618071603160713072b9b3a79286b6a476a38093826390637063ba438243b392a3616180926032603160) = box30396_6_gram4_run32 :=
  run_from_eq row30396Orientation.signs 32 31 0xa273a263726376a1a371a3617160613072b931a771b6b285a1b4b8a4b6a476a3ba73b16371637063b392ba32b63276a1a36171603160a3b7b3a771b5b285b8a4b6a4ba73a2737263b1637063ba43b39276a1a361618071603160713072b9b3a79286b6a476a38093826390637063ba438243b392a3616180926032603160 box30396_6_gram4_run0_eq (box30396_6_gram4_run32_eq)

def box30396_6_gram4 : Tree 12 := .close 63 0xa273a263726376a1a371a3617160613072b931a771b6b285a1b4b8a4b6a476a3ba73b16371637063b392ba32b63276a1a36171603160a3b7b3a771b5b285b8a4b6a4ba73a2737263b1637063ba43b39276a1a361618071603160713072b9b3a79286b6a476a38093826390637063ba438243b392a3616180926032603160
private theorem box30396_6_gram4_checked : box30396_6_gram4.checkToFrom row30396Orientation.signs (fun _ => false) box30396_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box30396_6_gram4_run (by decide +kernel)

def box30396_6_gram2 : Tree 12 := .split 13 0xb04142a64063a260439671b5b195a08464809180618080939063 0 6 (33869724161203) box30396_6_gram3 box30396_6_gram4
private theorem box30396_6_gram2_checked : box30396_6_gram2.checkToFrom row30396Orientation.signs (fun _ => false) box30396_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box30396_6_gram2_run box30396_6_gram2_left_eq box30396_6_gram2_right_eq box30396_6_gram3_checked box30396_6_gram4_checked

private def box30396_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_6_gram1_right.bind (run row30396Orientation.signs 12 0x72b9928671b5b19582639180618082938093906332607630))).map Grid.toRows)
private def box30396_6_gram5_run0 : Option (Grid 12) := box30396_6_gram5_run0Rows.map Grid.ofRows
private theorem box30396_6_gram5_run0_eq : (box30396_6_gram1_right.bind (run row30396Orientation.signs 12 0x72b9928671b5b19582639180618082938093906332607630)) = box30396_6_gram5_run0 := by decide +kernel

private theorem box30396_6_gram5_run : box30396_6_gram1_right.bind (run row30396Orientation.signs 12 0x72b9928671b5b19582639180618082938093906332607630) = box30396_6_gram5_run0 :=
  box30396_6_gram5_run0_eq

private def box30396_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_6_gram5_run0 0 0 0 6 (57147103687426) false).map Grid.toRows)
private def box30396_6_gram5_left : Option (Grid 12) := box30396_6_gram5_leftRows.map Grid.ofRows
private theorem box30396_6_gram5_left_eq : splitChild? row30396Orientation.signs box30396_6_gram5_run0 0 0 0 6 (57147103687426) false = box30396_6_gram5_left := by decide +kernel

private def box30396_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_6_gram5_run0 0 0 0 6 (57147103687426) true).map Grid.toRows)
private def box30396_6_gram5_right : Option (Grid 12) := box30396_6_gram5_rightRows.map Grid.ofRows
private theorem box30396_6_gram5_right_eq : splitChild? row30396Orientation.signs box30396_6_gram5_run0 0 0 0 6 (57147103687426) true = box30396_6_gram5_right := by decide +kernel

private def box30396_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_6_gram5_left.bind (run row30396Orientation.signs 32 0xb2737263b39276a17160713071b6b376b285b8a4b6a476a370a3ba73b863b163a063ba43b392b6327032a36164806180318072b9a3b7b3a79286b6a4809382639063ba43b392a3616480618032603160))).map Grid.toRows)
private def box30396_6_gram6_run0 : Option (Grid 12) := box30396_6_gram6_run0Rows.map Grid.ofRows
private theorem box30396_6_gram6_run0_eq : (box30396_6_gram5_left.bind (run row30396Orientation.signs 32 0xb2737263b39276a17160713071b6b376b285b8a4b6a476a370a3ba73b863b163a063ba43b392b6327032a36164806180318072b9a3b7b3a79286b6a4809382639063ba43b392a3616480618032603160)) = box30396_6_gram6_run0 := by decide +kernel

private def box30396_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_6_gram6_run0.bind (run row30396Orientation.signs 8 0xb2737263b39276a17160713071b6b376))).map Grid.toRows)
private def box30396_6_gram6_run32 : Option (Grid 12) := box30396_6_gram6_run32Rows.map Grid.ofRows
private theorem box30396_6_gram6_run32_eq : (box30396_6_gram6_run0.bind (run row30396Orientation.signs 8 0xb2737263b39276a17160713071b6b376)) = box30396_6_gram6_run32 := by decide +kernel

private theorem box30396_6_gram6_run : box30396_6_gram5_left.bind (run row30396Orientation.signs 40 0xb2737263b39276a17160713071b6b376b285b8a4b6a476a370a3ba73b863b163a063ba43b392b6327032a36164806180318072b9a3b7b3a79286b6a4809382639063ba43b392a3616480618032603160) = box30396_6_gram6_run32 :=
  run_from_eq row30396Orientation.signs 32 8 0xb2737263b39276a17160713071b6b376b285b8a4b6a476a370a3ba73b863b163a063ba43b392b6327032a36164806180318072b9a3b7b3a79286b6a4809382639063ba43b392a3616480618032603160 box30396_6_gram6_run0_eq (box30396_6_gram6_run32_eq)

def box30396_6_gram6 : Tree 12 := .close 40 0xb2737263b39276a17160713071b6b376b285b8a4b6a476a370a3ba73b863b163a063ba43b392b6327032a36164806180318072b9a3b7b3a79286b6a4809382639063ba43b392a3616480618032603160
private theorem box30396_6_gram6_checked : box30396_6_gram6.checkToFrom row30396Orientation.signs (fun _ => false) box30396_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box30396_6_gram6_run (by decide +kernel)

private def box30396_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_6_gram5_right.bind (run row30396Orientation.signs 32 0xa27676a372a3a273a2637263a362763272b9a3b7b285b8a476a3ba73a273a2637263ba43b892b39276a1a361618031607130a3b79286809382639063ba43b3927032a361618032603160))).map Grid.toRows)
private def box30396_6_gram7_run0 : Option (Grid 12) := box30396_6_gram7_run0Rows.map Grid.ofRows
private theorem box30396_6_gram7_run0_eq : (box30396_6_gram5_right.bind (run row30396Orientation.signs 32 0xa27676a372a3a273a2637263a362763272b9a3b7b285b8a476a3ba73a273a2637263ba43b892b39276a1a361618031607130a3b79286809382639063ba43b3927032a361618032603160)) = box30396_6_gram7_run0 := by decide +kernel

private def box30396_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_6_gram7_run0.bind (run row30396Orientation.signs 5 0xa27676a372a3a273a263))).map Grid.toRows)
private def box30396_6_gram7_run32 : Option (Grid 12) := box30396_6_gram7_run32Rows.map Grid.ofRows
private theorem box30396_6_gram7_run32_eq : (box30396_6_gram7_run0.bind (run row30396Orientation.signs 5 0xa27676a372a3a273a263)) = box30396_6_gram7_run32 := by decide +kernel

private theorem box30396_6_gram7_run : box30396_6_gram5_right.bind (run row30396Orientation.signs 37 0xa27676a372a3a273a2637263a362763272b9a3b7b285b8a476a3ba73a273a2637263ba43b892b39276a1a361618031607130a3b79286809382639063ba43b3927032a361618032603160) = box30396_6_gram7_run32 :=
  run_from_eq row30396Orientation.signs 32 5 0xa27676a372a3a273a2637263a362763272b9a3b7b285b8a476a3ba73a273a2637263ba43b892b39276a1a361618031607130a3b79286809382639063ba43b3927032a361618032603160 box30396_6_gram7_run0_eq (box30396_6_gram7_run32_eq)

def box30396_6_gram7 : Tree 12 := .close 37 0xa27676a372a3a273a2637263a362763272b9a3b7b285b8a476a3ba73a273a2637263ba43b892b39276a1a361618031607130a3b79286809382639063ba43b3927032a361618032603160
private theorem box30396_6_gram7_checked : box30396_6_gram7.checkToFrom row30396Orientation.signs (fun _ => false) box30396_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box30396_6_gram7_run (by decide +kernel)

def box30396_6_gram5 : Tree 12 := .split 12 0x72b9928671b5b19582639180618082938093906332607630 0 6 (57147103687426) box30396_6_gram6 box30396_6_gram7
private theorem box30396_6_gram5_checked : box30396_6_gram5.checkToFrom row30396Orientation.signs (fun _ => false) box30396_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box30396_6_gram5_run box30396_6_gram5_left_eq box30396_6_gram5_right_eq box30396_6_gram6_checked box30396_6_gram7_checked

def box30396_6_gram1 : Tree 12 := .split 8 0x40819140809390634081908680636120 0 6 (45508413924315) box30396_6_gram2 box30396_6_gram5
private theorem box30396_6_gram1_checked : box30396_6_gram1.checkToFrom row30396Orientation.signs (fun _ => false) box30396_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box30396_6_gram1_run box30396_6_gram1_left_eq box30396_6_gram1_right_eq box30396_6_gram2_checked box30396_6_gram5_checked

private def box30396_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_6_gram0_right.bind (run row30396Orientation.signs 18 0x618065926032a08172b99286218680938263906332606120908682938063603261803260))).map Grid.toRows)
private def box30396_6_gram8_run0 : Option (Grid 12) := box30396_6_gram8_run0Rows.map Grid.ofRows
private theorem box30396_6_gram8_run0_eq : (box30396_6_gram0_right.bind (run row30396Orientation.signs 18 0x618065926032a08172b99286218680938263906332606120908682938063603261803260)) = box30396_6_gram8_run0 := by decide +kernel

private theorem box30396_6_gram8_run : box30396_6_gram0_right.bind (run row30396Orientation.signs 18 0x618065926032a08172b99286218680938263906332606120908682938063603261803260) = box30396_6_gram8_run0 :=
  box30396_6_gram8_run0_eq

private def box30396_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_6_gram8_run0 0 0 0 6 (86075473384303) false).map Grid.toRows)
private def box30396_6_gram8_left : Option (Grid 12) := box30396_6_gram8_leftRows.map Grid.ofRows
private theorem box30396_6_gram8_left_eq : splitChild? row30396Orientation.signs box30396_6_gram8_run0 0 0 0 6 (86075473384303) false = box30396_6_gram8_left := by decide +kernel

private def box30396_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_6_gram8_run0 0 0 0 6 (86075473384303) true).map Grid.toRows)
private def box30396_6_gram8_right : Option (Grid 12) := box30396_6_gram8_rightRows.map Grid.ofRows
private theorem box30396_6_gram8_right_eq : splitChild? row30396Orientation.signs box30396_6_gram8_run0 0 0 0 6 (86075473384303) true = box30396_6_gram8_right := by decide +kernel

private def box30396_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_6_gram8_left.bind (run row30396Orientation.signs 32 0xb297b285b87597837583b87387637263b392763287a176a1716075b972b971b5b29572637063759253929732763276a1713075b99586b195726370636592658276a191806180713092868093826390637132703232603160216076306120))).map Grid.toRows)
private def box30396_6_gram9_run0 : Option (Grid 12) := box30396_6_gram9_run0Rows.map Grid.ofRows
private theorem box30396_6_gram9_run0_eq : (box30396_6_gram8_left.bind (run row30396Orientation.signs 32 0xb297b285b87597837583b87387637263b392763287a176a1716075b972b971b5b29572637063759253929732763276a1713075b99586b195726370636592658276a191806180713092868093826390637132703232603160216076306120)) = box30396_6_gram9_run0 := by decide +kernel

private def box30396_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_6_gram9_run0.bind (run row30396Orientation.signs 15 0xb297b285b87597837583b87387637263b392763287a176a1716075b972b9))).map Grid.toRows)
private def box30396_6_gram9_run32 : Option (Grid 12) := box30396_6_gram9_run32Rows.map Grid.ofRows
private theorem box30396_6_gram9_run32_eq : (box30396_6_gram9_run0.bind (run row30396Orientation.signs 15 0xb297b285b87597837583b87387637263b392763287a176a1716075b972b9)) = box30396_6_gram9_run32 := by decide +kernel

private theorem box30396_6_gram9_run : box30396_6_gram8_left.bind (run row30396Orientation.signs 47 0xb297b285b87597837583b87387637263b392763287a176a1716075b972b971b5b29572637063759253929732763276a1713075b99586b195726370636592658276a191806180713092868093826390637132703232603160216076306120) = box30396_6_gram9_run32 :=
  run_from_eq row30396Orientation.signs 32 15 0xb297b285b87597837583b87387637263b392763287a176a1716075b972b971b5b29572637063759253929732763276a1713075b99586b195726370636592658276a191806180713092868093826390637132703232603160216076306120 box30396_6_gram9_run0_eq (box30396_6_gram9_run32_eq)

def box30396_6_gram9 : Tree 12 := .close 47 0xb297b285b87597837583b87387637263b392763287a176a1716075b972b971b5b29572637063759253929732763276a1713075b99586b195726370636592658276a191806180713092868093826390637132703232603160216076306120
private theorem box30396_6_gram9_checked : box30396_6_gram9.checkToFrom row30396Orientation.signs (fun _ => false) box30396_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box30396_6_gram9_run (by decide +kernel)

private def box30396_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_6_gram8_right.bind (run row30396Orientation.signs 32 0xb285b8a4b27382637263b39276a1a861ba803260b8507630713061203120b0972186b0957095b0738263906380637063b892b39250626032506161808260326031606120))).map Grid.toRows)
private def box30396_6_gram10_run0 : Option (Grid 12) := box30396_6_gram10_run0Rows.map Grid.ofRows
private theorem box30396_6_gram10_run0_eq : (box30396_6_gram8_right.bind (run row30396Orientation.signs 32 0xb285b8a4b27382637263b39276a1a861ba803260b8507630713061203120b0972186b0957095b0738263906380637063b892b39250626032506161808260326031606120)) = box30396_6_gram10_run0 := by decide +kernel

private def box30396_6_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_6_gram10_run0.bind (run row30396Orientation.signs 2 0xb285b8a4))).map Grid.toRows)
private def box30396_6_gram10_run32 : Option (Grid 12) := box30396_6_gram10_run32Rows.map Grid.ofRows
private theorem box30396_6_gram10_run32_eq : (box30396_6_gram10_run0.bind (run row30396Orientation.signs 2 0xb285b8a4)) = box30396_6_gram10_run32 := by decide +kernel

private theorem box30396_6_gram10_run : box30396_6_gram8_right.bind (run row30396Orientation.signs 34 0xb285b8a4b27382637263b39276a1a861ba803260b8507630713061203120b0972186b0957095b0738263906380637063b892b39250626032506161808260326031606120) = box30396_6_gram10_run32 :=
  run_from_eq row30396Orientation.signs 32 2 0xb285b8a4b27382637263b39276a1a861ba803260b8507630713061203120b0972186b0957095b0738263906380637063b892b39250626032506161808260326031606120 box30396_6_gram10_run0_eq (box30396_6_gram10_run32_eq)

def box30396_6_gram10 : Tree 12 := .close 34 0xb285b8a4b27382637263b39276a1a861ba803260b8507630713061203120b0972186b0957095b0738263906380637063b892b39250626032506161808260326031606120
private theorem box30396_6_gram10_checked : box30396_6_gram10.checkToFrom row30396Orientation.signs (fun _ => false) box30396_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box30396_6_gram10_run (by decide +kernel)

def box30396_6_gram8 : Tree 12 := .split 18 0x618065926032a08172b99286218680938263906332606120908682938063603261803260 0 6 (86075473384303) box30396_6_gram9 box30396_6_gram10
private theorem box30396_6_gram8_checked : box30396_6_gram8.checkToFrom row30396Orientation.signs (fun _ => false) box30396_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box30396_6_gram8_run box30396_6_gram8_left_eq box30396_6_gram8_right_eq box30396_6_gram9_checked box30396_6_gram10_checked

def box30396_6_gram0 : Tree 12 := .split 8 0x6032326075b943a8a3847263a0637063 0 6 (68785793450538) box30396_6_gram1 box30396_6_gram8
private theorem box30396_6_gram0_checked : box30396_6_gram0.checkToFrom row30396Orientation.signs (fun _ => false) box30396_6_start = true :=
  Tree.checkToFrom_split_eq box30396_6_gram0_run box30396_6_gram0_left_eq box30396_6_gram0_right_eq box30396_6_gram1_checked box30396_6_gram8_checked

def box30396_6 : CoherenceTree 12 := .box box30396_6_gram0

theorem box30396_6_checked : box30396_6.withAngles row30396Pattern row30396Orientation.signs row30396Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30396Pattern) (s := row30396Orientation.signs) (cuts := row30396Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box30396_6_gram0)
    box30396_6_start_eq box30396_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
