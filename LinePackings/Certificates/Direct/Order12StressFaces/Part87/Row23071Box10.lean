module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23071Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23071Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23071 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23071_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23071Pattern row23071Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box23071_10_start : Option (Grid 12) := box23071_10_startRows.map Grid.ofRows
private theorem box23071_10_start_eq : (some (angleStart row23071Pattern row23071Cuts (208959985835573, 209329421742506))) = box23071_10_start := by decide +kernel

private def box23071_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_10_start.bind (run row23071Orientation.signs 15 0x80515021213032107385a0646490213064a9a5b785b7a5872185b275a062))).map Grid.toRows)
private def box23071_10_gram0_run0 : Option (Grid 12) := box23071_10_gram0_run0Rows.map Grid.ofRows
private theorem box23071_10_gram0_run0_eq : (box23071_10_start.bind (run row23071Orientation.signs 15 0x80515021213032107385a0646490213064a9a5b785b7a5872185b275a062)) = box23071_10_gram0_run0 := by decide +kernel

private theorem box23071_10_gram0_run : box23071_10_start.bind (run row23071Orientation.signs 15 0x80515021213032107385a0646490213064a9a5b785b7a5872185b275a062) = box23071_10_gram0_run0 :=
  box23071_10_gram0_run0_eq

private def box23071_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_10_gram0_run0 0 0 2 11 (97777037998774) false).map Grid.toRows)
private def box23071_10_gram0_left : Option (Grid 12) := box23071_10_gram0_leftRows.map Grid.ofRows
private theorem box23071_10_gram0_left_eq : splitChild? row23071Orientation.signs box23071_10_gram0_run0 0 0 2 11 (97777037998774) false = box23071_10_gram0_left := by decide +kernel

private def box23071_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_10_gram0_run0 0 0 2 11 (97777037998774) true).map Grid.toRows)
private def box23071_10_gram0_right : Option (Grid 12) := box23071_10_gram0_rightRows.map Grid.ofRows
private theorem box23071_10_gram0_right_eq : splitChild? row23071Orientation.signs box23071_10_gram0_run0 0 0 2 11 (97777037998774) true = box23071_10_gram0_right := by decide +kernel

private def box23071_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_10_gram0_left.bind (run row23071Orientation.signs 13 0xb1a5a1323210a253213032102153502121303210215321303210))).map Grid.toRows)
private def box23071_10_gram1_run0 : Option (Grid 12) := box23071_10_gram1_run0Rows.map Grid.ofRows
private theorem box23071_10_gram1_run0_eq : (box23071_10_gram0_left.bind (run row23071Orientation.signs 13 0xb1a5a1323210a253213032102153502121303210215321303210)) = box23071_10_gram1_run0 := by decide +kernel

private theorem box23071_10_gram1_run : box23071_10_gram0_left.bind (run row23071Orientation.signs 13 0xb1a5a1323210a253213032102153502121303210215321303210) = box23071_10_gram1_run0 :=
  box23071_10_gram1_run0_eq

private def box23071_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_10_gram1_run0 0 0 0 7 (140351993445308) false).map Grid.toRows)
private def box23071_10_gram1_left : Option (Grid 12) := box23071_10_gram1_leftRows.map Grid.ofRows
private theorem box23071_10_gram1_left_eq : splitChild? row23071Orientation.signs box23071_10_gram1_run0 0 0 0 7 (140351993445308) false = box23071_10_gram1_left := by decide +kernel

private def box23071_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_10_gram1_run0 0 0 0 7 (140351993445308) true).map Grid.toRows)
private def box23071_10_gram1_right : Option (Grid 12) := box23071_10_gram1_rightRows.map Grid.ofRows
private theorem box23071_10_gram1_right_eq : splitChild? row23071Orientation.signs box23071_10_gram1_run0 0 0 0 7 (140351993445308) true = box23071_10_gram1_right := by decide +kernel

private theorem box23071_10_gram2_run : box23071_10_gram1_left.bind (run row23071Orientation.signs 0 0x0) = box23071_10_gram1_left :=
  run_from_zero row23071Orientation.signs 0 box23071_10_gram1_left

private def box23071_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_10_gram1_left 0 0 2 11 (63277700128742) false).map Grid.toRows)
private def box23071_10_gram2_left : Option (Grid 12) := box23071_10_gram2_leftRows.map Grid.ofRows
private theorem box23071_10_gram2_left_eq : splitChild? row23071Orientation.signs box23071_10_gram1_left 0 0 2 11 (63277700128742) false = box23071_10_gram2_left := by decide +kernel

private def box23071_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_10_gram1_left 0 0 2 11 (63277700128742) true).map Grid.toRows)
private def box23071_10_gram2_right : Option (Grid 12) := box23071_10_gram2_rightRows.map Grid.ofRows
private theorem box23071_10_gram2_right_eq : splitChild? row23071Orientation.signs box23071_10_gram1_left 0 0 2 11 (63277700128742) true = box23071_10_gram2_right := by decide +kernel

private def box23071_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_10_gram2_left.bind (run row23071Orientation.signs 1 0x65b2))).map Grid.toRows)
private def box23071_10_gram3_run0 : Option (Grid 12) := box23071_10_gram3_run0Rows.map Grid.ofRows
private theorem box23071_10_gram3_run0_eq : (box23071_10_gram2_left.bind (run row23071Orientation.signs 1 0x65b2)) = box23071_10_gram3_run0 := by decide +kernel

private theorem box23071_10_gram3_run : box23071_10_gram2_left.bind (run row23071Orientation.signs 1 0x65b2) = box23071_10_gram3_run0 :=
  box23071_10_gram3_run0_eq

def box23071_10_gram3 : Tree 12 := .close 1 0x65b2
private theorem box23071_10_gram3_checked : box23071_10_gram3.checkToFrom row23071Orientation.signs (fun _ => false) box23071_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box23071_10_gram3_run (by decide +kernel)

private def box23071_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_10_gram2_right.bind (run row23071Orientation.signs 8 0x706276a2a07271307385718585b775b2))).map Grid.toRows)
private def box23071_10_gram4_run0 : Option (Grid 12) := box23071_10_gram4_run0Rows.map Grid.ofRows
private theorem box23071_10_gram4_run0_eq : (box23071_10_gram2_right.bind (run row23071Orientation.signs 8 0x706276a2a07271307385718585b775b2)) = box23071_10_gram4_run0 := by decide +kernel

private theorem box23071_10_gram4_run : box23071_10_gram2_right.bind (run row23071Orientation.signs 8 0x706276a2a07271307385718585b775b2) = box23071_10_gram4_run0 :=
  box23071_10_gram4_run0_eq

private def box23071_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_10_gram4_run0 0 0 0 7 (106336411490064) false).map Grid.toRows)
private def box23071_10_gram4_left : Option (Grid 12) := box23071_10_gram4_leftRows.map Grid.ofRows
private theorem box23071_10_gram4_left_eq : splitChild? row23071Orientation.signs box23071_10_gram4_run0 0 0 0 7 (106336411490064) false = box23071_10_gram4_left := by decide +kernel

private def box23071_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_10_gram4_run0 0 0 0 7 (106336411490064) true).map Grid.toRows)
private def box23071_10_gram4_right : Option (Grid 12) := box23071_10_gram4_rightRows.map Grid.ofRows
private theorem box23071_10_gram4_right_eq : splitChild? row23071Orientation.signs box23071_10_gram4_run0 0 0 0 7 (106336411490064) true = box23071_10_gram4_right := by decide +kernel

private def box23071_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_10_gram4_left.bind (run row23071Orientation.signs 3 0x73a073207310))).map Grid.toRows)
private def box23071_10_gram5_run0 : Option (Grid 12) := box23071_10_gram5_run0Rows.map Grid.ofRows
private theorem box23071_10_gram5_run0_eq : (box23071_10_gram4_left.bind (run row23071Orientation.signs 3 0x73a073207310)) = box23071_10_gram5_run0 := by decide +kernel

private theorem box23071_10_gram5_run : box23071_10_gram4_left.bind (run row23071Orientation.signs 3 0x73a073207310) = box23071_10_gram5_run0 :=
  box23071_10_gram5_run0_eq

def box23071_10_gram5 : Tree 12 := .close 3 0x73a073207310
private theorem box23071_10_gram5_checked : box23071_10_gram5.checkToFrom row23071Orientation.signs (fun _ => false) box23071_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box23071_10_gram5_run (by decide +kernel)

private def box23071_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_10_gram4_right.bind (run row23071Orientation.signs 10 0xa69464a0a690a960a940a072a2b7a27373517130))).map Grid.toRows)
private def box23071_10_gram6_run0 : Option (Grid 12) := box23071_10_gram6_run0Rows.map Grid.ofRows
private theorem box23071_10_gram6_run0_eq : (box23071_10_gram4_right.bind (run row23071Orientation.signs 10 0xa69464a0a690a960a940a072a2b7a27373517130)) = box23071_10_gram6_run0 := by decide +kernel

private theorem box23071_10_gram6_run : box23071_10_gram4_right.bind (run row23071Orientation.signs 10 0xa69464a0a690a960a940a072a2b7a27373517130) = box23071_10_gram6_run0 :=
  box23071_10_gram6_run0_eq

def box23071_10_gram6 : Tree 12 := .close 10 0xa69464a0a690a960a940a072a2b7a27373517130
private theorem box23071_10_gram6_checked : box23071_10_gram6.checkToFrom row23071Orientation.signs (fun _ => false) box23071_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box23071_10_gram6_run (by decide +kernel)

def box23071_10_gram4 : Tree 12 := .split 8 0x706276a2a07271307385718585b775b2 0 7 (106336411490064) box23071_10_gram5 box23071_10_gram6
private theorem box23071_10_gram4_checked : box23071_10_gram4.checkToFrom row23071Orientation.signs (fun _ => false) box23071_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box23071_10_gram4_run box23071_10_gram4_left_eq box23071_10_gram4_right_eq box23071_10_gram5_checked box23071_10_gram6_checked

def box23071_10_gram2 : Tree 12 := .split 0 0x0 2 11 (63277700128742) box23071_10_gram3 box23071_10_gram4
private theorem box23071_10_gram2_checked : box23071_10_gram2.checkToFrom row23071Orientation.signs (fun _ => false) box23071_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box23071_10_gram2_run box23071_10_gram2_left_eq box23071_10_gram2_right_eq box23071_10_gram3_checked box23071_10_gram4_checked

private theorem box23071_10_gram7_run : box23071_10_gram1_right.bind (run row23071Orientation.signs 0 0x0) = box23071_10_gram1_right :=
  run_from_zero row23071Orientation.signs 0 box23071_10_gram1_right

private def box23071_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_10_gram1_right 0 0 2 11 (63277700128742) false).map Grid.toRows)
private def box23071_10_gram7_left : Option (Grid 12) := box23071_10_gram7_leftRows.map Grid.ofRows
private theorem box23071_10_gram7_left_eq : splitChild? row23071Orientation.signs box23071_10_gram1_right 0 0 2 11 (63277700128742) false = box23071_10_gram7_left := by decide +kernel

private def box23071_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_10_gram1_right 0 0 2 11 (63277700128742) true).map Grid.toRows)
private def box23071_10_gram7_right : Option (Grid 12) := box23071_10_gram7_rightRows.map Grid.ofRows
private theorem box23071_10_gram7_right_eq : splitChild? row23071Orientation.signs box23071_10_gram1_right 0 0 2 11 (63277700128742) true = box23071_10_gram7_right := by decide +kernel

private def box23071_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_10_gram7_left.bind (run row23071Orientation.signs 1 0x65b2))).map Grid.toRows)
private def box23071_10_gram8_run0 : Option (Grid 12) := box23071_10_gram8_run0Rows.map Grid.ofRows
private theorem box23071_10_gram8_run0_eq : (box23071_10_gram7_left.bind (run row23071Orientation.signs 1 0x65b2)) = box23071_10_gram8_run0 := by decide +kernel

private theorem box23071_10_gram8_run : box23071_10_gram7_left.bind (run row23071Orientation.signs 1 0x65b2) = box23071_10_gram8_run0 :=
  box23071_10_gram8_run0_eq

def box23071_10_gram8 : Tree 12 := .close 1 0x65b2
private theorem box23071_10_gram8_checked : box23071_10_gram8.checkToFrom row23071Orientation.signs (fun _ => false) box23071_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box23071_10_gram8_run (by decide +kernel)

private def box23071_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_10_gram7_right.bind (run row23071Orientation.signs 3 0x85b775b2b052))).map Grid.toRows)
private def box23071_10_gram9_run0 : Option (Grid 12) := box23071_10_gram9_run0Rows.map Grid.ofRows
private theorem box23071_10_gram9_run0_eq : (box23071_10_gram7_right.bind (run row23071Orientation.signs 3 0x85b775b2b052)) = box23071_10_gram9_run0 := by decide +kernel

private theorem box23071_10_gram9_run : box23071_10_gram7_right.bind (run row23071Orientation.signs 3 0x85b775b2b052) = box23071_10_gram9_run0 :=
  box23071_10_gram9_run0_eq

private def box23071_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_10_gram9_run0 0 0 0 7 (174840707593907) false).map Grid.toRows)
private def box23071_10_gram9_left : Option (Grid 12) := box23071_10_gram9_leftRows.map Grid.ofRows
private theorem box23071_10_gram9_left_eq : splitChild? row23071Orientation.signs box23071_10_gram9_run0 0 0 0 7 (174840707593907) false = box23071_10_gram9_left := by decide +kernel

private def box23071_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_10_gram9_run0 0 0 0 7 (174840707593907) true).map Grid.toRows)
private def box23071_10_gram9_right : Option (Grid 12) := box23071_10_gram9_rightRows.map Grid.ofRows
private theorem box23071_10_gram9_right_eq : splitChild? row23071Orientation.signs box23071_10_gram9_run0 0 0 0 7 (174840707593907) true = box23071_10_gram9_right := by decide +kernel

private def box23071_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_10_gram9_left.bind (run row23071Orientation.signs 25 0x61a4a6b2a1b261b2b1a2b1526152a13221303210b2a882a7a28721852130321082b782a7218582baa2b7a27373b8b370b072))).map Grid.toRows)
private def box23071_10_gram10_run0 : Option (Grid 12) := box23071_10_gram10_run0Rows.map Grid.ofRows
private theorem box23071_10_gram10_run0_eq : (box23071_10_gram9_left.bind (run row23071Orientation.signs 25 0x61a4a6b2a1b261b2b1a2b1526152a13221303210b2a882a7a28721852130321082b782a7218582baa2b7a27373b8b370b072)) = box23071_10_gram10_run0 := by decide +kernel

private theorem box23071_10_gram10_run : box23071_10_gram9_left.bind (run row23071Orientation.signs 25 0x61a4a6b2a1b261b2b1a2b1526152a13221303210b2a882a7a28721852130321082b782a7218582baa2b7a27373b8b370b072) = box23071_10_gram10_run0 :=
  box23071_10_gram10_run0_eq

def box23071_10_gram10 : Tree 12 := .close 25 0x61a4a6b2a1b261b2b1a2b1526152a13221303210b2a882a7a28721852130321082b782a7218582baa2b7a27373b8b370b072
private theorem box23071_10_gram10_checked : box23071_10_gram10.checkToFrom row23071Orientation.signs (fun _ => false) box23071_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box23071_10_gram10_run (by decide +kernel)

private def box23071_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_10_gram9_right.bind (run row23071Orientation.signs 32 0x107373b271b2b172b352b152537132a0213071203210a3b8b2a8a0b782a7a287a087218571b27082b372b1728072b3528532537121307120321073b882b721b782a7a2877185b17571b2b152b3a08230813021307120321080b782a7b08721b5b05250212130b120321080baa0b7a08721b5b175b072713073207120))).map Grid.toRows)
private def box23071_10_gram11_run0 : Option (Grid 12) := box23071_10_gram11_run0Rows.map Grid.ofRows
private theorem box23071_10_gram11_run0_eq : (box23071_10_gram9_right.bind (run row23071Orientation.signs 32 0x107373b271b2b172b352b152537132a0213071203210a3b8b2a8a0b782a7a287a087218571b27082b372b1728072b3528532537121307120321073b882b721b782a7a2877185b17571b2b152b3a08230813021307120321080b782a7b08721b5b05250212130b120321080baa0b7a08721b5b175b072713073207120)) = box23071_10_gram11_run0 := by decide +kernel

private def box23071_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_10_gram11_run0.bind (run row23071Orientation.signs 30 0x107373b271b2b172b352b152537132a0213071203210a3b8b2a8a0b782a7a287a087218571b27082b372b1728072b3528532537121307120321073b8))).map Grid.toRows)
private def box23071_10_gram11_run32 : Option (Grid 12) := box23071_10_gram11_run32Rows.map Grid.ofRows
private theorem box23071_10_gram11_run32_eq : (box23071_10_gram11_run0.bind (run row23071Orientation.signs 30 0x107373b271b2b172b352b152537132a0213071203210a3b8b2a8a0b782a7a287a087218571b27082b372b1728072b3528532537121307120321073b8)) = box23071_10_gram11_run32 := by decide +kernel

private theorem box23071_10_gram11_run : box23071_10_gram9_right.bind (run row23071Orientation.signs 62 0x107373b271b2b172b352b152537132a0213071203210a3b8b2a8a0b782a7a287a087218571b27082b372b1728072b3528532537121307120321073b882b721b782a7a2877185b17571b2b152b3a08230813021307120321080b782a7b08721b5b05250212130b120321080baa0b7a08721b5b175b072713073207120) = box23071_10_gram11_run32 :=
  run_from_eq row23071Orientation.signs 32 30 0x107373b271b2b172b352b152537132a0213071203210a3b8b2a8a0b782a7a287a087218571b27082b372b1728072b3528532537121307120321073b882b721b782a7a2877185b17571b2b152b3a08230813021307120321080b782a7b08721b5b05250212130b120321080baa0b7a08721b5b175b072713073207120 box23071_10_gram11_run0_eq (box23071_10_gram11_run32_eq)

def box23071_10_gram11 : Tree 12 := .close 62 0x107373b271b2b172b352b152537132a0213071203210a3b8b2a8a0b782a7a287a087218571b27082b372b1728072b3528532537121307120321073b882b721b782a7a2877185b17571b2b152b3a08230813021307120321080b782a7b08721b5b05250212130b120321080baa0b7a08721b5b175b072713073207120
private theorem box23071_10_gram11_checked : box23071_10_gram11.checkToFrom row23071Orientation.signs (fun _ => false) box23071_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box23071_10_gram11_run (by decide +kernel)

def box23071_10_gram9 : Tree 12 := .split 3 0x85b775b2b052 0 7 (174840707593907) box23071_10_gram10 box23071_10_gram11
private theorem box23071_10_gram9_checked : box23071_10_gram9.checkToFrom row23071Orientation.signs (fun _ => false) box23071_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box23071_10_gram9_run box23071_10_gram9_left_eq box23071_10_gram9_right_eq box23071_10_gram10_checked box23071_10_gram11_checked

def box23071_10_gram7 : Tree 12 := .split 0 0x0 2 11 (63277700128742) box23071_10_gram8 box23071_10_gram9
private theorem box23071_10_gram7_checked : box23071_10_gram7.checkToFrom row23071Orientation.signs (fun _ => false) box23071_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box23071_10_gram7_run box23071_10_gram7_left_eq box23071_10_gram7_right_eq box23071_10_gram8_checked box23071_10_gram9_checked

def box23071_10_gram1 : Tree 12 := .split 13 0xb1a5a1323210a253213032102153502121303210215321303210 0 7 (140351993445308) box23071_10_gram2 box23071_10_gram7
private theorem box23071_10_gram1_checked : box23071_10_gram1.checkToFrom row23071Orientation.signs (fun _ => false) box23071_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box23071_10_gram1_run box23071_10_gram1_left_eq box23071_10_gram1_right_eq box23071_10_gram2_checked box23071_10_gram7_checked

private def box23071_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_10_gram0_right.bind (run row23071Orientation.signs 18 0xb0525021213032102153213032102153213032102153706221303210215376a282b7a2b5))).map Grid.toRows)
private def box23071_10_gram12_run0 : Option (Grid 12) := box23071_10_gram12_run0Rows.map Grid.ofRows
private theorem box23071_10_gram12_run0_eq : (box23071_10_gram0_right.bind (run row23071Orientation.signs 18 0xb0525021213032102153213032102153213032102153706221303210215376a282b7a2b5)) = box23071_10_gram12_run0 := by decide +kernel

private theorem box23071_10_gram12_run : box23071_10_gram0_right.bind (run row23071Orientation.signs 18 0xb0525021213032102153213032102153213032102153706221303210215376a282b7a2b5) = box23071_10_gram12_run0 :=
  box23071_10_gram12_run0_eq

private def box23071_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_10_gram12_run0 0 0 0 7 (141370667751899) false).map Grid.toRows)
private def box23071_10_gram12_left : Option (Grid 12) := box23071_10_gram12_leftRows.map Grid.ofRows
private theorem box23071_10_gram12_left_eq : splitChild? row23071Orientation.signs box23071_10_gram12_run0 0 0 0 7 (141370667751899) false = box23071_10_gram12_left := by decide +kernel

private def box23071_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_10_gram12_run0 0 0 0 7 (141370667751899) true).map Grid.toRows)
private def box23071_10_gram12_right : Option (Grid 12) := box23071_10_gram12_rightRows.map Grid.ofRows
private theorem box23071_10_gram12_right_eq : splitChild? row23071Orientation.signs box23071_10_gram12_run0 0 0 0 7 (141370667751899) true = box23071_10_gram12_right := by decide +kernel

private def box23071_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_10_gram12_left.bind (run row23071Orientation.signs 14 0xb0a9b0a7a09690a4a69464a0b960a960b940a940a0b7a087b0728072))).map Grid.toRows)
private def box23071_10_gram13_run0 : Option (Grid 12) := box23071_10_gram13_run0Rows.map Grid.ofRows
private theorem box23071_10_gram13_run0_eq : (box23071_10_gram12_left.bind (run row23071Orientation.signs 14 0xb0a9b0a7a09690a4a69464a0b960a960b940a940a0b7a087b0728072)) = box23071_10_gram13_run0 := by decide +kernel

private theorem box23071_10_gram13_run : box23071_10_gram12_left.bind (run row23071Orientation.signs 14 0xb0a9b0a7a09690a4a69464a0b960a960b940a940a0b7a087b0728072) = box23071_10_gram13_run0 :=
  box23071_10_gram13_run0_eq

def box23071_10_gram13 : Tree 12 := .close 14 0xb0a9b0a7a09690a4a69464a0b960a960b940a940a0b7a087b0728072
private theorem box23071_10_gram13_checked : box23071_10_gram13.checkToFrom row23071Orientation.signs (fun _ => false) box23071_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box23071_10_gram13_run (by decide +kernel)

private theorem box23071_10_gram14_run : box23071_10_gram12_right.bind (run row23071Orientation.signs 0 0x0) = box23071_10_gram12_right :=
  run_from_zero row23071Orientation.signs 0 box23071_10_gram12_right

private def box23071_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_10_gram12_right 0 0 2 11 (132276375868806) false).map Grid.toRows)
private def box23071_10_gram14_left : Option (Grid 12) := box23071_10_gram14_leftRows.map Grid.ofRows
private theorem box23071_10_gram14_left_eq : splitChild? row23071Orientation.signs box23071_10_gram12_right 0 0 2 11 (132276375868806) false = box23071_10_gram14_left := by decide +kernel

private def box23071_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_10_gram12_right 0 0 2 11 (132276375868806) true).map Grid.toRows)
private def box23071_10_gram14_right : Option (Grid 12) := box23071_10_gram14_rightRows.map Grid.ofRows
private theorem box23071_10_gram14_right_eq : splitChild? row23071Orientation.signs box23071_10_gram12_right 0 0 2 11 (132276375868806) true = box23071_10_gram14_right := by decide +kernel

private def box23071_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_10_gram14_left.bind (run row23071Orientation.signs 3 0x6490605265b2))).map Grid.toRows)
private def box23071_10_gram15_run0 : Option (Grid 12) := box23071_10_gram15_run0Rows.map Grid.ofRows
private theorem box23071_10_gram15_run0_eq : (box23071_10_gram14_left.bind (run row23071Orientation.signs 3 0x6490605265b2)) = box23071_10_gram15_run0 := by decide +kernel

private theorem box23071_10_gram15_run : box23071_10_gram14_left.bind (run row23071Orientation.signs 3 0x6490605265b2) = box23071_10_gram15_run0 :=
  box23071_10_gram15_run0_eq

private def box23071_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_10_gram15_run0 0 0 0 7 (175350044747202) false).map Grid.toRows)
private def box23071_10_gram15_left : Option (Grid 12) := box23071_10_gram15_leftRows.map Grid.ofRows
private theorem box23071_10_gram15_left_eq : splitChild? row23071Orientation.signs box23071_10_gram15_run0 0 0 0 7 (175350044747202) false = box23071_10_gram15_left := by decide +kernel

private def box23071_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_10_gram15_run0 0 0 0 7 (175350044747202) true).map Grid.toRows)
private def box23071_10_gram15_right : Option (Grid 12) := box23071_10_gram15_rightRows.map Grid.ofRows
private theorem box23071_10_gram15_right_eq : splitChild? row23071Orientation.signs box23071_10_gram15_run0 0 0 0 7 (175350044747202) true = box23071_10_gram15_right := by decide +kernel

private def box23071_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_10_gram15_left.bind (run row23071Orientation.signs 1 0xa087))).map Grid.toRows)
private def box23071_10_gram16_run0 : Option (Grid 12) := box23071_10_gram16_run0Rows.map Grid.ofRows
private theorem box23071_10_gram16_run0_eq : (box23071_10_gram15_left.bind (run row23071Orientation.signs 1 0xa087)) = box23071_10_gram16_run0 := by decide +kernel

private theorem box23071_10_gram16_run : box23071_10_gram15_left.bind (run row23071Orientation.signs 1 0xa087) = box23071_10_gram16_run0 :=
  box23071_10_gram16_run0_eq

private def box23071_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_10_gram16_run0 0 0 2 11 (115026706933790) false).map Grid.toRows)
private def box23071_10_gram16_left : Option (Grid 12) := box23071_10_gram16_leftRows.map Grid.ofRows
private theorem box23071_10_gram16_left_eq : splitChild? row23071Orientation.signs box23071_10_gram16_run0 0 0 2 11 (115026706933790) false = box23071_10_gram16_left := by decide +kernel

private def box23071_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_10_gram16_run0 0 0 2 11 (115026706933790) true).map Grid.toRows)
private def box23071_10_gram16_right : Option (Grid 12) := box23071_10_gram16_rightRows.map Grid.ofRows
private theorem box23071_10_gram16_right_eq : splitChild? row23071Orientation.signs box23071_10_gram16_run0 0 0 2 11 (115026706933790) true = box23071_10_gram16_right := by decide +kernel

private def box23071_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_10_gram16_left.bind (run row23071Orientation.signs 32 0xa19691a461a491a261a2a142428192a06490a960a940a130213042a640a6a064a6b2a382a072607232a0649082baa2b7a2b56184a06476b26052a5b776b575b265b2))).map Grid.toRows)
private def box23071_10_gram17_run0 : Option (Grid 12) := box23071_10_gram17_run0Rows.map Grid.ofRows
private theorem box23071_10_gram17_run0_eq : (box23071_10_gram16_left.bind (run row23071Orientation.signs 32 0xa19691a461a491a261a2a142428192a06490a960a940a130213042a640a6a064a6b2a382a072607232a0649082baa2b7a2b56184a06476b26052a5b776b575b265b2)) = box23071_10_gram17_run0 := by decide +kernel

private def box23071_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_10_gram17_run0.bind (run row23071Orientation.signs 1 0xa196))).map Grid.toRows)
private def box23071_10_gram17_run32 : Option (Grid 12) := box23071_10_gram17_run32Rows.map Grid.ofRows
private theorem box23071_10_gram17_run32_eq : (box23071_10_gram17_run0.bind (run row23071Orientation.signs 1 0xa196)) = box23071_10_gram17_run32 := by decide +kernel

private theorem box23071_10_gram17_run : box23071_10_gram16_left.bind (run row23071Orientation.signs 33 0xa19691a461a491a261a2a142428192a06490a960a940a130213042a640a6a064a6b2a382a072607232a0649082baa2b7a2b56184a06476b26052a5b776b575b265b2) = box23071_10_gram17_run32 :=
  run_from_eq row23071Orientation.signs 32 1 0xa19691a461a491a261a2a142428192a06490a960a940a130213042a640a6a064a6b2a382a072607232a0649082baa2b7a2b56184a06476b26052a5b776b575b265b2 box23071_10_gram17_run0_eq (box23071_10_gram17_run32_eq)

def box23071_10_gram17 : Tree 12 := .close 33 0xa19691a461a491a261a2a142428192a06490a960a940a130213042a640a6a064a6b2a382a072607232a0649082baa2b7a2b56184a06476b26052a5b776b575b265b2
private theorem box23071_10_gram17_checked : box23071_10_gram17.checkToFrom row23071Orientation.signs (fun _ => false) box23071_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box23071_10_gram17_run (by decide +kernel)

private def box23071_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_10_gram16_right.bind (run row23071Orientation.signs 9 0xb094b0646052b4a0b960a0b765b2b072b052))).map Grid.toRows)
private def box23071_10_gram18_run0 : Option (Grid 12) := box23071_10_gram18_run0Rows.map Grid.ofRows
private theorem box23071_10_gram18_run0_eq : (box23071_10_gram16_right.bind (run row23071Orientation.signs 9 0xb094b0646052b4a0b960a0b765b2b072b052)) = box23071_10_gram18_run0 := by decide +kernel

private theorem box23071_10_gram18_run : box23071_10_gram16_right.bind (run row23071Orientation.signs 9 0xb094b0646052b4a0b960a0b765b2b072b052) = box23071_10_gram18_run0 :=
  box23071_10_gram18_run0_eq

def box23071_10_gram18 : Tree 12 := .close 9 0xb094b0646052b4a0b960a0b765b2b072b052
private theorem box23071_10_gram18_checked : box23071_10_gram18.checkToFrom row23071Orientation.signs (fun _ => false) box23071_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box23071_10_gram18_run (by decide +kernel)

def box23071_10_gram16 : Tree 12 := .split 1 0xa087 2 11 (115026706933790) box23071_10_gram17 box23071_10_gram18
private theorem box23071_10_gram16_checked : box23071_10_gram16.checkToFrom row23071Orientation.signs (fun _ => false) box23071_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box23071_10_gram16_run box23071_10_gram16_left_eq box23071_10_gram16_right_eq box23071_10_gram17_checked box23071_10_gram18_checked

private def box23071_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_10_gram15_right.bind (run row23071Orientation.signs 1 0xa087))).map Grid.toRows)
private def box23071_10_gram19_run0 : Option (Grid 12) := box23071_10_gram19_run0Rows.map Grid.ofRows
private theorem box23071_10_gram19_run0_eq : (box23071_10_gram15_right.bind (run row23071Orientation.signs 1 0xa087)) = box23071_10_gram19_run0 := by decide +kernel

private theorem box23071_10_gram19_run : box23071_10_gram15_right.bind (run row23071Orientation.signs 1 0xa087) = box23071_10_gram19_run0 :=
  box23071_10_gram19_run0_eq

private def box23071_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_10_gram19_run0 0 0 2 11 (115026706933790) false).map Grid.toRows)
private def box23071_10_gram19_left : Option (Grid 12) := box23071_10_gram19_leftRows.map Grid.ofRows
private theorem box23071_10_gram19_left_eq : splitChild? row23071Orientation.signs box23071_10_gram19_run0 0 0 2 11 (115026706933790) false = box23071_10_gram19_left := by decide +kernel

private def box23071_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_10_gram19_run0 0 0 2 11 (115026706933790) true).map Grid.toRows)
private def box23071_10_gram19_right : Option (Grid 12) := box23071_10_gram19_rightRows.map Grid.ofRows
private theorem box23071_10_gram19_right_eq : splitChild? row23071Orientation.signs box23071_10_gram19_run0 0 0 2 11 (115026706933790) true = box23071_10_gram19_right := by decide +kernel

private def box23071_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_10_gram19_left.bind (run row23071Orientation.signs 32 0x21a881a686b46184a164b4a284a264a261a2b4628642a142a13242816490213086b782b742a6a6b2607232a0649082baa2b7a2b576b276a261526052a5b7a0b776b5a2b575b265b2b072b052))).map Grid.toRows)
private def box23071_10_gram20_run0 : Option (Grid 12) := box23071_10_gram20_run0Rows.map Grid.ofRows
private theorem box23071_10_gram20_run0_eq : (box23071_10_gram19_left.bind (run row23071Orientation.signs 32 0x21a881a686b46184a164b4a284a264a261a2b4628642a142a13242816490213086b782b742a6a6b2607232a0649082baa2b7a2b576b276a261526052a5b7a0b776b5a2b575b265b2b072b052)) = box23071_10_gram20_run0 := by decide +kernel

private def box23071_10_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_10_gram20_run0.bind (run row23071Orientation.signs 6 0x21a881a686b46184a164b4a2))).map Grid.toRows)
private def box23071_10_gram20_run32 : Option (Grid 12) := box23071_10_gram20_run32Rows.map Grid.ofRows
private theorem box23071_10_gram20_run32_eq : (box23071_10_gram20_run0.bind (run row23071Orientation.signs 6 0x21a881a686b46184a164b4a2)) = box23071_10_gram20_run32 := by decide +kernel

private theorem box23071_10_gram20_run : box23071_10_gram19_left.bind (run row23071Orientation.signs 38 0x21a881a686b46184a164b4a284a264a261a2b4628642a142a13242816490213086b782b742a6a6b2607232a0649082baa2b7a2b576b276a261526052a5b7a0b776b5a2b575b265b2b072b052) = box23071_10_gram20_run32 :=
  run_from_eq row23071Orientation.signs 32 6 0x21a881a686b46184a164b4a284a264a261a2b4628642a142a13242816490213086b782b742a6a6b2607232a0649082baa2b7a2b576b276a261526052a5b7a0b776b5a2b575b265b2b072b052 box23071_10_gram20_run0_eq (box23071_10_gram20_run32_eq)

def box23071_10_gram20 : Tree 12 := .close 38 0x21a881a686b46184a164b4a284a264a261a2b4628642a142a13242816490213086b782b742a6a6b2607232a0649082baa2b7a2b576b276a261526052a5b7a0b776b5a2b575b265b2b072b052
private theorem box23071_10_gram20_checked : box23071_10_gram20.checkToFrom row23071Orientation.signs (fun _ => false) box23071_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box23071_10_gram20_run (by decide +kernel)

private def box23071_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_10_gram19_right.bind (run row23071Orientation.signs 32 0x73b8a08761757164a382b352803232a0a087a382803232a0a087a382803232a0a38232a0712074ba74b8a0876184a382803232a0b46061a4a064649086b7a18276526152605282b7a2b576b265b2b072b052))).map Grid.toRows)
private def box23071_10_gram21_run0 : Option (Grid 12) := box23071_10_gram21_run0Rows.map Grid.ofRows
private theorem box23071_10_gram21_run0_eq : (box23071_10_gram19_right.bind (run row23071Orientation.signs 32 0x73b8a08761757164a382b352803232a0a087a382803232a0a087a382803232a0a38232a0712074ba74b8a0876184a382803232a0b46061a4a064649086b7a18276526152605282b7a2b576b265b2b072b052)) = box23071_10_gram21_run0 := by decide +kernel

private def box23071_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_10_gram21_run0.bind (run row23071Orientation.signs 9 0x73b8a08761757164a382b352803232a0a087))).map Grid.toRows)
private def box23071_10_gram21_run32 : Option (Grid 12) := box23071_10_gram21_run32Rows.map Grid.ofRows
private theorem box23071_10_gram21_run32_eq : (box23071_10_gram21_run0.bind (run row23071Orientation.signs 9 0x73b8a08761757164a382b352803232a0a087)) = box23071_10_gram21_run32 := by decide +kernel

private theorem box23071_10_gram21_run : box23071_10_gram19_right.bind (run row23071Orientation.signs 41 0x73b8a08761757164a382b352803232a0a087a382803232a0a087a382803232a0a38232a0712074ba74b8a0876184a382803232a0b46061a4a064649086b7a18276526152605282b7a2b576b265b2b072b052) = box23071_10_gram21_run32 :=
  run_from_eq row23071Orientation.signs 32 9 0x73b8a08761757164a382b352803232a0a087a382803232a0a087a382803232a0a38232a0712074ba74b8a0876184a382803232a0b46061a4a064649086b7a18276526152605282b7a2b576b265b2b072b052 box23071_10_gram21_run0_eq (box23071_10_gram21_run32_eq)

private def box23071_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_10_gram21_run32 0 0 0 7 (192339733244854) false).map Grid.toRows)
private def box23071_10_gram21_left : Option (Grid 12) := box23071_10_gram21_leftRows.map Grid.ofRows
private theorem box23071_10_gram21_left_eq : splitChild? row23071Orientation.signs box23071_10_gram21_run32 0 0 0 7 (192339733244854) false = box23071_10_gram21_left := by decide +kernel

private def box23071_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_10_gram21_run32 0 0 0 7 (192339733244854) true).map Grid.toRows)
private def box23071_10_gram21_right : Option (Grid 12) := box23071_10_gram21_rightRows.map Grid.ofRows
private theorem box23071_10_gram21_right_eq : splitChild? row23071Orientation.signs box23071_10_gram21_run32 0 0 0 7 (192339733244854) true = box23071_10_gram21_right := by decide +kernel

private def box23071_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_10_gram21_left.bind (run row23071Orientation.signs 22 0x7240742074ba40b742b642a642b5b0645481406164b06490b46084ba54b740b7b4a761757164b07274607160))).map Grid.toRows)
private def box23071_10_gram22_run0 : Option (Grid 12) := box23071_10_gram22_run0Rows.map Grid.ofRows
private theorem box23071_10_gram22_run0_eq : (box23071_10_gram21_left.bind (run row23071Orientation.signs 22 0x7240742074ba40b742b642a642b5b0645481406164b06490b46084ba54b740b7b4a761757164b07274607160)) = box23071_10_gram22_run0 := by decide +kernel

private theorem box23071_10_gram22_run : box23071_10_gram21_left.bind (run row23071Orientation.signs 22 0x7240742074ba40b742b642a642b5b0645481406164b06490b46084ba54b740b7b4a761757164b07274607160) = box23071_10_gram22_run0 :=
  box23071_10_gram22_run0_eq

def box23071_10_gram22 : Tree 12 := .close 22 0x7240742074ba40b742b642a642b5b0645481406164b06490b46084ba54b740b7b4a761757164b07274607160
private theorem box23071_10_gram22_checked : box23071_10_gram22.checkToFrom row23071Orientation.signs (fun _ => false) box23071_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box23071_10_gram22_run (by decide +kernel)

private def box23071_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_10_gram21_right.bind (run row23071Orientation.signs 32 0x6174716476546152753276b154717461762164a032a0649021307120321074baa3b873b8a08721b6b1756175b1a471a461a4a164a064a2737652b35276427532803254814281406132a06490b4607460a1307130213084ba74ba81baa3b873b8b4a7b387b087a08742a6b175617571a461a4a164a0642153b3528032406132a06490b4607460a130713074baa3b873b8b387b087a087617561a47164a064b3528032406132a0b460a130713074baa3b873b8b387b087a087617571a461a4a164b352803232a0b460a1307130a3b873b8b387a08761758073b072b352803232a0746071307320))).map Grid.toRows)
private def box23071_10_gram23_run0 : Option (Grid 12) := box23071_10_gram23_run0Rows.map Grid.ofRows
private theorem box23071_10_gram23_run0_eq : (box23071_10_gram21_right.bind (run row23071Orientation.signs 32 0x6174716476546152753276b154717461762164a032a0649021307120321074baa3b873b8a08721b6b1756175b1a471a461a4a164a064a2737652b35276427532803254814281406132a06490b4607460a1307130213084ba74ba81baa3b873b8b4a7b387b087a08742a6b175617571a461a4a164a0642153b3528032406132a06490b4607460a130713074baa3b873b8b387b087a087617561a47164a064b3528032406132a0b460a130713074baa3b873b8b387b087a087617571a461a4a164b352803232a0b460a1307130a3b873b8b387a08761758073b072b352803232a0746071307320)) = box23071_10_gram23_run0 := by decide +kernel

private def box23071_10_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_10_gram23_run0.bind (run row23071Orientation.signs 32 0x6174716476546152753276b154717461762164a032a0649021307120321074baa3b873b8a08721b6b1756175b1a471a461a4a164a064a2737652b35276427532803254814281406132a06490b4607460a1307130213084ba74ba81baa3b873b8b4a7b387b087a08742a6b175617571a461a4a164a0642153b3528032406132a06490b4607460a130713074baa3b873b8b387b087a087617561a47164a064b3528032406132a0))).map Grid.toRows)
private def box23071_10_gram23_run32 : Option (Grid 12) := box23071_10_gram23_run32Rows.map Grid.ofRows
private theorem box23071_10_gram23_run32_eq : (box23071_10_gram23_run0.bind (run row23071Orientation.signs 32 0x6174716476546152753276b154717461762164a032a0649021307120321074baa3b873b8a08721b6b1756175b1a471a461a4a164a064a2737652b35276427532803254814281406132a06490b4607460a1307130213084ba74ba81baa3b873b8b4a7b387b087a08742a6b175617571a461a4a164a0642153b3528032406132a06490b4607460a130713074baa3b873b8b387b087a087617561a47164a064b3528032406132a0)) = box23071_10_gram23_run32 := by decide +kernel

private def box23071_10_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_10_gram23_run32.bind (run row23071Orientation.signs 32 0x6174716476546152753276b154717461762164a032a0649021307120321074baa3b873b8a08721b6b1756175b1a471a461a4a164a064a2737652b35276427532803254814281406132a06490b4607460a1307130213084ba74ba81baa3b873b8b4a7b387b087))).map Grid.toRows)
private def box23071_10_gram23_run64 : Option (Grid 12) := box23071_10_gram23_run64Rows.map Grid.ofRows
private theorem box23071_10_gram23_run64_eq : (box23071_10_gram23_run32.bind (run row23071Orientation.signs 32 0x6174716476546152753276b154717461762164a032a0649021307120321074baa3b873b8a08721b6b1756175b1a471a461a4a164a064a2737652b35276427532803254814281406132a06490b4607460a1307130213084ba74ba81baa3b873b8b4a7b387b087)) = box23071_10_gram23_run64 := by decide +kernel

private def box23071_10_gram23_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_10_gram23_run64.bind (run row23071Orientation.signs 19 0x6174716476546152753276b154717461762164a032a0649021307120321074baa3b873b8a087))).map Grid.toRows)
private def box23071_10_gram23_run96 : Option (Grid 12) := box23071_10_gram23_run96Rows.map Grid.ofRows
private theorem box23071_10_gram23_run96_eq : (box23071_10_gram23_run64.bind (run row23071Orientation.signs 19 0x6174716476546152753276b154717461762164a032a0649021307120321074baa3b873b8a087)) = box23071_10_gram23_run96 := by decide +kernel

private theorem box23071_10_gram23_run : box23071_10_gram21_right.bind (run row23071Orientation.signs 115 0x6174716476546152753276b154717461762164a032a0649021307120321074baa3b873b8a08721b6b1756175b1a471a461a4a164a064a2737652b35276427532803254814281406132a06490b4607460a1307130213084ba74ba81baa3b873b8b4a7b387b087a08742a6b175617571a461a4a164a0642153b3528032406132a06490b4607460a130713074baa3b873b8b387b087a087617561a47164a064b3528032406132a0b460a130713074baa3b873b8b387b087a087617571a461a4a164b352803232a0b460a1307130a3b873b8b387a08761758073b072b352803232a0746071307320) = box23071_10_gram23_run96 :=
  run_from_eq row23071Orientation.signs 32 83 0x6174716476546152753276b154717461762164a032a0649021307120321074baa3b873b8a08721b6b1756175b1a471a461a4a164a064a2737652b35276427532803254814281406132a06490b4607460a1307130213084ba74ba81baa3b873b8b4a7b387b087a08742a6b175617571a461a4a164a0642153b3528032406132a06490b4607460a130713074baa3b873b8b387b087a087617561a47164a064b3528032406132a0b460a130713074baa3b873b8b387b087a087617571a461a4a164b352803232a0b460a1307130a3b873b8b387a08761758073b072b352803232a0746071307320 box23071_10_gram23_run0_eq (run_from_eq row23071Orientation.signs 32 51 0x6174716476546152753276b154717461762164a032a0649021307120321074baa3b873b8a08721b6b1756175b1a471a461a4a164a064a2737652b35276427532803254814281406132a06490b4607460a1307130213084ba74ba81baa3b873b8b4a7b387b087a08742a6b175617571a461a4a164a0642153b3528032406132a06490b4607460a130713074baa3b873b8b387b087a087617561a47164a064b3528032406132a0 box23071_10_gram23_run32_eq (run_from_eq row23071Orientation.signs 32 19 0x6174716476546152753276b154717461762164a032a0649021307120321074baa3b873b8a08721b6b1756175b1a471a461a4a164a064a2737652b35276427532803254814281406132a06490b4607460a1307130213084ba74ba81baa3b873b8b4a7b387b087 box23071_10_gram23_run64_eq (box23071_10_gram23_run96_eq)))

def box23071_10_gram23 : Tree 12 := .close 115 0x6174716476546152753276b154717461762164a032a0649021307120321074baa3b873b8a08721b6b1756175b1a471a461a4a164a064a2737652b35276427532803254814281406132a06490b4607460a1307130213084ba74ba81baa3b873b8b4a7b387b087a08742a6b175617571a461a4a164a0642153b3528032406132a06490b4607460a130713074baa3b873b8b387b087a087617561a47164a064b3528032406132a0b460a130713074baa3b873b8b387b087a087617571a461a4a164b352803232a0b460a1307130a3b873b8b387a08761758073b072b352803232a0746071307320
private theorem box23071_10_gram23_checked : box23071_10_gram23.checkToFrom row23071Orientation.signs (fun _ => false) box23071_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box23071_10_gram23_run (by decide +kernel)

def box23071_10_gram21 : Tree 12 := .split 41 0x73b8a08761757164a382b352803232a0a087a382803232a0a087a382803232a0a38232a0712074ba74b8a0876184a382803232a0b46061a4a064649086b7a18276526152605282b7a2b576b265b2b072b052 0 7 (192339733244854) box23071_10_gram22 box23071_10_gram23
private theorem box23071_10_gram21_checked : box23071_10_gram21.checkToFrom row23071Orientation.signs (fun _ => false) box23071_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box23071_10_gram21_run box23071_10_gram21_left_eq box23071_10_gram21_right_eq box23071_10_gram22_checked box23071_10_gram23_checked

def box23071_10_gram19 : Tree 12 := .split 1 0xa087 2 11 (115026706933790) box23071_10_gram20 box23071_10_gram21
private theorem box23071_10_gram19_checked : box23071_10_gram19.checkToFrom row23071Orientation.signs (fun _ => false) box23071_10_gram15_right = true :=
  Tree.checkToFrom_split_eq box23071_10_gram19_run box23071_10_gram19_left_eq box23071_10_gram19_right_eq box23071_10_gram20_checked box23071_10_gram21_checked

def box23071_10_gram15 : Tree 12 := .split 3 0x6490605265b2 0 7 (175350044747202) box23071_10_gram16 box23071_10_gram19
private theorem box23071_10_gram15_checked : box23071_10_gram15.checkToFrom row23071Orientation.signs (fun _ => false) box23071_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box23071_10_gram15_run box23071_10_gram15_left_eq box23071_10_gram15_right_eq box23071_10_gram16_checked box23071_10_gram19_checked

private def box23071_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_10_gram14_right.bind (run row23071Orientation.signs 1 0xb072))).map Grid.toRows)
private def box23071_10_gram24_run0 : Option (Grid 12) := box23071_10_gram24_run0Rows.map Grid.ofRows
private theorem box23071_10_gram24_run0_eq : (box23071_10_gram14_right.bind (run row23071Orientation.signs 1 0xb072)) = box23071_10_gram24_run0 := by decide +kernel

private theorem box23071_10_gram24_run : box23071_10_gram14_right.bind (run row23071Orientation.signs 1 0xb072) = box23071_10_gram24_run0 :=
  box23071_10_gram24_run0_eq

def box23071_10_gram24 : Tree 12 := .close 1 0xb072
private theorem box23071_10_gram24_checked : box23071_10_gram24.checkToFrom row23071Orientation.signs (fun _ => false) box23071_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box23071_10_gram24_run (by decide +kernel)

def box23071_10_gram14 : Tree 12 := .split 0 0x0 2 11 (132276375868806) box23071_10_gram15 box23071_10_gram24
private theorem box23071_10_gram14_checked : box23071_10_gram14.checkToFrom row23071Orientation.signs (fun _ => false) box23071_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box23071_10_gram14_run box23071_10_gram14_left_eq box23071_10_gram14_right_eq box23071_10_gram15_checked box23071_10_gram24_checked

def box23071_10_gram12 : Tree 12 := .split 18 0xb0525021213032102153213032102153213032102153706221303210215376a282b7a2b5 0 7 (141370667751899) box23071_10_gram13 box23071_10_gram14
private theorem box23071_10_gram12_checked : box23071_10_gram12.checkToFrom row23071Orientation.signs (fun _ => false) box23071_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box23071_10_gram12_run box23071_10_gram12_left_eq box23071_10_gram12_right_eq box23071_10_gram13_checked box23071_10_gram14_checked

def box23071_10_gram0 : Tree 12 := .split 15 0x80515021213032107385a0646490213064a9a5b785b7a5872185b275a062 2 11 (97777037998774) box23071_10_gram1 box23071_10_gram12
private theorem box23071_10_gram0_checked : box23071_10_gram0.checkToFrom row23071Orientation.signs (fun _ => false) box23071_10_start = true :=
  Tree.checkToFrom_split_eq box23071_10_gram0_run box23071_10_gram0_left_eq box23071_10_gram0_right_eq box23071_10_gram1_checked box23071_10_gram12_checked

def box23071_10 : CoherenceTree 12 := .box box23071_10_gram0

theorem box23071_10_checked : box23071_10.withAngles row23071Pattern row23071Orientation.signs row23071Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23071Pattern) (s := row23071Orientation.signs) (cuts := row23071Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box23071_10_gram0)
    box23071_10_start_eq box23071_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
