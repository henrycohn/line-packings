module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12313 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12313_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12313Pattern row12313Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box12313_10_start : Option (Grid 12) := box12313_10_startRows.map Grid.ofRows
private theorem box12313_10_start_eq : (some (angleStart row12313Pattern row12313Cuts (207482242207841, 207851678114774))) = box12313_10_start := by decide +kernel

private def box12313_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_10_start.bind (run row12313Orientation.signs 4 0x3210a38621303210))).map Grid.toRows)
private def box12313_10_gram0_run0 : Option (Grid 12) := box12313_10_gram0_run0Rows.map Grid.ofRows
private theorem box12313_10_gram0_run0_eq : (box12313_10_start.bind (run row12313Orientation.signs 4 0x3210a38621303210)) = box12313_10_gram0_run0 := by decide +kernel

private theorem box12313_10_gram0_run : box12313_10_start.bind (run row12313Orientation.signs 4 0x3210a38621303210) = box12313_10_gram0_run0 :=
  box12313_10_gram0_run0_eq

private def box12313_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_10_gram0_run0 0 0 6 11 (-114965182942013) false).map Grid.toRows)
private def box12313_10_gram0_left : Option (Grid 12) := box12313_10_gram0_leftRows.map Grid.ofRows
private theorem box12313_10_gram0_left_eq : splitChild? row12313Orientation.signs box12313_10_gram0_run0 0 0 6 11 (-114965182942013) false = box12313_10_gram0_left := by decide +kernel

private def box12313_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_10_gram0_run0 0 0 6 11 (-114965182942013) true).map Grid.toRows)
private def box12313_10_gram0_right : Option (Grid 12) := box12313_10_gram0_rightRows.map Grid.ofRows
private theorem box12313_10_gram0_right_eq : splitChild? row12313Orientation.signs box12313_10_gram0_run0 0 0 6 11 (-114965182942013) true = box12313_10_gram0_right := by decide +kernel

private def box12313_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_10_gram0_left.bind (run row12313Orientation.signs 14 0x2130a37632b863b7a7b692b6b682b286829564ba85b692b682b6b386))).map Grid.toRows)
private def box12313_10_gram1_run0 : Option (Grid 12) := box12313_10_gram1_run0Rows.map Grid.ofRows
private theorem box12313_10_gram1_run0_eq : (box12313_10_gram0_left.bind (run row12313Orientation.signs 14 0x2130a37632b863b7a7b692b6b682b286829564ba85b692b682b6b386)) = box12313_10_gram1_run0 := by decide +kernel

private theorem box12313_10_gram1_run : box12313_10_gram0_left.bind (run row12313Orientation.signs 14 0x2130a37632b863b7a7b692b6b682b286829564ba85b692b682b6b386) = box12313_10_gram1_run0 :=
  box12313_10_gram1_run0_eq

private def box12313_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_10_gram1_run0 0 0 9 11 (-81916699738507) false).map Grid.toRows)
private def box12313_10_gram1_left : Option (Grid 12) := box12313_10_gram1_leftRows.map Grid.ofRows
private theorem box12313_10_gram1_left_eq : splitChild? row12313Orientation.signs box12313_10_gram1_run0 0 0 9 11 (-81916699738507) false = box12313_10_gram1_left := by decide +kernel

private def box12313_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_10_gram1_run0 0 0 9 11 (-81916699738507) true).map Grid.toRows)
private def box12313_10_gram1_right : Option (Grid 12) := box12313_10_gram1_rightRows.map Grid.ofRows
private theorem box12313_10_gram1_right_eq : splitChild? row12313Orientation.signs box12313_10_gram1_run0 0 0 9 11 (-81916699738507) true = box12313_10_gram1_right := by decide +kernel

private def box12313_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_10_gram1_left.bind (run row12313Orientation.signs 21 0x74212130321072ba74b972a932b8a7b674a6a796a2964296b695b2958295b965a9648592659264b992b6))).map Grid.toRows)
private def box12313_10_gram2_run0 : Option (Grid 12) := box12313_10_gram2_run0Rows.map Grid.ofRows
private theorem box12313_10_gram2_run0_eq : (box12313_10_gram1_left.bind (run row12313Orientation.signs 21 0x74212130321072ba74b972a932b8a7b674a6a796a2964296b695b2958295b965a9648592659264b992b6)) = box12313_10_gram2_run0 := by decide +kernel

private theorem box12313_10_gram2_run : box12313_10_gram1_left.bind (run row12313Orientation.signs 21 0x74212130321072ba74b972a932b8a7b674a6a796a2964296b695b2958295b965a9648592659264b992b6) = box12313_10_gram2_run0 :=
  box12313_10_gram2_run0_eq

def box12313_10_gram2 : Tree 12 := .close 21 0x74212130321072ba74b972a932b8a7b674a6a796a2964296b695b2958295b965a9648592659264b992b6
private theorem box12313_10_gram2_checked : box12313_10_gram2.checkToFrom row12313Orientation.signs (fun _ => false) box12313_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box12313_10_gram2_run (by decide +kernel)

private def box12313_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_10_gram1_right.bind (run row12313Orientation.signs 31 0x21a3a382a142a13242513241a3212130512032104296a386a2865086436586b26082a1425142213064b965b853b832b84296b2868295b98585b964b93210))).map Grid.toRows)
private def box12313_10_gram3_run0 : Option (Grid 12) := box12313_10_gram3_run0Rows.map Grid.ofRows
private theorem box12313_10_gram3_run0_eq : (box12313_10_gram1_right.bind (run row12313Orientation.signs 31 0x21a3a382a142a13242513241a3212130512032104296a386a2865086436586b26082a1425142213064b965b853b832b84296b2868295b98585b964b93210)) = box12313_10_gram3_run0 := by decide +kernel

private theorem box12313_10_gram3_run : box12313_10_gram1_right.bind (run row12313Orientation.signs 31 0x21a3a382a142a13242513241a3212130512032104296a386a2865086436586b26082a1425142213064b965b853b832b84296b2868295b98585b964b93210) = box12313_10_gram3_run0 :=
  box12313_10_gram3_run0_eq

def box12313_10_gram3 : Tree 12 := .close 31 0x21a3a382a142a13242513241a3212130512032104296a386a2865086436586b26082a1425142213064b965b853b832b84296b2868295b98585b964b93210
private theorem box12313_10_gram3_checked : box12313_10_gram3.checkToFrom row12313Orientation.signs (fun _ => false) box12313_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box12313_10_gram3_run (by decide +kernel)

def box12313_10_gram1 : Tree 12 := .split 14 0x2130a37632b863b7a7b692b6b682b286829564ba85b692b682b6b386 9 11 (-81916699738507) box12313_10_gram2 box12313_10_gram3
private theorem box12313_10_gram1_checked : box12313_10_gram1.checkToFrom row12313Orientation.signs (fun _ => false) box12313_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box12313_10_gram1_run box12313_10_gram1_left_eq box12313_10_gram1_right_eq box12313_10_gram2_checked box12313_10_gram3_checked

private def box12313_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_10_gram0_right.bind (run row12313Orientation.signs 1 0xa7b6))).map Grid.toRows)
private def box12313_10_gram4_run0 : Option (Grid 12) := box12313_10_gram4_run0Rows.map Grid.ofRows
private theorem box12313_10_gram4_run0_eq : (box12313_10_gram0_right.bind (run row12313Orientation.signs 1 0xa7b6)) = box12313_10_gram4_run0 := by decide +kernel

private theorem box12313_10_gram4_run : box12313_10_gram0_right.bind (run row12313Orientation.signs 1 0xa7b6) = box12313_10_gram4_run0 :=
  box12313_10_gram4_run0_eq

private def box12313_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_10_gram4_run0 0 0 9 11 (-113523452323222) false).map Grid.toRows)
private def box12313_10_gram4_left : Option (Grid 12) := box12313_10_gram4_leftRows.map Grid.ofRows
private theorem box12313_10_gram4_left_eq : splitChild? row12313Orientation.signs box12313_10_gram4_run0 0 0 9 11 (-113523452323222) false = box12313_10_gram4_left := by decide +kernel

private def box12313_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_10_gram4_run0 0 0 9 11 (-113523452323222) true).map Grid.toRows)
private def box12313_10_gram4_right : Option (Grid 12) := box12313_10_gram4_rightRows.map Grid.ofRows
private theorem box12313_10_gram4_right_eq : splitChild? row12313Orientation.signs box12313_10_gram4_run0 0 0 9 11 (-113523452323222) true = box12313_10_gram4_right := by decide +kernel

private def box12313_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_10_gram4_left.bind (run row12313Orientation.signs 26 0x43b7b49774a62130321085b964b9b9742130321074a6213064b932a993b8b974a3b774a674b964b9b398a9b7b397b19792b692b5))).map Grid.toRows)
private def box12313_10_gram5_run0 : Option (Grid 12) := box12313_10_gram5_run0Rows.map Grid.ofRows
private theorem box12313_10_gram5_run0_eq : (box12313_10_gram4_left.bind (run row12313Orientation.signs 26 0x43b7b49774a62130321085b964b9b9742130321074a6213064b932a993b8b974a3b774a674b964b9b398a9b7b397b19792b692b5)) = box12313_10_gram5_run0 := by decide +kernel

private theorem box12313_10_gram5_run : box12313_10_gram4_left.bind (run row12313Orientation.signs 26 0x43b7b49774a62130321085b964b9b9742130321074a6213064b932a993b8b974a3b774a674b964b9b398a9b7b397b19792b692b5) = box12313_10_gram5_run0 :=
  box12313_10_gram5_run0_eq

private def box12313_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_10_gram5_run0 0 0 6 11 (-69685450903132) false).map Grid.toRows)
private def box12313_10_gram5_left : Option (Grid 12) := box12313_10_gram5_leftRows.map Grid.ofRows
private theorem box12313_10_gram5_left_eq : splitChild? row12313Orientation.signs box12313_10_gram5_run0 0 0 6 11 (-69685450903132) false = box12313_10_gram5_left := by decide +kernel

private def box12313_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_10_gram5_run0 0 0 6 11 (-69685450903132) true).map Grid.toRows)
private def box12313_10_gram5_right : Option (Grid 12) := box12313_10_gram5_rightRows.map Grid.ofRows
private theorem box12313_10_gram5_right_eq : splitChild? row12313Orientation.signs box12313_10_gram5_run0 0 0 6 11 (-69685450903132) true = box12313_10_gram5_right := by decide +kernel

private def box12313_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_10_gram5_left.bind (run row12313Orientation.signs 23 0xa8323241a3212130321082b943b774a6429682b5b295a142213064b942b932a9a3b7a9b6a7b692b64296b29592a3))).map Grid.toRows)
private def box12313_10_gram6_run0 : Option (Grid 12) := box12313_10_gram6_run0Rows.map Grid.ofRows
private theorem box12313_10_gram6_run0_eq : (box12313_10_gram5_left.bind (run row12313Orientation.signs 23 0xa8323241a3212130321082b943b774a6429682b5b295a142213064b942b932a9a3b7a9b6a7b692b64296b29592a3)) = box12313_10_gram6_run0 := by decide +kernel

private theorem box12313_10_gram6_run : box12313_10_gram5_left.bind (run row12313Orientation.signs 23 0xa8323241a3212130321082b943b774a6429682b5b295a142213064b942b932a9a3b7a9b6a7b692b64296b29592a3) = box12313_10_gram6_run0 :=
  box12313_10_gram6_run0_eq

def box12313_10_gram6 : Tree 12 := .close 23 0xa8323241a3212130321082b943b774a6429682b5b295a142213064b942b932a9a3b7a9b6a7b692b64296b29592a3
private theorem box12313_10_gram6_checked : box12313_10_gram6.checkToFrom row12313Orientation.signs (fun _ => false) box12313_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box12313_10_gram6_run (by decide +kernel)

private def box12313_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_10_gram5_right.bind (run row12313Orientation.signs 29 0x321021b6b186b29561a492a3b183a18361b2b1a281a2a1426142a1323241213064b932a8a3b7b6a7a7b682b642b6429682b542b5b29592a33210))).map Grid.toRows)
private def box12313_10_gram7_run0 : Option (Grid 12) := box12313_10_gram7_run0Rows.map Grid.ofRows
private theorem box12313_10_gram7_run0_eq : (box12313_10_gram5_right.bind (run row12313Orientation.signs 29 0x321021b6b186b29561a492a3b183a18361b2b1a281a2a1426142a1323241213064b932a8a3b7b6a7a7b682b642b6429682b542b5b29592a33210)) = box12313_10_gram7_run0 := by decide +kernel

private theorem box12313_10_gram7_run : box12313_10_gram5_right.bind (run row12313Orientation.signs 29 0x321021b6b186b29561a492a3b183a18361b2b1a281a2a1426142a1323241213064b932a8a3b7b6a7a7b682b642b6429682b542b5b29592a33210) = box12313_10_gram7_run0 :=
  box12313_10_gram7_run0_eq

def box12313_10_gram7 : Tree 12 := .close 29 0x321021b6b186b29561a492a3b183a18361b2b1a281a2a1426142a1323241213064b932a8a3b7b6a7a7b682b642b6429682b542b5b29592a33210
private theorem box12313_10_gram7_checked : box12313_10_gram7.checkToFrom row12313Orientation.signs (fun _ => false) box12313_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box12313_10_gram7_run (by decide +kernel)

def box12313_10_gram5 : Tree 12 := .split 26 0x43b7b49774a62130321085b964b9b9742130321074a6213064b932a993b8b974a3b774a674b964b9b398a9b7b397b19792b692b5 6 11 (-69685450903132) box12313_10_gram6 box12313_10_gram7
private theorem box12313_10_gram5_checked : box12313_10_gram5.checkToFrom row12313Orientation.signs (fun _ => false) box12313_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box12313_10_gram5_run box12313_10_gram5_left_eq box12313_10_gram5_right_eq box12313_10_gram6_checked box12313_10_gram7_checked

private theorem box12313_10_gram8_run : box12313_10_gram4_right.bind (run row12313Orientation.signs 0 0x0) = box12313_10_gram4_right :=
  run_from_zero row12313Orientation.signs 0 box12313_10_gram4_right

private def box12313_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_10_gram4_right 0 0 6 11 (-69685450903132) false).map Grid.toRows)
private def box12313_10_gram8_left : Option (Grid 12) := box12313_10_gram8_leftRows.map Grid.ofRows
private theorem box12313_10_gram8_left_eq : splitChild? row12313Orientation.signs box12313_10_gram4_right 0 0 6 11 (-69685450903132) false = box12313_10_gram8_left := by decide +kernel

private def box12313_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_10_gram4_right 0 0 6 11 (-69685450903132) true).map Grid.toRows)
private def box12313_10_gram8_right : Option (Grid 12) := box12313_10_gram8_rightRows.map Grid.ofRows
private theorem box12313_10_gram8_right_eq : splitChild? row12313Orientation.signs box12313_10_gram4_right 0 0 6 11 (-69685450903132) true = box12313_10_gram8_right := by decide +kernel

private def box12313_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_10_gram8_left.bind (run row12313Orientation.signs 1 0xb386))).map Grid.toRows)
private def box12313_10_gram9_run0 : Option (Grid 12) := box12313_10_gram9_run0Rows.map Grid.ofRows
private theorem box12313_10_gram9_run0_eq : (box12313_10_gram8_left.bind (run row12313Orientation.signs 1 0xb386)) = box12313_10_gram9_run0 := by decide +kernel

private theorem box12313_10_gram9_run : box12313_10_gram8_left.bind (run row12313Orientation.signs 1 0xb386) = box12313_10_gram9_run0 :=
  box12313_10_gram9_run0_eq

private def box12313_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_10_gram9_run0 0 0 9 11 (-68964585593736) false).map Grid.toRows)
private def box12313_10_gram9_left : Option (Grid 12) := box12313_10_gram9_leftRows.map Grid.ofRows
private theorem box12313_10_gram9_left_eq : splitChild? row12313Orientation.signs box12313_10_gram9_run0 0 0 9 11 (-68964585593736) false = box12313_10_gram9_left := by decide +kernel

private def box12313_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_10_gram9_run0 0 0 9 11 (-68964585593736) true).map Grid.toRows)
private def box12313_10_gram9_right : Option (Grid 12) := box12313_10_gram9_rightRows.map Grid.ofRows
private theorem box12313_10_gram9_right_eq : splitChild? row12313Orientation.signs box12313_10_gram9_run0 0 0 9 11 (-68964585593736) true = box12313_10_gram9_right := by decide +kernel

private theorem box12313_10_gram10_run : box12313_10_gram9_left.bind (run row12313Orientation.signs 0 0x0) = box12313_10_gram9_left :=
  run_from_zero row12313Orientation.signs 0 box12313_10_gram9_left

private def box12313_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_10_gram9_left 0 0 6 11 (-92325316922573) false).map Grid.toRows)
private def box12313_10_gram10_left : Option (Grid 12) := box12313_10_gram10_leftRows.map Grid.ofRows
private theorem box12313_10_gram10_left_eq : splitChild? row12313Orientation.signs box12313_10_gram9_left 0 0 6 11 (-92325316922573) false = box12313_10_gram10_left := by decide +kernel

private def box12313_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_10_gram9_left 0 0 6 11 (-92325316922573) true).map Grid.toRows)
private def box12313_10_gram10_right : Option (Grid 12) := box12313_10_gram10_rightRows.map Grid.ofRows
private theorem box12313_10_gram10_right_eq : splitChild? row12313Orientation.signs box12313_10_gram9_left 0 0 6 11 (-92325316922573) true = box12313_10_gram10_right := by decide +kernel

private def box12313_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_10_gram10_left.bind (run row12313Orientation.signs 5 0xb295a7b692b682b6b386))).map Grid.toRows)
private def box12313_10_gram11_run0 : Option (Grid 12) := box12313_10_gram11_run0Rows.map Grid.ofRows
private theorem box12313_10_gram11_run0_eq : (box12313_10_gram10_left.bind (run row12313Orientation.signs 5 0xb295a7b692b682b6b386)) = box12313_10_gram11_run0 := by decide +kernel

private theorem box12313_10_gram11_run : box12313_10_gram10_left.bind (run row12313Orientation.signs 5 0xb295a7b692b682b6b386) = box12313_10_gram11_run0 :=
  box12313_10_gram11_run0_eq

private def box12313_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_10_gram11_run0 0 0 9 11 (-91244018958479) false).map Grid.toRows)
private def box12313_10_gram11_left : Option (Grid 12) := box12313_10_gram11_leftRows.map Grid.ofRows
private theorem box12313_10_gram11_left_eq : splitChild? row12313Orientation.signs box12313_10_gram11_run0 0 0 9 11 (-91244018958479) false = box12313_10_gram11_left := by decide +kernel

private def box12313_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_10_gram11_run0 0 0 9 11 (-91244018958479) true).map Grid.toRows)
private def box12313_10_gram11_right : Option (Grid 12) := box12313_10_gram11_rightRows.map Grid.ofRows
private theorem box12313_10_gram11_right_eq : splitChild? row12313Orientation.signs box12313_10_gram11_run0 0 0 9 11 (-91244018958479) true = box12313_10_gram11_right := by decide +kernel

private def box12313_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_10_gram11_left.bind (run row12313Orientation.signs 26 0x724142317421432121304310321043b72174b4a242714021213032b8a2b672b674a64296b295829585b974b964b972a9a9b692b6))).map Grid.toRows)
private def box12313_10_gram12_run0 : Option (Grid 12) := box12313_10_gram12_run0Rows.map Grid.ofRows
private theorem box12313_10_gram12_run0_eq : (box12313_10_gram11_left.bind (run row12313Orientation.signs 26 0x724142317421432121304310321043b72174b4a242714021213032b8a2b672b674a64296b295829585b974b964b972a9a9b692b6)) = box12313_10_gram12_run0 := by decide +kernel

private theorem box12313_10_gram12_run : box12313_10_gram11_left.bind (run row12313Orientation.signs 26 0x724142317421432121304310321043b72174b4a242714021213032b8a2b672b674a64296b295829585b974b964b972a9a9b692b6) = box12313_10_gram12_run0 :=
  box12313_10_gram12_run0_eq

def box12313_10_gram12 : Tree 12 := .close 26 0x724142317421432121304310321043b72174b4a242714021213032b8a2b672b674a64296b295829585b974b964b972a9a9b692b6
private theorem box12313_10_gram12_checked : box12313_10_gram12.checkToFrom row12313Orientation.signs (fun _ => false) box12313_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box12313_10_gram12_run (by decide +kernel)

private def box12313_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_10_gram11_right.bind (run row12313Orientation.signs 5 0x53b8829585b974b964b9))).map Grid.toRows)
private def box12313_10_gram13_run0 : Option (Grid 12) := box12313_10_gram13_run0Rows.map Grid.ofRows
private theorem box12313_10_gram13_run0_eq : (box12313_10_gram11_right.bind (run row12313Orientation.signs 5 0x53b8829585b974b964b9)) = box12313_10_gram13_run0 := by decide +kernel

private theorem box12313_10_gram13_run : box12313_10_gram11_right.bind (run row12313Orientation.signs 5 0x53b8829585b974b964b9) = box12313_10_gram13_run0 :=
  box12313_10_gram13_run0_eq

private def box12313_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_10_gram13_run0 0 0 6 11 (-103645249932293) false).map Grid.toRows)
private def box12313_10_gram13_left : Option (Grid 12) := box12313_10_gram13_leftRows.map Grid.ofRows
private theorem box12313_10_gram13_left_eq : splitChild? row12313Orientation.signs box12313_10_gram13_run0 0 0 6 11 (-103645249932293) false = box12313_10_gram13_left := by decide +kernel

private def box12313_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_10_gram13_run0 0 0 6 11 (-103645249932293) true).map Grid.toRows)
private def box12313_10_gram13_right : Option (Grid 12) := box12313_10_gram13_rightRows.map Grid.ofRows
private theorem box12313_10_gram13_right_eq : splitChild? row12313Orientation.signs box12313_10_gram13_run0 0 0 6 11 (-103645249932293) true = box12313_10_gram13_right := by decide +kernel

private def box12313_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_10_gram13_left.bind (run row12313Orientation.signs 18 0x5174514242712130321032b872b674a64296b295213064ba64b932b8a7b692b682b6b386))).map Grid.toRows)
private def box12313_10_gram14_run0 : Option (Grid 12) := box12313_10_gram14_run0Rows.map Grid.ofRows
private theorem box12313_10_gram14_run0_eq : (box12313_10_gram13_left.bind (run row12313Orientation.signs 18 0x5174514242712130321032b872b674a64296b295213064ba64b932b8a7b692b682b6b386)) = box12313_10_gram14_run0 := by decide +kernel

private theorem box12313_10_gram14_run : box12313_10_gram13_left.bind (run row12313Orientation.signs 18 0x5174514242712130321032b872b674a64296b295213064ba64b932b8a7b692b682b6b386) = box12313_10_gram14_run0 :=
  box12313_10_gram14_run0_eq

def box12313_10_gram14 : Tree 12 := .close 18 0x5174514242712130321032b872b674a64296b295213064ba64b932b8a7b692b682b6b386
private theorem box12313_10_gram14_checked : box12313_10_gram14.checkToFrom row12313Orientation.signs (fun _ => false) box12313_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box12313_10_gram14_run (by decide +kernel)

private def box12313_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_10_gram13_right.bind (run row12313Orientation.signs 20 0x40314310321040312130431032104031213032104375213032b874a642968795b295a7b697b692b6))).map Grid.toRows)
private def box12313_10_gram15_run0 : Option (Grid 12) := box12313_10_gram15_run0Rows.map Grid.ofRows
private theorem box12313_10_gram15_run0_eq : (box12313_10_gram13_right.bind (run row12313Orientation.signs 20 0x40314310321040312130431032104031213032104375213032b874a642968795b295a7b697b692b6)) = box12313_10_gram15_run0 := by decide +kernel

private theorem box12313_10_gram15_run : box12313_10_gram13_right.bind (run row12313Orientation.signs 20 0x40314310321040312130431032104031213032104375213032b874a642968795b295a7b697b692b6) = box12313_10_gram15_run0 :=
  box12313_10_gram15_run0_eq

private def box12313_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_10_gram15_run0 0 0 9 11 (-80104302276108) false).map Grid.toRows)
private def box12313_10_gram15_left : Option (Grid 12) := box12313_10_gram15_leftRows.map Grid.ofRows
private theorem box12313_10_gram15_left_eq : splitChild? row12313Orientation.signs box12313_10_gram15_run0 0 0 9 11 (-80104302276108) false = box12313_10_gram15_left := by decide +kernel

private def box12313_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_10_gram15_run0 0 0 9 11 (-80104302276108) true).map Grid.toRows)
private def box12313_10_gram15_right : Option (Grid 12) := box12313_10_gram15_rightRows.map Grid.ofRows
private theorem box12313_10_gram15_right_eq : splitChild? row12313Orientation.signs box12313_10_gram15_run0 0 0 9 11 (-80104302276108) true = box12313_10_gram15_right := by decide +kernel

private def box12313_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_10_gram15_left.bind (run row12313Orientation.signs 30 0xa082a0424271a04140312130321032a8a3b7a197a8b672b674a64296a276b295829572954375213086b985b975b964b932b8a9b7a9b697b692b6b295))).map Grid.toRows)
private def box12313_10_gram16_run0 : Option (Grid 12) := box12313_10_gram16_run0Rows.map Grid.ofRows
private theorem box12313_10_gram16_run0_eq : (box12313_10_gram15_left.bind (run row12313Orientation.signs 30 0xa082a0424271a04140312130321032a8a3b7a197a8b672b674a64296a276b295829572954375213086b985b975b964b932b8a9b7a9b697b692b6b295)) = box12313_10_gram16_run0 := by decide +kernel

private theorem box12313_10_gram16_run : box12313_10_gram15_left.bind (run row12313Orientation.signs 30 0xa082a0424271a04140312130321032a8a3b7a197a8b672b674a64296a276b295829572954375213086b985b975b964b932b8a9b7a9b697b692b6b295) = box12313_10_gram16_run0 :=
  box12313_10_gram16_run0_eq

def box12313_10_gram16 : Tree 12 := .close 30 0xa082a0424271a04140312130321032a8a3b7a197a8b672b674a64296a276b295829572954375213086b985b975b964b932b8a9b7a9b697b692b6b295
private theorem box12313_10_gram16_checked : box12313_10_gram16.checkToFrom row12313Orientation.signs (fun _ => false) box12313_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box12313_10_gram16_run (by decide +kernel)

private def box12313_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_10_gram15_right.bind (run row12313Orientation.signs 32 0x807380a2a042403142a04310a8b670b64296b086a086a276a0768295729543757054b07380736082a04250424031431087b986b985b975b964b997b67054504240314310))).map Grid.toRows)
private def box12313_10_gram17_run0 : Option (Grid 12) := box12313_10_gram17_run0Rows.map Grid.ofRows
private theorem box12313_10_gram17_run0_eq : (box12313_10_gram15_right.bind (run row12313Orientation.signs 32 0x807380a2a042403142a04310a8b670b64296b086a086a276a0768295729543757054b07380736082a04250424031431087b986b985b975b964b997b67054504240314310)) = box12313_10_gram17_run0 := by decide +kernel

private def box12313_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_10_gram17_run0.bind (run row12313Orientation.signs 2 0x807380a2))).map Grid.toRows)
private def box12313_10_gram17_run32 : Option (Grid 12) := box12313_10_gram17_run32Rows.map Grid.ofRows
private theorem box12313_10_gram17_run32_eq : (box12313_10_gram17_run0.bind (run row12313Orientation.signs 2 0x807380a2)) = box12313_10_gram17_run32 := by decide +kernel

private theorem box12313_10_gram17_run : box12313_10_gram15_right.bind (run row12313Orientation.signs 34 0x807380a2a042403142a04310a8b670b64296b086a086a276a0768295729543757054b07380736082a04250424031431087b986b985b975b964b997b67054504240314310) = box12313_10_gram17_run32 :=
  run_from_eq row12313Orientation.signs 32 2 0x807380a2a042403142a04310a8b670b64296b086a086a276a0768295729543757054b07380736082a04250424031431087b986b985b975b964b997b67054504240314310 box12313_10_gram17_run0_eq (box12313_10_gram17_run32_eq)

def box12313_10_gram17 : Tree 12 := .close 34 0x807380a2a042403142a04310a8b670b64296b086a086a276a0768295729543757054b07380736082a04250424031431087b986b985b975b964b997b67054504240314310
private theorem box12313_10_gram17_checked : box12313_10_gram17.checkToFrom row12313Orientation.signs (fun _ => false) box12313_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box12313_10_gram17_run (by decide +kernel)

def box12313_10_gram15 : Tree 12 := .split 20 0x40314310321040312130431032104031213032104375213032b874a642968795b295a7b697b692b6 9 11 (-80104302276108) box12313_10_gram16 box12313_10_gram17
private theorem box12313_10_gram15_checked : box12313_10_gram15.checkToFrom row12313Orientation.signs (fun _ => false) box12313_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box12313_10_gram15_run box12313_10_gram15_left_eq box12313_10_gram15_right_eq box12313_10_gram16_checked box12313_10_gram17_checked

def box12313_10_gram13 : Tree 12 := .split 5 0x53b8829585b974b964b9 6 11 (-103645249932293) box12313_10_gram14 box12313_10_gram15
private theorem box12313_10_gram13_checked : box12313_10_gram13.checkToFrom row12313Orientation.signs (fun _ => false) box12313_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box12313_10_gram13_run box12313_10_gram13_left_eq box12313_10_gram13_right_eq box12313_10_gram14_checked box12313_10_gram15_checked

def box12313_10_gram11 : Tree 12 := .split 5 0xb295a7b692b682b6b386 9 11 (-91244018958479) box12313_10_gram12 box12313_10_gram13
private theorem box12313_10_gram11_checked : box12313_10_gram11.checkToFrom row12313Orientation.signs (fun _ => false) box12313_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box12313_10_gram11_run box12313_10_gram11_left_eq box12313_10_gram11_right_eq box12313_10_gram12_checked box12313_10_gram13_checked

private def box12313_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_10_gram10_right.bind (run row12313Orientation.signs 3 0x87a6a7b692b6))).map Grid.toRows)
private def box12313_10_gram18_run0 : Option (Grid 12) := box12313_10_gram18_run0Rows.map Grid.ofRows
private theorem box12313_10_gram18_run0_eq : (box12313_10_gram10_right.bind (run row12313Orientation.signs 3 0x87a6a7b692b6)) = box12313_10_gram18_run0 := by decide +kernel

private theorem box12313_10_gram18_run : box12313_10_gram10_right.bind (run row12313Orientation.signs 3 0x87a6a7b692b6) = box12313_10_gram18_run0 :=
  box12313_10_gram18_run0_eq

private def box12313_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_10_gram18_run0 0 0 9 11 (-91244018958479) false).map Grid.toRows)
private def box12313_10_gram18_left : Option (Grid 12) := box12313_10_gram18_leftRows.map Grid.ofRows
private theorem box12313_10_gram18_left_eq : splitChild? row12313Orientation.signs box12313_10_gram18_run0 0 0 9 11 (-91244018958479) false = box12313_10_gram18_left := by decide +kernel

private def box12313_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_10_gram18_run0 0 0 9 11 (-91244018958479) true).map Grid.toRows)
private def box12313_10_gram18_right : Option (Grid 12) := box12313_10_gram18_rightRows.map Grid.ofRows
private theorem box12313_10_gram18_right_eq : splitChild? row12313Orientation.signs box12313_10_gram18_run0 0 0 9 11 (-91244018958479) true = box12313_10_gram18_right := by decide +kernel

private def box12313_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_10_gram18_left.bind (run row12313Orientation.signs 14 0x21303210213032a8b49774a64296b295829585b964b9a3b7b39792b6))).map Grid.toRows)
private def box12313_10_gram19_run0 : Option (Grid 12) := box12313_10_gram19_run0Rows.map Grid.ofRows
private theorem box12313_10_gram19_run0_eq : (box12313_10_gram18_left.bind (run row12313Orientation.signs 14 0x21303210213032a8b49774a64296b295829585b964b9a3b7b39792b6)) = box12313_10_gram19_run0 := by decide +kernel

private theorem box12313_10_gram19_run : box12313_10_gram18_left.bind (run row12313Orientation.signs 14 0x21303210213032a8b49774a64296b295829585b964b9a3b7b39792b6) = box12313_10_gram19_run0 :=
  box12313_10_gram19_run0_eq

private def box12313_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_10_gram19_run0 0 0 6 11 (-81005383912853) false).map Grid.toRows)
private def box12313_10_gram19_left : Option (Grid 12) := box12313_10_gram19_leftRows.map Grid.ofRows
private theorem box12313_10_gram19_left_eq : splitChild? row12313Orientation.signs box12313_10_gram19_run0 0 0 6 11 (-81005383912853) false = box12313_10_gram19_left := by decide +kernel

private def box12313_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_10_gram19_run0 0 0 6 11 (-81005383912853) true).map Grid.toRows)
private def box12313_10_gram19_right : Option (Grid 12) := box12313_10_gram19_rightRows.map Grid.ofRows
private theorem box12313_10_gram19_right_eq : splitChild? row12313Orientation.signs box12313_10_gram19_run0 0 0 6 11 (-81005383912853) true = box12313_10_gram19_right := by decide +kernel

private def box12313_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_10_gram19_left.bind (run row12313Orientation.signs 32 0x4271726174516130213063205120321032a842b65086a27661a47183b4a281a260826072a1425142a132a3212130321032a8a2b672b674a64296b295a142213072ba65b964b932a8a3b7a7b687b6a2b692b682b6))).map Grid.toRows)
private def box12313_10_gram20_run0 : Option (Grid 12) := box12313_10_gram20_run0Rows.map Grid.ofRows
private theorem box12313_10_gram20_run0_eq : (box12313_10_gram19_left.bind (run row12313Orientation.signs 32 0x4271726174516130213063205120321032a842b65086a27661a47183b4a281a260826072a1425142a132a3212130321032a8a2b672b674a64296b295a142213072ba65b964b932a8a3b7a7b687b6a2b692b682b6)) = box12313_10_gram20_run0 := by decide +kernel

private def box12313_10_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_10_gram20_run0.bind (run row12313Orientation.signs 10 0x4271726174516130213063205120321032a842b6))).map Grid.toRows)
private def box12313_10_gram20_run32 : Option (Grid 12) := box12313_10_gram20_run32Rows.map Grid.ofRows
private theorem box12313_10_gram20_run32_eq : (box12313_10_gram20_run0.bind (run row12313Orientation.signs 10 0x4271726174516130213063205120321032a842b6)) = box12313_10_gram20_run32 := by decide +kernel

private theorem box12313_10_gram20_run : box12313_10_gram19_left.bind (run row12313Orientation.signs 42 0x4271726174516130213063205120321032a842b65086a27661a47183b4a281a260826072a1425142a132a3212130321032a8a2b672b674a64296b295a142213072ba65b964b932a8a3b7a7b687b6a2b692b682b6) = box12313_10_gram20_run32 :=
  run_from_eq row12313Orientation.signs 32 10 0x4271726174516130213063205120321032a842b65086a27661a47183b4a281a260826072a1425142a132a3212130321032a8a2b672b674a64296b295a142213072ba65b964b932a8a3b7a7b687b6a2b692b682b6 box12313_10_gram20_run0_eq (box12313_10_gram20_run32_eq)

def box12313_10_gram20 : Tree 12 := .close 42 0x4271726174516130213063205120321032a842b65086a27661a47183b4a281a260826072a1425142a132a3212130321032a8a2b672b674a64296b295a142213072ba65b964b932a8a3b7a7b687b6a2b692b682b6
private theorem box12313_10_gram20_checked : box12313_10_gram20.checkToFrom row12313Orientation.signs (fun _ => false) box12313_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box12313_10_gram20_run (by decide +kernel)

private def box12313_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_10_gram19_right.bind (run row12313Orientation.signs 27 0x217661a4a183718381a2a142a3212130321032a8a8b687b6a2b672b642b6b295a142213072ba86b932a8a3b7a7b6a2b692b642b63210))).map Grid.toRows)
private def box12313_10_gram21_run0 : Option (Grid 12) := box12313_10_gram21_run0Rows.map Grid.ofRows
private theorem box12313_10_gram21_run0_eq : (box12313_10_gram19_right.bind (run row12313Orientation.signs 27 0x217661a4a183718381a2a142a3212130321032a8a8b687b6a2b672b642b6b295a142213072ba86b932a8a3b7a7b6a2b692b642b63210)) = box12313_10_gram21_run0 := by decide +kernel

private theorem box12313_10_gram21_run : box12313_10_gram19_right.bind (run row12313Orientation.signs 27 0x217661a4a183718381a2a142a3212130321032a8a8b687b6a2b672b642b6b295a142213072ba86b932a8a3b7a7b6a2b692b642b63210) = box12313_10_gram21_run0 :=
  box12313_10_gram21_run0_eq

def box12313_10_gram21 : Tree 12 := .close 27 0x217661a4a183718381a2a142a3212130321032a8a8b687b6a2b672b642b6b295a142213072ba86b932a8a3b7a7b6a2b692b642b63210
private theorem box12313_10_gram21_checked : box12313_10_gram21.checkToFrom row12313Orientation.signs (fun _ => false) box12313_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box12313_10_gram21_run (by decide +kernel)

def box12313_10_gram19 : Tree 12 := .split 14 0x21303210213032a8b49774a64296b295829585b964b9a3b7b39792b6 6 11 (-81005383912853) box12313_10_gram20 box12313_10_gram21
private theorem box12313_10_gram19_checked : box12313_10_gram19.checkToFrom row12313Orientation.signs (fun _ => false) box12313_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box12313_10_gram19_run box12313_10_gram19_left_eq box12313_10_gram19_right_eq box12313_10_gram20_checked box12313_10_gram21_checked

private def box12313_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_10_gram18_right.bind (run row12313Orientation.signs 3 0x829585b974b9))).map Grid.toRows)
private def box12313_10_gram22_run0 : Option (Grid 12) := box12313_10_gram22_run0Rows.map Grid.ofRows
private theorem box12313_10_gram22_run0_eq : (box12313_10_gram18_right.bind (run row12313Orientation.signs 3 0x829585b974b9)) = box12313_10_gram22_run0 := by decide +kernel

private theorem box12313_10_gram22_run : box12313_10_gram18_right.bind (run row12313Orientation.signs 3 0x829585b974b9) = box12313_10_gram22_run0 :=
  box12313_10_gram22_run0_eq

private def box12313_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_10_gram22_run0 0 0 6 11 (-81005383912853) false).map Grid.toRows)
private def box12313_10_gram22_left : Option (Grid 12) := box12313_10_gram22_leftRows.map Grid.ofRows
private theorem box12313_10_gram22_left_eq : splitChild? row12313Orientation.signs box12313_10_gram22_run0 0 0 6 11 (-81005383912853) false = box12313_10_gram22_left := by decide +kernel

private def box12313_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_10_gram22_run0 0 0 6 11 (-81005383912853) true).map Grid.toRows)
private def box12313_10_gram22_right : Option (Grid 12) := box12313_10_gram22_rightRows.map Grid.ofRows
private theorem box12313_10_gram22_right_eq : splitChild? row12313Orientation.signs box12313_10_gram22_run0 0 0 6 11 (-81005383912853) true = box12313_10_gram22_right := by decide +kernel

private def box12313_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_10_gram22_left.bind (run row12313Orientation.signs 32 0x54212130321032a85197a296219691a461a46152a142514292717251425121303210a19751975194917451422130321097a691a4213065b832a8a3b7a197a9b6a8b674a64296829586b964b9a9b7a7b697b692b672b6b386))).map Grid.toRows)
private def box12313_10_gram23_run0 : Option (Grid 12) := box12313_10_gram23_run0Rows.map Grid.ofRows
private theorem box12313_10_gram23_run0_eq : (box12313_10_gram22_left.bind (run row12313Orientation.signs 32 0x54212130321032a85197a296219691a461a46152a142514292717251425121303210a19751975194917451422130321097a691a4213065b832a8a3b7a197a9b6a8b674a64296829586b964b9a9b7a7b697b692b672b6b386)) = box12313_10_gram23_run0 := by decide +kernel

private def box12313_10_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_10_gram23_run0.bind (run row12313Orientation.signs 12 0x54212130321032a85197a296219691a461a46152a1425142))).map Grid.toRows)
private def box12313_10_gram23_run32 : Option (Grid 12) := box12313_10_gram23_run32Rows.map Grid.ofRows
private theorem box12313_10_gram23_run32_eq : (box12313_10_gram23_run0.bind (run row12313Orientation.signs 12 0x54212130321032a85197a296219691a461a46152a1425142)) = box12313_10_gram23_run32 := by decide +kernel

private theorem box12313_10_gram23_run : box12313_10_gram22_left.bind (run row12313Orientation.signs 44 0x54212130321032a85197a296219691a461a46152a142514292717251425121303210a19751975194917451422130321097a691a4213065b832a8a3b7a197a9b6a8b674a64296829586b964b9a9b7a7b697b692b672b6b386) = box12313_10_gram23_run32 :=
  run_from_eq row12313Orientation.signs 32 12 0x54212130321032a85197a296219691a461a46152a142514292717251425121303210a19751975194917451422130321097a691a4213065b832a8a3b7a197a9b6a8b674a64296829586b964b9a9b7a7b697b692b672b6b386 box12313_10_gram23_run0_eq (box12313_10_gram23_run32_eq)

def box12313_10_gram23 : Tree 12 := .close 44 0x54212130321032a85197a296219691a461a46152a142514292717251425121303210a19751975194917451422130321097a691a4213065b832a8a3b7a197a9b6a8b674a64296829586b964b9a9b7a7b697b692b672b6b386
private theorem box12313_10_gram23_checked : box12313_10_gram23.checkToFrom row12313Orientation.signs (fun _ => false) box12313_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box12313_10_gram23_run (by decide +kernel)

private def box12313_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_10_gram22_right.bind (run row12313Orientation.signs 32 0x6154546264526152514242515421213032106197519751949174514274a997a674a6429642a591a4a13221303210a5b965b964a965b832a8a3b7b387a9b6a8b687b68295213086b932a8a9b7a3b7a7b697b692b6))).map Grid.toRows)
private def box12313_10_gram24_run0 : Option (Grid 12) := box12313_10_gram24_run0Rows.map Grid.ofRows
private theorem box12313_10_gram24_run0_eq : (box12313_10_gram22_right.bind (run row12313Orientation.signs 32 0x6154546264526152514242515421213032106197519751949174514274a997a674a6429642a591a4a13221303210a5b965b964a965b832a8a3b7b387a9b6a8b687b68295213086b932a8a9b7a3b7a7b697b692b6)) = box12313_10_gram24_run0 := by decide +kernel

private def box12313_10_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_10_gram24_run0.bind (run row12313Orientation.signs 10 0x6154546264526152514242515421213032106197))).map Grid.toRows)
private def box12313_10_gram24_run32 : Option (Grid 12) := box12313_10_gram24_run32Rows.map Grid.ofRows
private theorem box12313_10_gram24_run32_eq : (box12313_10_gram24_run0.bind (run row12313Orientation.signs 10 0x6154546264526152514242515421213032106197)) = box12313_10_gram24_run32 := by decide +kernel

private theorem box12313_10_gram24_run : box12313_10_gram22_right.bind (run row12313Orientation.signs 42 0x6154546264526152514242515421213032106197519751949174514274a997a674a6429642a591a4a13221303210a5b965b964a965b832a8a3b7b387a9b6a8b687b68295213086b932a8a9b7a3b7a7b697b692b6) = box12313_10_gram24_run32 :=
  run_from_eq row12313Orientation.signs 32 10 0x6154546264526152514242515421213032106197519751949174514274a997a674a6429642a591a4a13221303210a5b965b964a965b832a8a3b7b387a9b6a8b687b68295213086b932a8a9b7a3b7a7b697b692b6 box12313_10_gram24_run0_eq (box12313_10_gram24_run32_eq)

def box12313_10_gram24 : Tree 12 := .close 42 0x6154546264526152514242515421213032106197519751949174514274a997a674a6429642a591a4a13221303210a5b965b964a965b832a8a3b7b387a9b6a8b687b68295213086b932a8a9b7a3b7a7b697b692b6
private theorem box12313_10_gram24_checked : box12313_10_gram24.checkToFrom row12313Orientation.signs (fun _ => false) box12313_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box12313_10_gram24_run (by decide +kernel)

def box12313_10_gram22 : Tree 12 := .split 3 0x829585b974b9 6 11 (-81005383912853) box12313_10_gram23 box12313_10_gram24
private theorem box12313_10_gram22_checked : box12313_10_gram22.checkToFrom row12313Orientation.signs (fun _ => false) box12313_10_gram18_right = true :=
  Tree.checkToFrom_split_eq box12313_10_gram22_run box12313_10_gram22_left_eq box12313_10_gram22_right_eq box12313_10_gram23_checked box12313_10_gram24_checked

def box12313_10_gram18 : Tree 12 := .split 3 0x87a6a7b692b6 9 11 (-91244018958479) box12313_10_gram19 box12313_10_gram22
private theorem box12313_10_gram18_checked : box12313_10_gram18.checkToFrom row12313Orientation.signs (fun _ => false) box12313_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box12313_10_gram18_run box12313_10_gram18_left_eq box12313_10_gram18_right_eq box12313_10_gram19_checked box12313_10_gram22_checked

def box12313_10_gram10 : Tree 12 := .split 0 0x0 6 11 (-92325316922573) box12313_10_gram11 box12313_10_gram18
private theorem box12313_10_gram10_checked : box12313_10_gram10.checkToFrom row12313Orientation.signs (fun _ => false) box12313_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box12313_10_gram10_run box12313_10_gram10_left_eq box12313_10_gram10_right_eq box12313_10_gram11_checked box12313_10_gram18_checked

private def box12313_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_10_gram9_right.bind (run row12313Orientation.signs 4 0xb89585b9b98585b9))).map Grid.toRows)
private def box12313_10_gram25_run0 : Option (Grid 12) := box12313_10_gram25_run0Rows.map Grid.ofRows
private theorem box12313_10_gram25_run0_eq : (box12313_10_gram9_right.bind (run row12313Orientation.signs 4 0xb89585b9b98585b9)) = box12313_10_gram25_run0 := by decide +kernel

private theorem box12313_10_gram25_run : box12313_10_gram9_right.bind (run row12313Orientation.signs 4 0xb89585b9b98585b9) = box12313_10_gram25_run0 :=
  box12313_10_gram25_run0_eq

def box12313_10_gram25 : Tree 12 := .close 4 0xb89585b9b98585b9
private theorem box12313_10_gram25_checked : box12313_10_gram25.checkToFrom row12313Orientation.signs (fun _ => false) box12313_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box12313_10_gram25_run (by decide +kernel)

def box12313_10_gram9 : Tree 12 := .split 1 0xb386 9 11 (-68964585593736) box12313_10_gram10 box12313_10_gram25
private theorem box12313_10_gram9_checked : box12313_10_gram9.checkToFrom row12313Orientation.signs (fun _ => false) box12313_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box12313_10_gram9_run box12313_10_gram9_left_eq box12313_10_gram9_right_eq box12313_10_gram10_checked box12313_10_gram25_checked

private def box12313_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_10_gram8_right.bind (run row12313Orientation.signs 7 0xa7b6b6a7a7b6b6a7a7b6b6a7a7b6))).map Grid.toRows)
private def box12313_10_gram26_run0 : Option (Grid 12) := box12313_10_gram26_run0Rows.map Grid.ofRows
private theorem box12313_10_gram26_run0_eq : (box12313_10_gram8_right.bind (run row12313Orientation.signs 7 0xa7b6b6a7a7b6b6a7a7b6b6a7a7b6)) = box12313_10_gram26_run0 := by decide +kernel

private theorem box12313_10_gram26_run : box12313_10_gram8_right.bind (run row12313Orientation.signs 7 0xa7b6b6a7a7b6b6a7a7b6b6a7a7b6) = box12313_10_gram26_run0 :=
  box12313_10_gram26_run0_eq

def box12313_10_gram26 : Tree 12 := .close 7 0xa7b6b6a7a7b6b6a7a7b6b6a7a7b6
private theorem box12313_10_gram26_checked : box12313_10_gram26.checkToFrom row12313Orientation.signs (fun _ => false) box12313_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box12313_10_gram26_run (by decide +kernel)

def box12313_10_gram8 : Tree 12 := .split 0 0x0 6 11 (-69685450903132) box12313_10_gram9 box12313_10_gram26
private theorem box12313_10_gram8_checked : box12313_10_gram8.checkToFrom row12313Orientation.signs (fun _ => false) box12313_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box12313_10_gram8_run box12313_10_gram8_left_eq box12313_10_gram8_right_eq box12313_10_gram9_checked box12313_10_gram26_checked

def box12313_10_gram4 : Tree 12 := .split 1 0xa7b6 9 11 (-113523452323222) box12313_10_gram5 box12313_10_gram8
private theorem box12313_10_gram4_checked : box12313_10_gram4.checkToFrom row12313Orientation.signs (fun _ => false) box12313_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box12313_10_gram4_run box12313_10_gram4_left_eq box12313_10_gram4_right_eq box12313_10_gram5_checked box12313_10_gram8_checked

def box12313_10_gram0 : Tree 12 := .split 4 0x3210a38621303210 6 11 (-114965182942013) box12313_10_gram1 box12313_10_gram4
private theorem box12313_10_gram0_checked : box12313_10_gram0.checkToFrom row12313Orientation.signs (fun _ => false) box12313_10_start = true :=
  Tree.checkToFrom_split_eq box12313_10_gram0_run box12313_10_gram0_left_eq box12313_10_gram0_right_eq box12313_10_gram1_checked box12313_10_gram4_checked

def box12313_10 : CoherenceTree 12 := .box box12313_10_gram0

theorem box12313_10_checked : box12313_10.withAngles row12313Pattern row12313Orientation.signs row12313Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12313Pattern) (s := row12313Orientation.signs) (cuts := row12313Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box12313_10_gram0)
    box12313_10_start_eq box12313_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
