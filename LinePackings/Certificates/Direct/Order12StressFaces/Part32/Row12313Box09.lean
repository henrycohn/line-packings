module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12313 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12313_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12313Pattern row12313Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box12313_9_start : Option (Grid 12) := box12313_9_startRows.map Grid.ofRows
private theorem box12313_9_start_eq : (some (angleStart row12313Pattern row12313Cuts (207112806300908, 207482242207841))) = box12313_9_start := by decide +kernel

private def box12313_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_9_start.bind (run row12313Orientation.signs 5 0x3210213032102130a386))).map Grid.toRows)
private def box12313_9_gram0_run0 : Option (Grid 12) := box12313_9_gram0_run0Rows.map Grid.ofRows
private theorem box12313_9_gram0_run0_eq : (box12313_9_start.bind (run row12313Orientation.signs 5 0x3210213032102130a386)) = box12313_9_gram0_run0 := by decide +kernel

private theorem box12313_9_gram0_run : box12313_9_start.bind (run row12313Orientation.signs 5 0x3210213032102130a386) = box12313_9_gram0_run0 :=
  box12313_9_gram0_run0_eq

private def box12313_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_9_gram0_run0 0 0 6 11 (-114872357371954) false).map Grid.toRows)
private def box12313_9_gram0_left : Option (Grid 12) := box12313_9_gram0_leftRows.map Grid.ofRows
private theorem box12313_9_gram0_left_eq : splitChild? row12313Orientation.signs box12313_9_gram0_run0 0 0 6 11 (-114872357371954) false = box12313_9_gram0_left := by decide +kernel

private def box12313_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_9_gram0_run0 0 0 6 11 (-114872357371954) true).map Grid.toRows)
private def box12313_9_gram0_right : Option (Grid 12) := box12313_9_gram0_rightRows.map Grid.ofRows
private theorem box12313_9_gram0_right_eq : splitChild? row12313Orientation.signs box12313_9_gram0_run0 0 0 6 11 (-114872357371954) true = box12313_9_gram0_right := by decide +kernel

private def box12313_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_9_gram0_left.bind (run row12313Orientation.signs 12 0xa37663b7a7b692b6b682829564ba53b885b692b682b6b386))).map Grid.toRows)
private def box12313_9_gram1_run0 : Option (Grid 12) := box12313_9_gram1_run0Rows.map Grid.ofRows
private theorem box12313_9_gram1_run0_eq : (box12313_9_gram0_left.bind (run row12313Orientation.signs 12 0xa37663b7a7b692b6b682829564ba53b885b692b682b6b386)) = box12313_9_gram1_run0 := by decide +kernel

private theorem box12313_9_gram1_run : box12313_9_gram0_left.bind (run row12313Orientation.signs 12 0xa37663b7a7b692b6b682829564ba53b885b692b682b6b386) = box12313_9_gram1_run0 :=
  box12313_9_gram1_run0_eq

private def box12313_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_9_gram1_run0 0 0 9 11 (-81572549180308) false).map Grid.toRows)
private def box12313_9_gram1_left : Option (Grid 12) := box12313_9_gram1_leftRows.map Grid.ofRows
private theorem box12313_9_gram1_left_eq : splitChild? row12313Orientation.signs box12313_9_gram1_run0 0 0 9 11 (-81572549180308) false = box12313_9_gram1_left := by decide +kernel

private def box12313_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_9_gram1_run0 0 0 9 11 (-81572549180308) true).map Grid.toRows)
private def box12313_9_gram1_right : Option (Grid 12) := box12313_9_gram1_rightRows.map Grid.ofRows
private theorem box12313_9_gram1_right_eq : splitChild? row12313Orientation.signs box12313_9_gram1_run0 0 0 9 11 (-81572549180308) true = box12313_9_gram1_right := by decide +kernel

private def box12313_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_9_gram1_left.bind (run row12313Orientation.signs 15 0x863232412130321082b94296b295b96543656592213064b932b892b6b295))).map Grid.toRows)
private def box12313_9_gram2_run0 : Option (Grid 12) := box12313_9_gram2_run0Rows.map Grid.ofRows
private theorem box12313_9_gram2_run0_eq : (box12313_9_gram1_left.bind (run row12313Orientation.signs 15 0x863232412130321082b94296b295b96543656592213064b932b892b6b295)) = box12313_9_gram2_run0 := by decide +kernel

private theorem box12313_9_gram2_run : box12313_9_gram1_left.bind (run row12313Orientation.signs 15 0x863232412130321082b94296b295b96543656592213064b932b892b6b295) = box12313_9_gram2_run0 :=
  box12313_9_gram2_run0_eq

def box12313_9_gram2 : Tree 12 := .close 15 0x863232412130321082b94296b295b96543656592213064b932b892b6b295
private theorem box12313_9_gram2_checked : box12313_9_gram2.checkToFrom row12313Orientation.signs (fun _ => false) box12313_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box12313_9_gram2_run (by decide +kernel)

private def box12313_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_9_gram1_right.bind (run row12313Orientation.signs 24 0x61a4a142a132425161302130512032104296a386508686b260825142213064b965b832b84296b2868295b98585b964b9))).map Grid.toRows)
private def box12313_9_gram3_run0 : Option (Grid 12) := box12313_9_gram3_run0Rows.map Grid.ofRows
private theorem box12313_9_gram3_run0_eq : (box12313_9_gram1_right.bind (run row12313Orientation.signs 24 0x61a4a142a132425161302130512032104296a386508686b260825142213064b965b832b84296b2868295b98585b964b9)) = box12313_9_gram3_run0 := by decide +kernel

private theorem box12313_9_gram3_run : box12313_9_gram1_right.bind (run row12313Orientation.signs 24 0x61a4a142a132425161302130512032104296a386508686b260825142213064b965b832b84296b2868295b98585b964b9) = box12313_9_gram3_run0 :=
  box12313_9_gram3_run0_eq

def box12313_9_gram3 : Tree 12 := .close 24 0x61a4a142a132425161302130512032104296a386508686b260825142213064b965b832b84296b2868295b98585b964b9
private theorem box12313_9_gram3_checked : box12313_9_gram3.checkToFrom row12313Orientation.signs (fun _ => false) box12313_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box12313_9_gram3_run (by decide +kernel)

def box12313_9_gram1 : Tree 12 := .split 12 0xa37663b7a7b692b6b682829564ba53b885b692b682b6b386 9 11 (-81572549180308) box12313_9_gram2 box12313_9_gram3
private theorem box12313_9_gram1_checked : box12313_9_gram1.checkToFrom row12313Orientation.signs (fun _ => false) box12313_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box12313_9_gram1_run box12313_9_gram1_left_eq box12313_9_gram1_right_eq box12313_9_gram2_checked box12313_9_gram3_checked

private def box12313_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_9_gram0_right.bind (run row12313Orientation.signs 1 0xa7b6))).map Grid.toRows)
private def box12313_9_gram4_run0 : Option (Grid 12) := box12313_9_gram4_run0Rows.map Grid.ofRows
private theorem box12313_9_gram4_run0_eq : (box12313_9_gram0_right.bind (run row12313Orientation.signs 1 0xa7b6)) = box12313_9_gram4_run0 := by decide +kernel

private theorem box12313_9_gram4_run : box12313_9_gram0_right.bind (run row12313Orientation.signs 1 0xa7b6) = box12313_9_gram4_run0 :=
  box12313_9_gram4_run0_eq

private def box12313_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_9_gram4_run0 0 0 9 11 (-113417175218204) false).map Grid.toRows)
private def box12313_9_gram4_left : Option (Grid 12) := box12313_9_gram4_leftRows.map Grid.ofRows
private theorem box12313_9_gram4_left_eq : splitChild? row12313Orientation.signs box12313_9_gram4_run0 0 0 9 11 (-113417175218204) false = box12313_9_gram4_left := by decide +kernel

private def box12313_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_9_gram4_run0 0 0 9 11 (-113417175218204) true).map Grid.toRows)
private def box12313_9_gram4_right : Option (Grid 12) := box12313_9_gram4_rightRows.map Grid.ofRows
private theorem box12313_9_gram4_right_eq : splitChild? row12313Orientation.signs box12313_9_gram4_run0 0 0 9 11 (-113417175218204) true = box12313_9_gram4_right := by decide +kernel

private def box12313_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_9_gram4_left.bind (run row12313Orientation.signs 14 0x21303210213032a993b8b974a3b774a674b964b9b398a9b7b39792b5))).map Grid.toRows)
private def box12313_9_gram5_run0 : Option (Grid 12) := box12313_9_gram5_run0Rows.map Grid.ofRows
private theorem box12313_9_gram5_run0_eq : (box12313_9_gram4_left.bind (run row12313Orientation.signs 14 0x21303210213032a993b8b974a3b774a674b964b9b398a9b7b39792b5)) = box12313_9_gram5_run0 := by decide +kernel

private theorem box12313_9_gram5_run : box12313_9_gram4_left.bind (run row12313Orientation.signs 14 0x21303210213032a993b8b974a3b774a674b964b9b398a9b7b39792b5) = box12313_9_gram5_run0 :=
  box12313_9_gram5_run0_eq

private def box12313_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_9_gram5_run0 0 0 6 11 (-69094882116934) false).map Grid.toRows)
private def box12313_9_gram5_left : Option (Grid 12) := box12313_9_gram5_leftRows.map Grid.ofRows
private theorem box12313_9_gram5_left_eq : splitChild? row12313Orientation.signs box12313_9_gram5_run0 0 0 6 11 (-69094882116934) false = box12313_9_gram5_left := by decide +kernel

private def box12313_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_9_gram5_run0 0 0 6 11 (-69094882116934) true).map Grid.toRows)
private def box12313_9_gram5_right : Option (Grid 12) := box12313_9_gram5_rightRows.map Grid.ofRows
private theorem box12313_9_gram5_right_eq : splitChild? row12313Orientation.signs box12313_9_gram5_run0 0 0 6 11 (-69094882116934) true = box12313_9_gram5_right := by decide +kernel

private def box12313_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_9_gram5_left.bind (run row12313Orientation.signs 19 0xa142a13242717241324142312130321043b7b49774a64296213064b932a9a3b7a9b6a7b692b6))).map Grid.toRows)
private def box12313_9_gram6_run0 : Option (Grid 12) := box12313_9_gram6_run0Rows.map Grid.ofRows
private theorem box12313_9_gram6_run0_eq : (box12313_9_gram5_left.bind (run row12313Orientation.signs 19 0xa142a13242717241324142312130321043b7b49774a64296213064b932a9a3b7a9b6a7b692b6)) = box12313_9_gram6_run0 := by decide +kernel

private theorem box12313_9_gram6_run : box12313_9_gram5_left.bind (run row12313Orientation.signs 19 0xa142a13242717241324142312130321043b7b49774a64296213064b932a9a3b7a9b6a7b692b6) = box12313_9_gram6_run0 :=
  box12313_9_gram6_run0_eq

def box12313_9_gram6 : Tree 12 := .close 19 0xa142a13242717241324142312130321043b7b49774a64296213064b932a9a3b7a9b6a7b692b6
private theorem box12313_9_gram6_checked : box12313_9_gram6.checkToFrom row12313Orientation.signs (fun _ => false) box12313_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box12313_9_gram6_run (by decide +kernel)

private def box12313_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_9_gram5_right.bind (run row12313Orientation.signs 15 0x312032a8a3b7a7b682b6b29592a3a9b7a3b7b6a7a7b682b5b29592a33210))).map Grid.toRows)
private def box12313_9_gram7_run0 : Option (Grid 12) := box12313_9_gram7_run0Rows.map Grid.ofRows
private theorem box12313_9_gram7_run0_eq : (box12313_9_gram5_right.bind (run row12313Orientation.signs 15 0x312032a8a3b7a7b682b6b29592a3a9b7a3b7b6a7a7b682b5b29592a33210)) = box12313_9_gram7_run0 := by decide +kernel

private theorem box12313_9_gram7_run : box12313_9_gram5_right.bind (run row12313Orientation.signs 15 0x312032a8a3b7a7b682b6b29592a3a9b7a3b7b6a7a7b682b5b29592a33210) = box12313_9_gram7_run0 :=
  box12313_9_gram7_run0_eq

def box12313_9_gram7 : Tree 12 := .close 15 0x312032a8a3b7a7b682b6b29592a3a9b7a3b7b6a7a7b682b5b29592a33210
private theorem box12313_9_gram7_checked : box12313_9_gram7.checkToFrom row12313Orientation.signs (fun _ => false) box12313_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box12313_9_gram7_run (by decide +kernel)

def box12313_9_gram5 : Tree 12 := .split 14 0x21303210213032a993b8b974a3b774a674b964b9b398a9b7b39792b5 6 11 (-69094882116934) box12313_9_gram6 box12313_9_gram7
private theorem box12313_9_gram5_checked : box12313_9_gram5.checkToFrom row12313Orientation.signs (fun _ => false) box12313_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box12313_9_gram5_run box12313_9_gram5_left_eq box12313_9_gram5_right_eq box12313_9_gram6_checked box12313_9_gram7_checked

private theorem box12313_9_gram8_run : box12313_9_gram4_right.bind (run row12313Orientation.signs 0 0x0) = box12313_9_gram4_right :=
  run_from_zero row12313Orientation.signs 0 box12313_9_gram4_right

private def box12313_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_9_gram4_right 0 0 6 11 (-69094882116934) false).map Grid.toRows)
private def box12313_9_gram8_left : Option (Grid 12) := box12313_9_gram8_leftRows.map Grid.ofRows
private theorem box12313_9_gram8_left_eq : splitChild? row12313Orientation.signs box12313_9_gram4_right 0 0 6 11 (-69094882116934) false = box12313_9_gram8_left := by decide +kernel

private def box12313_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_9_gram4_right 0 0 6 11 (-69094882116934) true).map Grid.toRows)
private def box12313_9_gram8_right : Option (Grid 12) := box12313_9_gram8_rightRows.map Grid.ofRows
private theorem box12313_9_gram8_right_eq : splitChild? row12313Orientation.signs box12313_9_gram4_right 0 0 6 11 (-69094882116934) true = box12313_9_gram8_right := by decide +kernel

private def box12313_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_9_gram8_left.bind (run row12313Orientation.signs 1 0xb386))).map Grid.toRows)
private def box12313_9_gram9_run0 : Option (Grid 12) := box12313_9_gram9_run0Rows.map Grid.ofRows
private theorem box12313_9_gram9_run0_eq : (box12313_9_gram8_left.bind (run row12313Orientation.signs 1 0xb386)) = box12313_9_gram9_run0 := by decide +kernel

private theorem box12313_9_gram9_run : box12313_9_gram8_left.bind (run row12313Orientation.signs 1 0xb386) = box12313_9_gram9_run0 :=
  box12313_9_gram9_run0_eq

private def box12313_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_9_gram9_run0 0 0 9 11 (-68367291040059) false).map Grid.toRows)
private def box12313_9_gram9_left : Option (Grid 12) := box12313_9_gram9_leftRows.map Grid.ofRows
private theorem box12313_9_gram9_left_eq : splitChild? row12313Orientation.signs box12313_9_gram9_run0 0 0 9 11 (-68367291040059) false = box12313_9_gram9_left := by decide +kernel

private def box12313_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_9_gram9_run0 0 0 9 11 (-68367291040059) true).map Grid.toRows)
private def box12313_9_gram9_right : Option (Grid 12) := box12313_9_gram9_rightRows.map Grid.ofRows
private theorem box12313_9_gram9_right_eq : splitChild? row12313Orientation.signs box12313_9_gram9_run0 0 0 9 11 (-68367291040059) true = box12313_9_gram9_right := by decide +kernel

private theorem box12313_9_gram10_run : box12313_9_gram9_left.bind (run row12313Orientation.signs 0 0x0) = box12313_9_gram9_left :=
  run_from_zero row12313Orientation.signs 0 box12313_9_gram9_left

private def box12313_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_9_gram9_left 0 0 6 11 (-91983619744444) false).map Grid.toRows)
private def box12313_9_gram10_left : Option (Grid 12) := box12313_9_gram10_leftRows.map Grid.ofRows
private theorem box12313_9_gram10_left_eq : splitChild? row12313Orientation.signs box12313_9_gram9_left 0 0 6 11 (-91983619744444) false = box12313_9_gram10_left := by decide +kernel

private def box12313_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_9_gram9_left 0 0 6 11 (-91983619744444) true).map Grid.toRows)
private def box12313_9_gram10_right : Option (Grid 12) := box12313_9_gram10_rightRows.map Grid.ofRows
private theorem box12313_9_gram10_right_eq : splitChild? row12313Orientation.signs box12313_9_gram9_left 0 0 6 11 (-91983619744444) true = box12313_9_gram10_right := by decide +kernel

private def box12313_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_9_gram10_left.bind (run row12313Orientation.signs 5 0xb295a7b692b682b6b386))).map Grid.toRows)
private def box12313_9_gram11_run0 : Option (Grid 12) := box12313_9_gram11_run0Rows.map Grid.ofRows
private theorem box12313_9_gram11_run0_eq : (box12313_9_gram10_left.bind (run row12313Orientation.signs 5 0xb295a7b692b682b6b386)) = box12313_9_gram11_run0 := by decide +kernel

private theorem box12313_9_gram11_run : box12313_9_gram10_left.bind (run row12313Orientation.signs 5 0xb295a7b692b682b6b386) = box12313_9_gram11_run0 :=
  box12313_9_gram11_run0_eq

private def box12313_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_9_gram11_run0 0 0 9 11 (-90892233129132) false).map Grid.toRows)
private def box12313_9_gram11_left : Option (Grid 12) := box12313_9_gram11_leftRows.map Grid.ofRows
private theorem box12313_9_gram11_left_eq : splitChild? row12313Orientation.signs box12313_9_gram11_run0 0 0 9 11 (-90892233129132) false = box12313_9_gram11_left := by decide +kernel

private def box12313_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_9_gram11_run0 0 0 9 11 (-90892233129132) true).map Grid.toRows)
private def box12313_9_gram11_right : Option (Grid 12) := box12313_9_gram11_rightRows.map Grid.ofRows
private theorem box12313_9_gram11_right_eq : splitChild? row12313Orientation.signs box12313_9_gram11_run0 0 0 9 11 (-90892233129132) true = box12313_9_gram11_right := by decide +kernel

private def box12313_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_9_gram11_left.bind (run row12313Orientation.signs 19 0x81959175517481a2a14251424271213032b872b674a64296b2958295729585b974b964b992b6))).map Grid.toRows)
private def box12313_9_gram12_run0 : Option (Grid 12) := box12313_9_gram12_run0Rows.map Grid.ofRows
private theorem box12313_9_gram12_run0_eq : (box12313_9_gram11_left.bind (run row12313Orientation.signs 19 0x81959175517481a2a14251424271213032b872b674a64296b2958295729585b974b964b992b6)) = box12313_9_gram12_run0 := by decide +kernel

private theorem box12313_9_gram12_run : box12313_9_gram11_left.bind (run row12313Orientation.signs 19 0x81959175517481a2a14251424271213032b872b674a64296b2958295729585b974b964b992b6) = box12313_9_gram12_run0 :=
  box12313_9_gram12_run0_eq

def box12313_9_gram12 : Tree 12 := .close 19 0x81959175517481a2a14251424271213032b872b674a64296b2958295729585b974b964b992b6
private theorem box12313_9_gram12_checked : box12313_9_gram12.checkToFrom row12313Orientation.signs (fun _ => false) box12313_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box12313_9_gram12_run (by decide +kernel)

private def box12313_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_9_gram11_right.bind (run row12313Orientation.signs 5 0x53b8829585b974b964b9))).map Grid.toRows)
private def box12313_9_gram13_run0 : Option (Grid 12) := box12313_9_gram13_run0Rows.map Grid.ofRows
private theorem box12313_9_gram13_run0_eq : (box12313_9_gram11_right.bind (run row12313Orientation.signs 5 0x53b8829585b974b964b9)) = box12313_9_gram13_run0 := by decide +kernel

private theorem box12313_9_gram13_run : box12313_9_gram11_right.bind (run row12313Orientation.signs 5 0x53b8829585b974b964b9) = box12313_9_gram13_run0 :=
  box12313_9_gram13_run0_eq

private def box12313_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_9_gram13_run0 0 0 6 11 (-103427988558199) false).map Grid.toRows)
private def box12313_9_gram13_left : Option (Grid 12) := box12313_9_gram13_leftRows.map Grid.ofRows
private theorem box12313_9_gram13_left_eq : splitChild? row12313Orientation.signs box12313_9_gram13_run0 0 0 6 11 (-103427988558199) false = box12313_9_gram13_left := by decide +kernel

private def box12313_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_9_gram13_run0 0 0 6 11 (-103427988558199) true).map Grid.toRows)
private def box12313_9_gram13_right : Option (Grid 12) := box12313_9_gram13_rightRows.map Grid.ofRows
private theorem box12313_9_gram13_right_eq : splitChild? row12313Orientation.signs box12313_9_gram13_run0 0 0 6 11 (-103427988558199) true = box12313_9_gram13_right := by decide +kernel

private def box12313_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_9_gram13_left.bind (run row12313Orientation.signs 19 0x51747154514242712130321032b872b674a64296b295213064ba64b932b8a7b692b682b6b386))).map Grid.toRows)
private def box12313_9_gram14_run0 : Option (Grid 12) := box12313_9_gram14_run0Rows.map Grid.ofRows
private theorem box12313_9_gram14_run0_eq : (box12313_9_gram13_left.bind (run row12313Orientation.signs 19 0x51747154514242712130321032b872b674a64296b295213064ba64b932b8a7b692b682b6b386)) = box12313_9_gram14_run0 := by decide +kernel

private theorem box12313_9_gram14_run : box12313_9_gram13_left.bind (run row12313Orientation.signs 19 0x51747154514242712130321032b872b674a64296b295213064ba64b932b8a7b692b682b6b386) = box12313_9_gram14_run0 :=
  box12313_9_gram14_run0_eq

def box12313_9_gram14 : Tree 12 := .close 19 0x51747154514242712130321032b872b674a64296b295213064ba64b932b8a7b692b682b6b386
private theorem box12313_9_gram14_checked : box12313_9_gram14.checkToFrom row12313Orientation.signs (fun _ => false) box12313_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box12313_9_gram14_run (by decide +kernel)

private def box12313_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_9_gram13_right.bind (run row12313Orientation.signs 17 0x705450424031431040314310403143104031437587b987b687a674a64296a7b697b6))).map Grid.toRows)
private def box12313_9_gram15_run0 : Option (Grid 12) := box12313_9_gram15_run0Rows.map Grid.ofRows
private theorem box12313_9_gram15_run0_eq : (box12313_9_gram13_right.bind (run row12313Orientation.signs 17 0x705450424031431040314310403143104031437587b987b687a674a64296a7b697b6)) = box12313_9_gram15_run0 := by decide +kernel

private theorem box12313_9_gram15_run : box12313_9_gram13_right.bind (run row12313Orientation.signs 17 0x705450424031431040314310403143104031437587b987b687a674a64296a7b697b6) = box12313_9_gram15_run0 :=
  box12313_9_gram15_run0_eq

private def box12313_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_9_gram15_run0 0 0 9 11 (-79629762084596) false).map Grid.toRows)
private def box12313_9_gram15_left : Option (Grid 12) := box12313_9_gram15_leftRows.map Grid.ofRows
private theorem box12313_9_gram15_left_eq : splitChild? row12313Orientation.signs box12313_9_gram15_run0 0 0 9 11 (-79629762084596) false = box12313_9_gram15_left := by decide +kernel

private def box12313_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_9_gram15_run0 0 0 9 11 (-79629762084596) true).map Grid.toRows)
private def box12313_9_gram15_right : Option (Grid 12) := box12313_9_gram15_rightRows.map Grid.ofRows
private theorem box12313_9_gram15_right_eq : splitChild? row12313Orientation.signs box12313_9_gram15_run0 0 0 9 11 (-79629762084596) true = box12313_9_gram15_right := by decide +kernel

private def box12313_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_9_gram15_left.bind (run row12313Orientation.signs 23 0x431040b6b4a6b0a6b086a0864375b073b0a260826052a042a04186b975b965b964b9a197a9b697b6a2b6b2958073))).map Grid.toRows)
private def box12313_9_gram16_run0 : Option (Grid 12) := box12313_9_gram16_run0Rows.map Grid.ofRows
private theorem box12313_9_gram16_run0_eq : (box12313_9_gram15_left.bind (run row12313Orientation.signs 23 0x431040b6b4a6b0a6b086a0864375b073b0a260826052a042a04186b975b965b964b9a197a9b697b6a2b6b2958073)) = box12313_9_gram16_run0 := by decide +kernel

private theorem box12313_9_gram16_run : box12313_9_gram15_left.bind (run row12313Orientation.signs 23 0x431040b6b4a6b0a6b086a0864375b073b0a260826052a042a04186b975b965b964b9a197a9b697b6a2b6b2958073) = box12313_9_gram16_run0 :=
  box12313_9_gram16_run0_eq

def box12313_9_gram16 : Tree 12 := .close 23 0x431040b6b4a6b0a6b086a0864375b073b0a260826052a042a04186b975b965b964b9a197a9b697b6a2b6b2958073
private theorem box12313_9_gram16_checked : box12313_9_gram16.checkToFrom row12313Orientation.signs (fun _ => false) box12313_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box12313_9_gram16_run (by decide +kernel)

private def box12313_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_9_gram15_right.bind (run row12313Orientation.signs 30 0x6430431060ba64a963b7a9b640b6b4a6b0a6b086a086b076a0767054b073807360826052a042504287b986b975b965b9a9b797b67054807340314310))).map Grid.toRows)
private def box12313_9_gram17_run0 : Option (Grid 12) := box12313_9_gram17_run0Rows.map Grid.ofRows
private theorem box12313_9_gram17_run0_eq : (box12313_9_gram15_right.bind (run row12313Orientation.signs 30 0x6430431060ba64a963b7a9b640b6b4a6b0a6b086a086b076a0767054b073807360826052a042504287b986b975b965b9a9b797b67054807340314310)) = box12313_9_gram17_run0 := by decide +kernel

private theorem box12313_9_gram17_run : box12313_9_gram15_right.bind (run row12313Orientation.signs 30 0x6430431060ba64a963b7a9b640b6b4a6b0a6b086a086b076a0767054b073807360826052a042504287b986b975b965b9a9b797b67054807340314310) = box12313_9_gram17_run0 :=
  box12313_9_gram17_run0_eq

def box12313_9_gram17 : Tree 12 := .close 30 0x6430431060ba64a963b7a9b640b6b4a6b0a6b086a086b076a0767054b073807360826052a042504287b986b975b965b9a9b797b67054807340314310
private theorem box12313_9_gram17_checked : box12313_9_gram17.checkToFrom row12313Orientation.signs (fun _ => false) box12313_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box12313_9_gram17_run (by decide +kernel)

def box12313_9_gram15 : Tree 12 := .split 17 0x705450424031431040314310403143104031437587b987b687a674a64296a7b697b6 9 11 (-79629762084596) box12313_9_gram16 box12313_9_gram17
private theorem box12313_9_gram15_checked : box12313_9_gram15.checkToFrom row12313Orientation.signs (fun _ => false) box12313_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box12313_9_gram15_run box12313_9_gram15_left_eq box12313_9_gram15_right_eq box12313_9_gram16_checked box12313_9_gram17_checked

def box12313_9_gram13 : Tree 12 := .split 5 0x53b8829585b974b964b9 6 11 (-103427988558199) box12313_9_gram14 box12313_9_gram15
private theorem box12313_9_gram13_checked : box12313_9_gram13.checkToFrom row12313Orientation.signs (fun _ => false) box12313_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box12313_9_gram13_run box12313_9_gram13_left_eq box12313_9_gram13_right_eq box12313_9_gram14_checked box12313_9_gram15_checked

def box12313_9_gram11 : Tree 12 := .split 5 0xb295a7b692b682b6b386 9 11 (-90892233129132) box12313_9_gram12 box12313_9_gram13
private theorem box12313_9_gram11_checked : box12313_9_gram11.checkToFrom row12313Orientation.signs (fun _ => false) box12313_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box12313_9_gram11_run box12313_9_gram11_left_eq box12313_9_gram11_right_eq box12313_9_gram12_checked box12313_9_gram13_checked

private def box12313_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_9_gram10_right.bind (run row12313Orientation.signs 3 0x87a6a7b692b6))).map Grid.toRows)
private def box12313_9_gram18_run0 : Option (Grid 12) := box12313_9_gram18_run0Rows.map Grid.ofRows
private theorem box12313_9_gram18_run0_eq : (box12313_9_gram10_right.bind (run row12313Orientation.signs 3 0x87a6a7b692b6)) = box12313_9_gram18_run0 := by decide +kernel

private theorem box12313_9_gram18_run : box12313_9_gram10_right.bind (run row12313Orientation.signs 3 0x87a6a7b692b6) = box12313_9_gram18_run0 :=
  box12313_9_gram18_run0_eq

private def box12313_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_9_gram18_run0 0 0 9 11 (-90892233129132) false).map Grid.toRows)
private def box12313_9_gram18_left : Option (Grid 12) := box12313_9_gram18_leftRows.map Grid.ofRows
private theorem box12313_9_gram18_left_eq : splitChild? row12313Orientation.signs box12313_9_gram18_run0 0 0 9 11 (-90892233129132) false = box12313_9_gram18_left := by decide +kernel

private def box12313_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_9_gram18_run0 0 0 9 11 (-90892233129132) true).map Grid.toRows)
private def box12313_9_gram18_right : Option (Grid 12) := box12313_9_gram18_rightRows.map Grid.ofRows
private theorem box12313_9_gram18_right_eq : splitChild? row12313Orientation.signs box12313_9_gram18_run0 0 0 9 11 (-90892233129132) true = box12313_9_gram18_right := by decide +kernel

private def box12313_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_9_gram18_left.bind (run row12313Orientation.signs 11 0x213032a8b4a64296b295829585b964b9a3b7b39792b6))).map Grid.toRows)
private def box12313_9_gram19_run0 : Option (Grid 12) := box12313_9_gram19_run0Rows.map Grid.ofRows
private theorem box12313_9_gram19_run0_eq : (box12313_9_gram18_left.bind (run row12313Orientation.signs 11 0x213032a8b4a64296b295829585b964b9a3b7b39792b6)) = box12313_9_gram19_run0 := by decide +kernel

private theorem box12313_9_gram19_run : box12313_9_gram18_left.bind (run row12313Orientation.signs 11 0x213032a8b4a64296b295829585b964b9a3b7b39792b6) = box12313_9_gram19_run0 :=
  box12313_9_gram19_run0_eq

private def box12313_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_9_gram19_run0 0 0 6 11 (-80539250930689) false).map Grid.toRows)
private def box12313_9_gram19_left : Option (Grid 12) := box12313_9_gram19_leftRows.map Grid.ofRows
private theorem box12313_9_gram19_left_eq : splitChild? row12313Orientation.signs box12313_9_gram19_run0 0 0 6 11 (-80539250930689) false = box12313_9_gram19_left := by decide +kernel

private def box12313_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_9_gram19_run0 0 0 6 11 (-80539250930689) true).map Grid.toRows)
private def box12313_9_gram19_right : Option (Grid 12) := box12313_9_gram19_rightRows.map Grid.ofRows
private theorem box12313_9_gram19_right_eq : splitChild? row12313Orientation.signs box12313_9_gram19_run0 0 0 6 11 (-80539250930689) true = box12313_9_gram19_right := by decide +kernel

private def box12313_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_9_gram19_left.bind (run row12313Orientation.signs 28 0x321032a8a276217661a4718381a2a142a132a3212130321032a8a2b672b64296b295a142213072ba64b932a8a3b7a7b687b6a2b692b63210))).map Grid.toRows)
private def box12313_9_gram20_run0 : Option (Grid 12) := box12313_9_gram20_run0Rows.map Grid.ofRows
private theorem box12313_9_gram20_run0_eq : (box12313_9_gram19_left.bind (run row12313Orientation.signs 28 0x321032a8a276217661a4718381a2a142a132a3212130321032a8a2b672b64296b295a142213072ba64b932a8a3b7a7b687b6a2b692b63210)) = box12313_9_gram20_run0 := by decide +kernel

private theorem box12313_9_gram20_run : box12313_9_gram19_left.bind (run row12313Orientation.signs 28 0x321032a8a276217661a4718381a2a142a132a3212130321032a8a2b672b64296b295a142213072ba64b932a8a3b7a7b687b6a2b692b63210) = box12313_9_gram20_run0 :=
  box12313_9_gram20_run0_eq

def box12313_9_gram20 : Tree 12 := .close 28 0x321032a8a276217661a4718381a2a142a132a3212130321032a8a2b672b64296b295a142213072ba64b932a8a3b7a7b687b6a2b692b63210
private theorem box12313_9_gram20_checked : box12313_9_gram20.checkToFrom row12313Orientation.signs (fun _ => false) box12313_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box12313_9_gram20_run (by decide +kernel)

private def box12313_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_9_gram19_right.bind (run row12313Orientation.signs 20 0x217661a4a183718381a2a142a3212130321072b6a142213072ba32a8a3b7a7b687b6a2b642b63210))).map Grid.toRows)
private def box12313_9_gram21_run0 : Option (Grid 12) := box12313_9_gram21_run0Rows.map Grid.ofRows
private theorem box12313_9_gram21_run0_eq : (box12313_9_gram19_right.bind (run row12313Orientation.signs 20 0x217661a4a183718381a2a142a3212130321072b6a142213072ba32a8a3b7a7b687b6a2b642b63210)) = box12313_9_gram21_run0 := by decide +kernel

private theorem box12313_9_gram21_run : box12313_9_gram19_right.bind (run row12313Orientation.signs 20 0x217661a4a183718381a2a142a3212130321072b6a142213072ba32a8a3b7a7b687b6a2b642b63210) = box12313_9_gram21_run0 :=
  box12313_9_gram21_run0_eq

def box12313_9_gram21 : Tree 12 := .close 20 0x217661a4a183718381a2a142a3212130321072b6a142213072ba32a8a3b7a7b687b6a2b642b63210
private theorem box12313_9_gram21_checked : box12313_9_gram21.checkToFrom row12313Orientation.signs (fun _ => false) box12313_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box12313_9_gram21_run (by decide +kernel)

def box12313_9_gram19 : Tree 12 := .split 11 0x213032a8b4a64296b295829585b964b9a3b7b39792b6 6 11 (-80539250930689) box12313_9_gram20 box12313_9_gram21
private theorem box12313_9_gram19_checked : box12313_9_gram19.checkToFrom row12313Orientation.signs (fun _ => false) box12313_9_gram18_left = true :=
  Tree.checkToFrom_split_eq box12313_9_gram19_run box12313_9_gram19_left_eq box12313_9_gram19_right_eq box12313_9_gram20_checked box12313_9_gram21_checked

private def box12313_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_9_gram18_right.bind (run row12313Orientation.signs 3 0x829586b985b9))).map Grid.toRows)
private def box12313_9_gram22_run0 : Option (Grid 12) := box12313_9_gram22_run0Rows.map Grid.ofRows
private theorem box12313_9_gram22_run0_eq : (box12313_9_gram18_right.bind (run row12313Orientation.signs 3 0x829586b985b9)) = box12313_9_gram22_run0 := by decide +kernel

private theorem box12313_9_gram22_run : box12313_9_gram18_right.bind (run row12313Orientation.signs 3 0x829586b985b9) = box12313_9_gram22_run0 :=
  box12313_9_gram22_run0_eq

private def box12313_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_9_gram22_run0 0 0 6 11 (-80539250930689) false).map Grid.toRows)
private def box12313_9_gram22_left : Option (Grid 12) := box12313_9_gram22_leftRows.map Grid.ofRows
private theorem box12313_9_gram22_left_eq : splitChild? row12313Orientation.signs box12313_9_gram22_run0 0 0 6 11 (-80539250930689) false = box12313_9_gram22_left := by decide +kernel

private def box12313_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_9_gram22_run0 0 0 6 11 (-80539250930689) true).map Grid.toRows)
private def box12313_9_gram22_right : Option (Grid 12) := box12313_9_gram22_rightRows.map Grid.ofRows
private theorem box12313_9_gram22_right_eq : splitChild? row12313Orientation.signs box12313_9_gram22_run0 0 0 6 11 (-80539250930689) true = box12313_9_gram22_right := by decide +kernel

private def box12313_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_9_gram22_left.bind (run row12313Orientation.signs 32 0x321032a8a296219691a461a4a19491526152514292717251425121303210a19751975194917497a691a451422130321065b832a8a197a9b6a8b674a642968295213086b964b932a8a9b7a3b7a8b6a7b697b692b672b6b386))).map Grid.toRows)
private def box12313_9_gram23_run0 : Option (Grid 12) := box12313_9_gram23_run0Rows.map Grid.ofRows
private theorem box12313_9_gram23_run0_eq : (box12313_9_gram22_left.bind (run row12313Orientation.signs 32 0x321032a8a296219691a461a4a19491526152514292717251425121303210a19751975194917497a691a451422130321065b832a8a197a9b6a8b674a642968295213086b964b932a8a9b7a3b7a8b6a7b697b692b672b6b386)) = box12313_9_gram23_run0 := by decide +kernel

private def box12313_9_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_9_gram23_run0.bind (run row12313Orientation.signs 12 0x321032a8a296219691a461a4a19491526152514292717251))).map Grid.toRows)
private def box12313_9_gram23_run32 : Option (Grid 12) := box12313_9_gram23_run32Rows.map Grid.ofRows
private theorem box12313_9_gram23_run32_eq : (box12313_9_gram23_run0.bind (run row12313Orientation.signs 12 0x321032a8a296219691a461a4a19491526152514292717251)) = box12313_9_gram23_run32 := by decide +kernel

private theorem box12313_9_gram23_run : box12313_9_gram22_left.bind (run row12313Orientation.signs 44 0x321032a8a296219691a461a4a19491526152514292717251425121303210a19751975194917497a691a451422130321065b832a8a197a9b6a8b674a642968295213086b964b932a8a9b7a3b7a8b6a7b697b692b672b6b386) = box12313_9_gram23_run32 :=
  run_from_eq row12313Orientation.signs 32 12 0x321032a8a296219691a461a4a19491526152514292717251425121303210a19751975194917497a691a451422130321065b832a8a197a9b6a8b674a642968295213086b964b932a8a9b7a3b7a8b6a7b697b692b672b6b386 box12313_9_gram23_run0_eq (box12313_9_gram23_run32_eq)

def box12313_9_gram23 : Tree 12 := .close 44 0x321032a8a296219691a461a4a19491526152514292717251425121303210a19751975194917497a691a451422130321065b832a8a197a9b6a8b674a642968295213086b964b932a8a9b7a3b7a8b6a7b697b692b672b6b386
private theorem box12313_9_gram23_checked : box12313_9_gram23.checkToFrom row12313Orientation.signs (fun _ => false) box12313_9_gram22_left = true :=
  Tree.checkToFrom_close_eq box12313_9_gram23_run (by decide +kernel)

private def box12313_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_9_gram22_right.bind (run row12313Orientation.signs 32 0x6542425154212130321032a85197a2964296829591a4519491745142927121303210a19797a674a6429642a591a4a1322130321064a932a8a3b7b387a9b6a8b687b6a5b6213086b965b965b832a8a9b7a3b7a7b697b672b6))).map Grid.toRows)
private def box12313_9_gram24_run0 : Option (Grid 12) := box12313_9_gram24_run0Rows.map Grid.ofRows
private theorem box12313_9_gram24_run0_eq : (box12313_9_gram22_right.bind (run row12313Orientation.signs 32 0x6542425154212130321032a85197a2964296829591a4519491745142927121303210a19797a674a6429642a591a4a1322130321064a932a8a3b7b387a9b6a8b687b6a5b6213086b965b965b832a8a9b7a3b7a7b697b672b6)) = box12313_9_gram24_run0 := by decide +kernel

private def box12313_9_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_9_gram24_run0.bind (run row12313Orientation.signs 12 0x6542425154212130321032a85197a2964296829591a45194))).map Grid.toRows)
private def box12313_9_gram24_run32 : Option (Grid 12) := box12313_9_gram24_run32Rows.map Grid.ofRows
private theorem box12313_9_gram24_run32_eq : (box12313_9_gram24_run0.bind (run row12313Orientation.signs 12 0x6542425154212130321032a85197a2964296829591a45194)) = box12313_9_gram24_run32 := by decide +kernel

private theorem box12313_9_gram24_run : box12313_9_gram22_right.bind (run row12313Orientation.signs 44 0x6542425154212130321032a85197a2964296829591a4519491745142927121303210a19797a674a6429642a591a4a1322130321064a932a8a3b7b387a9b6a8b687b6a5b6213086b965b965b832a8a9b7a3b7a7b697b672b6) = box12313_9_gram24_run32 :=
  run_from_eq row12313Orientation.signs 32 12 0x6542425154212130321032a85197a2964296829591a4519491745142927121303210a19797a674a6429642a591a4a1322130321064a932a8a3b7b387a9b6a8b687b6a5b6213086b965b965b832a8a9b7a3b7a7b697b672b6 box12313_9_gram24_run0_eq (box12313_9_gram24_run32_eq)

def box12313_9_gram24 : Tree 12 := .close 44 0x6542425154212130321032a85197a2964296829591a4519491745142927121303210a19797a674a6429642a591a4a1322130321064a932a8a3b7b387a9b6a8b687b6a5b6213086b965b965b832a8a9b7a3b7a7b697b672b6
private theorem box12313_9_gram24_checked : box12313_9_gram24.checkToFrom row12313Orientation.signs (fun _ => false) box12313_9_gram22_right = true :=
  Tree.checkToFrom_close_eq box12313_9_gram24_run (by decide +kernel)

def box12313_9_gram22 : Tree 12 := .split 3 0x829586b985b9 6 11 (-80539250930689) box12313_9_gram23 box12313_9_gram24
private theorem box12313_9_gram22_checked : box12313_9_gram22.checkToFrom row12313Orientation.signs (fun _ => false) box12313_9_gram18_right = true :=
  Tree.checkToFrom_split_eq box12313_9_gram22_run box12313_9_gram22_left_eq box12313_9_gram22_right_eq box12313_9_gram23_checked box12313_9_gram24_checked

def box12313_9_gram18 : Tree 12 := .split 3 0x87a6a7b692b6 9 11 (-90892233129132) box12313_9_gram19 box12313_9_gram22
private theorem box12313_9_gram18_checked : box12313_9_gram18.checkToFrom row12313Orientation.signs (fun _ => false) box12313_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box12313_9_gram18_run box12313_9_gram18_left_eq box12313_9_gram18_right_eq box12313_9_gram19_checked box12313_9_gram22_checked

def box12313_9_gram10 : Tree 12 := .split 0 0x0 6 11 (-91983619744444) box12313_9_gram11 box12313_9_gram18
private theorem box12313_9_gram10_checked : box12313_9_gram10.checkToFrom row12313Orientation.signs (fun _ => false) box12313_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box12313_9_gram10_run box12313_9_gram10_left_eq box12313_9_gram10_right_eq box12313_9_gram11_checked box12313_9_gram18_checked

private def box12313_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_9_gram9_right.bind (run row12313Orientation.signs 5 0x85b9b98585b9b98585b9))).map Grid.toRows)
private def box12313_9_gram25_run0 : Option (Grid 12) := box12313_9_gram25_run0Rows.map Grid.ofRows
private theorem box12313_9_gram25_run0_eq : (box12313_9_gram9_right.bind (run row12313Orientation.signs 5 0x85b9b98585b9b98585b9)) = box12313_9_gram25_run0 := by decide +kernel

private theorem box12313_9_gram25_run : box12313_9_gram9_right.bind (run row12313Orientation.signs 5 0x85b9b98585b9b98585b9) = box12313_9_gram25_run0 :=
  box12313_9_gram25_run0_eq

def box12313_9_gram25 : Tree 12 := .close 5 0x85b9b98585b9b98585b9
private theorem box12313_9_gram25_checked : box12313_9_gram25.checkToFrom row12313Orientation.signs (fun _ => false) box12313_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box12313_9_gram25_run (by decide +kernel)

def box12313_9_gram9 : Tree 12 := .split 1 0xb386 9 11 (-68367291040059) box12313_9_gram10 box12313_9_gram25
private theorem box12313_9_gram9_checked : box12313_9_gram9.checkToFrom row12313Orientation.signs (fun _ => false) box12313_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box12313_9_gram9_run box12313_9_gram9_left_eq box12313_9_gram9_right_eq box12313_9_gram10_checked box12313_9_gram25_checked

private def box12313_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_9_gram8_right.bind (run row12313Orientation.signs 11 0xa7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6))).map Grid.toRows)
private def box12313_9_gram26_run0 : Option (Grid 12) := box12313_9_gram26_run0Rows.map Grid.ofRows
private theorem box12313_9_gram26_run0_eq : (box12313_9_gram8_right.bind (run row12313Orientation.signs 11 0xa7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6)) = box12313_9_gram26_run0 := by decide +kernel

private theorem box12313_9_gram26_run : box12313_9_gram8_right.bind (run row12313Orientation.signs 11 0xa7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6) = box12313_9_gram26_run0 :=
  box12313_9_gram26_run0_eq

def box12313_9_gram26 : Tree 12 := .close 11 0xa7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6
private theorem box12313_9_gram26_checked : box12313_9_gram26.checkToFrom row12313Orientation.signs (fun _ => false) box12313_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box12313_9_gram26_run (by decide +kernel)

def box12313_9_gram8 : Tree 12 := .split 0 0x0 6 11 (-69094882116934) box12313_9_gram9 box12313_9_gram26
private theorem box12313_9_gram8_checked : box12313_9_gram8.checkToFrom row12313Orientation.signs (fun _ => false) box12313_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box12313_9_gram8_run box12313_9_gram8_left_eq box12313_9_gram8_right_eq box12313_9_gram9_checked box12313_9_gram26_checked

def box12313_9_gram4 : Tree 12 := .split 1 0xa7b6 9 11 (-113417175218204) box12313_9_gram5 box12313_9_gram8
private theorem box12313_9_gram4_checked : box12313_9_gram4.checkToFrom row12313Orientation.signs (fun _ => false) box12313_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box12313_9_gram4_run box12313_9_gram4_left_eq box12313_9_gram4_right_eq box12313_9_gram5_checked box12313_9_gram8_checked

def box12313_9_gram0 : Tree 12 := .split 5 0x3210213032102130a386 6 11 (-114872357371954) box12313_9_gram1 box12313_9_gram4
private theorem box12313_9_gram0_checked : box12313_9_gram0.checkToFrom row12313Orientation.signs (fun _ => false) box12313_9_start = true :=
  Tree.checkToFrom_split_eq box12313_9_gram0_run box12313_9_gram0_left_eq box12313_9_gram0_right_eq box12313_9_gram1_checked box12313_9_gram4_checked

def box12313_9 : CoherenceTree 12 := .box box12313_9_gram0

theorem box12313_9_checked : box12313_9.withAngles row12313Pattern row12313Orientation.signs row12313Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12313Pattern) (s := row12313Orientation.signs) (cuts := row12313Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box12313_9_gram0)
    box12313_9_start_eq box12313_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
