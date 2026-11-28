module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.Bounds

/-! # Gram checks for row 18909 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram1_left.bind (run row18909Orientation.signs 2 0x63979531))).map Grid.toRows)
private def box18909_5_gram2_run0 : Option (Grid 12) := box18909_5_gram2_run0Rows.map Grid.ofRows
private theorem box18909_5_gram2_run0_eq : (box18909_5_gram1_left.bind (run row18909Orientation.signs 2 0x63979531)) = box18909_5_gram2_run0 := by decide +kernel

private theorem box18909_5_gram2_run : box18909_5_gram1_left.bind (run row18909Orientation.signs 2 0x63979531) = box18909_5_gram2_run0 :=
  box18909_5_gram2_run0_eq

private def box18909_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram2_run0 0 0 5 9 (10007980706967) false).map Grid.toRows)
private def box18909_5_gram2_left : Option (Grid 12) := box18909_5_gram2_leftRows.map Grid.ofRows
private theorem box18909_5_gram2_left_eq : splitChild? row18909Orientation.signs box18909_5_gram2_run0 0 0 5 9 (10007980706967) false = box18909_5_gram2_left := by decide +kernel

private def box18909_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram2_run0 0 0 5 9 (10007980706967) true).map Grid.toRows)
private def box18909_5_gram2_right : Option (Grid 12) := box18909_5_gram2_rightRows.map Grid.ofRows
private theorem box18909_5_gram2_right_eq : splitChild? row18909Orientation.signs box18909_5_gram2_run0 0 0 5 9 (10007980706967) true = box18909_5_gram2_right := by decide +kernel

private def box18909_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram2_left.bind (run row18909Orientation.signs 2 0x91539351))).map Grid.toRows)
private def box18909_5_gram3_run0 : Option (Grid 12) := box18909_5_gram3_run0Rows.map Grid.ofRows
private theorem box18909_5_gram3_run0_eq : (box18909_5_gram2_left.bind (run row18909Orientation.signs 2 0x91539351)) = box18909_5_gram3_run0 := by decide +kernel

private theorem box18909_5_gram3_run : box18909_5_gram2_left.bind (run row18909Orientation.signs 2 0x91539351) = box18909_5_gram3_run0 :=
  box18909_5_gram3_run0_eq

private def box18909_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram3_run0 0 0 5 9 (-12760947236570) false).map Grid.toRows)
private def box18909_5_gram3_left : Option (Grid 12) := box18909_5_gram3_leftRows.map Grid.ofRows
private theorem box18909_5_gram3_left_eq : splitChild? row18909Orientation.signs box18909_5_gram3_run0 0 0 5 9 (-12760947236570) false = box18909_5_gram3_left := by decide +kernel

private def box18909_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram3_run0 0 0 5 9 (-12760947236570) true).map Grid.toRows)
private def box18909_5_gram3_right : Option (Grid 12) := box18909_5_gram3_rightRows.map Grid.ofRows
private theorem box18909_5_gram3_right_eq : splitChild? row18909Orientation.signs box18909_5_gram3_run0 0 0 5 9 (-12760947236570) true = box18909_5_gram3_right := by decide +kernel

private def box18909_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram3_left.bind (run row18909Orientation.signs 8 0x30626352605232106593215353919351))).map Grid.toRows)
private def box18909_5_gram4_run0 : Option (Grid 12) := box18909_5_gram4_run0Rows.map Grid.ofRows
private theorem box18909_5_gram4_run0_eq : (box18909_5_gram3_left.bind (run row18909Orientation.signs 8 0x30626352605232106593215353919351)) = box18909_5_gram4_run0 := by decide +kernel

private theorem box18909_5_gram4_run : box18909_5_gram3_left.bind (run row18909Orientation.signs 8 0x30626352605232106593215353919351) = box18909_5_gram4_run0 :=
  box18909_5_gram4_run0_eq

def box18909_5_gram4 : Tree 12 := .close 8 0x30626352605232106593215353919351
private theorem box18909_5_gram4_checked : box18909_5_gram4.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram4_run (by decide +kernel)

private def box18909_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram3_right.bind (run row18909Orientation.signs 7 0x2130503132102153539191535391))).map Grid.toRows)
private def box18909_5_gram5_run0 : Option (Grid 12) := box18909_5_gram5_run0Rows.map Grid.ofRows
private theorem box18909_5_gram5_run0_eq : (box18909_5_gram3_right.bind (run row18909Orientation.signs 7 0x2130503132102153539191535391)) = box18909_5_gram5_run0 := by decide +kernel

private theorem box18909_5_gram5_run : box18909_5_gram3_right.bind (run row18909Orientation.signs 7 0x2130503132102153539191535391) = box18909_5_gram5_run0 :=
  box18909_5_gram5_run0_eq

private def box18909_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram5_run0 0 0 1 9 (40452085097922) false).map Grid.toRows)
private def box18909_5_gram5_left : Option (Grid 12) := box18909_5_gram5_leftRows.map Grid.ofRows
private theorem box18909_5_gram5_left_eq : splitChild? row18909Orientation.signs box18909_5_gram5_run0 0 0 1 9 (40452085097922) false = box18909_5_gram5_left := by decide +kernel

private def box18909_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram5_run0 0 0 1 9 (40452085097922) true).map Grid.toRows)
private def box18909_5_gram5_right : Option (Grid 12) := box18909_5_gram5_rightRows.map Grid.ofRows
private theorem box18909_5_gram5_right_eq : splitChild? row18909Orientation.signs box18909_5_gram5_run0 0 0 1 9 (40452085097922) true = box18909_5_gram5_right := by decide +kernel

private def box18909_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram5_left.bind (run row18909Orientation.signs 14 0x50626591603163956195615265325031639032106194215353919051))).map Grid.toRows)
private def box18909_5_gram6_run0 : Option (Grid 12) := box18909_5_gram6_run0Rows.map Grid.ofRows
private theorem box18909_5_gram6_run0_eq : (box18909_5_gram5_left.bind (run row18909Orientation.signs 14 0x50626591603163956195615265325031639032106194215353919051)) = box18909_5_gram6_run0 := by decide +kernel

private theorem box18909_5_gram6_run : box18909_5_gram5_left.bind (run row18909Orientation.signs 14 0x50626591603163956195615265325031639032106194215353919051) = box18909_5_gram6_run0 :=
  box18909_5_gram6_run0_eq

def box18909_5_gram6 : Tree 12 := .close 14 0x50626591603163956195615265325031639032106194215353919051
private theorem box18909_5_gram6_checked : box18909_5_gram6.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram6_run (by decide +kernel)

private def box18909_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram5_right.bind (run row18909Orientation.signs 6 0x312032969253215353919351))).map Grid.toRows)
private def box18909_5_gram7_run0 : Option (Grid 12) := box18909_5_gram7_run0Rows.map Grid.ofRows
private theorem box18909_5_gram7_run0_eq : (box18909_5_gram5_right.bind (run row18909Orientation.signs 6 0x312032969253215353919351)) = box18909_5_gram7_run0 := by decide +kernel

private theorem box18909_5_gram7_run : box18909_5_gram5_right.bind (run row18909Orientation.signs 6 0x312032969253215353919351) = box18909_5_gram7_run0 :=
  box18909_5_gram7_run0_eq

def box18909_5_gram7 : Tree 12 := .close 6 0x312032969253215353919351
private theorem box18909_5_gram7_checked : box18909_5_gram7.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram7_run (by decide +kernel)

def box18909_5_gram5 : Tree 12 := .split 7 0x2130503132102153539191535391 1 9 (40452085097922) box18909_5_gram6 box18909_5_gram7
private theorem box18909_5_gram5_checked : box18909_5_gram5.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram5_run box18909_5_gram5_left_eq box18909_5_gram5_right_eq box18909_5_gram6_checked box18909_5_gram7_checked

def box18909_5_gram3 : Tree 12 := .split 2 0x91539351 5 9 (-12760947236570) box18909_5_gram4 box18909_5_gram5
private theorem box18909_5_gram3_checked : box18909_5_gram3.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram3_run box18909_5_gram3_left_eq box18909_5_gram3_right_eq box18909_5_gram4_checked box18909_5_gram5_checked

private def box18909_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram2_right.bind (run row18909Orientation.signs 1 0x9153))).map Grid.toRows)
private def box18909_5_gram8_run0 : Option (Grid 12) := box18909_5_gram8_run0Rows.map Grid.ofRows
private theorem box18909_5_gram8_run0_eq : (box18909_5_gram2_right.bind (run row18909Orientation.signs 1 0x9153)) = box18909_5_gram8_run0 := by decide +kernel

private theorem box18909_5_gram8_run : box18909_5_gram2_right.bind (run row18909Orientation.signs 1 0x9153) = box18909_5_gram8_run0 :=
  box18909_5_gram8_run0_eq

private def box18909_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram8_run0 0 0 1 9 (63606697289637) false).map Grid.toRows)
private def box18909_5_gram8_left : Option (Grid 12) := box18909_5_gram8_leftRows.map Grid.ofRows
private theorem box18909_5_gram8_left_eq : splitChild? row18909Orientation.signs box18909_5_gram8_run0 0 0 1 9 (63606697289637) false = box18909_5_gram8_left := by decide +kernel

private def box18909_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram8_run0 0 0 1 9 (63606697289637) true).map Grid.toRows)
private def box18909_5_gram8_right : Option (Grid 12) := box18909_5_gram8_rightRows.map Grid.ofRows
private theorem box18909_5_gram8_right_eq : splitChild? row18909Orientation.signs box18909_5_gram8_run0 0 0 1 9 (63606697289637) true = box18909_5_gram8_right := by decide +kernel

private def box18909_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram8_left.bind (run row18909Orientation.signs 4 0x6194759154914391))).map Grid.toRows)
private def box18909_5_gram9_run0 : Option (Grid 12) := box18909_5_gram9_run0Rows.map Grid.ofRows
private theorem box18909_5_gram9_run0_eq : (box18909_5_gram8_left.bind (run row18909Orientation.signs 4 0x6194759154914391)) = box18909_5_gram9_run0 := by decide +kernel

private theorem box18909_5_gram9_run : box18909_5_gram8_left.bind (run row18909Orientation.signs 4 0x6194759154914391) = box18909_5_gram9_run0 :=
  box18909_5_gram9_run0_eq

private def box18909_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram9_run0 0 0 3 9 (-137299043415711) false).map Grid.toRows)
private def box18909_5_gram9_left : Option (Grid 12) := box18909_5_gram9_leftRows.map Grid.ofRows
private theorem box18909_5_gram9_left_eq : splitChild? row18909Orientation.signs box18909_5_gram9_run0 0 0 3 9 (-137299043415711) false = box18909_5_gram9_left := by decide +kernel

private def box18909_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram9_run0 0 0 3 9 (-137299043415711) true).map Grid.toRows)
private def box18909_5_gram9_right : Option (Grid 12) := box18909_5_gram9_rightRows.map Grid.ofRows
private theorem box18909_5_gram9_right_eq : splitChild? row18909Orientation.signs box18909_5_gram9_run0 0 0 3 9 (-137299043415711) true = box18909_5_gram9_right := by decide +kernel

private def box18909_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram9_left.bind (run row18909Orientation.signs 27 0x603293512130321098532153859153919351321098532153605285915391935185415031213032106397215381435391439198319531))).map Grid.toRows)
private def box18909_5_gram10_run0 : Option (Grid 12) := box18909_5_gram10_run0Rows.map Grid.ofRows
private theorem box18909_5_gram10_run0_eq : (box18909_5_gram9_left.bind (run row18909Orientation.signs 27 0x603293512130321098532153859153919351321098532153605285915391935185415031213032106397215381435391439198319531)) = box18909_5_gram10_run0 := by decide +kernel

private theorem box18909_5_gram10_run : box18909_5_gram9_left.bind (run row18909Orientation.signs 27 0x603293512130321098532153859153919351321098532153605285915391935185415031213032106397215381435391439198319531) = box18909_5_gram10_run0 :=
  box18909_5_gram10_run0_eq

private def box18909_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram10_run0 0 0 1 9 (41295125763661) false).map Grid.toRows)
private def box18909_5_gram10_left : Option (Grid 12) := box18909_5_gram10_leftRows.map Grid.ofRows
private theorem box18909_5_gram10_left_eq : splitChild? row18909Orientation.signs box18909_5_gram10_run0 0 0 1 9 (41295125763661) false = box18909_5_gram10_left := by decide +kernel

private def box18909_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram10_run0 0 0 1 9 (41295125763661) true).map Grid.toRows)
private def box18909_5_gram10_right : Option (Grid 12) := box18909_5_gram10_rightRows.map Grid.ofRows
private theorem box18909_5_gram10_right_eq : splitChild? row18909Orientation.signs box18909_5_gram10_run0 0 0 1 9 (41295125763661) true = box18909_5_gram10_right := by decide +kernel

private def box18909_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram10_left.bind (run row18909Orientation.signs 32 0x8052859182315031213085203210219882b6927686959865b265726381438043b562653276918591539193515031438021303210b598b986869563956195985392538253215381436532859153919351405154316390438021303210619460934083985321538143804360528591659154915391439190519031213061203210))).map Grid.toRows)
private def box18909_5_gram11_run0 : Option (Grid 12) := box18909_5_gram11_run0Rows.map Grid.ofRows
private theorem box18909_5_gram11_run0_eq : (box18909_5_gram10_left.bind (run row18909Orientation.signs 32 0x8052859182315031213085203210219882b6927686959865b265726381438043b562653276918591539193515031438021303210b598b986869563956195985392538253215381436532859153919351405154316390438021303210619460934083985321538143804360528591659154915391439190519031213061203210)) = box18909_5_gram11_run0 := by decide +kernel

private def box18909_5_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram11_run0.bind (run row18909Orientation.signs 32 0x8052859182315031213085203210219882b6927686959865b265726381438043b562653276918591539193515031438021303210b598b9868695639561959853))).map Grid.toRows)
private def box18909_5_gram11_run32 : Option (Grid 12) := box18909_5_gram11_run32Rows.map Grid.ofRows
private theorem box18909_5_gram11_run32_eq : (box18909_5_gram11_run0.bind (run row18909Orientation.signs 32 0x8052859182315031213085203210219882b6927686959865b265726381438043b562653276918591539193515031438021303210b598b9868695639561959853)) = box18909_5_gram11_run32 := by decide +kernel

private theorem box18909_5_gram11_run : box18909_5_gram10_left.bind (run row18909Orientation.signs 64 0x8052859182315031213085203210219882b6927686959865b265726381438043b562653276918591539193515031438021303210b598b986869563956195985392538253215381436532859153919351405154316390438021303210619460934083985321538143804360528591659154915391439190519031213061203210) = box18909_5_gram11_run32 :=
  run_from_eq row18909Orientation.signs 32 32 0x8052859182315031213085203210219882b6927686959865b265726381438043b562653276918591539193515031438021303210b598b986869563956195985392538253215381436532859153919351405154316390438021303210619460934083985321538143804360528591659154915391439190519031213061203210 box18909_5_gram11_run0_eq (box18909_5_gram11_run32_eq)

def box18909_5_gram11 : Tree 12 := .close 64 0x8052859182315031213085203210219882b6927686959865b265726381438043b562653276918591539193515031438021303210b598b986869563956195985392538253215381436532859153919351405154316390438021303210619460934083985321538143804360528591659154915391439190519031213061203210
private theorem box18909_5_gram11_checked : box18909_5_gram11.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram11_run (by decide +kernel)

private def box18909_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram10_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_5_gram12_run0 : Option (Grid 12) := box18909_5_gram12_run0Rows.map Grid.ofRows
private theorem box18909_5_gram12_run0_eq : (box18909_5_gram10_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_5_gram12_run0 := by decide +kernel

private theorem box18909_5_gram12_run : box18909_5_gram10_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_5_gram12_run0 :=
  box18909_5_gram12_run0_eq

def box18909_5_gram12 : Tree 12 := .close 1 0x9531
private theorem box18909_5_gram12_checked : box18909_5_gram12.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram12_run (by decide +kernel)

def box18909_5_gram10 : Tree 12 := .split 27 0x603293512130321098532153859153919351321098532153605285915391935185415031213032106397215381435391439198319531 1 9 (41295125763661) box18909_5_gram11 box18909_5_gram12
private theorem box18909_5_gram10_checked : box18909_5_gram10.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram10_run box18909_5_gram10_left_eq box18909_5_gram10_right_eq box18909_5_gram11_checked box18909_5_gram12_checked

private def box18909_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram9_right.bind (run row18909Orientation.signs 2 0x85418193))).map Grid.toRows)
private def box18909_5_gram13_run0 : Option (Grid 12) := box18909_5_gram13_run0Rows.map Grid.ofRows
private theorem box18909_5_gram13_run0_eq : (box18909_5_gram9_right.bind (run row18909Orientation.signs 2 0x85418193)) = box18909_5_gram13_run0 := by decide +kernel

private theorem box18909_5_gram13_run : box18909_5_gram9_right.bind (run row18909Orientation.signs 2 0x85418193) = box18909_5_gram13_run0 :=
  box18909_5_gram13_run0_eq

private def box18909_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram13_run0 0 0 5 9 (32776908650503) false).map Grid.toRows)
private def box18909_5_gram13_left : Option (Grid 12) := box18909_5_gram13_leftRows.map Grid.ofRows
private theorem box18909_5_gram13_left_eq : splitChild? row18909Orientation.signs box18909_5_gram13_run0 0 0 5 9 (32776908650503) false = box18909_5_gram13_left := by decide +kernel

private def box18909_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram13_run0 0 0 5 9 (32776908650503) true).map Grid.toRows)
private def box18909_5_gram13_right : Option (Grid 12) := box18909_5_gram13_rightRows.map Grid.ofRows
private theorem box18909_5_gram13_right_eq : splitChild? row18909Orientation.signs box18909_5_gram13_run0 0 0 5 9 (32776908650503) true = box18909_5_gram13_right := by decide +kernel

private def box18909_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram13_left.bind (run row18909Orientation.signs 32 0x82b6b29686959865b26585949253b562653285916591823121303210b5985496b2962196b986869598658594618498539253814365324361854121303210219692768695649563954395819561958594726392533210549676957693985364536532859163959853215361526532854163902130321021537591549153919051))).map Grid.toRows)
private def box18909_5_gram14_run0 : Option (Grid 12) := box18909_5_gram14_run0Rows.map Grid.ofRows
private theorem box18909_5_gram14_run0_eq : (box18909_5_gram13_left.bind (run row18909Orientation.signs 32 0x82b6b29686959865b26585949253b562653285916591823121303210b5985496b2962196b986869598658594618498539253814365324361854121303210219692768695649563954395819561958594726392533210549676957693985364536532859163959853215361526532854163902130321021537591549153919051)) = box18909_5_gram14_run0 := by decide +kernel

private def box18909_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram14_run0.bind (run row18909Orientation.signs 32 0x82b6b29686959865b26585949253b562653285916591823121303210b5985496b2962196b9868695986585946184985392538143653243618541213032102196))).map Grid.toRows)
private def box18909_5_gram14_run32 : Option (Grid 12) := box18909_5_gram14_run32Rows.map Grid.ofRows
private theorem box18909_5_gram14_run32_eq : (box18909_5_gram14_run0.bind (run row18909Orientation.signs 32 0x82b6b29686959865b26585949253b562653285916591823121303210b5985496b2962196b9868695986585946184985392538143653243618541213032102196)) = box18909_5_gram14_run32 := by decide +kernel

private theorem box18909_5_gram14_run : box18909_5_gram13_left.bind (run row18909Orientation.signs 64 0x82b6b29686959865b26585949253b562653285916591823121303210b5985496b2962196b986869598658594618498539253814365324361854121303210219692768695649563954395819561958594726392533210549676957693985364536532859163959853215361526532854163902130321021537591549153919051) = box18909_5_gram14_run32 :=
  run_from_eq row18909Orientation.signs 32 32 0x82b6b29686959865b26585949253b562653285916591823121303210b5985496b2962196b986869598658594618498539253814365324361854121303210219692768695649563954395819561958594726392533210549676957693985364536532859163959853215361526532854163902130321021537591549153919051 box18909_5_gram14_run0_eq (box18909_5_gram14_run32_eq)

def box18909_5_gram14 : Tree 12 := .close 64 0x82b6b29686959865b26585949253b562653285916591823121303210b5985496b2962196b986869598658594618498539253814365324361854121303210219692768695649563954395819561958594726392533210549676957693985364536532859163959853215361526532854163902130321021537591549153919051
private theorem box18909_5_gram14_checked : box18909_5_gram14.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram14_run (by decide +kernel)

private def box18909_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram13_right.bind (run row18909Orientation.signs 30 0xa195a971a195a971a195a971a1958653a971a19585949853a9715496a1956453a9716395a1956532a9716395a19561526532a9716390a17575939051))).map Grid.toRows)
private def box18909_5_gram15_run0 : Option (Grid 12) := box18909_5_gram15_run0Rows.map Grid.ofRows
private theorem box18909_5_gram15_run0_eq : (box18909_5_gram13_right.bind (run row18909Orientation.signs 30 0xa195a971a195a971a195a971a1958653a971a19585949853a9715496a1956453a9716395a1956532a9716395a19561526532a9716390a17575939051)) = box18909_5_gram15_run0 := by decide +kernel

private theorem box18909_5_gram15_run : box18909_5_gram13_right.bind (run row18909Orientation.signs 30 0xa195a971a195a971a195a971a1958653a971a19585949853a9715496a1956453a9716395a1956532a9716395a19561526532a9716390a17575939051) = box18909_5_gram15_run0 :=
  box18909_5_gram15_run0_eq

private def box18909_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram15_run0 0 0 1 9 (41295125763661) false).map Grid.toRows)
private def box18909_5_gram15_left : Option (Grid 12) := box18909_5_gram15_leftRows.map Grid.ofRows
private theorem box18909_5_gram15_left_eq : splitChild? row18909Orientation.signs box18909_5_gram15_run0 0 0 1 9 (41295125763661) false = box18909_5_gram15_left := by decide +kernel

private def box18909_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram15_run0 0 0 1 9 (41295125763661) true).map Grid.toRows)
private def box18909_5_gram15_right : Option (Grid 12) := box18909_5_gram15_rightRows.map Grid.ofRows
private theorem box18909_5_gram15_right_eq : splitChild? row18909Orientation.signs box18909_5_gram15_run0 0 0 1 9 (41295125763661) true = box18909_5_gram15_right := by decide +kernel

private def box18909_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram15_left.bind (run row18909Orientation.signs 32 0xa198a8b68695a195986565328541321086ba85a9a8b65496219692a5869598536532a891a691a971a2518541213032105496219692a5a195619561946453814354914391a291a97192519831))).map Grid.toRows)
private def box18909_5_gram16_run0 : Option (Grid 12) := box18909_5_gram16_run0Rows.map Grid.ofRows
private theorem box18909_5_gram16_run0_eq : (box18909_5_gram15_left.bind (run row18909Orientation.signs 32 0xa198a8b68695a195986565328541321086ba85a9a8b65496219692a5869598536532a891a691a971a2518541213032105496219692a5a195619561946453814354914391a291a97192519831)) = box18909_5_gram16_run0 := by decide +kernel

private def box18909_5_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram16_run0.bind (run row18909Orientation.signs 6 0xa198a8b68695a19598656532))).map Grid.toRows)
private def box18909_5_gram16_run32 : Option (Grid 12) := box18909_5_gram16_run32Rows.map Grid.ofRows
private theorem box18909_5_gram16_run32_eq : (box18909_5_gram16_run0.bind (run row18909Orientation.signs 6 0xa198a8b68695a19598656532)) = box18909_5_gram16_run32 := by decide +kernel

private theorem box18909_5_gram16_run : box18909_5_gram15_left.bind (run row18909Orientation.signs 38 0xa198a8b68695a195986565328541321086ba85a9a8b65496219692a5869598536532a891a691a971a2518541213032105496219692a5a195619561946453814354914391a291a97192519831) = box18909_5_gram16_run32 :=
  run_from_eq row18909Orientation.signs 32 6 0xa198a8b68695a195986565328541321086ba85a9a8b65496219692a5869598536532a891a691a971a2518541213032105496219692a5a195619561946453814354914391a291a97192519831 box18909_5_gram16_run0_eq (box18909_5_gram16_run32_eq)

def box18909_5_gram16 : Tree 12 := .close 38 0xa198a8b68695a195986565328541321086ba85a9a8b65496219692a5869598536532a891a691a971a2518541213032105496219692a5a195619561946453814354914391a291a97192519831
private theorem box18909_5_gram16_checked : box18909_5_gram16.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram16_run (by decide +kernel)

private def box18909_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram15_right.bind (run row18909Orientation.signs 4 0x9165619464535491))).map Grid.toRows)
private def box18909_5_gram17_run0 : Option (Grid 12) := box18909_5_gram17_run0Rows.map Grid.ofRows
private theorem box18909_5_gram17_run0_eq : (box18909_5_gram15_right.bind (run row18909Orientation.signs 4 0x9165619464535491)) = box18909_5_gram17_run0 := by decide +kernel

private theorem box18909_5_gram17_run : box18909_5_gram15_right.bind (run row18909Orientation.signs 4 0x9165619464535491) = box18909_5_gram17_run0 :=
  box18909_5_gram17_run0_eq

def box18909_5_gram17 : Tree 12 := .close 4 0x9165619464535491
private theorem box18909_5_gram17_checked : box18909_5_gram17.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram17_run (by decide +kernel)

def box18909_5_gram15 : Tree 12 := .split 30 0xa195a971a195a971a195a971a1958653a971a19585949853a9715496a1956453a9716395a1956532a9716395a19561526532a9716390a17575939051 1 9 (41295125763661) box18909_5_gram16 box18909_5_gram17
private theorem box18909_5_gram15_checked : box18909_5_gram15.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram15_run box18909_5_gram15_left_eq box18909_5_gram15_right_eq box18909_5_gram16_checked box18909_5_gram17_checked

def box18909_5_gram13 : Tree 12 := .split 2 0x85418193 5 9 (32776908650503) box18909_5_gram14 box18909_5_gram15
private theorem box18909_5_gram13_checked : box18909_5_gram13.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram13_run box18909_5_gram13_left_eq box18909_5_gram13_right_eq box18909_5_gram14_checked box18909_5_gram15_checked

def box18909_5_gram9 : Tree 12 := .split 4 0x6194759154914391 3 9 (-137299043415711) box18909_5_gram10 box18909_5_gram13
private theorem box18909_5_gram9_checked : box18909_5_gram9.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram9_run box18909_5_gram9_left_eq box18909_5_gram9_right_eq box18909_5_gram10_checked box18909_5_gram13_checked

private def box18909_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram8_right.bind (run row18909Orientation.signs 20 0x63545463645365436392653254915391439193516390321092539153215390535391935190519531))).map Grid.toRows)
private def box18909_5_gram18_run0 : Option (Grid 12) := box18909_5_gram18_run0Rows.map Grid.ofRows
private theorem box18909_5_gram18_run0_eq : (box18909_5_gram8_right.bind (run row18909Orientation.signs 20 0x63545463645365436392653254915391439193516390321092539153215390535391935190519531)) = box18909_5_gram18_run0 := by decide +kernel

private theorem box18909_5_gram18_run : box18909_5_gram8_right.bind (run row18909Orientation.signs 20 0x63545463645365436392653254915391439193516390321092539153215390535391935190519531) = box18909_5_gram18_run0 :=
  box18909_5_gram18_run0_eq

def box18909_5_gram18 : Tree 12 := .close 20 0x63545463645365436392653254915391439193516390321092539153215390535391935190519531
private theorem box18909_5_gram18_checked : box18909_5_gram18.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram18_run (by decide +kernel)

def box18909_5_gram8 : Tree 12 := .split 1 0x9153 1 9 (63606697289637) box18909_5_gram9 box18909_5_gram18
private theorem box18909_5_gram8_checked : box18909_5_gram8.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram8_run box18909_5_gram8_left_eq box18909_5_gram8_right_eq box18909_5_gram9_checked box18909_5_gram18_checked

def box18909_5_gram2 : Tree 12 := .split 2 0x63979531 5 9 (10007980706967) box18909_5_gram3 box18909_5_gram8
theorem box18909_5_gram2_checked : box18909_5_gram2.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram2_run box18909_5_gram2_left_eq box18909_5_gram2_right_eq box18909_5_gram3_checked box18909_5_gram8_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
