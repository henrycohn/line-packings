module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21897 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21897_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21897Pattern row21897Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box21897_9_start : Option (Grid 12) := box21897_9_startRows.map Grid.ofRows
private theorem box21897_9_start_eq : (some (angleStart row21897Pattern row21897Cuts (207112806300908, 207482242207841))) = box21897_9_start := by decide +kernel

private def box21897_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_9_start.bind (run row21897Orientation.signs 11 0x73855371738553715021213032107385735121303210))).map Grid.toRows)
private def box21897_9_gram0_run0 : Option (Grid 12) := box21897_9_gram0_run0Rows.map Grid.ofRows
private theorem box21897_9_gram0_run0_eq : (box21897_9_start.bind (run row21897Orientation.signs 11 0x73855371738553715021213032107385735121303210)) = box21897_9_gram0_run0 := by decide +kernel

private theorem box21897_9_gram0_run : box21897_9_start.bind (run row21897Orientation.signs 11 0x73855371738553715021213032107385735121303210) = box21897_9_gram0_run0 :=
  box21897_9_gram0_run0_eq

private def box21897_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_9_gram0_run0 0 0 1 10 (129475738619135) false).map Grid.toRows)
private def box21897_9_gram0_left : Option (Grid 12) := box21897_9_gram0_leftRows.map Grid.ofRows
private theorem box21897_9_gram0_left_eq : splitChild? row21897Orientation.signs box21897_9_gram0_run0 0 0 1 10 (129475738619135) false = box21897_9_gram0_left := by decide +kernel

private def box21897_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_9_gram0_run0 0 0 1 10 (129475738619135) true).map Grid.toRows)
private def box21897_9_gram0_right : Option (Grid 12) := box21897_9_gram0_rightRows.map Grid.ofRows
private theorem box21897_9_gram0_right_eq : splitChild? row21897Orientation.signs box21897_9_gram0_run0 0 0 1 10 (129475738619135) true = box21897_9_gram0_right := by decide +kernel

private def box21897_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_9_gram0_left.bind (run row21897Orientation.signs 25 0x6372803270323210502121303210b2a1a0512130321021303210213032108253a152827176212130321061a521a561a4a751))).map Grid.toRows)
private def box21897_9_gram1_run0 : Option (Grid 12) := box21897_9_gram1_run0Rows.map Grid.ofRows
private theorem box21897_9_gram1_run0_eq : (box21897_9_gram0_left.bind (run row21897Orientation.signs 25 0x6372803270323210502121303210b2a1a0512130321021303210213032108253a152827176212130321061a521a561a4a751)) = box21897_9_gram1_run0 := by decide +kernel

private theorem box21897_9_gram1_run : box21897_9_gram0_left.bind (run row21897Orientation.signs 25 0x6372803270323210502121303210b2a1a0512130321021303210213032108253a152827176212130321061a521a561a4a751) = box21897_9_gram1_run0 :=
  box21897_9_gram1_run0_eq

private def box21897_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_9_gram1_run0 0 0 3 10 (-93700854815058) false).map Grid.toRows)
private def box21897_9_gram1_left : Option (Grid 12) := box21897_9_gram1_leftRows.map Grid.ofRows
private theorem box21897_9_gram1_left_eq : splitChild? row21897Orientation.signs box21897_9_gram1_run0 0 0 3 10 (-93700854815058) false = box21897_9_gram1_left := by decide +kernel

private def box21897_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_9_gram1_run0 0 0 3 10 (-93700854815058) true).map Grid.toRows)
private def box21897_9_gram1_right : Option (Grid 12) := box21897_9_gram1_rightRows.map Grid.ofRows
private theorem box21897_9_gram1_right_eq : splitChild? row21897Orientation.signs box21897_9_gram1_run0 0 0 3 10 (-93700854815058) true = box21897_9_gram1_right := by decide +kernel

private def box21897_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_9_gram1_left.bind (run row21897Orientation.signs 32 0x73a86072a73273a870a4a73273a8a73273a8a73273a87642a73240b1a94073a8b1a5a352a152b052a73240b1a021946073a8b2a5b1a5a083a253425343a2a352a152b052a73254a1b2a5a253a352))).map Grid.toRows)
private def box21897_9_gram2_run0 : Option (Grid 12) := box21897_9_gram2_run0Rows.map Grid.ofRows
private theorem box21897_9_gram2_run0_eq : (box21897_9_gram1_left.bind (run row21897Orientation.signs 32 0x73a86072a73273a870a4a73273a8a73273a8a73273a87642a73240b1a94073a8b1a5a352a152b052a73240b1a021946073a8b2a5b1a5a083a253425343a2a352a152b052a73254a1b2a5a253a352)) = box21897_9_gram2_run0 := by decide +kernel

private def box21897_9_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_9_gram2_run0.bind (run row21897Orientation.signs 7 0x73a86072a73273a870a4a73273a8))).map Grid.toRows)
private def box21897_9_gram2_run32 : Option (Grid 12) := box21897_9_gram2_run32Rows.map Grid.ofRows
private theorem box21897_9_gram2_run32_eq : (box21897_9_gram2_run0.bind (run row21897Orientation.signs 7 0x73a86072a73273a870a4a73273a8)) = box21897_9_gram2_run32 := by decide +kernel

private theorem box21897_9_gram2_run : box21897_9_gram1_left.bind (run row21897Orientation.signs 39 0x73a86072a73273a870a4a73273a8a73273a8a73273a87642a73240b1a94073a8b1a5a352a152b052a73240b1a021946073a8b2a5b1a5a083a253425343a2a352a152b052a73254a1b2a5a253a352) = box21897_9_gram2_run32 :=
  run_from_eq row21897Orientation.signs 32 7 0x73a86072a73273a870a4a73273a8a73273a8a73273a87642a73240b1a94073a8b1a5a352a152b052a73240b1a021946073a8b2a5b1a5a083a253425343a2a352a152b052a73254a1b2a5a253a352 box21897_9_gram2_run0_eq (box21897_9_gram2_run32_eq)

private def box21897_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_9_gram2_run32 0 0 1 10 (97059121264609) false).map Grid.toRows)
private def box21897_9_gram2_left : Option (Grid 12) := box21897_9_gram2_leftRows.map Grid.ofRows
private theorem box21897_9_gram2_left_eq : splitChild? row21897Orientation.signs box21897_9_gram2_run32 0 0 1 10 (97059121264609) false = box21897_9_gram2_left := by decide +kernel

private def box21897_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_9_gram2_run32 0 0 1 10 (97059121264609) true).map Grid.toRows)
private def box21897_9_gram2_right : Option (Grid 12) := box21897_9_gram2_rightRows.map Grid.ofRows
private theorem box21897_9_gram2_right_eq : splitChild? row21897Orientation.signs box21897_9_gram2_run32 0 0 1 10 (97059121264609) true = box21897_9_gram2_right := by decide +kernel

private def box21897_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_9_gram2_left.bind (run row21897Orientation.signs 2 0x765454a1))).map Grid.toRows)
private def box21897_9_gram3_run0 : Option (Grid 12) := box21897_9_gram3_run0Rows.map Grid.ofRows
private theorem box21897_9_gram3_run0_eq : (box21897_9_gram2_left.bind (run row21897Orientation.signs 2 0x765454a1)) = box21897_9_gram3_run0 := by decide +kernel

private theorem box21897_9_gram3_run : box21897_9_gram2_left.bind (run row21897Orientation.signs 2 0x765454a1) = box21897_9_gram3_run0 :=
  box21897_9_gram3_run0_eq

def box21897_9_gram3 : Tree 12 := .close 2 0x765454a1
private theorem box21897_9_gram3_checked : box21897_9_gram3.checkToFrom row21897Orientation.signs (fun _ => false) box21897_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box21897_9_gram3_run (by decide +kernel)

private def box21897_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_9_gram2_right.bind (run row21897Orientation.signs 32 0xa9b5a963956363726532537195ba63b973a8a9b5a674716495636372b352a7327632b6a1a96095ba63b973a8b2a5b1a561a4a674765465a3a2536372b352a732b6a154a1b2a1a051a321a960))).map Grid.toRows)
private def box21897_9_gram4_run0 : Option (Grid 12) := box21897_9_gram4_run0Rows.map Grid.ofRows
private theorem box21897_9_gram4_run0_eq : (box21897_9_gram2_right.bind (run row21897Orientation.signs 32 0xa9b5a963956363726532537195ba63b973a8a9b5a674716495636372b352a7327632b6a1a96095ba63b973a8b2a5b1a561a4a674765465a3a2536372b352a732b6a154a1b2a1a051a321a960)) = box21897_9_gram4_run0 := by decide +kernel

private def box21897_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_9_gram4_run0.bind (run row21897Orientation.signs 6 0xa9b5a9639563637265325371))).map Grid.toRows)
private def box21897_9_gram4_run32 : Option (Grid 12) := box21897_9_gram4_run32Rows.map Grid.ofRows
private theorem box21897_9_gram4_run32_eq : (box21897_9_gram4_run0.bind (run row21897Orientation.signs 6 0xa9b5a9639563637265325371)) = box21897_9_gram4_run32 := by decide +kernel

private theorem box21897_9_gram4_run : box21897_9_gram2_right.bind (run row21897Orientation.signs 38 0xa9b5a963956363726532537195ba63b973a8a9b5a674716495636372b352a7327632b6a1a96095ba63b973a8b2a5b1a561a4a674765465a3a2536372b352a732b6a154a1b2a1a051a321a960) = box21897_9_gram4_run32 :=
  run_from_eq row21897Orientation.signs 32 6 0xa9b5a963956363726532537195ba63b973a8a9b5a674716495636372b352a7327632b6a1a96095ba63b973a8b2a5b1a561a4a674765465a3a2536372b352a732b6a154a1b2a1a051a321a960 box21897_9_gram4_run0_eq (box21897_9_gram4_run32_eq)

def box21897_9_gram4 : Tree 12 := .close 38 0xa9b5a963956363726532537195ba63b973a8a9b5a674716495636372b352a7327632b6a1a96095ba63b973a8b2a5b1a561a4a674765465a3a2536372b352a732b6a154a1b2a1a051a321a960
private theorem box21897_9_gram4_checked : box21897_9_gram4.checkToFrom row21897Orientation.signs (fun _ => false) box21897_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box21897_9_gram4_run (by decide +kernel)

def box21897_9_gram2 : Tree 12 := .split 39 0x73a86072a73273a870a4a73273a8a73273a8a73273a87642a73240b1a94073a8b1a5a352a152b052a73240b1a021946073a8b2a5b1a5a083a253425343a2a352a152b052a73254a1b2a5a253a352 1 10 (97059121264609) box21897_9_gram3 box21897_9_gram4
private theorem box21897_9_gram2_checked : box21897_9_gram2.checkToFrom row21897Orientation.signs (fun _ => false) box21897_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box21897_9_gram2_run box21897_9_gram2_left_eq box21897_9_gram2_right_eq box21897_9_gram3_checked box21897_9_gram4_checked

private def box21897_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_9_gram1_right.bind (run row21897Orientation.signs 13 0x6072a96061a470a4a674a73276a1a051a321a021b1a5a732a132))).map Grid.toRows)
private def box21897_9_gram5_run0 : Option (Grid 12) := box21897_9_gram5_run0Rows.map Grid.ofRows
private theorem box21897_9_gram5_run0_eq : (box21897_9_gram1_right.bind (run row21897Orientation.signs 13 0x6072a96061a470a4a674a73276a1a051a321a021b1a5a732a132)) = box21897_9_gram5_run0 := by decide +kernel

private theorem box21897_9_gram5_run : box21897_9_gram1_right.bind (run row21897Orientation.signs 13 0x6072a96061a470a4a674a73276a1a051a321a021b1a5a732a132) = box21897_9_gram5_run0 :=
  box21897_9_gram5_run0_eq

private def box21897_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_9_gram5_run0 0 0 1 10 (101532212089952) false).map Grid.toRows)
private def box21897_9_gram5_left : Option (Grid 12) := box21897_9_gram5_leftRows.map Grid.ofRows
private theorem box21897_9_gram5_left_eq : splitChild? row21897Orientation.signs box21897_9_gram5_run0 0 0 1 10 (101532212089952) false = box21897_9_gram5_left := by decide +kernel

private def box21897_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_9_gram5_run0 0 0 1 10 (101532212089952) true).map Grid.toRows)
private def box21897_9_gram5_right : Option (Grid 12) := box21897_9_gram5_rightRows.map Grid.ofRows
private theorem box21897_9_gram5_right_eq : splitChild? row21897Orientation.signs box21897_9_gram5_run0 0 0 1 10 (101532212089952) true = box21897_9_gram5_right := by decide +kernel

private def box21897_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_9_gram5_left.bind (run row21897Orientation.signs 2 0xa152a231))).map Grid.toRows)
private def box21897_9_gram6_run0 : Option (Grid 12) := box21897_9_gram6_run0Rows.map Grid.ofRows
private theorem box21897_9_gram6_run0_eq : (box21897_9_gram5_left.bind (run row21897Orientation.signs 2 0xa152a231)) = box21897_9_gram6_run0 := by decide +kernel

private theorem box21897_9_gram6_run : box21897_9_gram5_left.bind (run row21897Orientation.signs 2 0xa152a231) = box21897_9_gram6_run0 :=
  box21897_9_gram6_run0_eq

def box21897_9_gram6 : Tree 12 := .close 2 0xa152a231
private theorem box21897_9_gram6_checked : box21897_9_gram6.checkToFrom row21897Orientation.signs (fun _ => false) box21897_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box21897_9_gram6_run (by decide +kernel)

private def box21897_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_9_gram5_right.bind (run row21897Orientation.signs 32 0xa396a9b5a674956365325371a75195ba63b9a9b571649563b35276326532b6a15371b2516541a96095ba63b9b1a571a461a4a6747654b352a732b6a154a1b2a1a051a321))).map Grid.toRows)
private def box21897_9_gram7_run0 : Option (Grid 12) := box21897_9_gram7_run0Rows.map Grid.ofRows
private theorem box21897_9_gram7_run0_eq : (box21897_9_gram5_right.bind (run row21897Orientation.signs 32 0xa396a9b5a674956365325371a75195ba63b9a9b571649563b35276326532b6a15371b2516541a96095ba63b9b1a571a461a4a6747654b352a732b6a154a1b2a1a051a321)) = box21897_9_gram7_run0 := by decide +kernel

private def box21897_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_9_gram7_run0.bind (run row21897Orientation.signs 2 0xa396a9b5))).map Grid.toRows)
private def box21897_9_gram7_run32 : Option (Grid 12) := box21897_9_gram7_run32Rows.map Grid.ofRows
private theorem box21897_9_gram7_run32_eq : (box21897_9_gram7_run0.bind (run row21897Orientation.signs 2 0xa396a9b5)) = box21897_9_gram7_run32 := by decide +kernel

private theorem box21897_9_gram7_run : box21897_9_gram5_right.bind (run row21897Orientation.signs 34 0xa396a9b5a674956365325371a75195ba63b9a9b571649563b35276326532b6a15371b2516541a96095ba63b9b1a571a461a4a6747654b352a732b6a154a1b2a1a051a321) = box21897_9_gram7_run32 :=
  run_from_eq row21897Orientation.signs 32 2 0xa396a9b5a674956365325371a75195ba63b9a9b571649563b35276326532b6a15371b2516541a96095ba63b9b1a571a461a4a6747654b352a732b6a154a1b2a1a051a321 box21897_9_gram7_run0_eq (box21897_9_gram7_run32_eq)

def box21897_9_gram7 : Tree 12 := .close 34 0xa396a9b5a674956365325371a75195ba63b9a9b571649563b35276326532b6a15371b2516541a96095ba63b9b1a571a461a4a6747654b352a732b6a154a1b2a1a051a321
private theorem box21897_9_gram7_checked : box21897_9_gram7.checkToFrom row21897Orientation.signs (fun _ => false) box21897_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box21897_9_gram7_run (by decide +kernel)

def box21897_9_gram5 : Tree 12 := .split 13 0x6072a96061a470a4a674a73276a1a051a321a021b1a5a732a132 1 10 (101532212089952) box21897_9_gram6 box21897_9_gram7
private theorem box21897_9_gram5_checked : box21897_9_gram5.checkToFrom row21897Orientation.signs (fun _ => false) box21897_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box21897_9_gram5_run box21897_9_gram5_left_eq box21897_9_gram5_right_eq box21897_9_gram6_checked box21897_9_gram7_checked

def box21897_9_gram1 : Tree 12 := .split 25 0x6372803270323210502121303210b2a1a0512130321021303210213032108253a152827176212130321061a521a561a4a751 3 10 (-93700854815058) box21897_9_gram2 box21897_9_gram5
private theorem box21897_9_gram1_checked : box21897_9_gram1.checkToFrom row21897Orientation.signs (fun _ => false) box21897_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box21897_9_gram1_run box21897_9_gram1_left_eq box21897_9_gram1_right_eq box21897_9_gram2_checked box21897_9_gram5_checked

private def box21897_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_9_gram0_right.bind (run row21897Orientation.signs 12 0x32102153213032102153213032102153213032102153a781))).map Grid.toRows)
private def box21897_9_gram8_run0 : Option (Grid 12) := box21897_9_gram8_run0Rows.map Grid.ofRows
private theorem box21897_9_gram8_run0_eq : (box21897_9_gram0_right.bind (run row21897Orientation.signs 12 0x32102153213032102153213032102153213032102153a781)) = box21897_9_gram8_run0 := by decide +kernel

private theorem box21897_9_gram8_run : box21897_9_gram0_right.bind (run row21897Orientation.signs 12 0x32102153213032102153213032102153213032102153a781) = box21897_9_gram8_run0 :=
  box21897_9_gram8_run0_eq

private def box21897_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_9_gram8_run0 0 0 3 10 (-66581604258615) false).map Grid.toRows)
private def box21897_9_gram8_left : Option (Grid 12) := box21897_9_gram8_leftRows.map Grid.ofRows
private theorem box21897_9_gram8_left_eq : splitChild? row21897Orientation.signs box21897_9_gram8_run0 0 0 3 10 (-66581604258615) false = box21897_9_gram8_left := by decide +kernel

private def box21897_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_9_gram8_run0 0 0 3 10 (-66581604258615) true).map Grid.toRows)
private def box21897_9_gram8_right : Option (Grid 12) := box21897_9_gram8_rightRows.map Grid.ofRows
private theorem box21897_9_gram8_right_eq : splitChild? row21897Orientation.signs box21897_9_gram8_run0 0 0 3 10 (-66581604258615) true = box21897_9_gram8_right := by decide +kernel

private def box21897_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_9_gram8_left.bind (run row21897Orientation.signs 24 0x21534051503121303210738571a4a153215354b154a15371b1a5738571a4a1535371a751a351738571a4a1535371a351))).map Grid.toRows)
private def box21897_9_gram9_run0 : Option (Grid 12) := box21897_9_gram9_run0Rows.map Grid.ofRows
private theorem box21897_9_gram9_run0_eq : (box21897_9_gram8_left.bind (run row21897Orientation.signs 24 0x21534051503121303210738571a4a153215354b154a15371b1a5738571a4a1535371a751a351738571a4a1535371a351)) = box21897_9_gram9_run0 := by decide +kernel

private theorem box21897_9_gram9_run : box21897_9_gram8_left.bind (run row21897Orientation.signs 24 0x21534051503121303210738571a4a153215354b154a15371b1a5738571a4a1535371a751a351738571a4a1535371a351) = box21897_9_gram9_run0 :=
  box21897_9_gram9_run0_eq

private def box21897_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_9_gram9_run0 0 0 1 10 (153943339711172) false).map Grid.toRows)
private def box21897_9_gram9_left : Option (Grid 12) := box21897_9_gram9_leftRows.map Grid.ofRows
private theorem box21897_9_gram9_left_eq : splitChild? row21897Orientation.signs box21897_9_gram9_run0 0 0 1 10 (153943339711172) false = box21897_9_gram9_left := by decide +kernel

private def box21897_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_9_gram9_run0 0 0 1 10 (153943339711172) true).map Grid.toRows)
private def box21897_9_gram9_right : Option (Grid 12) := box21897_9_gram9_rightRows.map Grid.ofRows
private theorem box21897_9_gram9_right_eq : splitChild? row21897Orientation.signs box21897_9_gram9_run0 0 0 1 10 (153943339711172) true = box21897_9_gram9_right := by decide +kernel

private def box21897_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_9_gram9_left.bind (run row21897Orientation.signs 32 0xb06550b4b094b6936593b4936573756340639453904360727362b05276326532405153416531543194a0946043606340b21095ba63b943b9b396a9b570a4b0949543904360727642a0b170514051503194b042a0b69094604360a940b64095ba63b9a9b5b094954363726072b052764275325371b251a05170514051b341503142a0a9609460b6402130321095bab4a5738570a4a6746072b0527642753254b153714351b251b0517051405142a0a96021303210b1a521a571a470a4753254a143a1a751a05121303210))).map Grid.toRows)
private def box21897_9_gram10_run0 : Option (Grid 12) := box21897_9_gram10_run0Rows.map Grid.ofRows
private theorem box21897_9_gram10_run0_eq : (box21897_9_gram9_left.bind (run row21897Orientation.signs 32 0xb06550b4b094b6936593b4936573756340639453904360727362b05276326532405153416531543194a0946043606340b21095ba63b943b9b396a9b570a4b0949543904360727642a0b170514051503194b042a0b69094604360a940b64095ba63b9a9b5b094954363726072b052764275325371b251a05170514051b341503142a0a9609460b6402130321095bab4a5738570a4a6746072b0527642753254b153714351b251b0517051405142a0a96021303210b1a521a571a470a4753254a143a1a751a05121303210)) = box21897_9_gram10_run0 := by decide +kernel

private def box21897_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_9_gram10_run0.bind (run row21897Orientation.signs 32 0xb06550b4b094b6936593b4936573756340639453904360727362b05276326532405153416531543194a0946043606340b21095ba63b943b9b396a9b570a4b0949543904360727642a0b170514051503194b042a0b69094604360a940b64095ba63b9a9b5b094954363726072b052764275325371b251a05170514051b341503142a0a9609460b6402130))).map Grid.toRows)
private def box21897_9_gram10_run32 : Option (Grid 12) := box21897_9_gram10_run32Rows.map Grid.ofRows
private theorem box21897_9_gram10_run32_eq : (box21897_9_gram10_run0.bind (run row21897Orientation.signs 32 0xb06550b4b094b6936593b4936573756340639453904360727362b05276326532405153416531543194a0946043606340b21095ba63b943b9b396a9b570a4b0949543904360727642a0b170514051503194b042a0b69094604360a940b64095ba63b9a9b5b094954363726072b052764275325371b251a05170514051b341503142a0a9609460b6402130)) = box21897_9_gram10_run32 := by decide +kernel

private def box21897_9_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_9_gram10_run32.bind (run row21897Orientation.signs 32 0xb06550b4b094b6936593b4936573756340639453904360727362b05276326532405153416531543194a0946043606340b21095ba63b943b9b396a9b570a4b0949543904360727642a0b1))).map Grid.toRows)
private def box21897_9_gram10_run64 : Option (Grid 12) := box21897_9_gram10_run64Rows.map Grid.ofRows
private theorem box21897_9_gram10_run64_eq : (box21897_9_gram10_run32.bind (run row21897Orientation.signs 32 0xb06550b4b094b6936593b4936573756340639453904360727362b05276326532405153416531543194a0946043606340b21095ba63b943b9b396a9b570a4b0949543904360727642a0b1)) = box21897_9_gram10_run64 := by decide +kernel

private def box21897_9_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_9_gram10_run64.bind (run row21897Orientation.signs 5 0xb06550b4b094b6936593))).map Grid.toRows)
private def box21897_9_gram10_run96 : Option (Grid 12) := box21897_9_gram10_run96Rows.map Grid.ofRows
private theorem box21897_9_gram10_run96_eq : (box21897_9_gram10_run64.bind (run row21897Orientation.signs 5 0xb06550b4b094b6936593)) = box21897_9_gram10_run96 := by decide +kernel

private theorem box21897_9_gram10_run : box21897_9_gram9_left.bind (run row21897Orientation.signs 101 0xb06550b4b094b6936593b4936573756340639453904360727362b05276326532405153416531543194a0946043606340b21095ba63b943b9b396a9b570a4b0949543904360727642a0b170514051503194b042a0b69094604360a940b64095ba63b9a9b5b094954363726072b052764275325371b251a05170514051b341503142a0a9609460b6402130321095bab4a5738570a4a6746072b0527642753254b153714351b251b0517051405142a0a96021303210b1a521a571a470a4753254a143a1a751a05121303210) = box21897_9_gram10_run96 :=
  run_from_eq row21897Orientation.signs 32 69 0xb06550b4b094b6936593b4936573756340639453904360727362b05276326532405153416531543194a0946043606340b21095ba63b943b9b396a9b570a4b0949543904360727642a0b170514051503194b042a0b69094604360a940b64095ba63b9a9b5b094954363726072b052764275325371b251a05170514051b341503142a0a9609460b6402130321095bab4a5738570a4a6746072b0527642753254b153714351b251b0517051405142a0a96021303210b1a521a571a470a4753254a143a1a751a05121303210 box21897_9_gram10_run0_eq (run_from_eq row21897Orientation.signs 32 37 0xb06550b4b094b6936593b4936573756340639453904360727362b05276326532405153416531543194a0946043606340b21095ba63b943b9b396a9b570a4b0949543904360727642a0b170514051503194b042a0b69094604360a940b64095ba63b9a9b5b094954363726072b052764275325371b251a05170514051b341503142a0a9609460b6402130 box21897_9_gram10_run32_eq (run_from_eq row21897Orientation.signs 32 5 0xb06550b4b094b6936593b4936573756340639453904360727362b05276326532405153416531543194a0946043606340b21095ba63b943b9b396a9b570a4b0949543904360727642a0b1 box21897_9_gram10_run64_eq (box21897_9_gram10_run96_eq)))

def box21897_9_gram10 : Tree 12 := .close 101 0xb06550b4b094b6936593b4936573756340639453904360727362b05276326532405153416531543194a0946043606340b21095ba63b943b9b396a9b570a4b0949543904360727642a0b170514051503194b042a0b69094604360a940b64095ba63b9a9b5b094954363726072b052764275325371b251a05170514051b341503142a0a9609460b6402130321095bab4a5738570a4a6746072b0527642753254b153714351b251b0517051405142a0a96021303210b1a521a571a470a4753254a143a1a751a05121303210
private theorem box21897_9_gram10_checked : box21897_9_gram10.checkToFrom row21897Orientation.signs (fun _ => false) box21897_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box21897_9_gram10_run (by decide +kernel)

private def box21897_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_9_gram9_right.bind (run row21897Orientation.signs 1 0xa031))).map Grid.toRows)
private def box21897_9_gram11_run0 : Option (Grid 12) := box21897_9_gram11_run0Rows.map Grid.ofRows
private theorem box21897_9_gram11_run0_eq : (box21897_9_gram9_right.bind (run row21897Orientation.signs 1 0xa031)) = box21897_9_gram11_run0 := by decide +kernel

private theorem box21897_9_gram11_run : box21897_9_gram9_right.bind (run row21897Orientation.signs 1 0xa031) = box21897_9_gram11_run0 :=
  box21897_9_gram11_run0_eq

def box21897_9_gram11 : Tree 12 := .close 1 0xa031
private theorem box21897_9_gram11_checked : box21897_9_gram11.checkToFrom row21897Orientation.signs (fun _ => false) box21897_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box21897_9_gram11_run (by decide +kernel)

def box21897_9_gram9 : Tree 12 := .split 24 0x21534051503121303210738571a4a153215354b154a15371b1a5738571a4a1535371a751a351738571a4a1535371a351 1 10 (153943339711172) box21897_9_gram10 box21897_9_gram11
private theorem box21897_9_gram9_checked : box21897_9_gram9.checkToFrom row21897Orientation.signs (fun _ => false) box21897_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box21897_9_gram9_run box21897_9_gram9_left_eq box21897_9_gram9_right_eq box21897_9_gram10_checked box21897_9_gram11_checked

private def box21897_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_9_gram8_right.bind (run row21897Orientation.signs 2 0xb031b3a5))).map Grid.toRows)
private def box21897_9_gram12_run0 : Option (Grid 12) := box21897_9_gram12_run0Rows.map Grid.ofRows
private theorem box21897_9_gram12_run0_eq : (box21897_9_gram8_right.bind (run row21897Orientation.signs 2 0xb031b3a5)) = box21897_9_gram12_run0 := by decide +kernel

private theorem box21897_9_gram12_run : box21897_9_gram8_right.bind (run row21897Orientation.signs 2 0xb031b3a5) = box21897_9_gram12_run0 :=
  box21897_9_gram12_run0_eq

private def box21897_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_9_gram12_run0 0 0 1 10 (167951523250564) false).map Grid.toRows)
private def box21897_9_gram12_left : Option (Grid 12) := box21897_9_gram12_leftRows.map Grid.ofRows
private theorem box21897_9_gram12_left_eq : splitChild? row21897Orientation.signs box21897_9_gram12_run0 0 0 1 10 (167951523250564) false = box21897_9_gram12_left := by decide +kernel

private def box21897_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_9_gram12_run0 0 0 1 10 (167951523250564) true).map Grid.toRows)
private def box21897_9_gram12_right : Option (Grid 12) := box21897_9_gram12_rightRows.map Grid.ofRows
private theorem box21897_9_gram12_right_eq : splitChild? row21897Orientation.signs box21897_9_gram12_run0 0 0 1 10 (167951523250564) true = box21897_9_gram12_right := by decide +kernel

private def box21897_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_9_gram12_left.bind (run row21897Orientation.signs 32 0xa3b9b3a570a4a063a3b963b9b3a5a960b640a3b9b3a56072b0527532b2517051a96021303210a3b9637260725031a960a674765321536072753265325371b051705150312130321063b9b3a5738570a476a365a321536372b6402130321063b921536072b05275325371b251b051a05170515031b6402130321070a476a363b9b3a5738521536372b052764275325371b251b051503142a0b6402130321073852153b0525371b251b051a05140515031738554b15371a751b1a571a454a1))).map Grid.toRows)
private def box21897_9_gram13_run0 : Option (Grid 12) := box21897_9_gram13_run0Rows.map Grid.ofRows
private theorem box21897_9_gram13_run0_eq : (box21897_9_gram12_left.bind (run row21897Orientation.signs 32 0xa3b9b3a570a4a063a3b963b9b3a5a960b640a3b9b3a56072b0527532b2517051a96021303210a3b9637260725031a960a674765321536072753265325371b051705150312130321063b9b3a5738570a476a365a321536372b6402130321063b921536072b05275325371b251b051a05170515031b6402130321070a476a363b9b3a5738521536372b052764275325371b251b051503142a0b6402130321073852153b0525371b251b051a05140515031738554b15371a751b1a571a454a1)) = box21897_9_gram13_run0 := by decide +kernel

private def box21897_9_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_9_gram13_run0.bind (run row21897Orientation.signs 32 0xa3b9b3a570a4a063a3b963b9b3a5a960b640a3b9b3a56072b0527532b2517051a96021303210a3b9637260725031a960a674765321536072753265325371b051705150312130321063b9b3a5738570a476a365a321536372b6402130321063b921536072b05275325371b251b051a05170515031b6402130321070a476a3))).map Grid.toRows)
private def box21897_9_gram13_run32 : Option (Grid 12) := box21897_9_gram13_run32Rows.map Grid.ofRows
private theorem box21897_9_gram13_run32_eq : (box21897_9_gram13_run0.bind (run row21897Orientation.signs 32 0xa3b9b3a570a4a063a3b963b9b3a5a960b640a3b9b3a56072b0527532b2517051a96021303210a3b9637260725031a960a674765321536072753265325371b051705150312130321063b9b3a5738570a476a365a321536372b6402130321063b921536072b05275325371b251b051a05170515031b6402130321070a476a3)) = box21897_9_gram13_run32 := by decide +kernel

private def box21897_9_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_9_gram13_run32.bind (run row21897Orientation.signs 31 0xa3b9b3a570a4a063a3b963b9b3a5a960b640a3b9b3a56072b0527532b2517051a96021303210a3b9637260725031a960a674765321536072753265325371))).map Grid.toRows)
private def box21897_9_gram13_run64 : Option (Grid 12) := box21897_9_gram13_run64Rows.map Grid.ofRows
private theorem box21897_9_gram13_run64_eq : (box21897_9_gram13_run32.bind (run row21897Orientation.signs 31 0xa3b9b3a570a4a063a3b963b9b3a5a960b640a3b9b3a56072b0527532b2517051a96021303210a3b9637260725031a960a674765321536072753265325371)) = box21897_9_gram13_run64 := by decide +kernel

private theorem box21897_9_gram13_run : box21897_9_gram12_left.bind (run row21897Orientation.signs 95 0xa3b9b3a570a4a063a3b963b9b3a5a960b640a3b9b3a56072b0527532b2517051a96021303210a3b9637260725031a960a674765321536072753265325371b051705150312130321063b9b3a5738570a476a365a321536372b6402130321063b921536072b05275325371b251b051a05170515031b6402130321070a476a363b9b3a5738521536372b052764275325371b251b051503142a0b6402130321073852153b0525371b251b051a05140515031738554b15371a751b1a571a454a1) = box21897_9_gram13_run64 :=
  run_from_eq row21897Orientation.signs 32 63 0xa3b9b3a570a4a063a3b963b9b3a5a960b640a3b9b3a56072b0527532b2517051a96021303210a3b9637260725031a960a674765321536072753265325371b051705150312130321063b9b3a5738570a476a365a321536372b6402130321063b921536072b05275325371b251b051a05170515031b6402130321070a476a363b9b3a5738521536372b052764275325371b251b051503142a0b6402130321073852153b0525371b251b051a05140515031738554b15371a751b1a571a454a1 box21897_9_gram13_run0_eq (run_from_eq row21897Orientation.signs 32 31 0xa3b9b3a570a4a063a3b963b9b3a5a960b640a3b9b3a56072b0527532b2517051a96021303210a3b9637260725031a960a674765321536072753265325371b051705150312130321063b9b3a5738570a476a365a321536372b6402130321063b921536072b05275325371b251b051a05170515031b6402130321070a476a3 box21897_9_gram13_run32_eq (box21897_9_gram13_run64_eq))

private def box21897_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_9_gram13_run64 0 0 1 10 (148713630934849) false).map Grid.toRows)
private def box21897_9_gram13_left : Option (Grid 12) := box21897_9_gram13_leftRows.map Grid.ofRows
private theorem box21897_9_gram13_left_eq : splitChild? row21897Orientation.signs box21897_9_gram13_run64 0 0 1 10 (148713630934849) false = box21897_9_gram13_left := by decide +kernel

private def box21897_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_9_gram13_run64 0 0 1 10 (148713630934849) true).map Grid.toRows)
private def box21897_9_gram13_right : Option (Grid 12) := box21897_9_gram13_rightRows.map Grid.ofRows
private theorem box21897_9_gram13_right_eq : splitChild? row21897Orientation.signs box21897_9_gram13_run64 0 0 1 10 (148713630934849) true = box21897_9_gram13_right := by decide +kernel

private def box21897_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_9_gram13_left.bind (run row21897Orientation.signs 21 0x63b9b3a563a0b640a3b9b4a5b3a5b094a6746072b0527632b4a154a1b2a1a751a0517051946021303210))).map Grid.toRows)
private def box21897_9_gram14_run0 : Option (Grid 12) := box21897_9_gram14_run0Rows.map Grid.ofRows
private theorem box21897_9_gram14_run0_eq : (box21897_9_gram13_left.bind (run row21897Orientation.signs 21 0x63b9b3a563a0b640a3b9b4a5b3a5b094a6746072b0527632b4a154a1b2a1a751a0517051946021303210)) = box21897_9_gram14_run0 := by decide +kernel

private theorem box21897_9_gram14_run : box21897_9_gram13_left.bind (run row21897Orientation.signs 21 0x63b9b3a563a0b640a3b9b4a5b3a5b094a6746072b0527632b4a154a1b2a1a751a0517051946021303210) = box21897_9_gram14_run0 :=
  box21897_9_gram14_run0_eq

def box21897_9_gram14 : Tree 12 := .close 21 0x63b9b3a563a0b640a3b9b4a5b3a5b094a6746072b0527632b4a154a1b2a1a751a0517051946021303210
private theorem box21897_9_gram14_checked : box21897_9_gram14.checkToFrom row21897Orientation.signs (fun _ => false) box21897_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box21897_9_gram14_run (by decide +kernel)

private def box21897_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_9_gram13_right.bind (run row21897Orientation.signs 22 0x43b9b3a9b4a5b3a554b143a14351a9b094b0a9609460b4a5b1a5b094a674b0546072b4a154a1a781a0519460))).map Grid.toRows)
private def box21897_9_gram15_run0 : Option (Grid 12) := box21897_9_gram15_run0Rows.map Grid.ofRows
private theorem box21897_9_gram15_run0_eq : (box21897_9_gram13_right.bind (run row21897Orientation.signs 22 0x43b9b3a9b4a5b3a554b143a14351a9b094b0a9609460b4a5b1a5b094a674b0546072b4a154a1a781a0519460)) = box21897_9_gram15_run0 := by decide +kernel

private theorem box21897_9_gram15_run : box21897_9_gram13_right.bind (run row21897Orientation.signs 22 0x43b9b3a9b4a5b3a554b143a14351a9b094b0a9609460b4a5b1a5b094a674b0546072b4a154a1a781a0519460) = box21897_9_gram15_run0 :=
  box21897_9_gram15_run0_eq

def box21897_9_gram15 : Tree 12 := .close 22 0x43b9b3a9b4a5b3a554b143a14351a9b094b0a9609460b4a5b1a5b094a674b0546072b4a154a1a781a0519460
private theorem box21897_9_gram15_checked : box21897_9_gram15.checkToFrom row21897Orientation.signs (fun _ => false) box21897_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box21897_9_gram15_run (by decide +kernel)

def box21897_9_gram13 : Tree 12 := .split 95 0xa3b9b3a570a4a063a3b963b9b3a5a960b640a3b9b3a56072b0527532b2517051a96021303210a3b9637260725031a960a674765321536072753265325371b051705150312130321063b9b3a5738570a476a365a321536372b6402130321063b921536072b05275325371b251b051a05170515031b6402130321070a476a363b9b3a5738521536372b052764275325371b251b051503142a0b6402130321073852153b0525371b251b051a05140515031738554b15371a751b1a571a454a1 1 10 (148713630934849) box21897_9_gram14 box21897_9_gram15
private theorem box21897_9_gram13_checked : box21897_9_gram13.checkToFrom row21897Orientation.signs (fun _ => false) box21897_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box21897_9_gram13_run box21897_9_gram13_left_eq box21897_9_gram13_right_eq box21897_9_gram14_checked box21897_9_gram15_checked

private def box21897_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_9_gram12_right.bind (run row21897Orientation.signs 32 0xa5415431436063b9b6a5b3a5a67465a36072a732653240b15371a351321063b9b096b3a5b1a5a1857365b06571b470a4b674706465a3b693a063a25321536372a7327632653240b143a15371a351a0512130321085ba63b9b7a8b096b3a5b1a5a1857365b06571b4b67465a3b69321536372a732763275326532b8a154a15371a351b05150312130321085ba63b9b7a8b3a5b1a57385a18571b4b6742153a732b8a1537185bab7a865a381a3a25376a2b8a1a781a351))).map Grid.toRows)
private def box21897_9_gram16_run0 : Option (Grid 12) := box21897_9_gram16_run0Rows.map Grid.ofRows
private theorem box21897_9_gram16_run0_eq : (box21897_9_gram12_right.bind (run row21897Orientation.signs 32 0xa5415431436063b9b6a5b3a5a67465a36072a732653240b15371a351321063b9b096b3a5b1a5a1857365b06571b470a4b674706465a3b693a063a25321536372a7327632653240b143a15371a351a0512130321085ba63b9b7a8b096b3a5b1a5a1857365b06571b4b67465a3b69321536372a732763275326532b8a154a15371a351b05150312130321085ba63b9b7a8b3a5b1a57385a18571b4b6742153a732b8a1537185bab7a865a381a3a25376a2b8a1a781a351)) = box21897_9_gram16_run0 := by decide +kernel

private def box21897_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_9_gram16_run0.bind (run row21897Orientation.signs 32 0xa5415431436063b9b6a5b3a5a67465a36072a732653240b15371a351321063b9b096b3a5b1a5a1857365b06571b470a4b674706465a3b693a063a25321536372a7327632653240b143a15371a351a0512130321085ba63b9b7a8b096b3a5b1a5a1857365b06571b4b67465a3b69321536372a7327632))).map Grid.toRows)
private def box21897_9_gram16_run32 : Option (Grid 12) := box21897_9_gram16_run32Rows.map Grid.ofRows
private theorem box21897_9_gram16_run32_eq : (box21897_9_gram16_run0.bind (run row21897Orientation.signs 32 0xa5415431436063b9b6a5b3a5a67465a36072a732653240b15371a351321063b9b096b3a5b1a5a1857365b06571b470a4b674706465a3b693a063a25321536372a7327632653240b143a15371a351a0512130321085ba63b9b7a8b096b3a5b1a5a1857365b06571b4b67465a3b69321536372a7327632)) = box21897_9_gram16_run32 := by decide +kernel

private def box21897_9_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_9_gram16_run32.bind (run row21897Orientation.signs 27 0xa5415431436063b9b6a5b3a5a67465a36072a732653240b15371a351321063b9b096b3a5b1a5a1857365b06571b470a4b674706465a3))).map Grid.toRows)
private def box21897_9_gram16_run64 : Option (Grid 12) := box21897_9_gram16_run64Rows.map Grid.ofRows
private theorem box21897_9_gram16_run64_eq : (box21897_9_gram16_run32.bind (run row21897Orientation.signs 27 0xa5415431436063b9b6a5b3a5a67465a36072a732653240b15371a351321063b9b096b3a5b1a5a1857365b06571b470a4b674706465a3)) = box21897_9_gram16_run64 := by decide +kernel

private theorem box21897_9_gram16_run : box21897_9_gram12_right.bind (run row21897Orientation.signs 91 0xa5415431436063b9b6a5b3a5a67465a36072a732653240b15371a351321063b9b096b3a5b1a5a1857365b06571b470a4b674706465a3b693a063a25321536372a7327632653240b143a15371a351a0512130321085ba63b9b7a8b096b3a5b1a5a1857365b06571b4b67465a3b69321536372a732763275326532b8a154a15371a351b05150312130321085ba63b9b7a8b3a5b1a57385a18571b4b6742153a732b8a1537185bab7a865a381a3a25376a2b8a1a781a351) = box21897_9_gram16_run64 :=
  run_from_eq row21897Orientation.signs 32 59 0xa5415431436063b9b6a5b3a5a67465a36072a732653240b15371a351321063b9b096b3a5b1a5a1857365b06571b470a4b674706465a3b693a063a25321536372a7327632653240b143a15371a351a0512130321085ba63b9b7a8b096b3a5b1a5a1857365b06571b4b67465a3b69321536372a732763275326532b8a154a15371a351b05150312130321085ba63b9b7a8b3a5b1a57385a18571b4b6742153a732b8a1537185bab7a865a381a3a25376a2b8a1a781a351 box21897_9_gram16_run0_eq (run_from_eq row21897Orientation.signs 32 27 0xa5415431436063b9b6a5b3a5a67465a36072a732653240b15371a351321063b9b096b3a5b1a5a1857365b06571b470a4b674706465a3b693a063a25321536372a7327632653240b143a15371a351a0512130321085ba63b9b7a8b096b3a5b1a5a1857365b06571b4b67465a3b69321536372a7327632 box21897_9_gram16_run32_eq (box21897_9_gram16_run64_eq))

def box21897_9_gram16 : Tree 12 := .close 91 0xa5415431436063b9b6a5b3a5a67465a36072a732653240b15371a351321063b9b096b3a5b1a5a1857365b06571b470a4b674706465a3b693a063a25321536372a7327632653240b143a15371a351a0512130321085ba63b9b7a8b096b3a5b1a5a1857365b06571b4b67465a3b69321536372a732763275326532b8a154a15371a351b05150312130321085ba63b9b7a8b3a5b1a57385a18571b4b6742153a732b8a1537185bab7a865a381a3a25376a2b8a1a781a351
private theorem box21897_9_gram16_checked : box21897_9_gram16.checkToFrom row21897Orientation.signs (fun _ => false) box21897_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box21897_9_gram16_run (by decide +kernel)

def box21897_9_gram12 : Tree 12 := .split 2 0xb031b3a5 1 10 (167951523250564) box21897_9_gram13 box21897_9_gram16
private theorem box21897_9_gram12_checked : box21897_9_gram12.checkToFrom row21897Orientation.signs (fun _ => false) box21897_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box21897_9_gram12_run box21897_9_gram12_left_eq box21897_9_gram12_right_eq box21897_9_gram13_checked box21897_9_gram16_checked

def box21897_9_gram8 : Tree 12 := .split 12 0x32102153213032102153213032102153213032102153a781 3 10 (-66581604258615) box21897_9_gram9 box21897_9_gram12
private theorem box21897_9_gram8_checked : box21897_9_gram8.checkToFrom row21897Orientation.signs (fun _ => false) box21897_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box21897_9_gram8_run box21897_9_gram8_left_eq box21897_9_gram8_right_eq box21897_9_gram9_checked box21897_9_gram12_checked

def box21897_9_gram0 : Tree 12 := .split 11 0x73855371738553715021213032107385735121303210 1 10 (129475738619135) box21897_9_gram1 box21897_9_gram8
private theorem box21897_9_gram0_checked : box21897_9_gram0.checkToFrom row21897Orientation.signs (fun _ => false) box21897_9_start = true :=
  Tree.checkToFrom_split_eq box21897_9_gram0_run box21897_9_gram0_left_eq box21897_9_gram0_right_eq box21897_9_gram1_checked box21897_9_gram8_checked

def box21897_9 : CoherenceTree 12 := .box box21897_9_gram0

theorem box21897_9_checked : box21897_9.withAngles row21897Pattern row21897Orientation.signs row21897Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21897Pattern) (s := row21897Orientation.signs) (cuts := row21897Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box21897_9_gram0)
    box21897_9_start_eq box21897_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
