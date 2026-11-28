module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11145Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11145Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11145 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11145_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11145Pattern row11145Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box11145_4_start : Option (Grid 12) := box11145_4_startRows.map Grid.ofRows
private theorem box11145_4_start_eq : (some (angleStart row11145Pattern row11145Cuts (205265626766245, 205635062673177))) = box11145_4_start := by decide +kernel

private def box11145_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_4_start.bind (run row11145Orientation.signs 13 0x938797baba9797baba9797baba979241321097bab176ba752140))).map Grid.toRows)
private def box11145_4_gram0_run0 : Option (Grid 12) := box11145_4_gram0_run0Rows.map Grid.ofRows
private theorem box11145_4_gram0_run0_eq : (box11145_4_start.bind (run row11145Orientation.signs 13 0x938797baba9797baba9797baba979241321097bab176ba752140)) = box11145_4_gram0_run0 := by decide +kernel

private theorem box11145_4_gram0_run : box11145_4_start.bind (run row11145Orientation.signs 13 0x938797baba9797baba9797baba979241321097bab176ba752140) = box11145_4_gram0_run0 :=
  box11145_4_gram0_run0_eq

private def box11145_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_4_gram0_run0 0 0 4 7 (-116254521519037) false).map Grid.toRows)
private def box11145_4_gram0_left : Option (Grid 12) := box11145_4_gram0_leftRows.map Grid.ofRows
private theorem box11145_4_gram0_left_eq : splitChild? row11145Orientation.signs box11145_4_gram0_run0 0 0 4 7 (-116254521519037) false = box11145_4_gram0_left := by decide +kernel

private def box11145_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_4_gram0_run0 0 0 4 7 (-116254521519037) true).map Grid.toRows)
private def box11145_4_gram0_right : Option (Grid 12) := box11145_4_gram0_rightRows.map Grid.ofRows
private theorem box11145_4_gram0_right_eq : splitChild? row11145Orientation.signs box11145_4_gram0_run0 0 0 4 7 (-116254521519037) true = box11145_4_gram0_right := by decide +kernel

private def box11145_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_4_gram0_left.bind (run row11145Orientation.signs 1 0xb497))).map Grid.toRows)
private def box11145_4_gram1_run0 : Option (Grid 12) := box11145_4_gram1_run0Rows.map Grid.ofRows
private theorem box11145_4_gram1_run0_eq : (box11145_4_gram0_left.bind (run row11145Orientation.signs 1 0xb497)) = box11145_4_gram1_run0 := by decide +kernel

private theorem box11145_4_gram1_run : box11145_4_gram0_left.bind (run row11145Orientation.signs 1 0xb497) = box11145_4_gram1_run0 :=
  box11145_4_gram1_run0_eq

private def box11145_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_4_gram1_run0 0 0 3 4 (75850095055840) false).map Grid.toRows)
private def box11145_4_gram1_left : Option (Grid 12) := box11145_4_gram1_leftRows.map Grid.ofRows
private theorem box11145_4_gram1_left_eq : splitChild? row11145Orientation.signs box11145_4_gram1_run0 0 0 3 4 (75850095055840) false = box11145_4_gram1_left := by decide +kernel

private def box11145_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_4_gram1_run0 0 0 3 4 (75850095055840) true).map Grid.toRows)
private def box11145_4_gram1_right : Option (Grid 12) := box11145_4_gram1_rightRows.map Grid.ofRows
private theorem box11145_4_gram1_right_eq : splitChild? row11145Orientation.signs box11145_4_gram1_run0 0 0 3 4 (75850095055840) true = box11145_4_gram1_right := by decide +kernel

private def box11145_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_4_gram1_left.bind (run row11145Orientation.signs 4 0x3240214074834031))).map Grid.toRows)
private def box11145_4_gram2_run0 : Option (Grid 12) := box11145_4_gram2_run0Rows.map Grid.ofRows
private theorem box11145_4_gram2_run0_eq : (box11145_4_gram1_left.bind (run row11145Orientation.signs 4 0x3240214074834031)) = box11145_4_gram2_run0 := by decide +kernel

private theorem box11145_4_gram2_run : box11145_4_gram1_left.bind (run row11145Orientation.signs 4 0x3240214074834031) = box11145_4_gram2_run0 :=
  box11145_4_gram2_run0_eq

private def box11145_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_4_gram2_run0 0 0 4 7 (-147273968835764) false).map Grid.toRows)
private def box11145_4_gram2_left : Option (Grid 12) := box11145_4_gram2_leftRows.map Grid.ofRows
private theorem box11145_4_gram2_left_eq : splitChild? row11145Orientation.signs box11145_4_gram2_run0 0 0 4 7 (-147273968835764) false = box11145_4_gram2_left := by decide +kernel

private def box11145_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_4_gram2_run0 0 0 4 7 (-147273968835764) true).map Grid.toRows)
private def box11145_4_gram2_right : Option (Grid 12) := box11145_4_gram2_rightRows.map Grid.ofRows
private theorem box11145_4_gram2_right_eq : splitChild? row11145Orientation.signs box11145_4_gram2_run0 0 0 4 7 (-147273968835764) true = box11145_4_gram2_right := by decide +kernel

private def box11145_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_4_gram2_left.bind (run row11145Orientation.signs 17 0x312032942194938792b69783b271924196a7b197938796a4b194a674937491749741))).map Grid.toRows)
private def box11145_4_gram3_run0 : Option (Grid 12) := box11145_4_gram3_run0Rows.map Grid.ofRows
private theorem box11145_4_gram3_run0_eq : (box11145_4_gram2_left.bind (run row11145Orientation.signs 17 0x312032942194938792b69783b271924196a7b197938796a4b194a674937491749741)) = box11145_4_gram3_run0 := by decide +kernel

private theorem box11145_4_gram3_run : box11145_4_gram2_left.bind (run row11145Orientation.signs 17 0x312032942194938792b69783b271924196a7b197938796a4b194a674937491749741) = box11145_4_gram3_run0 :=
  box11145_4_gram3_run0_eq

def box11145_4_gram3 : Tree 12 := .close 17 0x312032942194938792b69783b271924196a7b197938796a4b194a674937491749741
private theorem box11145_4_gram3_checked : box11145_4_gram3.checkToFrom row11145Orientation.signs (fun _ => false) box11145_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box11145_4_gram3_run (by decide +kernel)

private def box11145_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_4_gram2_right.bind (run row11145Orientation.signs 7 0xb194a26496ba96a7b4a7a6749174))).map Grid.toRows)
private def box11145_4_gram4_run0 : Option (Grid 12) := box11145_4_gram4_run0Rows.map Grid.ofRows
private theorem box11145_4_gram4_run0_eq : (box11145_4_gram2_right.bind (run row11145Orientation.signs 7 0xb194a26496ba96a7b4a7a6749174)) = box11145_4_gram4_run0 := by decide +kernel

private theorem box11145_4_gram4_run : box11145_4_gram2_right.bind (run row11145Orientation.signs 7 0xb194a26496ba96a7b4a7a6749174) = box11145_4_gram4_run0 :=
  box11145_4_gram4_run0_eq

private def box11145_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_4_gram4_run0 0 0 3 4 (46877517491875) false).map Grid.toRows)
private def box11145_4_gram4_left : Option (Grid 12) := box11145_4_gram4_leftRows.map Grid.ofRows
private theorem box11145_4_gram4_left_eq : splitChild? row11145Orientation.signs box11145_4_gram4_run0 0 0 3 4 (46877517491875) false = box11145_4_gram4_left := by decide +kernel

private def box11145_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_4_gram4_run0 0 0 3 4 (46877517491875) true).map Grid.toRows)
private def box11145_4_gram4_right : Option (Grid 12) := box11145_4_gram4_rightRows.map Grid.ofRows
private theorem box11145_4_gram4_right_eq : splitChild? row11145Orientation.signs box11145_4_gram4_run0 0 0 3 4 (46877517491875) true = box11145_4_gram4_right := by decide +kernel

private def box11145_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_4_gram4_left.bind (run row11145Orientation.signs 32 0x42b992b7b29792b6428672a4a2b3b4a3978392438243b362964293426342b432b271726121303210b3a8ba97b897a897b197b38793874286219432849783924382439342b8a9b3a9b897938792b6b2a692a397838273a843a243934292413240214092b6b2a672a482648473a2434031))).map Grid.toRows)
private def box11145_4_gram5_run0 : Option (Grid 12) := box11145_4_gram5_run0Rows.map Grid.ofRows
private theorem box11145_4_gram5_run0_eq : (box11145_4_gram4_left.bind (run row11145Orientation.signs 32 0x42b992b7b29792b6428672a4a2b3b4a3978392438243b362964293426342b432b271726121303210b3a8ba97b897a897b197b38793874286219432849783924382439342b8a9b3a9b897938792b6b2a692a397838273a843a243934292413240214092b6b2a672a482648473a2434031)) = box11145_4_gram5_run0 := by decide +kernel

private def box11145_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_4_gram5_run0.bind (run row11145Orientation.signs 24 0x42b992b7b29792b6428672a4a2b3b4a3978392438243b362964293426342b432b271726121303210b3a8ba97b897a897))).map Grid.toRows)
private def box11145_4_gram5_run32 : Option (Grid 12) := box11145_4_gram5_run32Rows.map Grid.ofRows
private theorem box11145_4_gram5_run32_eq : (box11145_4_gram5_run0.bind (run row11145Orientation.signs 24 0x42b992b7b29792b6428672a4a2b3b4a3978392438243b362964293426342b432b271726121303210b3a8ba97b897a897)) = box11145_4_gram5_run32 := by decide +kernel

private theorem box11145_4_gram5_run : box11145_4_gram4_left.bind (run row11145Orientation.signs 56 0x42b992b7b29792b6428672a4a2b3b4a3978392438243b362964293426342b432b271726121303210b3a8ba97b897a897b197b38793874286219432849783924382439342b8a9b3a9b897938792b6b2a692a397838273a843a243934292413240214092b6b2a672a482648473a2434031) = box11145_4_gram5_run32 :=
  run_from_eq row11145Orientation.signs 32 24 0x42b992b7b29792b6428672a4a2b3b4a3978392438243b362964293426342b432b271726121303210b3a8ba97b897a897b197b38793874286219432849783924382439342b8a9b3a9b897938792b6b2a692a397838273a843a243934292413240214092b6b2a672a482648473a2434031 box11145_4_gram5_run0_eq (box11145_4_gram5_run32_eq)

def box11145_4_gram5 : Tree 12 := .close 56 0x42b992b7b29792b6428672a4a2b3b4a3978392438243b362964293426342b432b271726121303210b3a8ba97b897a897b197b38793874286219432849783924382439342b8a9b3a9b897938792b6b2a692a397838273a843a243934292413240214092b6b2a672a482648473a2434031
private theorem box11145_4_gram5_checked : box11145_4_gram5.checkToFrom row11145Orientation.signs (fun _ => false) box11145_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box11145_4_gram5_run (by decide +kernel)

private def box11145_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_4_gram4_right.bind (run row11145Orientation.signs 10 0x8043804284328240324082308264847340313240))).map Grid.toRows)
private def box11145_4_gram6_run0 : Option (Grid 12) := box11145_4_gram6_run0Rows.map Grid.ofRows
private theorem box11145_4_gram6_run0_eq : (box11145_4_gram4_right.bind (run row11145Orientation.signs 10 0x8043804284328240324082308264847340313240)) = box11145_4_gram6_run0 := by decide +kernel

private theorem box11145_4_gram6_run : box11145_4_gram4_right.bind (run row11145Orientation.signs 10 0x8043804284328240324082308264847340313240) = box11145_4_gram6_run0 :=
  box11145_4_gram6_run0_eq

def box11145_4_gram6 : Tree 12 := .close 10 0x8043804284328240324082308264847340313240
private theorem box11145_4_gram6_checked : box11145_4_gram6.checkToFrom row11145Orientation.signs (fun _ => false) box11145_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box11145_4_gram6_run (by decide +kernel)

def box11145_4_gram4 : Tree 12 := .split 7 0xb194a26496ba96a7b4a7a6749174 3 4 (46877517491875) box11145_4_gram5 box11145_4_gram6
private theorem box11145_4_gram4_checked : box11145_4_gram4.checkToFrom row11145Orientation.signs (fun _ => false) box11145_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box11145_4_gram4_run box11145_4_gram4_left_eq box11145_4_gram4_right_eq box11145_4_gram5_checked box11145_4_gram6_checked

def box11145_4_gram2 : Tree 12 := .split 4 0x3240214074834031 4 7 (-147273968835764) box11145_4_gram3 box11145_4_gram4
private theorem box11145_4_gram2_checked : box11145_4_gram2.checkToFrom row11145Orientation.signs (fun _ => false) box11145_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box11145_4_gram2_run box11145_4_gram2_left_eq box11145_4_gram2_right_eq box11145_4_gram3_checked box11145_4_gram4_checked

private def box11145_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_4_gram1_right.bind (run row11145Orientation.signs 2 0x73989374))).map Grid.toRows)
private def box11145_4_gram7_run0 : Option (Grid 12) := box11145_4_gram7_run0Rows.map Grid.ofRows
private theorem box11145_4_gram7_run0_eq : (box11145_4_gram1_right.bind (run row11145Orientation.signs 2 0x73989374)) = box11145_4_gram7_run0 := by decide +kernel

private theorem box11145_4_gram7_run : box11145_4_gram1_right.bind (run row11145Orientation.signs 2 0x73989374) = box11145_4_gram7_run0 :=
  box11145_4_gram7_run0_eq

def box11145_4_gram7 : Tree 12 := .close 2 0x73989374
private theorem box11145_4_gram7_checked : box11145_4_gram7.checkToFrom row11145Orientation.signs (fun _ => false) box11145_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box11145_4_gram7_run (by decide +kernel)

def box11145_4_gram1 : Tree 12 := .split 1 0xb497 3 4 (75850095055840) box11145_4_gram2 box11145_4_gram7
private theorem box11145_4_gram1_checked : box11145_4_gram1.checkToFrom row11145Orientation.signs (fun _ => false) box11145_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box11145_4_gram1_run box11145_4_gram1_left_eq box11145_4_gram1_right_eq box11145_4_gram2_checked box11145_4_gram7_checked

private def box11145_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_4_gram0_right.bind (run row11145Orientation.signs 1 0x72a4))).map Grid.toRows)
private def box11145_4_gram8_run0 : Option (Grid 12) := box11145_4_gram8_run0Rows.map Grid.ofRows
private theorem box11145_4_gram8_run0_eq : (box11145_4_gram0_right.bind (run row11145Orientation.signs 1 0x72a4)) = box11145_4_gram8_run0 := by decide +kernel

private theorem box11145_4_gram8_run : box11145_4_gram0_right.bind (run row11145Orientation.signs 1 0x72a4) = box11145_4_gram8_run0 :=
  box11145_4_gram8_run0_eq

private def box11145_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_4_gram8_run0 0 0 3 4 (100681131799397) false).map Grid.toRows)
private def box11145_4_gram8_left : Option (Grid 12) := box11145_4_gram8_leftRows.map Grid.ofRows
private theorem box11145_4_gram8_left_eq : splitChild? row11145Orientation.signs box11145_4_gram8_run0 0 0 3 4 (100681131799397) false = box11145_4_gram8_left := by decide +kernel

private def box11145_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_4_gram8_run0 0 0 3 4 (100681131799397) true).map Grid.toRows)
private def box11145_4_gram8_right : Option (Grid 12) := box11145_4_gram8_rightRows.map Grid.ofRows
private theorem box11145_4_gram8_right_eq : splitChild? row11145Orientation.signs box11145_4_gram8_run0 0 0 3 4 (100681131799397) true = box11145_4_gram8_right := by decide +kernel

private def box11145_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_4_gram8_left.bind (run row11145Orientation.signs 3 0x321021404031))).map Grid.toRows)
private def box11145_4_gram9_run0 : Option (Grid 12) := box11145_4_gram9_run0Rows.map Grid.ofRows
private theorem box11145_4_gram9_run0_eq : (box11145_4_gram8_left.bind (run row11145Orientation.signs 3 0x321021404031)) = box11145_4_gram9_run0 := by decide +kernel

private theorem box11145_4_gram9_run : box11145_4_gram8_left.bind (run row11145Orientation.signs 3 0x321021404031) = box11145_4_gram9_run0 :=
  box11145_4_gram9_run0_eq

private def box11145_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_4_gram9_run0 0 0 4 7 (-74575133800004) false).map Grid.toRows)
private def box11145_4_gram9_left : Option (Grid 12) := box11145_4_gram9_leftRows.map Grid.ofRows
private theorem box11145_4_gram9_left_eq : splitChild? row11145Orientation.signs box11145_4_gram9_run0 0 0 4 7 (-74575133800004) false = box11145_4_gram9_left := by decide +kernel

private def box11145_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_4_gram9_run0 0 0 4 7 (-74575133800004) true).map Grid.toRows)
private def box11145_4_gram9_right : Option (Grid 12) := box11145_4_gram9_rightRows.map Grid.ofRows
private theorem box11145_4_gram9_right_eq : splitChild? row11145Orientation.signs box11145_4_gram9_run0 0 0 4 7 (-74575133800004) true = box11145_4_gram9_right := by decide +kernel

private def box11145_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_4_gram9_left.bind (run row11145Orientation.signs 32 0x7243439243724271726192412130321032a9938721749783934272612130321032a9938797839342213032a993879783934232a993879783934292b6a26492a396bab2a6a276a67491747264))).map Grid.toRows)
private def box11145_4_gram10_run0 : Option (Grid 12) := box11145_4_gram10_run0Rows.map Grid.ofRows
private theorem box11145_4_gram10_run0_eq : (box11145_4_gram9_left.bind (run row11145Orientation.signs 32 0x7243439243724271726192412130321032a9938721749783934272612130321032a9938797839342213032a993879783934232a993879783934292b6a26492a396bab2a6a276a67491747264)) = box11145_4_gram10_run0 := by decide +kernel

private def box11145_4_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_4_gram10_run0.bind (run row11145Orientation.signs 6 0x724343924372427172619241))).map Grid.toRows)
private def box11145_4_gram10_run32 : Option (Grid 12) := box11145_4_gram10_run32Rows.map Grid.ofRows
private theorem box11145_4_gram10_run32_eq : (box11145_4_gram10_run0.bind (run row11145Orientation.signs 6 0x724343924372427172619241)) = box11145_4_gram10_run32 := by decide +kernel

private theorem box11145_4_gram10_run : box11145_4_gram9_left.bind (run row11145Orientation.signs 38 0x7243439243724271726192412130321032a9938721749783934272612130321032a9938797839342213032a993879783934232a993879783934292b6a26492a396bab2a6a276a67491747264) = box11145_4_gram10_run32 :=
  run_from_eq row11145Orientation.signs 32 6 0x7243439243724271726192412130321032a9938721749783934272612130321032a9938797839342213032a993879783934232a993879783934292b6a26492a396bab2a6a276a67491747264 box11145_4_gram10_run0_eq (box11145_4_gram10_run32_eq)

def box11145_4_gram10 : Tree 12 := .close 38 0x7243439243724271726192412130321032a9938721749783934272612130321032a9938797839342213032a993879783934232a993879783934292b6a26492a396bab2a6a276a67491747264
private theorem box11145_4_gram10_checked : box11145_4_gram10.checkToFrom row11145Orientation.signs (fun _ => false) box11145_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box11145_4_gram10_run (by decide +kernel)

private def box11145_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_4_gram9_right.bind (run row11145Orientation.signs 2 0xa065a674))).map Grid.toRows)
private def box11145_4_gram11_run0 : Option (Grid 12) := box11145_4_gram11_run0Rows.map Grid.ofRows
private theorem box11145_4_gram11_run0_eq : (box11145_4_gram9_right.bind (run row11145Orientation.signs 2 0xa065a674)) = box11145_4_gram11_run0 := by decide +kernel

private theorem box11145_4_gram11_run : box11145_4_gram9_right.bind (run row11145Orientation.signs 2 0xa065a674) = box11145_4_gram11_run0 :=
  box11145_4_gram11_run0_eq

def box11145_4_gram11 : Tree 12 := .close 2 0xa065a674
private theorem box11145_4_gram11_checked : box11145_4_gram11.checkToFrom row11145Orientation.signs (fun _ => false) box11145_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box11145_4_gram11_run (by decide +kernel)

def box11145_4_gram9 : Tree 12 := .split 3 0x321021404031 4 7 (-74575133800004) box11145_4_gram10 box11145_4_gram11
private theorem box11145_4_gram9_checked : box11145_4_gram9.checkToFrom row11145Orientation.signs (fun _ => false) box11145_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box11145_4_gram9_run box11145_4_gram9_left_eq box11145_4_gram9_right_eq box11145_4_gram10_checked box11145_4_gram11_checked

private def box11145_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_4_gram8_right.bind (run row11145Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11145_4_gram12_run0 : Option (Grid 12) := box11145_4_gram12_run0Rows.map Grid.ofRows
private theorem box11145_4_gram12_run0_eq : (box11145_4_gram8_right.bind (run row11145Orientation.signs 1 0x3041)) = box11145_4_gram12_run0 := by decide +kernel

private theorem box11145_4_gram12_run : box11145_4_gram8_right.bind (run row11145Orientation.signs 1 0x3041) = box11145_4_gram12_run0 :=
  box11145_4_gram12_run0_eq

def box11145_4_gram12 : Tree 12 := .close 1 0x3041
private theorem box11145_4_gram12_checked : box11145_4_gram12.checkToFrom row11145Orientation.signs (fun _ => false) box11145_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box11145_4_gram12_run (by decide +kernel)

def box11145_4_gram8 : Tree 12 := .split 1 0x72a4 3 4 (100681131799397) box11145_4_gram9 box11145_4_gram12
private theorem box11145_4_gram8_checked : box11145_4_gram8.checkToFrom row11145Orientation.signs (fun _ => false) box11145_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box11145_4_gram8_run box11145_4_gram8_left_eq box11145_4_gram8_right_eq box11145_4_gram9_checked box11145_4_gram12_checked

def box11145_4_gram0 : Tree 12 := .split 13 0x938797baba9797baba9797baba979241321097bab176ba752140 4 7 (-116254521519037) box11145_4_gram1 box11145_4_gram8
private theorem box11145_4_gram0_checked : box11145_4_gram0.checkToFrom row11145Orientation.signs (fun _ => false) box11145_4_start = true :=
  Tree.checkToFrom_split_eq box11145_4_gram0_run box11145_4_gram0_left_eq box11145_4_gram0_right_eq box11145_4_gram1_checked box11145_4_gram8_checked

def box11145_4 : CoherenceTree 12 := .box box11145_4_gram0

theorem box11145_4_checked : box11145_4.withAngles row11145Pattern row11145Orientation.signs row11145Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11145Pattern) (s := row11145Orientation.signs) (cuts := row11145Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box11145_4_gram0)
    box11145_4_start_eq box11145_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
