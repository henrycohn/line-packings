module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11145Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11145Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11145 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11145_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11145Pattern row11145Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box11145_5_start : Option (Grid 12) := box11145_5_startRows.map Grid.ofRows
private theorem box11145_5_start_eq : (some (angleStart row11145Pattern row11145Cuts (205635062673177, 206004498580110))) = box11145_5_start := by decide +kernel

private def box11145_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_5_start.bind (run row11145Orientation.signs 15 0xb387938797baba97b89797baba9797baba9797baba753210726192412140))).map Grid.toRows)
private def box11145_5_gram0_run0 : Option (Grid 12) := box11145_5_gram0_run0Rows.map Grid.ofRows
private theorem box11145_5_gram0_run0_eq : (box11145_5_start.bind (run row11145Orientation.signs 15 0xb387938797baba97b89797baba9797baba9797baba753210726192412140)) = box11145_5_gram0_run0 := by decide +kernel

private theorem box11145_5_gram0_run : box11145_5_start.bind (run row11145Orientation.signs 15 0xb387938797baba97b89797baba9797baba9797baba753210726192412140) = box11145_5_gram0_run0 :=
  box11145_5_gram0_run0_eq

private def box11145_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_5_gram0_run0 0 0 4 7 (-117655080447313) false).map Grid.toRows)
private def box11145_5_gram0_left : Option (Grid 12) := box11145_5_gram0_leftRows.map Grid.ofRows
private theorem box11145_5_gram0_left_eq : splitChild? row11145Orientation.signs box11145_5_gram0_run0 0 0 4 7 (-117655080447313) false = box11145_5_gram0_left := by decide +kernel

private def box11145_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_5_gram0_run0 0 0 4 7 (-117655080447313) true).map Grid.toRows)
private def box11145_5_gram0_right : Option (Grid 12) := box11145_5_gram0_rightRows.map Grid.ofRows
private theorem box11145_5_gram0_right_eq : splitChild? row11145Orientation.signs box11145_5_gram0_run0 0 0 4 7 (-117655080447313) true = box11145_5_gram0_right := by decide +kernel

private def box11145_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_5_gram0_left.bind (run row11145Orientation.signs 1 0xb497))).map Grid.toRows)
private def box11145_5_gram1_run0 : Option (Grid 12) := box11145_5_gram1_run0Rows.map Grid.ofRows
private theorem box11145_5_gram1_run0_eq : (box11145_5_gram0_left.bind (run row11145Orientation.signs 1 0xb497)) = box11145_5_gram1_run0 := by decide +kernel

private theorem box11145_5_gram1_run : box11145_5_gram0_left.bind (run row11145Orientation.signs 1 0xb497) = box11145_5_gram1_run0 :=
  box11145_5_gram1_run0_eq

private def box11145_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_5_gram1_run0 0 0 3 4 (75578126024870) false).map Grid.toRows)
private def box11145_5_gram1_left : Option (Grid 12) := box11145_5_gram1_leftRows.map Grid.ofRows
private theorem box11145_5_gram1_left_eq : splitChild? row11145Orientation.signs box11145_5_gram1_run0 0 0 3 4 (75578126024870) false = box11145_5_gram1_left := by decide +kernel

private def box11145_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_5_gram1_run0 0 0 3 4 (75578126024870) true).map Grid.toRows)
private def box11145_5_gram1_right : Option (Grid 12) := box11145_5_gram1_rightRows.map Grid.ofRows
private theorem box11145_5_gram1_right_eq : splitChild? row11145Orientation.signs box11145_5_gram1_run0 0 0 3 4 (75578126024870) true = box11145_5_gram1_right := by decide +kernel

private def box11145_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_5_gram1_left.bind (run row11145Orientation.signs 4 0x3240214074834031))).map Grid.toRows)
private def box11145_5_gram2_run0 : Option (Grid 12) := box11145_5_gram2_run0Rows.map Grid.ofRows
private theorem box11145_5_gram2_run0_eq : (box11145_5_gram1_left.bind (run row11145Orientation.signs 4 0x3240214074834031)) = box11145_5_gram2_run0 := by decide +kernel

private theorem box11145_5_gram2_run : box11145_5_gram1_left.bind (run row11145Orientation.signs 4 0x3240214074834031) = box11145_5_gram2_run0 :=
  box11145_5_gram2_run0_eq

private def box11145_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_5_gram2_run0 0 0 4 7 (-147107927612184) false).map Grid.toRows)
private def box11145_5_gram2_left : Option (Grid 12) := box11145_5_gram2_leftRows.map Grid.ofRows
private theorem box11145_5_gram2_left_eq : splitChild? row11145Orientation.signs box11145_5_gram2_run0 0 0 4 7 (-147107927612184) false = box11145_5_gram2_left := by decide +kernel

private def box11145_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_5_gram2_run0 0 0 4 7 (-147107927612184) true).map Grid.toRows)
private def box11145_5_gram2_right : Option (Grid 12) := box11145_5_gram2_rightRows.map Grid.ofRows
private theorem box11145_5_gram2_right_eq : splitChild? row11145Orientation.signs box11145_5_gram2_run0 0 0 4 7 (-147107927612184) true = box11145_5_gram2_right := by decide +kernel

private def box11145_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_5_gram2_left.bind (run row11145Orientation.signs 32 0x32103297938792b621b672a43294b194a2b3b4a392a397837483b243a2439671ba97b397a3974397938792b6b4a39783b271b3a9b3a896a7ba97b897a897b497b1979387a87696a4b194a674937491749741))).map Grid.toRows)
private def box11145_5_gram3_run0 : Option (Grid 12) := box11145_5_gram3_run0Rows.map Grid.ofRows
private theorem box11145_5_gram3_run0_eq : (box11145_5_gram2_left.bind (run row11145Orientation.signs 32 0x32103297938792b621b672a43294b194a2b3b4a392a397837483b243a2439671ba97b397a3974397938792b6b4a39783b271b3a9b3a896a7ba97b897a897b497b1979387a87696a4b194a674937491749741)) = box11145_5_gram3_run0 := by decide +kernel

private def box11145_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_5_gram3_run0.bind (run row11145Orientation.signs 9 0x32103297938792b621b672a43294b194a2b3))).map Grid.toRows)
private def box11145_5_gram3_run32 : Option (Grid 12) := box11145_5_gram3_run32Rows.map Grid.ofRows
private theorem box11145_5_gram3_run32_eq : (box11145_5_gram3_run0.bind (run row11145Orientation.signs 9 0x32103297938792b621b672a43294b194a2b3)) = box11145_5_gram3_run32 := by decide +kernel

private theorem box11145_5_gram3_run : box11145_5_gram2_left.bind (run row11145Orientation.signs 41 0x32103297938792b621b672a43294b194a2b3b4a392a397837483b243a2439671ba97b397a3974397938792b6b4a39783b271b3a9b3a896a7ba97b897a897b497b1979387a87696a4b194a674937491749741) = box11145_5_gram3_run32 :=
  run_from_eq row11145Orientation.signs 32 9 0x32103297938792b621b672a43294b194a2b3b4a392a397837483b243a2439671ba97b397a3974397938792b6b4a39783b271b3a9b3a896a7ba97b897a897b497b1979387a87696a4b194a674937491749741 box11145_5_gram3_run0_eq (box11145_5_gram3_run32_eq)

def box11145_5_gram3 : Tree 12 := .close 41 0x32103297938792b621b672a43294b194a2b3b4a392a397837483b243a2439671ba97b397a3974397938792b6b4a39783b271b3a9b3a896a7ba97b897a897b497b1979387a87696a4b194a674937491749741
private theorem box11145_5_gram3_checked : box11145_5_gram3.checkToFrom row11145Orientation.signs (fun _ => false) box11145_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box11145_5_gram3_run (by decide +kernel)

private def box11145_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_5_gram2_right.bind (run row11145Orientation.signs 5 0xb19496ba96a7a6749174))).map Grid.toRows)
private def box11145_5_gram4_run0 : Option (Grid 12) := box11145_5_gram4_run0Rows.map Grid.ofRows
private theorem box11145_5_gram4_run0_eq : (box11145_5_gram2_right.bind (run row11145Orientation.signs 5 0xb19496ba96a7a6749174)) = box11145_5_gram4_run0 := by decide +kernel

private theorem box11145_5_gram4_run : box11145_5_gram2_right.bind (run row11145Orientation.signs 5 0xb19496ba96a7a6749174) = box11145_5_gram4_run0 :=
  box11145_5_gram4_run0_eq

private def box11145_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_5_gram4_run0 0 0 3 4 (47280840131278) false).map Grid.toRows)
private def box11145_5_gram4_left : Option (Grid 12) := box11145_5_gram4_leftRows.map Grid.ofRows
private theorem box11145_5_gram4_left_eq : splitChild? row11145Orientation.signs box11145_5_gram4_run0 0 0 3 4 (47280840131278) false = box11145_5_gram4_left := by decide +kernel

private def box11145_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_5_gram4_run0 0 0 3 4 (47280840131278) true).map Grid.toRows)
private def box11145_5_gram4_right : Option (Grid 12) := box11145_5_gram4_rightRows.map Grid.ofRows
private theorem box11145_5_gram4_right_eq : splitChild? row11145Orientation.signs box11145_5_gram4_run0 0 0 3 4 (47280840131278) true = box11145_5_gram4_right := by decide +kernel

private def box11145_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_5_gram4_left.bind (run row11145Orientation.signs 32 0xb493b483b3a284924392b36293426342b2717261924121303210b3a8b897b1979387a28792b64286b294219432849783924382439342a897938792b6b2a692a397838273a843a243934292413240214092b6b2a672a482648473a2434031))).map Grid.toRows)
private def box11145_5_gram5_run0 : Option (Grid 12) := box11145_5_gram5_run0Rows.map Grid.ofRows
private theorem box11145_5_gram5_run0_eq : (box11145_5_gram4_left.bind (run row11145Orientation.signs 32 0xb493b483b3a284924392b36293426342b2717261924121303210b3a8b897b1979387a28792b64286b294219432849783924382439342a897938792b6b2a692a397838273a843a243934292413240214092b6b2a672a482648473a2434031)) = box11145_5_gram5_run0 := by decide +kernel

private def box11145_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_5_gram5_run0.bind (run row11145Orientation.signs 15 0xb493b483b3a284924392b36293426342b2717261924121303210b3a8b897))).map Grid.toRows)
private def box11145_5_gram5_run32 : Option (Grid 12) := box11145_5_gram5_run32Rows.map Grid.ofRows
private theorem box11145_5_gram5_run32_eq : (box11145_5_gram5_run0.bind (run row11145Orientation.signs 15 0xb493b483b3a284924392b36293426342b2717261924121303210b3a8b897)) = box11145_5_gram5_run32 := by decide +kernel

private theorem box11145_5_gram5_run : box11145_5_gram4_left.bind (run row11145Orientation.signs 47 0xb493b483b3a284924392b36293426342b2717261924121303210b3a8b897b1979387a28792b64286b294219432849783924382439342a897938792b6b2a692a397838273a843a243934292413240214092b6b2a672a482648473a2434031) = box11145_5_gram5_run32 :=
  run_from_eq row11145Orientation.signs 32 15 0xb493b483b3a284924392b36293426342b2717261924121303210b3a8b897b1979387a28792b64286b294219432849783924382439342a897938792b6b2a692a397838273a843a243934292413240214092b6b2a672a482648473a2434031 box11145_5_gram5_run0_eq (box11145_5_gram5_run32_eq)

def box11145_5_gram5 : Tree 12 := .close 47 0xb493b483b3a284924392b36293426342b2717261924121303210b3a8b897b1979387a28792b64286b294219432849783924382439342a897938792b6b2a692a397838273a843a243934292413240214092b6b2a672a482648473a2434031
private theorem box11145_5_gram5_checked : box11145_5_gram5.checkToFrom row11145Orientation.signs (fun _ => false) box11145_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box11145_5_gram5_run (by decide +kernel)

private def box11145_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_5_gram4_right.bind (run row11145Orientation.signs 8 0x84328240324082308264847340313240))).map Grid.toRows)
private def box11145_5_gram6_run0 : Option (Grid 12) := box11145_5_gram6_run0Rows.map Grid.ofRows
private theorem box11145_5_gram6_run0_eq : (box11145_5_gram4_right.bind (run row11145Orientation.signs 8 0x84328240324082308264847340313240)) = box11145_5_gram6_run0 := by decide +kernel

private theorem box11145_5_gram6_run : box11145_5_gram4_right.bind (run row11145Orientation.signs 8 0x84328240324082308264847340313240) = box11145_5_gram6_run0 :=
  box11145_5_gram6_run0_eq

def box11145_5_gram6 : Tree 12 := .close 8 0x84328240324082308264847340313240
private theorem box11145_5_gram6_checked : box11145_5_gram6.checkToFrom row11145Orientation.signs (fun _ => false) box11145_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box11145_5_gram6_run (by decide +kernel)

def box11145_5_gram4 : Tree 12 := .split 5 0xb19496ba96a7a6749174 3 4 (47280840131278) box11145_5_gram5 box11145_5_gram6
private theorem box11145_5_gram4_checked : box11145_5_gram4.checkToFrom row11145Orientation.signs (fun _ => false) box11145_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box11145_5_gram4_run box11145_5_gram4_left_eq box11145_5_gram4_right_eq box11145_5_gram5_checked box11145_5_gram6_checked

def box11145_5_gram2 : Tree 12 := .split 4 0x3240214074834031 4 7 (-147107927612184) box11145_5_gram3 box11145_5_gram4
private theorem box11145_5_gram2_checked : box11145_5_gram2.checkToFrom row11145Orientation.signs (fun _ => false) box11145_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box11145_5_gram2_run box11145_5_gram2_left_eq box11145_5_gram2_right_eq box11145_5_gram3_checked box11145_5_gram4_checked

private def box11145_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_5_gram1_right.bind (run row11145Orientation.signs 2 0x73989374))).map Grid.toRows)
private def box11145_5_gram7_run0 : Option (Grid 12) := box11145_5_gram7_run0Rows.map Grid.ofRows
private theorem box11145_5_gram7_run0_eq : (box11145_5_gram1_right.bind (run row11145Orientation.signs 2 0x73989374)) = box11145_5_gram7_run0 := by decide +kernel

private theorem box11145_5_gram7_run : box11145_5_gram1_right.bind (run row11145Orientation.signs 2 0x73989374) = box11145_5_gram7_run0 :=
  box11145_5_gram7_run0_eq

def box11145_5_gram7 : Tree 12 := .close 2 0x73989374
private theorem box11145_5_gram7_checked : box11145_5_gram7.checkToFrom row11145Orientation.signs (fun _ => false) box11145_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box11145_5_gram7_run (by decide +kernel)

def box11145_5_gram1 : Tree 12 := .split 1 0xb497 3 4 (75578126024870) box11145_5_gram2 box11145_5_gram7
private theorem box11145_5_gram1_checked : box11145_5_gram1.checkToFrom row11145Orientation.signs (fun _ => false) box11145_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box11145_5_gram1_run box11145_5_gram1_left_eq box11145_5_gram1_right_eq box11145_5_gram2_checked box11145_5_gram7_checked

private def box11145_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_5_gram0_right.bind (run row11145Orientation.signs 2 0xb4a7b476))).map Grid.toRows)
private def box11145_5_gram8_run0 : Option (Grid 12) := box11145_5_gram8_run0Rows.map Grid.ofRows
private theorem box11145_5_gram8_run0_eq : (box11145_5_gram0_right.bind (run row11145Orientation.signs 2 0xb4a7b476)) = box11145_5_gram8_run0 := by decide +kernel

private theorem box11145_5_gram8_run : box11145_5_gram0_right.bind (run row11145Orientation.signs 2 0xb4a7b476) = box11145_5_gram8_run0 :=
  box11145_5_gram8_run0_eq

private def box11145_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_5_gram8_run0 0 0 3 4 (101186307127954) false).map Grid.toRows)
private def box11145_5_gram8_left : Option (Grid 12) := box11145_5_gram8_leftRows.map Grid.ofRows
private theorem box11145_5_gram8_left_eq : splitChild? row11145Orientation.signs box11145_5_gram8_run0 0 0 3 4 (101186307127954) false = box11145_5_gram8_left := by decide +kernel

private def box11145_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_5_gram8_run0 0 0 3 4 (101186307127954) true).map Grid.toRows)
private def box11145_5_gram8_right : Option (Grid 12) := box11145_5_gram8_rightRows.map Grid.ofRows
private theorem box11145_5_gram8_right_eq : splitChild? row11145Orientation.signs box11145_5_gram8_run0 0 0 3 4 (101186307127954) true = box11145_5_gram8_right := by decide +kernel

private def box11145_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_5_gram8_left.bind (run row11145Orientation.signs 3 0x321021404031))).map Grid.toRows)
private def box11145_5_gram9_run0 : Option (Grid 12) := box11145_5_gram9_run0Rows.map Grid.ofRows
private theorem box11145_5_gram9_run0_eq : (box11145_5_gram8_left.bind (run row11145Orientation.signs 3 0x321021404031)) = box11145_5_gram9_run0 := by decide +kernel

private theorem box11145_5_gram9_run : box11145_5_gram8_left.bind (run row11145Orientation.signs 3 0x321021404031) = box11145_5_gram9_run0 :=
  box11145_5_gram9_run0_eq

private def box11145_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_5_gram9_run0 0 0 4 7 (-76205189607640) false).map Grid.toRows)
private def box11145_5_gram9_left : Option (Grid 12) := box11145_5_gram9_leftRows.map Grid.ofRows
private theorem box11145_5_gram9_left_eq : splitChild? row11145Orientation.signs box11145_5_gram9_run0 0 0 4 7 (-76205189607640) false = box11145_5_gram9_left := by decide +kernel

private def box11145_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_5_gram9_run0 0 0 4 7 (-76205189607640) true).map Grid.toRows)
private def box11145_5_gram9_right : Option (Grid 12) := box11145_5_gram9_rightRows.map Grid.ofRows
private theorem box11145_5_gram9_right_eq : splitChild? row11145Orientation.signs box11145_5_gram9_run0 0 0 4 7 (-76205189607640) true = box11145_5_gram9_right := by decide +kernel

private def box11145_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_5_gram9_left.bind (run row11145Orientation.signs 32 0x4273724343924271726192412130321032bab3a9b3a8ba97b897a89793873294b2742174978391a2934272612130321032a9938792a3978393422130321032a99387978393422130321032a9938797839342213032a993879783934292b6a26492a396bab2a6a276a176a6747264))).map Grid.toRows)
private def box11145_5_gram10_run0 : Option (Grid 12) := box11145_5_gram10_run0Rows.map Grid.ofRows
private theorem box11145_5_gram10_run0_eq : (box11145_5_gram9_left.bind (run row11145Orientation.signs 32 0x4273724343924271726192412130321032bab3a9b3a8ba97b897a89793873294b2742174978391a2934272612130321032a9938792a3978393422130321032a99387978393422130321032a9938797839342213032a993879783934292b6a26492a396bab2a6a276a176a6747264)) = box11145_5_gram10_run0 := by decide +kernel

private def box11145_5_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_5_gram10_run0.bind (run row11145Orientation.signs 23 0x4273724343924271726192412130321032bab3a9b3a8ba97b897a89793873294b2742174978391a2934272612130))).map Grid.toRows)
private def box11145_5_gram10_run32 : Option (Grid 12) := box11145_5_gram10_run32Rows.map Grid.ofRows
private theorem box11145_5_gram10_run32_eq : (box11145_5_gram10_run0.bind (run row11145Orientation.signs 23 0x4273724343924271726192412130321032bab3a9b3a8ba97b897a89793873294b2742174978391a2934272612130)) = box11145_5_gram10_run32 := by decide +kernel

private theorem box11145_5_gram10_run : box11145_5_gram9_left.bind (run row11145Orientation.signs 55 0x4273724343924271726192412130321032bab3a9b3a8ba97b897a89793873294b2742174978391a2934272612130321032a9938792a3978393422130321032a99387978393422130321032a9938797839342213032a993879783934292b6a26492a396bab2a6a276a176a6747264) = box11145_5_gram10_run32 :=
  run_from_eq row11145Orientation.signs 32 23 0x4273724343924271726192412130321032bab3a9b3a8ba97b897a89793873294b2742174978391a2934272612130321032a9938792a3978393422130321032a99387978393422130321032a9938797839342213032a993879783934292b6a26492a396bab2a6a276a176a6747264 box11145_5_gram10_run0_eq (box11145_5_gram10_run32_eq)

def box11145_5_gram10 : Tree 12 := .close 55 0x4273724343924271726192412130321032bab3a9b3a8ba97b897a89793873294b2742174978391a2934272612130321032a9938792a3978393422130321032a99387978393422130321032a9938797839342213032a993879783934292b6a26492a396bab2a6a276a176a6747264
private theorem box11145_5_gram10_checked : box11145_5_gram10.checkToFrom row11145Orientation.signs (fun _ => false) box11145_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box11145_5_gram10_run (by decide +kernel)

private def box11145_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_5_gram9_right.bind (run row11145Orientation.signs 2 0xa065a674))).map Grid.toRows)
private def box11145_5_gram11_run0 : Option (Grid 12) := box11145_5_gram11_run0Rows.map Grid.ofRows
private theorem box11145_5_gram11_run0_eq : (box11145_5_gram9_right.bind (run row11145Orientation.signs 2 0xa065a674)) = box11145_5_gram11_run0 := by decide +kernel

private theorem box11145_5_gram11_run : box11145_5_gram9_right.bind (run row11145Orientation.signs 2 0xa065a674) = box11145_5_gram11_run0 :=
  box11145_5_gram11_run0_eq

def box11145_5_gram11 : Tree 12 := .close 2 0xa065a674
private theorem box11145_5_gram11_checked : box11145_5_gram11.checkToFrom row11145Orientation.signs (fun _ => false) box11145_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box11145_5_gram11_run (by decide +kernel)

def box11145_5_gram9 : Tree 12 := .split 3 0x321021404031 4 7 (-76205189607640) box11145_5_gram10 box11145_5_gram11
private theorem box11145_5_gram9_checked : box11145_5_gram9.checkToFrom row11145Orientation.signs (fun _ => false) box11145_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box11145_5_gram9_run box11145_5_gram9_left_eq box11145_5_gram9_right_eq box11145_5_gram10_checked box11145_5_gram11_checked

private def box11145_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_5_gram8_right.bind (run row11145Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11145_5_gram12_run0 : Option (Grid 12) := box11145_5_gram12_run0Rows.map Grid.ofRows
private theorem box11145_5_gram12_run0_eq : (box11145_5_gram8_right.bind (run row11145Orientation.signs 1 0x3041)) = box11145_5_gram12_run0 := by decide +kernel

private theorem box11145_5_gram12_run : box11145_5_gram8_right.bind (run row11145Orientation.signs 1 0x3041) = box11145_5_gram12_run0 :=
  box11145_5_gram12_run0_eq

def box11145_5_gram12 : Tree 12 := .close 1 0x3041
private theorem box11145_5_gram12_checked : box11145_5_gram12.checkToFrom row11145Orientation.signs (fun _ => false) box11145_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box11145_5_gram12_run (by decide +kernel)

def box11145_5_gram8 : Tree 12 := .split 2 0xb4a7b476 3 4 (101186307127954) box11145_5_gram9 box11145_5_gram12
private theorem box11145_5_gram8_checked : box11145_5_gram8.checkToFrom row11145Orientation.signs (fun _ => false) box11145_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box11145_5_gram8_run box11145_5_gram8_left_eq box11145_5_gram8_right_eq box11145_5_gram9_checked box11145_5_gram12_checked

def box11145_5_gram0 : Tree 12 := .split 15 0xb387938797baba97b89797baba9797baba9797baba753210726192412140 4 7 (-117655080447313) box11145_5_gram1 box11145_5_gram8
private theorem box11145_5_gram0_checked : box11145_5_gram0.checkToFrom row11145Orientation.signs (fun _ => false) box11145_5_start = true :=
  Tree.checkToFrom_split_eq box11145_5_gram0_run box11145_5_gram0_left_eq box11145_5_gram0_right_eq box11145_5_gram1_checked box11145_5_gram8_checked

def box11145_5 : CoherenceTree 12 := .box box11145_5_gram0

theorem box11145_5_checked : box11145_5.withAngles row11145Pattern row11145Orientation.signs row11145Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11145Pattern) (s := row11145Orientation.signs) (cuts := row11145Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box11145_5_gram0)
    box11145_5_start_eq box11145_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
