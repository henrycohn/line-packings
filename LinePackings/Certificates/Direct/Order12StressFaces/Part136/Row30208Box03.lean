module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30208Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30208Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30208 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30208_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30208Pattern row30208Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box30208_3_start : Option (Grid 12) := box30208_3_startRows.map Grid.ofRows
private theorem box30208_3_start_eq : (some (angleStart row30208Pattern row30208Cuts (204896190859312, 205265626766245))) = box30208_3_start := by decide +kernel

private def box30208_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_3_start.bind (run row30208Orientation.signs 29 0xba87608787ba85b7ba87a1b571b5b2a582a5a683768393b187ba75a8b3a885b7a3b7ba8787ba75a8b3a885b7ba8787ba75ba75a8ba87619487b3))).map Grid.toRows)
private def box30208_3_gram0_run0 : Option (Grid 12) := box30208_3_gram0_run0Rows.map Grid.ofRows
private theorem box30208_3_gram0_run0_eq : (box30208_3_start.bind (run row30208Orientation.signs 29 0xba87608787ba85b7ba87a1b571b5b2a582a5a683768393b187ba75a8b3a885b7a3b7ba8787ba75a8b3a885b7ba8787ba75ba75a8ba87619487b3)) = box30208_3_gram0_run0 := by decide +kernel

private theorem box30208_3_gram0_run : box30208_3_start.bind (run row30208Orientation.signs 29 0xba87608787ba85b7ba87a1b571b5b2a582a5a683768393b187ba75a8b3a885b7a3b7ba8787ba75a8b3a885b7ba8787ba75ba75a8ba87619487b3) = box30208_3_gram0_run0 :=
  box30208_3_gram0_run0_eq

private def box30208_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_3_gram0_run0 0 0 8 9 (115565750559221) false).map Grid.toRows)
private def box30208_3_gram0_left : Option (Grid 12) := box30208_3_gram0_leftRows.map Grid.ofRows
private theorem box30208_3_gram0_left_eq : splitChild? row30208Orientation.signs box30208_3_gram0_run0 0 0 8 9 (115565750559221) false = box30208_3_gram0_left := by decide +kernel

private def box30208_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_3_gram0_run0 0 0 8 9 (115565750559221) true).map Grid.toRows)
private def box30208_3_gram0_right : Option (Grid 12) := box30208_3_gram0_rightRows.map Grid.ofRows
private theorem box30208_3_gram0_right_eq : splitChild? row30208Orientation.signs box30208_3_gram0_run0 0 0 8 9 (115565750559221) true = box30208_3_gram0_right := by decide +kernel

private def box30208_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_3_gram0_left.bind (run row30208Orientation.signs 11 0x21baa198a697618498ba81b9a9b882b585948194a984))).map Grid.toRows)
private def box30208_3_gram1_run0 : Option (Grid 12) := box30208_3_gram1_run0Rows.map Grid.ofRows
private theorem box30208_3_gram1_run0_eq : (box30208_3_gram0_left.bind (run row30208Orientation.signs 11 0x21baa198a697618498ba81b9a9b882b585948194a984)) = box30208_3_gram1_run0 := by decide +kernel

private theorem box30208_3_gram1_run : box30208_3_gram0_left.bind (run row30208Orientation.signs 11 0x21baa198a697618498ba81b9a9b882b585948194a984) = box30208_3_gram1_run0 :=
  box30208_3_gram1_run0_eq

private def box30208_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_3_gram1_run0 0 0 3 9 (-100736906552608) false).map Grid.toRows)
private def box30208_3_gram1_left : Option (Grid 12) := box30208_3_gram1_leftRows.map Grid.ofRows
private theorem box30208_3_gram1_left_eq : splitChild? row30208Orientation.signs box30208_3_gram1_run0 0 0 3 9 (-100736906552608) false = box30208_3_gram1_left := by decide +kernel

private def box30208_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_3_gram1_run0 0 0 3 9 (-100736906552608) true).map Grid.toRows)
private def box30208_3_gram1_right : Option (Grid 12) := box30208_3_gram1_rightRows.map Grid.ofRows
private theorem box30208_3_gram1_right_eq : splitChild? row30208Orientation.signs box30208_3_gram1_run0 0 0 3 9 (-100736906552608) true = box30208_3_gram1_right := by decide +kernel

private def box30208_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_3_gram1_left.bind (run row30208Orientation.signs 32 0xa973a963a3b2b3a2ba32a6b1b691b3916130619832963196a1868164b2a393b16130312032ba31ba21ba92a8a19882a6329682b58164b2a392a382a393b1b39161303120321032ba31baa397b391))).map Grid.toRows)
private def box30208_3_gram2_run0 : Option (Grid 12) := box30208_3_gram2_run0Rows.map Grid.ofRows
private theorem box30208_3_gram2_run0_eq : (box30208_3_gram1_left.bind (run row30208Orientation.signs 32 0xa973a963a3b2b3a2ba32a6b1b691b3916130619832963196a1868164b2a393b16130312032ba31ba21ba92a8a19882a6329682b58164b2a392a382a393b1b39161303120321032ba31baa397b391)) = box30208_3_gram2_run0 := by decide +kernel

private def box30208_3_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_3_gram2_run0.bind (run row30208Orientation.signs 7 0xa973a963a3b2b3a2ba32a6b1b691))).map Grid.toRows)
private def box30208_3_gram2_run32 : Option (Grid 12) := box30208_3_gram2_run32Rows.map Grid.ofRows
private theorem box30208_3_gram2_run32_eq : (box30208_3_gram2_run0.bind (run row30208Orientation.signs 7 0xa973a963a3b2b3a2ba32a6b1b691)) = box30208_3_gram2_run32 := by decide +kernel

private theorem box30208_3_gram2_run : box30208_3_gram1_left.bind (run row30208Orientation.signs 39 0xa973a963a3b2b3a2ba32a6b1b691b3916130619832963196a1868164b2a393b16130312032ba31ba21ba92a8a19882a6329682b58164b2a392a382a393b1b39161303120321032ba31baa397b391) = box30208_3_gram2_run32 :=
  run_from_eq row30208Orientation.signs 32 7 0xa973a963a3b2b3a2ba32a6b1b691b3916130619832963196a1868164b2a393b16130312032ba31ba21ba92a8a19882a6329682b58164b2a392a382a393b1b39161303120321032ba31baa397b391 box30208_3_gram2_run0_eq (box30208_3_gram2_run32_eq)

def box30208_3_gram2 : Tree 12 := .close 39 0xa973a963a3b2b3a2ba32a6b1b691b3916130619832963196a1868164b2a393b16130312032ba31ba21ba92a8a19882a6329682b58164b2a392a382a393b1b39161303120321032ba31baa397b391
private theorem box30208_3_gram2_checked : box30208_3_gram2.checkToFrom row30208Orientation.signs (fun _ => false) box30208_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box30208_3_gram2_run (by decide +kernel)

private theorem box30208_3_gram3_run : box30208_3_gram1_right.bind (run row30208Orientation.signs 0 0x0) = box30208_3_gram1_right :=
  run_from_zero row30208Orientation.signs 0 box30208_3_gram1_right

private def box30208_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_3_gram1_right 0 0 3 9 (-58782585854625) false).map Grid.toRows)
private def box30208_3_gram3_left : Option (Grid 12) := box30208_3_gram3_leftRows.map Grid.ofRows
private theorem box30208_3_gram3_left_eq : splitChild? row30208Orientation.signs box30208_3_gram1_right 0 0 3 9 (-58782585854625) false = box30208_3_gram3_left := by decide +kernel

private def box30208_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_3_gram1_right 0 0 3 9 (-58782585854625) true).map Grid.toRows)
private def box30208_3_gram3_right : Option (Grid 12) := box30208_3_gram3_rightRows.map Grid.ofRows
private theorem box30208_3_gram3_right_eq : splitChild? row30208Orientation.signs box30208_3_gram1_right 0 0 3 9 (-58782585854625) true = box30208_3_gram3_right := by decide +kernel

private def box30208_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_3_gram3_left.bind (run row30208Orientation.signs 19 0x61a4a18661a48164612021baa1868164612021baa186816461206032329692a882a6a6977693))).map Grid.toRows)
private def box30208_3_gram4_run0 : Option (Grid 12) := box30208_3_gram4_run0Rows.map Grid.ofRows
private theorem box30208_3_gram4_run0_eq : (box30208_3_gram3_left.bind (run row30208Orientation.signs 19 0x61a4a18661a48164612021baa1868164612021baa186816461206032329692a882a6a6977693)) = box30208_3_gram4_run0 := by decide +kernel

private theorem box30208_3_gram4_run : box30208_3_gram3_left.bind (run row30208Orientation.signs 19 0x61a4a18661a48164612021baa1868164612021baa186816461206032329692a882a6a6977693) = box30208_3_gram4_run0 :=
  box30208_3_gram4_run0_eq

private def box30208_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_3_gram4_run0 0 0 8 9 (79307930837690) false).map Grid.toRows)
private def box30208_3_gram4_left : Option (Grid 12) := box30208_3_gram4_leftRows.map Grid.ofRows
private theorem box30208_3_gram4_left_eq : splitChild? row30208Orientation.signs box30208_3_gram4_run0 0 0 8 9 (79307930837690) false = box30208_3_gram4_left := by decide +kernel

private def box30208_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_3_gram4_run0 0 0 8 9 (79307930837690) true).map Grid.toRows)
private def box30208_3_gram4_right : Option (Grid 12) := box30208_3_gram4_rightRows.map Grid.ofRows
private theorem box30208_3_gram4_right_eq : splitChild? row30208Orientation.signs box30208_3_gram4_run0 0 0 8 9 (79307930837690) true = box30208_3_gram4_right := by decide +kernel

private def box30208_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_3_gram4_left.bind (run row30208Orientation.signs 4 0x41baba98b498a984))).map Grid.toRows)
private def box30208_3_gram5_run0 : Option (Grid 12) := box30208_3_gram5_run0Rows.map Grid.ofRows
private theorem box30208_3_gram5_run0_eq : (box30208_3_gram4_left.bind (run row30208Orientation.signs 4 0x41baba98b498a984)) = box30208_3_gram5_run0 := by decide +kernel

private theorem box30208_3_gram5_run : box30208_3_gram4_left.bind (run row30208Orientation.signs 4 0x41baba98b498a984) = box30208_3_gram5_run0 :=
  box30208_3_gram5_run0_eq

def box30208_3_gram5 : Tree 12 := .close 4 0x41baba98b498a984
private theorem box30208_3_gram5_checked : box30208_3_gram5.checkToFrom row30208Orientation.signs (fun _ => false) box30208_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box30208_3_gram5_run (by decide +kernel)

private def box30208_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_3_gram4_right.bind (run row30208Orientation.signs 32 0x81a6819691a461a48164a96264a1a641612092a821b782a661a4a1646032a6b1b6917120612071ba72a821b772963296a186718671a481646032612087ba74ba21ba92a872a87296329682b5b2a5ba9492a8b498))).map Grid.toRows)
private def box30208_3_gram6_run0 : Option (Grid 12) := box30208_3_gram6_run0Rows.map Grid.ofRows
private theorem box30208_3_gram6_run0_eq : (box30208_3_gram4_right.bind (run row30208Orientation.signs 32 0x81a6819691a461a48164a96264a1a641612092a821b782a661a4a1646032a6b1b6917120612071ba72a821b772963296a186718671a481646032612087ba74ba21ba92a872a87296329682b5b2a5ba9492a8b498)) = box30208_3_gram6_run0 := by decide +kernel

private def box30208_3_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_3_gram6_run0.bind (run row30208Orientation.signs 10 0x81a6819691a461a48164a96264a1a641612092a8))).map Grid.toRows)
private def box30208_3_gram6_run32 : Option (Grid 12) := box30208_3_gram6_run32Rows.map Grid.ofRows
private theorem box30208_3_gram6_run32_eq : (box30208_3_gram6_run0.bind (run row30208Orientation.signs 10 0x81a6819691a461a48164a96264a1a641612092a8)) = box30208_3_gram6_run32 := by decide +kernel

private theorem box30208_3_gram6_run : box30208_3_gram4_right.bind (run row30208Orientation.signs 42 0x81a6819691a461a48164a96264a1a641612092a821b782a661a4a1646032a6b1b6917120612071ba72a821b772963296a186718671a481646032612087ba74ba21ba92a872a87296329682b5b2a5ba9492a8b498) = box30208_3_gram6_run32 :=
  run_from_eq row30208Orientation.signs 32 10 0x81a6819691a461a48164a96264a1a641612092a821b782a661a4a1646032a6b1b6917120612071ba72a821b772963296a186718671a481646032612087ba74ba21ba92a872a87296329682b5b2a5ba9492a8b498 box30208_3_gram6_run0_eq (box30208_3_gram6_run32_eq)

def box30208_3_gram6 : Tree 12 := .close 42 0x81a6819691a461a48164a96264a1a641612092a821b782a661a4a1646032a6b1b6917120612071ba72a821b772963296a186718671a481646032612087ba74ba21ba92a872a87296329682b5b2a5ba9492a8b498
private theorem box30208_3_gram6_checked : box30208_3_gram6.checkToFrom row30208Orientation.signs (fun _ => false) box30208_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box30208_3_gram6_run (by decide +kernel)

def box30208_3_gram4 : Tree 12 := .split 19 0x61a4a18661a48164612021baa1868164612021baa186816461206032329692a882a6a6977693 8 9 (79307930837690) box30208_3_gram5 box30208_3_gram6
private theorem box30208_3_gram4_checked : box30208_3_gram4.checkToFrom row30208Orientation.signs (fun _ => false) box30208_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box30208_3_gram4_run box30208_3_gram4_left_eq box30208_3_gram4_right_eq box30208_3_gram5_checked box30208_3_gram6_checked

private def box30208_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_3_gram3_right.bind (run row30208Orientation.signs 2 0x93767693))).map Grid.toRows)
private def box30208_3_gram7_run0 : Option (Grid 12) := box30208_3_gram7_run0Rows.map Grid.ofRows
private theorem box30208_3_gram7_run0_eq : (box30208_3_gram3_right.bind (run row30208Orientation.signs 2 0x93767693)) = box30208_3_gram7_run0 := by decide +kernel

private theorem box30208_3_gram7_run : box30208_3_gram3_right.bind (run row30208Orientation.signs 2 0x93767693) = box30208_3_gram7_run0 :=
  box30208_3_gram7_run0_eq

def box30208_3_gram7 : Tree 12 := .close 2 0x93767693
private theorem box30208_3_gram7_checked : box30208_3_gram7.checkToFrom row30208Orientation.signs (fun _ => false) box30208_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box30208_3_gram7_run (by decide +kernel)

def box30208_3_gram3 : Tree 12 := .split 0 0x0 3 9 (-58782585854625) box30208_3_gram4 box30208_3_gram7
private theorem box30208_3_gram3_checked : box30208_3_gram3.checkToFrom row30208Orientation.signs (fun _ => false) box30208_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box30208_3_gram3_run box30208_3_gram3_left_eq box30208_3_gram3_right_eq box30208_3_gram4_checked box30208_3_gram7_checked

def box30208_3_gram1 : Tree 12 := .split 11 0x21baa198a697618498ba81b9a9b882b585948194a984 3 9 (-100736906552608) box30208_3_gram2 box30208_3_gram3
private theorem box30208_3_gram1_checked : box30208_3_gram1.checkToFrom row30208Orientation.signs (fun _ => false) box30208_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box30208_3_gram1_run box30208_3_gram1_left_eq box30208_3_gram1_right_eq box30208_3_gram2_checked box30208_3_gram3_checked

private def box30208_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_3_gram0_right.bind (run row30208Orientation.signs 1 0xa987))).map Grid.toRows)
private def box30208_3_gram8_run0 : Option (Grid 12) := box30208_3_gram8_run0Rows.map Grid.ofRows
private theorem box30208_3_gram8_run0_eq : (box30208_3_gram0_right.bind (run row30208Orientation.signs 1 0xa987)) = box30208_3_gram8_run0 := by decide +kernel

private theorem box30208_3_gram8_run : box30208_3_gram0_right.bind (run row30208Orientation.signs 1 0xa987) = box30208_3_gram8_run0 :=
  box30208_3_gram8_run0_eq

private def box30208_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_3_gram8_run0 0 0 3 9 (-75783929015072) false).map Grid.toRows)
private def box30208_3_gram8_left : Option (Grid 12) := box30208_3_gram8_leftRows.map Grid.ofRows
private theorem box30208_3_gram8_left_eq : splitChild? row30208Orientation.signs box30208_3_gram8_run0 0 0 3 9 (-75783929015072) false = box30208_3_gram8_left := by decide +kernel

private def box30208_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_3_gram8_run0 0 0 3 9 (-75783929015072) true).map Grid.toRows)
private def box30208_3_gram8_right : Option (Grid 12) := box30208_3_gram8_rightRows.map Grid.ofRows
private theorem box30208_3_gram8_right_eq : splitChild? row30208Orientation.signs box30208_3_gram8_run0 0 0 3 9 (-75783929015072) true = box30208_3_gram8_right := by decide +kernel

private theorem box30208_3_gram9_run : box30208_3_gram8_left.bind (run row30208Orientation.signs 0 0x0) = box30208_3_gram8_left :=
  run_from_zero row30208Orientation.signs 0 box30208_3_gram8_left

private def box30208_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_3_gram8_left 0 0 8 9 (156734138180898) false).map Grid.toRows)
private def box30208_3_gram9_left : Option (Grid 12) := box30208_3_gram9_leftRows.map Grid.ofRows
private theorem box30208_3_gram9_left_eq : splitChild? row30208Orientation.signs box30208_3_gram8_left 0 0 8 9 (156734138180898) false = box30208_3_gram9_left := by decide +kernel

private def box30208_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_3_gram8_left 0 0 8 9 (156734138180898) true).map Grid.toRows)
private def box30208_3_gram9_right : Option (Grid 12) := box30208_3_gram9_rightRows.map Grid.ofRows
private theorem box30208_3_gram9_right_eq : splitChild? row30208Orientation.signs box30208_3_gram8_left 0 0 8 9 (156734138180898) true = box30208_3_gram9_right := by decide +kernel

private theorem box30208_3_gram10_run : box30208_3_gram9_left.bind (run row30208Orientation.signs 0 0x0) = box30208_3_gram9_left :=
  run_from_zero row30208Orientation.signs 0 box30208_3_gram9_left

private def box30208_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_3_gram9_left 0 0 3 9 (-105261760944287) false).map Grid.toRows)
private def box30208_3_gram10_left : Option (Grid 12) := box30208_3_gram10_leftRows.map Grid.ofRows
private theorem box30208_3_gram10_left_eq : splitChild? row30208Orientation.signs box30208_3_gram9_left 0 0 3 9 (-105261760944287) false = box30208_3_gram10_left := by decide +kernel

private def box30208_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_3_gram9_left 0 0 3 9 (-105261760944287) true).map Grid.toRows)
private def box30208_3_gram10_right : Option (Grid 12) := box30208_3_gram10_rightRows.map Grid.ofRows
private theorem box30208_3_gram10_right_eq : splitChild? row30208Orientation.signs box30208_3_gram9_left 0 0 3 9 (-105261760944287) true = box30208_3_gram10_right := by decide +kernel

private def box30208_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_3_gram10_left.bind (run row30208Orientation.signs 1 0x9083))).map Grid.toRows)
private def box30208_3_gram11_run0 : Option (Grid 12) := box30208_3_gram11_run0Rows.map Grid.ofRows
private theorem box30208_3_gram11_run0_eq : (box30208_3_gram10_left.bind (run row30208Orientation.signs 1 0x9083)) = box30208_3_gram11_run0 := by decide +kernel

private theorem box30208_3_gram11_run : box30208_3_gram10_left.bind (run row30208Orientation.signs 1 0x9083) = box30208_3_gram11_run0 :=
  box30208_3_gram11_run0_eq

def box30208_3_gram11 : Tree 12 := .close 1 0x9083
private theorem box30208_3_gram11_checked : box30208_3_gram11.checkToFrom row30208Orientation.signs (fun _ => false) box30208_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box30208_3_gram11_run (by decide +kernel)

private def box30208_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_3_gram10_right.bind (run row30208Orientation.signs 5 0x60878793769380939063))).map Grid.toRows)
private def box30208_3_gram12_run0 : Option (Grid 12) := box30208_3_gram12_run0Rows.map Grid.ofRows
private theorem box30208_3_gram12_run0_eq : (box30208_3_gram10_right.bind (run row30208Orientation.signs 5 0x60878793769380939063)) = box30208_3_gram12_run0 := by decide +kernel

private theorem box30208_3_gram12_run : box30208_3_gram10_right.bind (run row30208Orientation.signs 5 0x60878793769380939063) = box30208_3_gram12_run0 :=
  box30208_3_gram12_run0_eq

private def box30208_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_3_gram12_run0 0 0 8 9 (136149944370059) false).map Grid.toRows)
private def box30208_3_gram12_left : Option (Grid 12) := box30208_3_gram12_leftRows.map Grid.ofRows
private theorem box30208_3_gram12_left_eq : splitChild? row30208Orientation.signs box30208_3_gram12_run0 0 0 8 9 (136149944370059) false = box30208_3_gram12_left := by decide +kernel

private def box30208_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_3_gram12_run0 0 0 8 9 (136149944370059) true).map Grid.toRows)
private def box30208_3_gram12_right : Option (Grid 12) := box30208_3_gram12_rightRows.map Grid.ofRows
private theorem box30208_3_gram12_right_eq : splitChild? row30208Orientation.signs box30208_3_gram12_run0 0 0 8 9 (136149944370059) true = box30208_3_gram12_right := by decide +kernel

private def box30208_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_3_gram12_left.bind (run row30208Orientation.signs 5 0xa1b481b9a9b8b4988194))).map Grid.toRows)
private def box30208_3_gram13_run0 : Option (Grid 12) := box30208_3_gram13_run0Rows.map Grid.ofRows
private theorem box30208_3_gram13_run0_eq : (box30208_3_gram12_left.bind (run row30208Orientation.signs 5 0xa1b481b9a9b8b4988194)) = box30208_3_gram13_run0 := by decide +kernel

private theorem box30208_3_gram13_run : box30208_3_gram12_left.bind (run row30208Orientation.signs 5 0xa1b481b9a9b8b4988194) = box30208_3_gram13_run0 :=
  box30208_3_gram13_run0_eq

private def box30208_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_3_gram13_run0 0 0 3 9 (-90522844979680) false).map Grid.toRows)
private def box30208_3_gram13_left : Option (Grid 12) := box30208_3_gram13_leftRows.map Grid.ofRows
private theorem box30208_3_gram13_left_eq : splitChild? row30208Orientation.signs box30208_3_gram13_run0 0 0 3 9 (-90522844979680) false = box30208_3_gram13_left := by decide +kernel

private def box30208_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_3_gram13_run0 0 0 3 9 (-90522844979680) true).map Grid.toRows)
private def box30208_3_gram13_right : Option (Grid 12) := box30208_3_gram13_rightRows.map Grid.ofRows
private theorem box30208_3_gram13_right_eq : splitChild? row30208Orientation.signs box30208_3_gram13_run0 0 0 3 9 (-90522844979680) true = box30208_3_gram13_right := by decide +kernel

private def box30208_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_3_gram13_left.bind (run row30208Orientation.signs 18 0x9631319091306130312032ba31ba21ba61b9b398a397ba87a987b6876087879390839063))).map Grid.toRows)
private def box30208_3_gram14_run0 : Option (Grid 12) := box30208_3_gram14_run0Rows.map Grid.ofRows
private theorem box30208_3_gram14_run0_eq : (box30208_3_gram13_left.bind (run row30208Orientation.signs 18 0x9631319091306130312032ba31ba21ba61b9b398a397ba87a987b6876087879390839063)) = box30208_3_gram14_run0 := by decide +kernel

private theorem box30208_3_gram14_run : box30208_3_gram13_left.bind (run row30208Orientation.signs 18 0x9631319091306130312032ba31ba21ba61b9b398a397ba87a987b6876087879390839063) = box30208_3_gram14_run0 :=
  box30208_3_gram14_run0_eq

def box30208_3_gram14 : Tree 12 := .close 18 0x9631319091306130312032ba31ba21ba61b9b398a397ba87a987b6876087879390839063
private theorem box30208_3_gram14_checked : box30208_3_gram14.checkToFrom row30208Orientation.signs (fun _ => false) box30208_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box30208_3_gram14_run (by decide +kernel)

private def box30208_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_3_gram13_right.bind (run row30208Orientation.signs 32 0x91a771a4a93274919230712072a821b7729632969286718671a461a48270612021ba72a8608782a6a1868093906370638270612074ba21ba74b8a697a397ba87a987608772968793769380939063))).map Grid.toRows)
private def box30208_3_gram15_run0 : Option (Grid 12) := box30208_3_gram15_run0Rows.map Grid.ofRows
private theorem box30208_3_gram15_run0_eq : (box30208_3_gram13_right.bind (run row30208Orientation.signs 32 0x91a771a4a93274919230712072a821b7729632969286718671a461a48270612021ba72a8608782a6a1868093906370638270612074ba21ba74b8a697a397ba87a987608772968793769380939063)) = box30208_3_gram15_run0 := by decide +kernel

private def box30208_3_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_3_gram15_run0.bind (run row30208Orientation.signs 7 0x91a771a4a93274919230712072a8))).map Grid.toRows)
private def box30208_3_gram15_run32 : Option (Grid 12) := box30208_3_gram15_run32Rows.map Grid.ofRows
private theorem box30208_3_gram15_run32_eq : (box30208_3_gram15_run0.bind (run row30208Orientation.signs 7 0x91a771a4a93274919230712072a8)) = box30208_3_gram15_run32 := by decide +kernel

private theorem box30208_3_gram15_run : box30208_3_gram13_right.bind (run row30208Orientation.signs 39 0x91a771a4a93274919230712072a821b7729632969286718671a461a48270612021ba72a8608782a6a1868093906370638270612074ba21ba74b8a697a397ba87a987608772968793769380939063) = box30208_3_gram15_run32 :=
  run_from_eq row30208Orientation.signs 32 7 0x91a771a4a93274919230712072a821b7729632969286718671a461a48270612021ba72a8608782a6a1868093906370638270612074ba21ba74b8a697a397ba87a987608772968793769380939063 box30208_3_gram15_run0_eq (box30208_3_gram15_run32_eq)

def box30208_3_gram15 : Tree 12 := .close 39 0x91a771a4a93274919230712072a821b7729632969286718671a461a48270612021ba72a8608782a6a1868093906370638270612074ba21ba74b8a697a397ba87a987608772968793769380939063
private theorem box30208_3_gram15_checked : box30208_3_gram15.checkToFrom row30208Orientation.signs (fun _ => false) box30208_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box30208_3_gram15_run (by decide +kernel)

def box30208_3_gram13 : Tree 12 := .split 5 0xa1b481b9a9b8b4988194 3 9 (-90522844979680) box30208_3_gram14 box30208_3_gram15
private theorem box30208_3_gram13_checked : box30208_3_gram13.checkToFrom row30208Orientation.signs (fun _ => false) box30208_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box30208_3_gram13_run box30208_3_gram13_left_eq box30208_3_gram13_right_eq box30208_3_gram14_checked box30208_3_gram15_checked

private def box30208_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_3_gram12_right.bind (run row30208Orientation.signs 1 0x9083))).map Grid.toRows)
private def box30208_3_gram16_run0 : Option (Grid 12) := box30208_3_gram16_run0Rows.map Grid.ofRows
private theorem box30208_3_gram16_run0_eq : (box30208_3_gram12_right.bind (run row30208Orientation.signs 1 0x9083)) = box30208_3_gram16_run0 := by decide +kernel

private theorem box30208_3_gram16_run : box30208_3_gram12_right.bind (run row30208Orientation.signs 1 0x9083) = box30208_3_gram16_run0 :=
  box30208_3_gram16_run0_eq

def box30208_3_gram16 : Tree 12 := .close 1 0x9083
private theorem box30208_3_gram16_checked : box30208_3_gram16.checkToFrom row30208Orientation.signs (fun _ => false) box30208_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box30208_3_gram16_run (by decide +kernel)

def box30208_3_gram12 : Tree 12 := .split 5 0x60878793769380939063 8 9 (136149944370059) box30208_3_gram13 box30208_3_gram16
private theorem box30208_3_gram12_checked : box30208_3_gram12.checkToFrom row30208Orientation.signs (fun _ => false) box30208_3_gram10_right = true :=
  Tree.checkToFrom_split_eq box30208_3_gram12_run box30208_3_gram12_left_eq box30208_3_gram12_right_eq box30208_3_gram13_checked box30208_3_gram16_checked

def box30208_3_gram10 : Tree 12 := .split 0 0x0 3 9 (-105261760944287) box30208_3_gram11 box30208_3_gram12
private theorem box30208_3_gram10_checked : box30208_3_gram10.checkToFrom row30208Orientation.signs (fun _ => false) box30208_3_gram9_left = true :=
  Tree.checkToFrom_split_eq box30208_3_gram10_run box30208_3_gram10_left_eq box30208_3_gram10_right_eq box30208_3_gram11_checked box30208_3_gram12_checked

private def box30208_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_3_gram9_right.bind (run row30208Orientation.signs 1 0x9083))).map Grid.toRows)
private def box30208_3_gram17_run0 : Option (Grid 12) := box30208_3_gram17_run0Rows.map Grid.ofRows
private theorem box30208_3_gram17_run0_eq : (box30208_3_gram9_right.bind (run row30208Orientation.signs 1 0x9083)) = box30208_3_gram17_run0 := by decide +kernel

private theorem box30208_3_gram17_run : box30208_3_gram9_right.bind (run row30208Orientation.signs 1 0x9083) = box30208_3_gram17_run0 :=
  box30208_3_gram17_run0_eq

def box30208_3_gram17 : Tree 12 := .close 1 0x9083
private theorem box30208_3_gram17_checked : box30208_3_gram17.checkToFrom row30208Orientation.signs (fun _ => false) box30208_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box30208_3_gram17_run (by decide +kernel)

def box30208_3_gram9 : Tree 12 := .split 0 0x0 8 9 (156734138180898) box30208_3_gram10 box30208_3_gram17
private theorem box30208_3_gram9_checked : box30208_3_gram9.checkToFrom row30208Orientation.signs (fun _ => false) box30208_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box30208_3_gram9_run box30208_3_gram9_left_eq box30208_3_gram9_right_eq box30208_3_gram10_checked box30208_3_gram17_checked

private def box30208_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_3_gram8_right.bind (run row30208Orientation.signs 3 0x937676939073))).map Grid.toRows)
private def box30208_3_gram18_run0 : Option (Grid 12) := box30208_3_gram18_run0Rows.map Grid.ofRows
private theorem box30208_3_gram18_run0_eq : (box30208_3_gram8_right.bind (run row30208Orientation.signs 3 0x937676939073)) = box30208_3_gram18_run0 := by decide +kernel

private theorem box30208_3_gram18_run : box30208_3_gram8_right.bind (run row30208Orientation.signs 3 0x937676939073) = box30208_3_gram18_run0 :=
  box30208_3_gram18_run0_eq

private def box30208_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_3_gram18_run0 0 0 8 9 (160415688662733) false).map Grid.toRows)
private def box30208_3_gram18_left : Option (Grid 12) := box30208_3_gram18_leftRows.map Grid.ofRows
private theorem box30208_3_gram18_left_eq : splitChild? row30208Orientation.signs box30208_3_gram18_run0 0 0 8 9 (160415688662733) false = box30208_3_gram18_left := by decide +kernel

private def box30208_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_3_gram18_run0 0 0 8 9 (160415688662733) true).map Grid.toRows)
private def box30208_3_gram18_right : Option (Grid 12) := box30208_3_gram18_rightRows.map Grid.ofRows
private theorem box30208_3_gram18_right_eq : splitChild? row30208Orientation.signs box30208_3_gram18_run0 0 0 8 9 (160415688662733) true = box30208_3_gram18_right := by decide +kernel

private theorem box30208_3_gram19_run : box30208_3_gram18_left.bind (run row30208Orientation.signs 0 0x0) = box30208_3_gram18_left :=
  run_from_zero row30208Orientation.signs 0 box30208_3_gram18_left

private def box30208_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_3_gram18_left 0 0 3 9 (-50256564619742) false).map Grid.toRows)
private def box30208_3_gram19_left : Option (Grid 12) := box30208_3_gram19_leftRows.map Grid.ofRows
private theorem box30208_3_gram19_left_eq : splitChild? row30208Orientation.signs box30208_3_gram18_left 0 0 3 9 (-50256564619742) false = box30208_3_gram19_left := by decide +kernel

private def box30208_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_3_gram18_left 0 0 3 9 (-50256564619742) true).map Grid.toRows)
private def box30208_3_gram19_right : Option (Grid 12) := box30208_3_gram19_rightRows.map Grid.ofRows
private theorem box30208_3_gram19_right_eq : splitChild? row30208Orientation.signs box30208_3_gram18_left 0 0 3 9 (-50256564619742) true = box30208_3_gram19_right := by decide +kernel

private def box30208_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_3_gram19_left.bind (run row30208Orientation.signs 3 0x82a6a6977693))).map Grid.toRows)
private def box30208_3_gram20_run0 : Option (Grid 12) := box30208_3_gram20_run0Rows.map Grid.ofRows
private theorem box30208_3_gram20_run0_eq : (box30208_3_gram19_left.bind (run row30208Orientation.signs 3 0x82a6a6977693)) = box30208_3_gram20_run0 := by decide +kernel

private theorem box30208_3_gram20_run : box30208_3_gram19_left.bind (run row30208Orientation.signs 3 0x82a6a6977693) = box30208_3_gram20_run0 :=
  box30208_3_gram20_run0_eq

private def box30208_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_3_gram20_run0 0 0 8 9 (137990719610977) false).map Grid.toRows)
private def box30208_3_gram20_left : Option (Grid 12) := box30208_3_gram20_leftRows.map Grid.ofRows
private theorem box30208_3_gram20_left_eq : splitChild? row30208Orientation.signs box30208_3_gram20_run0 0 0 8 9 (137990719610977) false = box30208_3_gram20_left := by decide +kernel

private def box30208_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_3_gram20_run0 0 0 8 9 (137990719610977) true).map Grid.toRows)
private def box30208_3_gram20_right : Option (Grid 12) := box30208_3_gram20_rightRows.map Grid.ofRows
private theorem box30208_3_gram20_right_eq : splitChild? row30208Orientation.signs box30208_3_gram20_run0 0 0 8 9 (137990719610977) true = box30208_3_gram20_right := by decide +kernel

private def box30208_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_3_gram20_left.bind (run row30208Orientation.signs 32 0x2071702121707120721071a474917251712071a474917251712021b771a474917120a1b721b771a47491712021b77296928682a671a4a697a1b474baa9b874b8b498))).map Grid.toRows)
private def box30208_3_gram21_run0 : Option (Grid 12) := box30208_3_gram21_run0Rows.map Grid.ofRows
private theorem box30208_3_gram21_run0_eq : (box30208_3_gram20_left.bind (run row30208Orientation.signs 32 0x2071702121707120721071a474917251712071a474917251712021b771a474917120a1b721b771a47491712021b77296928682a671a4a697a1b474baa9b874b8b498)) = box30208_3_gram21_run0 := by decide +kernel

private def box30208_3_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_3_gram21_run0.bind (run row30208Orientation.signs 1 0x2071))).map Grid.toRows)
private def box30208_3_gram21_run32 : Option (Grid 12) := box30208_3_gram21_run32Rows.map Grid.ofRows
private theorem box30208_3_gram21_run32_eq : (box30208_3_gram21_run0.bind (run row30208Orientation.signs 1 0x2071)) = box30208_3_gram21_run32 := by decide +kernel

private theorem box30208_3_gram21_run : box30208_3_gram20_left.bind (run row30208Orientation.signs 33 0x2071702121707120721071a474917251712071a474917251712021b771a474917120a1b721b771a47491712021b77296928682a671a4a697a1b474baa9b874b8b498) = box30208_3_gram21_run32 :=
  run_from_eq row30208Orientation.signs 32 1 0x2071702121707120721071a474917251712071a474917251712021b771a474917120a1b721b771a47491712021b77296928682a671a4a697a1b474baa9b874b8b498 box30208_3_gram21_run0_eq (box30208_3_gram21_run32_eq)

def box30208_3_gram21 : Tree 12 := .close 33 0x2071702121707120721071a474917251712071a474917251712021b771a474917120a1b721b771a47491712021b77296928682a671a4a697a1b474baa9b874b8b498
private theorem box30208_3_gram21_checked : box30208_3_gram21.checkToFrom row30208Orientation.signs (fun _ => false) box30208_3_gram20_left = true :=
  Tree.checkToFrom_close_eq box30208_3_gram21_run (by decide +kernel)

private def box30208_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_3_gram20_right.bind (run row30208Orientation.signs 20 0x71a47491712072a821b7a1b571a4a8949184827074b981b974b8b498ba87a9877296928687938093))).map Grid.toRows)
private def box30208_3_gram22_run0 : Option (Grid 12) := box30208_3_gram22_run0Rows.map Grid.ofRows
private theorem box30208_3_gram22_run0_eq : (box30208_3_gram20_right.bind (run row30208Orientation.signs 20 0x71a47491712072a821b7a1b571a4a8949184827074b981b974b8b498ba87a9877296928687938093)) = box30208_3_gram22_run0 := by decide +kernel

private theorem box30208_3_gram22_run : box30208_3_gram20_right.bind (run row30208Orientation.signs 20 0x71a47491712072a821b7a1b571a4a8949184827074b981b974b8b498ba87a9877296928687938093) = box30208_3_gram22_run0 :=
  box30208_3_gram22_run0_eq

def box30208_3_gram22 : Tree 12 := .close 20 0x71a47491712072a821b7a1b571a4a8949184827074b981b974b8b498ba87a9877296928687938093
private theorem box30208_3_gram22_checked : box30208_3_gram22.checkToFrom row30208Orientation.signs (fun _ => false) box30208_3_gram20_right = true :=
  Tree.checkToFrom_close_eq box30208_3_gram22_run (by decide +kernel)

def box30208_3_gram20 : Tree 12 := .split 3 0x82a6a6977693 8 9 (137990719610977) box30208_3_gram21 box30208_3_gram22
private theorem box30208_3_gram20_checked : box30208_3_gram20.checkToFrom row30208Orientation.signs (fun _ => false) box30208_3_gram19_left = true :=
  Tree.checkToFrom_split_eq box30208_3_gram20_run box30208_3_gram20_left_eq box30208_3_gram20_right_eq box30208_3_gram21_checked box30208_3_gram22_checked

private def box30208_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_3_gram19_right.bind (run row30208Orientation.signs 1 0x9763))).map Grid.toRows)
private def box30208_3_gram23_run0 : Option (Grid 12) := box30208_3_gram23_run0Rows.map Grid.ofRows
private theorem box30208_3_gram23_run0_eq : (box30208_3_gram19_right.bind (run row30208Orientation.signs 1 0x9763)) = box30208_3_gram23_run0 := by decide +kernel

private theorem box30208_3_gram23_run : box30208_3_gram19_right.bind (run row30208Orientation.signs 1 0x9763) = box30208_3_gram23_run0 :=
  box30208_3_gram23_run0_eq

def box30208_3_gram23 : Tree 12 := .close 1 0x9763
private theorem box30208_3_gram23_checked : box30208_3_gram23.checkToFrom row30208Orientation.signs (fun _ => false) box30208_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box30208_3_gram23_run (by decide +kernel)

def box30208_3_gram19 : Tree 12 := .split 0 0x0 3 9 (-50256564619742) box30208_3_gram20 box30208_3_gram23
private theorem box30208_3_gram19_checked : box30208_3_gram19.checkToFrom row30208Orientation.signs (fun _ => false) box30208_3_gram18_left = true :=
  Tree.checkToFrom_split_eq box30208_3_gram19_run box30208_3_gram19_left_eq box30208_3_gram19_right_eq box30208_3_gram20_checked box30208_3_gram23_checked

private def box30208_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_3_gram18_right.bind (run row30208Orientation.signs 1 0x7698))).map Grid.toRows)
private def box30208_3_gram24_run0 : Option (Grid 12) := box30208_3_gram24_run0Rows.map Grid.ofRows
private theorem box30208_3_gram24_run0_eq : (box30208_3_gram18_right.bind (run row30208Orientation.signs 1 0x7698)) = box30208_3_gram24_run0 := by decide +kernel

private theorem box30208_3_gram24_run : box30208_3_gram18_right.bind (run row30208Orientation.signs 1 0x7698) = box30208_3_gram24_run0 :=
  box30208_3_gram24_run0_eq

def box30208_3_gram24 : Tree 12 := .close 1 0x7698
private theorem box30208_3_gram24_checked : box30208_3_gram24.checkToFrom row30208Orientation.signs (fun _ => false) box30208_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box30208_3_gram24_run (by decide +kernel)

def box30208_3_gram18 : Tree 12 := .split 3 0x937676939073 8 9 (160415688662733) box30208_3_gram19 box30208_3_gram24
private theorem box30208_3_gram18_checked : box30208_3_gram18.checkToFrom row30208Orientation.signs (fun _ => false) box30208_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box30208_3_gram18_run box30208_3_gram18_left_eq box30208_3_gram18_right_eq box30208_3_gram19_checked box30208_3_gram24_checked

def box30208_3_gram8 : Tree 12 := .split 1 0xa987 3 9 (-75783929015072) box30208_3_gram9 box30208_3_gram18
private theorem box30208_3_gram8_checked : box30208_3_gram8.checkToFrom row30208Orientation.signs (fun _ => false) box30208_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box30208_3_gram8_run box30208_3_gram8_left_eq box30208_3_gram8_right_eq box30208_3_gram9_checked box30208_3_gram18_checked

def box30208_3_gram0 : Tree 12 := .split 29 0xba87608787ba85b7ba87a1b571b5b2a582a5a683768393b187ba75a8b3a885b7a3b7ba8787ba75a8b3a885b7ba8787ba75ba75a8ba87619487b3 8 9 (115565750559221) box30208_3_gram1 box30208_3_gram8
private theorem box30208_3_gram0_checked : box30208_3_gram0.checkToFrom row30208Orientation.signs (fun _ => false) box30208_3_start = true :=
  Tree.checkToFrom_split_eq box30208_3_gram0_run box30208_3_gram0_left_eq box30208_3_gram0_right_eq box30208_3_gram1_checked box30208_3_gram8_checked

def box30208_3 : CoherenceTree 12 := .box box30208_3_gram0

theorem box30208_3_checked : box30208_3.withAngles row30208Pattern row30208Orientation.signs row30208Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30208Pattern) (s := row30208Orientation.signs) (cuts := row30208Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box30208_3_gram0)
    box30208_3_start_eq box30208_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
