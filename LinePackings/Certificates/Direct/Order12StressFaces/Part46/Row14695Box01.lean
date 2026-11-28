module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part46.Row14695Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part46.Row14695Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14695 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14695_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14695Pattern row14695Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box14695_1_start : Option (Grid 12) := box14695_1_startRows.map Grid.ofRows
private theorem box14695_1_start_eq : (some (angleStart row14695Pattern row14695Cuts (204157319045446, 204526754952379))) = box14695_1_start := by decide +kernel

private def box14695_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_1_start.bind (run row14695Orientation.signs 8 0xa58432606032a6974253a78140317230))).map Grid.toRows)
private def box14695_1_gram0_run0 : Option (Grid 12) := box14695_1_gram0_run0Rows.map Grid.ofRows
private theorem box14695_1_gram0_run0_eq : (box14695_1_start.bind (run row14695Orientation.signs 8 0xa58432606032a6974253a78140317230)) = box14695_1_gram0_run0 := by decide +kernel

private theorem box14695_1_gram0_run : box14695_1_start.bind (run row14695Orientation.signs 8 0xa58432606032a6974253a78140317230) = box14695_1_gram0_run0 :=
  box14695_1_gram0_run0_eq

private def box14695_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_1_gram0_run0 0 0 2 9 (-109603744591010) false).map Grid.toRows)
private def box14695_1_gram0_left : Option (Grid 12) := box14695_1_gram0_leftRows.map Grid.ofRows
private theorem box14695_1_gram0_left_eq : splitChild? row14695Orientation.signs box14695_1_gram0_run0 0 0 2 9 (-109603744591010) false = box14695_1_gram0_left := by decide +kernel

private def box14695_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_1_gram0_run0 0 0 2 9 (-109603744591010) true).map Grid.toRows)
private def box14695_1_gram0_right : Option (Grid 12) := box14695_1_gram0_rightRows.map Grid.ofRows
private theorem box14695_1_gram0_right_eq : splitChild? row14695Orientation.signs box14695_1_gram0_run0 0 0 2 9 (-109603744591010) true = box14695_1_gram0_right := by decide +kernel

private def box14695_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_1_gram0_left.bind (run row14695Orientation.signs 3 0xa297a2963290))).map Grid.toRows)
private def box14695_1_gram1_run0 : Option (Grid 12) := box14695_1_gram1_run0Rows.map Grid.ofRows
private theorem box14695_1_gram1_run0_eq : (box14695_1_gram0_left.bind (run row14695Orientation.signs 3 0xa297a2963290)) = box14695_1_gram1_run0 := by decide +kernel

private theorem box14695_1_gram1_run : box14695_1_gram0_left.bind (run row14695Orientation.signs 3 0xa297a2963290) = box14695_1_gram1_run0 :=
  box14695_1_gram1_run0_eq

private def box14695_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_1_gram1_run0 0 0 2 3 (75967611170903) false).map Grid.toRows)
private def box14695_1_gram1_left : Option (Grid 12) := box14695_1_gram1_leftRows.map Grid.ofRows
private theorem box14695_1_gram1_left_eq : splitChild? row14695Orientation.signs box14695_1_gram1_run0 0 0 2 3 (75967611170903) false = box14695_1_gram1_left := by decide +kernel

private def box14695_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_1_gram1_run0 0 0 2 3 (75967611170903) true).map Grid.toRows)
private def box14695_1_gram1_right : Option (Grid 12) := box14695_1_gram1_rightRows.map Grid.ofRows
private theorem box14695_1_gram1_right_eq : splitChild? row14695Orientation.signs box14695_1_gram1_run0 0 0 2 3 (75967611170903) true = box14695_1_gram1_right := by decide +kernel

private def box14695_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_1_gram1_left.bind (run row14695Orientation.signs 1 0x6532))).map Grid.toRows)
private def box14695_1_gram2_run0 : Option (Grid 12) := box14695_1_gram2_run0Rows.map Grid.ofRows
private theorem box14695_1_gram2_run0_eq : (box14695_1_gram1_left.bind (run row14695Orientation.signs 1 0x6532)) = box14695_1_gram2_run0 := by decide +kernel

private theorem box14695_1_gram2_run : box14695_1_gram1_left.bind (run row14695Orientation.signs 1 0x6532) = box14695_1_gram2_run0 :=
  box14695_1_gram2_run0_eq

private def box14695_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_1_gram2_run0 0 0 2 9 (-157065249771695) false).map Grid.toRows)
private def box14695_1_gram2_left : Option (Grid 12) := box14695_1_gram2_leftRows.map Grid.ofRows
private theorem box14695_1_gram2_left_eq : splitChild? row14695Orientation.signs box14695_1_gram2_run0 0 0 2 9 (-157065249771695) false = box14695_1_gram2_left := by decide +kernel

private def box14695_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_1_gram2_run0 0 0 2 9 (-157065249771695) true).map Grid.toRows)
private def box14695_1_gram2_right : Option (Grid 12) := box14695_1_gram2_rightRows.map Grid.ofRows
private theorem box14695_1_gram2_right_eq : splitChild? row14695Orientation.signs box14695_1_gram2_run0 0 0 2 9 (-157065249771695) true = box14695_1_gram2_right := by decide +kernel

private def box14695_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_1_gram2_left.bind (run row14695Orientation.signs 23 0xa697a781a180a2968692a092a697a29682968692a781a180a6978296a054827376537598509875937293a0929532))).map Grid.toRows)
private def box14695_1_gram3_run0 : Option (Grid 12) := box14695_1_gram3_run0Rows.map Grid.ofRows
private theorem box14695_1_gram3_run0_eq : (box14695_1_gram2_left.bind (run row14695Orientation.signs 23 0xa697a781a180a2968692a092a697a29682968692a781a180a6978296a054827376537598509875937293a0929532)) = box14695_1_gram3_run0 := by decide +kernel

private theorem box14695_1_gram3_run : box14695_1_gram2_left.bind (run row14695Orientation.signs 23 0xa697a781a180a2968692a092a697a29682968692a781a180a6978296a054827376537598509875937293a0929532) = box14695_1_gram3_run0 :=
  box14695_1_gram3_run0_eq

private def box14695_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_1_gram3_run0 0 0 2 3 (45324172700271) false).map Grid.toRows)
private def box14695_1_gram3_left : Option (Grid 12) := box14695_1_gram3_leftRows.map Grid.ofRows
private theorem box14695_1_gram3_left_eq : splitChild? row14695Orientation.signs box14695_1_gram3_run0 0 0 2 3 (45324172700271) false = box14695_1_gram3_left := by decide +kernel

private def box14695_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_1_gram3_run0 0 0 2 3 (45324172700271) true).map Grid.toRows)
private def box14695_1_gram3_right : Option (Grid 12) := box14695_1_gram3_rightRows.map Grid.ofRows
private theorem box14695_1_gram3_right_eq : splitChild? row14695Orientation.signs box14695_1_gram3_run0 0 0 2 3 (45324172700271) true = box14695_1_gram3_right := by decide +kernel

private def box14695_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_1_gram3_left.bind (run row14695Orientation.signs 32 0xa154a582a1825182a281a890a18021303298a29682969286a0868692a63286a082a0a290a397a296a793a392a092a632a781a281a081a397a296a793a193a392a68161a9a296a182a781a681a18061a9a6978697a296a0547653a0926132613075985098a697827376539532653260322130))).map Grid.toRows)
private def box14695_1_gram4_run0 : Option (Grid 12) := box14695_1_gram4_run0Rows.map Grid.ofRows
private theorem box14695_1_gram4_run0_eq : (box14695_1_gram3_left.bind (run row14695Orientation.signs 32 0xa154a582a1825182a281a890a18021303298a29682969286a0868692a63286a082a0a290a397a296a793a392a092a632a781a281a081a397a296a793a193a392a68161a9a296a182a781a681a18061a9a6978697a296a0547653a0926132613075985098a697827376539532653260322130)) = box14695_1_gram4_run0 := by decide +kernel

private def box14695_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_1_gram4_run0.bind (run row14695Orientation.signs 25 0xa154a582a1825182a281a890a18021303298a29682969286a0868692a63286a082a0a290a397a296a793a392a092a632a781))).map Grid.toRows)
private def box14695_1_gram4_run32 : Option (Grid 12) := box14695_1_gram4_run32Rows.map Grid.ofRows
private theorem box14695_1_gram4_run32_eq : (box14695_1_gram4_run0.bind (run row14695Orientation.signs 25 0xa154a582a1825182a281a890a18021303298a29682969286a0868692a63286a082a0a290a397a296a793a392a092a632a781)) = box14695_1_gram4_run32 := by decide +kernel

private theorem box14695_1_gram4_run : box14695_1_gram3_left.bind (run row14695Orientation.signs 57 0xa154a582a1825182a281a890a18021303298a29682969286a0868692a63286a082a0a290a397a296a793a392a092a632a781a281a081a397a296a793a193a392a68161a9a296a182a781a681a18061a9a6978697a296a0547653a0926132613075985098a697827376539532653260322130) = box14695_1_gram4_run32 :=
  run_from_eq row14695Orientation.signs 32 25 0xa154a582a1825182a281a890a18021303298a29682969286a0868692a63286a082a0a290a397a296a793a392a092a632a781a281a081a397a296a793a193a392a68161a9a296a182a781a681a18061a9a6978697a296a0547653a0926132613075985098a697827376539532653260322130 box14695_1_gram4_run0_eq (box14695_1_gram4_run32_eq)

def box14695_1_gram4 : Tree 12 := .close 57 0xa154a582a1825182a281a890a18021303298a29682969286a0868692a63286a082a0a290a397a296a793a392a092a632a781a281a081a397a296a793a193a392a68161a9a296a182a781a681a18061a9a6978697a296a0547653a0926132613075985098a697827376539532653260322130
private theorem box14695_1_gram4_checked : box14695_1_gram4.checkToFrom row14695Orientation.signs (fun _ => false) box14695_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box14695_1_gram4_run (by decide +kernel)

private def box14695_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_1_gram3_right.bind (run row14695Orientation.signs 6 0xa692a682a281923182312130))).map Grid.toRows)
private def box14695_1_gram5_run0 : Option (Grid 12) := box14695_1_gram5_run0Rows.map Grid.ofRows
private theorem box14695_1_gram5_run0_eq : (box14695_1_gram3_right.bind (run row14695Orientation.signs 6 0xa692a682a281923182312130)) = box14695_1_gram5_run0 := by decide +kernel

private theorem box14695_1_gram5_run : box14695_1_gram3_right.bind (run row14695Orientation.signs 6 0xa692a682a281923182312130) = box14695_1_gram5_run0 :=
  box14695_1_gram5_run0_eq

def box14695_1_gram5 : Tree 12 := .close 6 0xa692a682a281923182312130
private theorem box14695_1_gram5_checked : box14695_1_gram5.checkToFrom row14695Orientation.signs (fun _ => false) box14695_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box14695_1_gram5_run (by decide +kernel)

def box14695_1_gram3 : Tree 12 := .split 23 0xa697a781a180a2968692a092a697a29682968692a781a180a6978296a054827376537598509875937293a0929532 2 3 (45324172700271) box14695_1_gram4 box14695_1_gram5
private theorem box14695_1_gram3_checked : box14695_1_gram3.checkToFrom row14695Orientation.signs (fun _ => false) box14695_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box14695_1_gram3_run box14695_1_gram3_left_eq box14695_1_gram3_right_eq box14695_1_gram4_checked box14695_1_gram5_checked

private def box14695_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_1_gram2_right.bind (run row14695Orientation.signs 1 0xa296))).map Grid.toRows)
private def box14695_1_gram6_run0 : Option (Grid 12) := box14695_1_gram6_run0Rows.map Grid.ofRows
private theorem box14695_1_gram6_run0_eq : (box14695_1_gram2_right.bind (run row14695Orientation.signs 1 0xa296)) = box14695_1_gram6_run0 := by decide +kernel

private theorem box14695_1_gram6_run : box14695_1_gram2_right.bind (run row14695Orientation.signs 1 0xa296) = box14695_1_gram6_run0 :=
  box14695_1_gram6_run0_eq

private def box14695_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_1_gram6_run0 0 0 2 3 (45324172700271) false).map Grid.toRows)
private def box14695_1_gram6_left : Option (Grid 12) := box14695_1_gram6_leftRows.map Grid.ofRows
private theorem box14695_1_gram6_left_eq : splitChild? row14695Orientation.signs box14695_1_gram6_run0 0 0 2 3 (45324172700271) false = box14695_1_gram6_left := by decide +kernel

private def box14695_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_1_gram6_run0 0 0 2 3 (45324172700271) true).map Grid.toRows)
private def box14695_1_gram6_right : Option (Grid 12) := box14695_1_gram6_rightRows.map Grid.ofRows
private theorem box14695_1_gram6_right_eq : splitChild? row14695Orientation.signs box14695_1_gram6_run0 0 0 2 3 (45324172700271) true = box14695_1_gram6_right := by decide +kernel

private def box14695_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_1_gram6_left.bind (run row14695Orientation.signs 5 0x61326130653260322130))).map Grid.toRows)
private def box14695_1_gram7_run0 : Option (Grid 12) := box14695_1_gram7_run0Rows.map Grid.ofRows
private theorem box14695_1_gram7_run0_eq : (box14695_1_gram6_left.bind (run row14695Orientation.signs 5 0x61326130653260322130)) = box14695_1_gram7_run0 := by decide +kernel

private theorem box14695_1_gram7_run : box14695_1_gram6_left.bind (run row14695Orientation.signs 5 0x61326130653260322130) = box14695_1_gram7_run0 :=
  box14695_1_gram7_run0_eq

private def box14695_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_1_gram7_run0 0 0 2 9 (-133334497181353) false).map Grid.toRows)
private def box14695_1_gram7_left : Option (Grid 12) := box14695_1_gram7_leftRows.map Grid.ofRows
private theorem box14695_1_gram7_left_eq : splitChild? row14695Orientation.signs box14695_1_gram7_run0 0 0 2 9 (-133334497181353) false = box14695_1_gram7_left := by decide +kernel

private def box14695_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_1_gram7_run0 0 0 2 9 (-133334497181353) true).map Grid.toRows)
private def box14695_1_gram7_right : Option (Grid 12) := box14695_1_gram7_rightRows.map Grid.ofRows
private theorem box14695_1_gram7_right_eq : splitChild? row14695Orientation.signs box14695_1_gram7_run0 0 0 2 9 (-133334497181353) true = box14695_1_gram7_right := by decide +kernel

private def box14695_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_1_gram7_left.bind (run row14695Orientation.signs 24 0xa154a193918381a2a392a53251322130321021a8a397a296a692a632a781a281a397a297a296a793a1938273a3927293))).map Grid.toRows)
private def box14695_1_gram8_run0 : Option (Grid 12) := box14695_1_gram8_run0Rows.map Grid.ofRows
private theorem box14695_1_gram8_run0_eq : (box14695_1_gram7_left.bind (run row14695Orientation.signs 24 0xa154a193918381a2a392a53251322130321021a8a397a296a692a632a781a281a397a297a296a793a1938273a3927293)) = box14695_1_gram8_run0 := by decide +kernel

private theorem box14695_1_gram8_run : box14695_1_gram7_left.bind (run row14695Orientation.signs 24 0xa154a193918381a2a392a53251322130321021a8a397a296a692a632a781a281a397a297a296a793a1938273a3927293) = box14695_1_gram8_run0 :=
  box14695_1_gram8_run0_eq

def box14695_1_gram8 : Tree 12 := .close 24 0xa154a193918381a2a392a53251322130321021a8a397a296a692a632a781a281a397a297a296a793a1938273a3927293
private theorem box14695_1_gram8_checked : box14695_1_gram8.checkToFrom row14695Orientation.signs (fun _ => false) box14695_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box14695_1_gram8_run (by decide +kernel)

private def box14695_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_1_gram7_right.bind (run row14695Orientation.signs 32 0xa3212130321021a8a397a297a154a1935163a792a392a532a72161a9a397a297a2968273a792a681a72161a9a69721977293a19386927692a3927298a296829371939132))).map Grid.toRows)
private def box14695_1_gram9_run0 : Option (Grid 12) := box14695_1_gram9_run0Rows.map Grid.ofRows
private theorem box14695_1_gram9_run0_eq : (box14695_1_gram7_right.bind (run row14695Orientation.signs 32 0xa3212130321021a8a397a297a154a1935163a792a392a532a72161a9a397a297a2968273a792a681a72161a9a69721977293a19386927692a3927298a296829371939132)) = box14695_1_gram9_run0 := by decide +kernel

private def box14695_1_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_1_gram9_run0.bind (run row14695Orientation.signs 2 0xa3212130))).map Grid.toRows)
private def box14695_1_gram9_run32 : Option (Grid 12) := box14695_1_gram9_run32Rows.map Grid.ofRows
private theorem box14695_1_gram9_run32_eq : (box14695_1_gram9_run0.bind (run row14695Orientation.signs 2 0xa3212130)) = box14695_1_gram9_run32 := by decide +kernel

private theorem box14695_1_gram9_run : box14695_1_gram7_right.bind (run row14695Orientation.signs 34 0xa3212130321021a8a397a297a154a1935163a792a392a532a72161a9a397a297a2968273a792a681a72161a9a69721977293a19386927692a3927298a296829371939132) = box14695_1_gram9_run32 :=
  run_from_eq row14695Orientation.signs 32 2 0xa3212130321021a8a397a297a154a1935163a792a392a532a72161a9a397a297a2968273a792a681a72161a9a69721977293a19386927692a3927298a296829371939132 box14695_1_gram9_run0_eq (box14695_1_gram9_run32_eq)

def box14695_1_gram9 : Tree 12 := .close 34 0xa3212130321021a8a397a297a154a1935163a792a392a532a72161a9a397a297a2968273a792a681a72161a9a69721977293a19386927692a3927298a296829371939132
private theorem box14695_1_gram9_checked : box14695_1_gram9.checkToFrom row14695Orientation.signs (fun _ => false) box14695_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box14695_1_gram9_run (by decide +kernel)

def box14695_1_gram7 : Tree 12 := .split 5 0x61326130653260322130 2 9 (-133334497181353) box14695_1_gram8 box14695_1_gram9
private theorem box14695_1_gram7_checked : box14695_1_gram7.checkToFrom row14695Orientation.signs (fun _ => false) box14695_1_gram6_left = true :=
  Tree.checkToFrom_split_eq box14695_1_gram7_run box14695_1_gram7_left_eq box14695_1_gram7_right_eq box14695_1_gram8_checked box14695_1_gram9_checked

private def box14695_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_1_gram6_right.bind (run row14695Orientation.signs 3 0xa28182312130))).map Grid.toRows)
private def box14695_1_gram10_run0 : Option (Grid 12) := box14695_1_gram10_run0Rows.map Grid.ofRows
private theorem box14695_1_gram10_run0_eq : (box14695_1_gram6_right.bind (run row14695Orientation.signs 3 0xa28182312130)) = box14695_1_gram10_run0 := by decide +kernel

private theorem box14695_1_gram10_run : box14695_1_gram6_right.bind (run row14695Orientation.signs 3 0xa28182312130) = box14695_1_gram10_run0 :=
  box14695_1_gram10_run0_eq

def box14695_1_gram10 : Tree 12 := .close 3 0xa28182312130
private theorem box14695_1_gram10_checked : box14695_1_gram10.checkToFrom row14695Orientation.signs (fun _ => false) box14695_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box14695_1_gram10_run (by decide +kernel)

def box14695_1_gram6 : Tree 12 := .split 1 0xa296 2 3 (45324172700271) box14695_1_gram7 box14695_1_gram10
private theorem box14695_1_gram6_checked : box14695_1_gram6.checkToFrom row14695Orientation.signs (fun _ => false) box14695_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box14695_1_gram6_run box14695_1_gram6_left_eq box14695_1_gram6_right_eq box14695_1_gram7_checked box14695_1_gram10_checked

def box14695_1_gram2 : Tree 12 := .split 1 0x6532 2 9 (-157065249771695) box14695_1_gram3 box14695_1_gram6
private theorem box14695_1_gram2_checked : box14695_1_gram2.checkToFrom row14695Orientation.signs (fun _ => false) box14695_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box14695_1_gram2_run box14695_1_gram2_left_eq box14695_1_gram2_right_eq box14695_1_gram3_checked box14695_1_gram6_checked

private def box14695_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_1_gram1_right.bind (run row14695Orientation.signs 10 0xa263a653a352a5326532a2813241823121304320))).map Grid.toRows)
private def box14695_1_gram11_run0 : Option (Grid 12) := box14695_1_gram11_run0Rows.map Grid.ofRows
private theorem box14695_1_gram11_run0_eq : (box14695_1_gram1_right.bind (run row14695Orientation.signs 10 0xa263a653a352a5326532a2813241823121304320)) = box14695_1_gram11_run0 := by decide +kernel

private theorem box14695_1_gram11_run : box14695_1_gram1_right.bind (run row14695Orientation.signs 10 0xa263a653a352a5326532a2813241823121304320) = box14695_1_gram11_run0 :=
  box14695_1_gram11_run0_eq

def box14695_1_gram11 : Tree 12 := .close 10 0xa263a653a352a5326532a2813241823121304320
private theorem box14695_1_gram11_checked : box14695_1_gram11.checkToFrom row14695Orientation.signs (fun _ => false) box14695_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box14695_1_gram11_run (by decide +kernel)

def box14695_1_gram1 : Tree 12 := .split 3 0xa297a2963290 2 3 (75967611170903) box14695_1_gram2 box14695_1_gram11
private theorem box14695_1_gram1_checked : box14695_1_gram1.checkToFrom row14695Orientation.signs (fun _ => false) box14695_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box14695_1_gram1_run box14695_1_gram1_left_eq box14695_1_gram1_right_eq box14695_1_gram2_checked box14695_1_gram11_checked

private theorem box14695_1_gram12_run : box14695_1_gram0_right.bind (run row14695Orientation.signs 0 0x0) = box14695_1_gram0_right :=
  run_from_zero row14695Orientation.signs 0 box14695_1_gram0_right

private def box14695_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_1_gram0_right 0 0 2 3 (77004252270090) false).map Grid.toRows)
private def box14695_1_gram12_left : Option (Grid 12) := box14695_1_gram12_leftRows.map Grid.ofRows
private theorem box14695_1_gram12_left_eq : splitChild? row14695Orientation.signs box14695_1_gram0_right 0 0 2 3 (77004252270090) false = box14695_1_gram12_left := by decide +kernel

private def box14695_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_1_gram0_right 0 0 2 3 (77004252270090) true).map Grid.toRows)
private def box14695_1_gram12_right : Option (Grid 12) := box14695_1_gram12_rightRows.map Grid.ofRows
private theorem box14695_1_gram12_right_eq : splitChild? row14695Orientation.signs box14695_1_gram0_right 0 0 2 3 (77004252270090) true = box14695_1_gram12_right := by decide +kernel

private def box14695_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_1_gram12_left.bind (run row14695Orientation.signs 4 0x7298829082932130))).map Grid.toRows)
private def box14695_1_gram13_run0 : Option (Grid 12) := box14695_1_gram13_run0Rows.map Grid.ofRows
private theorem box14695_1_gram13_run0_eq : (box14695_1_gram12_left.bind (run row14695Orientation.signs 4 0x7298829082932130)) = box14695_1_gram13_run0 := by decide +kernel

private theorem box14695_1_gram13_run : box14695_1_gram12_left.bind (run row14695Orientation.signs 4 0x7298829082932130) = box14695_1_gram13_run0 :=
  box14695_1_gram13_run0_eq

private def box14695_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_1_gram13_run0 0 0 2 9 (-62142239410325) false).map Grid.toRows)
private def box14695_1_gram13_left : Option (Grid 12) := box14695_1_gram13_leftRows.map Grid.ofRows
private theorem box14695_1_gram13_left_eq : splitChild? row14695Orientation.signs box14695_1_gram13_run0 0 0 2 9 (-62142239410325) false = box14695_1_gram13_left := by decide +kernel

private def box14695_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_1_gram13_run0 0 0 2 9 (-62142239410325) true).map Grid.toRows)
private def box14695_1_gram13_right : Option (Grid 12) := box14695_1_gram13_rightRows.map Grid.ofRows
private theorem box14695_1_gram13_right_eq : splitChild? row14695Orientation.signs box14695_1_gram13_run0 0 0 2 9 (-62142239410325) true = box14695_1_gram13_right := by decide +kernel

private def box14695_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_1_gram13_left.bind (run row14695Orientation.signs 32 0x21a4a254a154a193a563a6534253a3926392a372653251329231a7214321213032102197a296a285428582937293a1937193913292312130321021979172729072988290))).map Grid.toRows)
private def box14695_1_gram14_run0 : Option (Grid 12) := box14695_1_gram14_run0Rows.map Grid.ofRows
private theorem box14695_1_gram14_run0_eq : (box14695_1_gram13_left.bind (run row14695Orientation.signs 32 0x21a4a254a154a193a563a6534253a3926392a372653251329231a7214321213032102197a296a285428582937293a1937193913292312130321021979172729072988290)) = box14695_1_gram14_run0 := by decide +kernel

private def box14695_1_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_1_gram14_run0.bind (run row14695Orientation.signs 2 0x21a4a254))).map Grid.toRows)
private def box14695_1_gram14_run32 : Option (Grid 12) := box14695_1_gram14_run32Rows.map Grid.ofRows
private theorem box14695_1_gram14_run32_eq : (box14695_1_gram14_run0.bind (run row14695Orientation.signs 2 0x21a4a254)) = box14695_1_gram14_run32 := by decide +kernel

private theorem box14695_1_gram14_run : box14695_1_gram13_left.bind (run row14695Orientation.signs 34 0x21a4a254a154a193a563a6534253a3926392a372653251329231a7214321213032102197a296a285428582937293a1937193913292312130321021979172729072988290) = box14695_1_gram14_run32 :=
  run_from_eq row14695Orientation.signs 32 2 0x21a4a254a154a193a563a6534253a3926392a372653251329231a7214321213032102197a296a285428582937293a1937193913292312130321021979172729072988290 box14695_1_gram14_run0_eq (box14695_1_gram14_run32_eq)

def box14695_1_gram14 : Tree 12 := .close 34 0x21a4a254a154a193a563a6534253a3926392a372653251329231a7214321213032102197a296a285428582937293a1937193913292312130321021979172729072988290
private theorem box14695_1_gram14_checked : box14695_1_gram14.checkToFrom row14695Orientation.signs (fun _ => false) box14695_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box14695_1_gram14_run (by decide +kernel)

private def box14695_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_1_gram13_right.bind (run row14695Orientation.signs 2 0x97217290))).map Grid.toRows)
private def box14695_1_gram15_run0 : Option (Grid 12) := box14695_1_gram15_run0Rows.map Grid.ofRows
private theorem box14695_1_gram15_run0_eq : (box14695_1_gram13_right.bind (run row14695Orientation.signs 2 0x97217290)) = box14695_1_gram15_run0 := by decide +kernel

private theorem box14695_1_gram15_run : box14695_1_gram13_right.bind (run row14695Orientation.signs 2 0x97217290) = box14695_1_gram15_run0 :=
  box14695_1_gram15_run0_eq

def box14695_1_gram15 : Tree 12 := .close 2 0x97217290
private theorem box14695_1_gram15_checked : box14695_1_gram15.checkToFrom row14695Orientation.signs (fun _ => false) box14695_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box14695_1_gram15_run (by decide +kernel)

def box14695_1_gram13 : Tree 12 := .split 4 0x7298829082932130 2 9 (-62142239410325) box14695_1_gram14 box14695_1_gram15
private theorem box14695_1_gram13_checked : box14695_1_gram13.checkToFrom row14695Orientation.signs (fun _ => false) box14695_1_gram12_left = true :=
  Tree.checkToFrom_split_eq box14695_1_gram13_run box14695_1_gram13_left_eq box14695_1_gram13_right_eq box14695_1_gram14_checked box14695_1_gram15_checked

private def box14695_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_1_gram12_right.bind (run row14695Orientation.signs 6 0x219391823241823121304320))).map Grid.toRows)
private def box14695_1_gram16_run0 : Option (Grid 12) := box14695_1_gram16_run0Rows.map Grid.ofRows
private theorem box14695_1_gram16_run0_eq : (box14695_1_gram12_right.bind (run row14695Orientation.signs 6 0x219391823241823121304320)) = box14695_1_gram16_run0 := by decide +kernel

private theorem box14695_1_gram16_run : box14695_1_gram12_right.bind (run row14695Orientation.signs 6 0x219391823241823121304320) = box14695_1_gram16_run0 :=
  box14695_1_gram16_run0_eq

def box14695_1_gram16 : Tree 12 := .close 6 0x219391823241823121304320
private theorem box14695_1_gram16_checked : box14695_1_gram16.checkToFrom row14695Orientation.signs (fun _ => false) box14695_1_gram12_right = true :=
  Tree.checkToFrom_close_eq box14695_1_gram16_run (by decide +kernel)

def box14695_1_gram12 : Tree 12 := .split 0 0x0 2 3 (77004252270090) box14695_1_gram13 box14695_1_gram16
private theorem box14695_1_gram12_checked : box14695_1_gram12.checkToFrom row14695Orientation.signs (fun _ => false) box14695_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box14695_1_gram12_run box14695_1_gram12_left_eq box14695_1_gram12_right_eq box14695_1_gram13_checked box14695_1_gram16_checked

def box14695_1_gram0 : Tree 12 := .split 8 0xa58432606032a6974253a78140317230 2 9 (-109603744591010) box14695_1_gram1 box14695_1_gram12
private theorem box14695_1_gram0_checked : box14695_1_gram0.checkToFrom row14695Orientation.signs (fun _ => false) box14695_1_start = true :=
  Tree.checkToFrom_split_eq box14695_1_gram0_run box14695_1_gram0_left_eq box14695_1_gram0_right_eq box14695_1_gram1_checked box14695_1_gram12_checked

def box14695_1 : CoherenceTree 12 := .box box14695_1_gram0

theorem box14695_1_checked : box14695_1.withAngles row14695Pattern row14695Orientation.signs row14695Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14695Pattern) (s := row14695Orientation.signs) (cuts := row14695Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box14695_1_gram0)
    box14695_1_start_eq box14695_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
