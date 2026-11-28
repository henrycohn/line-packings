module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part46.Row14695Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part46.Row14695Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14695 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14695_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14695Pattern row14695Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box14695_7_start : Option (Grid 12) := box14695_7_startRows.map Grid.ofRows
private theorem box14695_7_start_eq : (some (angleStart row14695Pattern row14695Cuts (206373934487043, 206743370393976))) = box14695_7_start := by decide +kernel

private def box14695_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_7_start.bind (run row14695Orientation.signs 6 0xa697a5844253403132607230))).map Grid.toRows)
private def box14695_7_gram0_run0 : Option (Grid 12) := box14695_7_gram0_run0Rows.map Grid.ofRows
private theorem box14695_7_gram0_run0_eq : (box14695_7_start.bind (run row14695Orientation.signs 6 0xa697a5844253403132607230)) = box14695_7_gram0_run0 := by decide +kernel

private theorem box14695_7_gram0_run : box14695_7_start.bind (run row14695Orientation.signs 6 0xa697a5844253403132607230) = box14695_7_gram0_run0 :=
  box14695_7_gram0_run0_eq

private def box14695_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_7_gram0_run0 0 0 2 9 (-113944985933378) false).map Grid.toRows)
private def box14695_7_gram0_left : Option (Grid 12) := box14695_7_gram0_leftRows.map Grid.ofRows
private theorem box14695_7_gram0_left_eq : splitChild? row14695Orientation.signs box14695_7_gram0_run0 0 0 2 9 (-113944985933378) false = box14695_7_gram0_left := by decide +kernel

private def box14695_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_7_gram0_run0 0 0 2 9 (-113944985933378) true).map Grid.toRows)
private def box14695_7_gram0_right : Option (Grid 12) := box14695_7_gram0_rightRows.map Grid.ofRows
private theorem box14695_7_gram0_right_eq : splitChild? row14695Orientation.signs box14695_7_gram0_run0 0 0 2 9 (-113944985933378) true = box14695_7_gram0_right := by decide +kernel

private def box14695_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_7_gram0_left.bind (run row14695Orientation.signs 3 0xa29772933290))).map Grid.toRows)
private def box14695_7_gram1_run0 : Option (Grid 12) := box14695_7_gram1_run0Rows.map Grid.ofRows
private theorem box14695_7_gram1_run0_eq : (box14695_7_gram0_left.bind (run row14695Orientation.signs 3 0xa29772933290)) = box14695_7_gram1_run0 := by decide +kernel

private theorem box14695_7_gram1_run : box14695_7_gram0_left.bind (run row14695Orientation.signs 3 0xa29772933290) = box14695_7_gram1_run0 :=
  box14695_7_gram1_run0_eq

private def box14695_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_7_gram1_run0 0 0 2 3 (76346444226914) false).map Grid.toRows)
private def box14695_7_gram1_left : Option (Grid 12) := box14695_7_gram1_leftRows.map Grid.ofRows
private theorem box14695_7_gram1_left_eq : splitChild? row14695Orientation.signs box14695_7_gram1_run0 0 0 2 3 (76346444226914) false = box14695_7_gram1_left := by decide +kernel

private def box14695_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_7_gram1_run0 0 0 2 3 (76346444226914) true).map Grid.toRows)
private def box14695_7_gram1_right : Option (Grid 12) := box14695_7_gram1_rightRows.map Grid.ofRows
private theorem box14695_7_gram1_right_eq : splitChild? row14695Orientation.signs box14695_7_gram1_run0 0 0 2 3 (76346444226914) true = box14695_7_gram1_right := by decide +kernel

private theorem box14695_7_gram2_run : box14695_7_gram1_left.bind (run row14695Orientation.signs 0 0x0) = box14695_7_gram1_left :=
  run_from_zero row14695Orientation.signs 0 box14695_7_gram1_left

private def box14695_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_7_gram1_left 0 0 2 9 (-160344178163677) false).map Grid.toRows)
private def box14695_7_gram2_left : Option (Grid 12) := box14695_7_gram2_leftRows.map Grid.ofRows
private theorem box14695_7_gram2_left_eq : splitChild? row14695Orientation.signs box14695_7_gram1_left 0 0 2 9 (-160344178163677) false = box14695_7_gram2_left := by decide +kernel

private def box14695_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_7_gram1_left 0 0 2 9 (-160344178163677) true).map Grid.toRows)
private def box14695_7_gram2_right : Option (Grid 12) := box14695_7_gram2_rightRows.map Grid.ofRows
private theorem box14695_7_gram2_right_eq : splitChild? row14695Orientation.signs box14695_7_gram1_left 0 0 2 9 (-160344178163677) true = box14695_7_gram2_right := by decide +kernel

private def box14695_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_7_gram2_left.bind (run row14695Orientation.signs 11 0xa180a092a296a0546130759850986032759372939532))).map Grid.toRows)
private def box14695_7_gram3_run0 : Option (Grid 12) := box14695_7_gram3_run0Rows.map Grid.ofRows
private theorem box14695_7_gram3_run0_eq : (box14695_7_gram2_left.bind (run row14695Orientation.signs 11 0xa180a092a296a0546130759850986032759372939532)) = box14695_7_gram3_run0 := by decide +kernel

private theorem box14695_7_gram3_run : box14695_7_gram2_left.bind (run row14695Orientation.signs 11 0xa180a092a296a0546130759850986032759372939532) = box14695_7_gram3_run0 :=
  box14695_7_gram3_run0_eq

private def box14695_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_7_gram3_run0 0 0 2 3 (48120141256568) false).map Grid.toRows)
private def box14695_7_gram3_left : Option (Grid 12) := box14695_7_gram3_leftRows.map Grid.ofRows
private theorem box14695_7_gram3_left_eq : splitChild? row14695Orientation.signs box14695_7_gram3_run0 0 0 2 3 (48120141256568) false = box14695_7_gram3_left := by decide +kernel

private def box14695_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_7_gram3_run0 0 0 2 3 (48120141256568) true).map Grid.toRows)
private def box14695_7_gram3_right : Option (Grid 12) := box14695_7_gram3_rightRows.map Grid.ofRows
private theorem box14695_7_gram3_right_eq : splitChild? row14695Orientation.signs box14695_7_gram3_run0 0 0 2 3 (48120141256568) true = box14695_7_gram3_right := by decide +kernel

private def box14695_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_7_gram3_left.bind (run row14695Orientation.signs 32 0x82969286827386a28692a862863286a0a8903298a2968296a632a08186a0a890a290a680a180a397a296a793a392a092a681a08161a9a296a182a681a29682966132a281618061a9a697869782737653653260322130))).map Grid.toRows)
private def box14695_7_gram4_run0 : Option (Grid 12) := box14695_7_gram4_run0Rows.map Grid.ofRows
private theorem box14695_7_gram4_run0_eq : (box14695_7_gram3_left.bind (run row14695Orientation.signs 32 0x82969286827386a28692a862863286a0a8903298a2968296a632a08186a0a890a290a680a180a397a296a793a392a092a681a08161a9a296a182a681a29682966132a281618061a9a697869782737653653260322130)) = box14695_7_gram4_run0 := by decide +kernel

private def box14695_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_7_gram4_run0.bind (run row14695Orientation.signs 11 0x82969286827386a28692a862863286a0a8903298a296))).map Grid.toRows)
private def box14695_7_gram4_run32 : Option (Grid 12) := box14695_7_gram4_run32Rows.map Grid.ofRows
private theorem box14695_7_gram4_run32_eq : (box14695_7_gram4_run0.bind (run row14695Orientation.signs 11 0x82969286827386a28692a862863286a0a8903298a296)) = box14695_7_gram4_run32 := by decide +kernel

private theorem box14695_7_gram4_run : box14695_7_gram3_left.bind (run row14695Orientation.signs 43 0x82969286827386a28692a862863286a0a8903298a2968296a632a08186a0a890a290a680a180a397a296a793a392a092a681a08161a9a296a182a681a29682966132a281618061a9a697869782737653653260322130) = box14695_7_gram4_run32 :=
  run_from_eq row14695Orientation.signs 32 11 0x82969286827386a28692a862863286a0a8903298a2968296a632a08186a0a890a290a680a180a397a296a793a392a092a681a08161a9a296a182a681a29682966132a281618061a9a697869782737653653260322130 box14695_7_gram4_run0_eq (box14695_7_gram4_run32_eq)

def box14695_7_gram4 : Tree 12 := .close 43 0x82969286827386a28692a862863286a0a8903298a2968296a632a08186a0a890a290a680a180a397a296a793a392a092a681a08161a9a296a182a681a29682966132a281618061a9a697869782737653653260322130
private theorem box14695_7_gram4_checked : box14695_7_gram4.checkToFrom row14695Orientation.signs (fun _ => false) box14695_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box14695_7_gram4_run (by decide +kernel)

private def box14695_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_7_gram3_right.bind (run row14695Orientation.signs 1 0x9032))).map Grid.toRows)
private def box14695_7_gram5_run0 : Option (Grid 12) := box14695_7_gram5_run0Rows.map Grid.ofRows
private theorem box14695_7_gram5_run0_eq : (box14695_7_gram3_right.bind (run row14695Orientation.signs 1 0x9032)) = box14695_7_gram5_run0 := by decide +kernel

private theorem box14695_7_gram5_run : box14695_7_gram3_right.bind (run row14695Orientation.signs 1 0x9032) = box14695_7_gram5_run0 :=
  box14695_7_gram5_run0_eq

def box14695_7_gram5 : Tree 12 := .close 1 0x9032
private theorem box14695_7_gram5_checked : box14695_7_gram5.checkToFrom row14695Orientation.signs (fun _ => false) box14695_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box14695_7_gram5_run (by decide +kernel)

def box14695_7_gram3 : Tree 12 := .split 11 0xa180a092a296a0546130759850986032759372939532 2 3 (48120141256568) box14695_7_gram4 box14695_7_gram5
private theorem box14695_7_gram3_checked : box14695_7_gram3.checkToFrom row14695Orientation.signs (fun _ => false) box14695_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box14695_7_gram3_run box14695_7_gram3_left_eq box14695_7_gram3_right_eq box14695_7_gram4_checked box14695_7_gram5_checked

private def box14695_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_7_gram2_right.bind (run row14695Orientation.signs 1 0xa296))).map Grid.toRows)
private def box14695_7_gram6_run0 : Option (Grid 12) := box14695_7_gram6_run0Rows.map Grid.ofRows
private theorem box14695_7_gram6_run0_eq : (box14695_7_gram2_right.bind (run row14695Orientation.signs 1 0xa296)) = box14695_7_gram6_run0 := by decide +kernel

private theorem box14695_7_gram6_run : box14695_7_gram2_right.bind (run row14695Orientation.signs 1 0xa296) = box14695_7_gram6_run0 :=
  box14695_7_gram6_run0_eq

private def box14695_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_7_gram6_run0 0 0 2 3 (48746522849847) false).map Grid.toRows)
private def box14695_7_gram6_left : Option (Grid 12) := box14695_7_gram6_leftRows.map Grid.ofRows
private theorem box14695_7_gram6_left_eq : splitChild? row14695Orientation.signs box14695_7_gram6_run0 0 0 2 3 (48746522849847) false = box14695_7_gram6_left := by decide +kernel

private def box14695_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_7_gram6_run0 0 0 2 3 (48746522849847) true).map Grid.toRows)
private def box14695_7_gram6_right : Option (Grid 12) := box14695_7_gram6_rightRows.map Grid.ofRows
private theorem box14695_7_gram6_right_eq : splitChild? row14695Orientation.signs box14695_7_gram6_run0 0 0 2 3 (48746522849847) true = box14695_7_gram6_right := by decide +kernel

private def box14695_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_7_gram6_left.bind (run row14695Orientation.signs 4 0x6130827360322130))).map Grid.toRows)
private def box14695_7_gram7_run0 : Option (Grid 12) := box14695_7_gram7_run0Rows.map Grid.ofRows
private theorem box14695_7_gram7_run0_eq : (box14695_7_gram6_left.bind (run row14695Orientation.signs 4 0x6130827360322130)) = box14695_7_gram7_run0 := by decide +kernel

private theorem box14695_7_gram7_run : box14695_7_gram6_left.bind (run row14695Orientation.signs 4 0x6130827360322130) = box14695_7_gram7_run0 :=
  box14695_7_gram7_run0_eq

private def box14695_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_7_gram7_run0 0 0 2 9 (-137144582048528) false).map Grid.toRows)
private def box14695_7_gram7_left : Option (Grid 12) := box14695_7_gram7_leftRows.map Grid.ofRows
private theorem box14695_7_gram7_left_eq : splitChild? row14695Orientation.signs box14695_7_gram7_run0 0 0 2 9 (-137144582048528) false = box14695_7_gram7_left := by decide +kernel

private def box14695_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_7_gram7_run0 0 0 2 9 (-137144582048528) true).map Grid.toRows)
private def box14695_7_gram7_right : Option (Grid 12) := box14695_7_gram7_rightRows.map Grid.ofRows
private theorem box14695_7_gram7_right_eq : splitChild? row14695Orientation.signs box14695_7_gram7_run0 0 0 2 9 (-137144582048528) true = box14695_7_gram7_right := by decide +kernel

private def box14695_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_7_gram7_left.bind (run row14695Orientation.signs 32 0xa062a632a231a321a1802130321060a921a8a397a2968296a793a193a692a392a092a281a2968273a632a281a081a031a397a297a296a79382937293a193a392))).map Grid.toRows)
private def box14695_7_gram8_run0 : Option (Grid 12) := box14695_7_gram8_run0Rows.map Grid.ofRows
private theorem box14695_7_gram8_run0_eq : (box14695_7_gram7_left.bind (run row14695Orientation.signs 32 0xa062a632a231a321a1802130321060a921a8a397a2968296a793a193a692a392a092a281a2968273a632a281a081a031a397a297a296a79382937293a193a392)) = box14695_7_gram8_run0 := by decide +kernel

private theorem box14695_7_gram8_run : box14695_7_gram7_left.bind (run row14695Orientation.signs 32 0xa062a632a231a321a1802130321060a921a8a397a2968296a793a193a692a392a092a281a2968273a632a281a081a031a397a297a296a79382937293a193a392) = box14695_7_gram8_run0 :=
  box14695_7_gram8_run0_eq

def box14695_7_gram8 : Tree 12 := .close 32 0xa062a632a231a321a1802130321060a921a8a397a2968296a793a193a692a392a092a281a2968273a632a281a081a031a397a297a296a79382937293a193a392
private theorem box14695_7_gram8_checked : box14695_7_gram8.checkToFrom row14695Orientation.signs (fun _ => false) box14695_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box14695_7_gram8_run (by decide +kernel)

private def box14695_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_7_gram7_right.bind (run row14695Orientation.signs 32 0x215442a34253513243a1a3212130321021a8a132a231a397a792a392a132a72121a8a397a296a792a68161a97293a1938692a392613261807298a29682938692))).map Grid.toRows)
private def box14695_7_gram9_run0 : Option (Grid 12) := box14695_7_gram9_run0Rows.map Grid.ofRows
private theorem box14695_7_gram9_run0_eq : (box14695_7_gram7_right.bind (run row14695Orientation.signs 32 0x215442a34253513243a1a3212130321021a8a132a231a397a792a392a132a72121a8a397a296a792a68161a97293a1938692a392613261807298a29682938692)) = box14695_7_gram9_run0 := by decide +kernel

private theorem box14695_7_gram9_run : box14695_7_gram7_right.bind (run row14695Orientation.signs 32 0x215442a34253513243a1a3212130321021a8a132a231a397a792a392a132a72121a8a397a296a792a68161a97293a1938692a392613261807298a29682938692) = box14695_7_gram9_run0 :=
  box14695_7_gram9_run0_eq

def box14695_7_gram9 : Tree 12 := .close 32 0x215442a34253513243a1a3212130321021a8a132a231a397a792a392a132a72121a8a397a296a792a68161a97293a1938692a392613261807298a29682938692
private theorem box14695_7_gram9_checked : box14695_7_gram9.checkToFrom row14695Orientation.signs (fun _ => false) box14695_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box14695_7_gram9_run (by decide +kernel)

def box14695_7_gram7 : Tree 12 := .split 4 0x6130827360322130 2 9 (-137144582048528) box14695_7_gram8 box14695_7_gram9
private theorem box14695_7_gram7_checked : box14695_7_gram7.checkToFrom row14695Orientation.signs (fun _ => false) box14695_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box14695_7_gram7_run box14695_7_gram7_left_eq box14695_7_gram7_right_eq box14695_7_gram8_checked box14695_7_gram9_checked

private def box14695_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_7_gram6_right.bind (run row14695Orientation.signs 3 0xa28182312130))).map Grid.toRows)
private def box14695_7_gram10_run0 : Option (Grid 12) := box14695_7_gram10_run0Rows.map Grid.ofRows
private theorem box14695_7_gram10_run0_eq : (box14695_7_gram6_right.bind (run row14695Orientation.signs 3 0xa28182312130)) = box14695_7_gram10_run0 := by decide +kernel

private theorem box14695_7_gram10_run : box14695_7_gram6_right.bind (run row14695Orientation.signs 3 0xa28182312130) = box14695_7_gram10_run0 :=
  box14695_7_gram10_run0_eq

def box14695_7_gram10 : Tree 12 := .close 3 0xa28182312130
private theorem box14695_7_gram10_checked : box14695_7_gram10.checkToFrom row14695Orientation.signs (fun _ => false) box14695_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box14695_7_gram10_run (by decide +kernel)

def box14695_7_gram6 : Tree 12 := .split 1 0xa296 2 3 (48746522849847) box14695_7_gram7 box14695_7_gram10
private theorem box14695_7_gram6_checked : box14695_7_gram6.checkToFrom row14695Orientation.signs (fun _ => false) box14695_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box14695_7_gram6_run box14695_7_gram6_left_eq box14695_7_gram6_right_eq box14695_7_gram7_checked box14695_7_gram10_checked

def box14695_7_gram2 : Tree 12 := .split 0 0x0 2 9 (-160344178163677) box14695_7_gram3 box14695_7_gram6
private theorem box14695_7_gram2_checked : box14695_7_gram2.checkToFrom row14695Orientation.signs (fun _ => false) box14695_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box14695_7_gram2_run box14695_7_gram2_left_eq box14695_7_gram2_right_eq box14695_7_gram3_checked box14695_7_gram6_checked

private def box14695_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_7_gram1_right.bind (run row14695Orientation.signs 13 0xa2858273a263a653a352a5326532a28132418231723021304320))).map Grid.toRows)
private def box14695_7_gram11_run0 : Option (Grid 12) := box14695_7_gram11_run0Rows.map Grid.ofRows
private theorem box14695_7_gram11_run0_eq : (box14695_7_gram1_right.bind (run row14695Orientation.signs 13 0xa2858273a263a653a352a5326532a28132418231723021304320)) = box14695_7_gram11_run0 := by decide +kernel

private theorem box14695_7_gram11_run : box14695_7_gram1_right.bind (run row14695Orientation.signs 13 0xa2858273a263a653a352a5326532a28132418231723021304320) = box14695_7_gram11_run0 :=
  box14695_7_gram11_run0_eq

def box14695_7_gram11 : Tree 12 := .close 13 0xa2858273a263a653a352a5326532a28132418231723021304320
private theorem box14695_7_gram11_checked : box14695_7_gram11.checkToFrom row14695Orientation.signs (fun _ => false) box14695_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box14695_7_gram11_run (by decide +kernel)

def box14695_7_gram1 : Tree 12 := .split 3 0xa29772933290 2 3 (76346444226914) box14695_7_gram2 box14695_7_gram11
private theorem box14695_7_gram1_checked : box14695_7_gram1.checkToFrom row14695Orientation.signs (fun _ => false) box14695_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box14695_7_gram1_run box14695_7_gram1_left_eq box14695_7_gram1_right_eq box14695_7_gram2_checked box14695_7_gram11_checked

private theorem box14695_7_gram12_run : box14695_7_gram0_right.bind (run row14695Orientation.signs 0 0x0) = box14695_7_gram0_right :=
  run_from_zero row14695Orientation.signs 0 box14695_7_gram0_right

private def box14695_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_7_gram0_right 0 0 2 3 (79629502855513) false).map Grid.toRows)
private def box14695_7_gram12_left : Option (Grid 12) := box14695_7_gram12_leftRows.map Grid.ofRows
private theorem box14695_7_gram12_left_eq : splitChild? row14695Orientation.signs box14695_7_gram0_right 0 0 2 3 (79629502855513) false = box14695_7_gram12_left := by decide +kernel

private def box14695_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_7_gram0_right 0 0 2 3 (79629502855513) true).map Grid.toRows)
private def box14695_7_gram12_right : Option (Grid 12) := box14695_7_gram12_rightRows.map Grid.ofRows
private theorem box14695_7_gram12_right_eq : splitChild? row14695Orientation.signs box14695_7_gram0_right 0 0 2 3 (79629502855513) true = box14695_7_gram12_right := by decide +kernel

private def box14695_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_7_gram12_left.bind (run row14695Orientation.signs 1 0x2130))).map Grid.toRows)
private def box14695_7_gram13_run0 : Option (Grid 12) := box14695_7_gram13_run0Rows.map Grid.ofRows
private theorem box14695_7_gram13_run0_eq : (box14695_7_gram12_left.bind (run row14695Orientation.signs 1 0x2130)) = box14695_7_gram13_run0 := by decide +kernel

private theorem box14695_7_gram13_run : box14695_7_gram12_left.bind (run row14695Orientation.signs 1 0x2130) = box14695_7_gram13_run0 :=
  box14695_7_gram13_run0_eq

private def box14695_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_7_gram13_run0 0 0 2 9 (-67545793703079) false).map Grid.toRows)
private def box14695_7_gram13_left : Option (Grid 12) := box14695_7_gram13_leftRows.map Grid.ofRows
private theorem box14695_7_gram13_left_eq : splitChild? row14695Orientation.signs box14695_7_gram13_run0 0 0 2 9 (-67545793703079) false = box14695_7_gram13_left := by decide +kernel

private def box14695_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_7_gram13_run0 0 0 2 9 (-67545793703079) true).map Grid.toRows)
private def box14695_7_gram13_right : Option (Grid 12) := box14695_7_gram13_rightRows.map Grid.ofRows
private theorem box14695_7_gram13_right_eq : splitChild? row14695Orientation.signs box14695_7_gram13_run0 0 0 2 9 (-67545793703079) true = box14695_7_gram13_right := by decide +kernel

private def box14695_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_7_gram13_left.bind (run row14695Orientation.signs 1 0xa296))).map Grid.toRows)
private def box14695_7_gram14_run0 : Option (Grid 12) := box14695_7_gram14_run0Rows.map Grid.ofRows
private theorem box14695_7_gram14_run0_eq : (box14695_7_gram13_left.bind (run row14695Orientation.signs 1 0xa296)) = box14695_7_gram14_run0 := by decide +kernel

private theorem box14695_7_gram14_run : box14695_7_gram13_left.bind (run row14695Orientation.signs 1 0xa296) = box14695_7_gram14_run0 :=
  box14695_7_gram14_run0_eq

private def box14695_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_7_gram14_run0 0 0 2 3 (50388052164146) false).map Grid.toRows)
private def box14695_7_gram14_left : Option (Grid 12) := box14695_7_gram14_leftRows.map Grid.ofRows
private theorem box14695_7_gram14_left_eq : splitChild? row14695Orientation.signs box14695_7_gram14_run0 0 0 2 3 (50388052164146) false = box14695_7_gram14_left := by decide +kernel

private def box14695_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_7_gram14_run0 0 0 2 3 (50388052164146) true).map Grid.toRows)
private def box14695_7_gram14_right : Option (Grid 12) := box14695_7_gram14_rightRows.map Grid.ofRows
private theorem box14695_7_gram14_right_eq : splitChild? row14695Orientation.signs box14695_7_gram14_run0 0 0 2 3 (50388052164146) true = box14695_7_gram14_right := by decide +kernel

private def box14695_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_7_gram14_left.bind (run row14695Orientation.signs 32 0x21a4a15442a3a563a6534253a543a392a372a1726532a281a2414321213032102197518772938193719382734253a17291727532432121303210a2972197a2964285729371938273a7929172927121303210a697219772934391a781943172988293a1938193719391322130))).map Grid.toRows)
private def box14695_7_gram15_run0 : Option (Grid 12) := box14695_7_gram15_run0Rows.map Grid.ofRows
private theorem box14695_7_gram15_run0_eq : (box14695_7_gram14_left.bind (run row14695Orientation.signs 32 0x21a4a15442a3a563a6534253a543a392a372a1726532a281a2414321213032102197518772938193719382734253a17291727532432121303210a2972197a2964285729371938273a7929172927121303210a697219772934391a781943172988293a1938193719391322130)) = box14695_7_gram15_run0 := by decide +kernel

private def box14695_7_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_7_gram15_run0.bind (run row14695Orientation.signs 22 0x21a4a15442a3a563a6534253a543a392a372a1726532a281a241432121303210219751877293819371938273))).map Grid.toRows)
private def box14695_7_gram15_run32 : Option (Grid 12) := box14695_7_gram15_run32Rows.map Grid.ofRows
private theorem box14695_7_gram15_run32_eq : (box14695_7_gram15_run0.bind (run row14695Orientation.signs 22 0x21a4a15442a3a563a6534253a543a392a372a1726532a281a241432121303210219751877293819371938273)) = box14695_7_gram15_run32 := by decide +kernel

private theorem box14695_7_gram15_run : box14695_7_gram14_left.bind (run row14695Orientation.signs 54 0x21a4a15442a3a563a6534253a543a392a372a1726532a281a2414321213032102197518772938193719382734253a17291727532432121303210a2972197a2964285729371938273a7929172927121303210a697219772934391a781943172988293a1938193719391322130) = box14695_7_gram15_run32 :=
  run_from_eq row14695Orientation.signs 32 22 0x21a4a15442a3a563a6534253a543a392a372a1726532a281a2414321213032102197518772938193719382734253a17291727532432121303210a2972197a2964285729371938273a7929172927121303210a697219772934391a781943172988293a1938193719391322130 box14695_7_gram15_run0_eq (box14695_7_gram15_run32_eq)

def box14695_7_gram15 : Tree 12 := .close 54 0x21a4a15442a3a563a6534253a543a392a372a1726532a281a2414321213032102197518772938193719382734253a17291727532432121303210a2972197a2964285729371938273a7929172927121303210a697219772934391a781943172988293a1938193719391322130
private theorem box14695_7_gram15_checked : box14695_7_gram15.checkToFrom row14695Orientation.signs (fun _ => false) box14695_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box14695_7_gram15_run (by decide +kernel)

private def box14695_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_7_gram14_right.bind (run row14695Orientation.signs 5 0xa792a281823172302130))).map Grid.toRows)
private def box14695_7_gram16_run0 : Option (Grid 12) := box14695_7_gram16_run0Rows.map Grid.ofRows
private theorem box14695_7_gram16_run0_eq : (box14695_7_gram14_right.bind (run row14695Orientation.signs 5 0xa792a281823172302130)) = box14695_7_gram16_run0 := by decide +kernel

private theorem box14695_7_gram16_run : box14695_7_gram14_right.bind (run row14695Orientation.signs 5 0xa792a281823172302130) = box14695_7_gram16_run0 :=
  box14695_7_gram16_run0_eq

def box14695_7_gram16 : Tree 12 := .close 5 0xa792a281823172302130
private theorem box14695_7_gram16_checked : box14695_7_gram16.checkToFrom row14695Orientation.signs (fun _ => false) box14695_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box14695_7_gram16_run (by decide +kernel)

def box14695_7_gram14 : Tree 12 := .split 1 0xa296 2 3 (50388052164146) box14695_7_gram15 box14695_7_gram16
private theorem box14695_7_gram14_checked : box14695_7_gram14.checkToFrom row14695Orientation.signs (fun _ => false) box14695_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box14695_7_gram14_run box14695_7_gram14_left_eq box14695_7_gram14_right_eq box14695_7_gram15_checked box14695_7_gram16_checked

private def box14695_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_7_gram13_right.bind (run row14695Orientation.signs 7 0x9721729021303210729882932193))).map Grid.toRows)
private def box14695_7_gram17_run0 : Option (Grid 12) := box14695_7_gram17_run0Rows.map Grid.ofRows
private theorem box14695_7_gram17_run0_eq : (box14695_7_gram13_right.bind (run row14695Orientation.signs 7 0x9721729021303210729882932193)) = box14695_7_gram17_run0 := by decide +kernel

private theorem box14695_7_gram17_run : box14695_7_gram13_right.bind (run row14695Orientation.signs 7 0x9721729021303210729882932193) = box14695_7_gram17_run0 :=
  box14695_7_gram17_run0_eq

def box14695_7_gram17 : Tree 12 := .close 7 0x9721729021303210729882932193
private theorem box14695_7_gram17_checked : box14695_7_gram17.checkToFrom row14695Orientation.signs (fun _ => false) box14695_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box14695_7_gram17_run (by decide +kernel)

def box14695_7_gram13 : Tree 12 := .split 1 0x2130 2 9 (-67545793703079) box14695_7_gram14 box14695_7_gram17
private theorem box14695_7_gram13_checked : box14695_7_gram13.checkToFrom row14695Orientation.signs (fun _ => false) box14695_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box14695_7_gram13_run box14695_7_gram13_left_eq box14695_7_gram13_right_eq box14695_7_gram14_checked box14695_7_gram17_checked

private def box14695_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_7_gram12_right.bind (run row14695Orientation.signs 8 0x21a8a297a29682739271324172302130))).map Grid.toRows)
private def box14695_7_gram18_run0 : Option (Grid 12) := box14695_7_gram18_run0Rows.map Grid.ofRows
private theorem box14695_7_gram18_run0_eq : (box14695_7_gram12_right.bind (run row14695Orientation.signs 8 0x21a8a297a29682739271324172302130)) = box14695_7_gram18_run0 := by decide +kernel

private theorem box14695_7_gram18_run : box14695_7_gram12_right.bind (run row14695Orientation.signs 8 0x21a8a297a29682739271324172302130) = box14695_7_gram18_run0 :=
  box14695_7_gram18_run0_eq

def box14695_7_gram18 : Tree 12 := .close 8 0x21a8a297a29682739271324172302130
private theorem box14695_7_gram18_checked : box14695_7_gram18.checkToFrom row14695Orientation.signs (fun _ => false) box14695_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box14695_7_gram18_run (by decide +kernel)

def box14695_7_gram12 : Tree 12 := .split 0 0x0 2 3 (79629502855513) box14695_7_gram13 box14695_7_gram18
private theorem box14695_7_gram12_checked : box14695_7_gram12.checkToFrom row14695Orientation.signs (fun _ => false) box14695_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box14695_7_gram12_run box14695_7_gram12_left_eq box14695_7_gram12_right_eq box14695_7_gram13_checked box14695_7_gram18_checked

def box14695_7_gram0 : Tree 12 := .split 6 0xa697a5844253403132607230 2 9 (-113944985933378) box14695_7_gram1 box14695_7_gram12
private theorem box14695_7_gram0_checked : box14695_7_gram0.checkToFrom row14695Orientation.signs (fun _ => false) box14695_7_start = true :=
  Tree.checkToFrom_split_eq box14695_7_gram0_run box14695_7_gram0_left_eq box14695_7_gram0_right_eq box14695_7_gram1_checked box14695_7_gram12_checked

def box14695_7 : CoherenceTree 12 := .box box14695_7_gram0

theorem box14695_7_checked : box14695_7.withAngles row14695Pattern row14695Orientation.signs row14695Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14695Pattern) (s := row14695Orientation.signs) (cuts := row14695Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box14695_7_gram0)
    box14695_7_start_eq box14695_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
